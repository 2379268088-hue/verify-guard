"""Three-stage deterministic refactor-aware alignment of Base and Head CaseIRs."""

from __future__ import annotations

from collections.abc import Sequence
import dataclasses

from verify_guard.types import AlignedCasePair, CaseIR, ExpectationPair

_SIMILARITY_THRESHOLD: float = 0.5


def _case_key(case: CaseIR) -> tuple[str, str]:
    return (case.file_path, case.qualname)


def _expectation_key(exp: ExpectationPair) -> tuple[str, tuple[tuple[str, str], ...], str, int]:
    args_sig = tuple((lit.kind.value, lit.canonical_text) for lit in exp.args_literals) + tuple(
        (f"{k}={lit.kind.value}", lit.canonical_text) for k, lit in exp.kwargs_literals
    )
    exp_sig = f"{exp.expected_literal.kind.value}:{exp.expected_literal.canonical_text}"
    return (exp.target_func.split(".")[-1], args_sig, exp_sig, exp.polarity)


def _case_signature(case: CaseIR) -> set[str]:
    sig: set[str] = set()
    for a in case.assertions:
        sig.add(f"assert:{a.canonical_expr}")
        sig.add(f"op:{a.kind.value}:{a.operator}")
    for e in case.expectations:
        fn_short, args_sig, exp_sig, pol = _expectation_key(e)
        sig.add(f"exp:{fn_short}:{args_sig!r}:{exp_sig}:{pol}")
    for sym in case.called_sut_symbols:
        sig.add(f"call:{sym.split('.')[-1]}")
    return sig


def _jaccard(left: set[str], right: set[str]) -> float:
    if not left and not right:
        return 0.0
    if not left or not right:
        return 0.0
    inter = len(left & right)
    union = len(left | right)
    return inter / union if union else 0.0


def _mark_all_expectations_new(case: CaseIR) -> CaseIR:
    if not case.expectations:
        return case
    updated = tuple(dataclasses.replace(exp, from_base_ref=False) for exp in case.expectations)
    return dataclasses.replace(case, expectations=updated)


def align_cases(
    base_cases: Sequence[CaseIR],
    head_cases: Sequence[CaseIR],
) -> tuple[
    tuple[AlignedCasePair, ...],
    tuple[CaseIR, ...],
    tuple[CaseIR, ...],
    tuple[CaseIR, ...],
]:
    """Align Base and Head CaseIRs across exact, moved/renamed, and @parametrize stages.

    Returns:
        (aligned_pairs, deleted_base_cases, added_head_cases, updated_all_head_cases)
        where ExpectationPair.from_base_ref is set to False on brand-new tests and newly
        added expectation rows, and True on expectations originating from Base.
    """
    ordered_base = sorted(base_cases, key=lambda c: (c.file_path, c.start_line, c.qualname))
    ordered_head = sorted(head_cases, key=lambda c: (c.file_path, c.start_line, c.qualname))

    aligned: list[AlignedCasePair] = []

    # ------------------------------------------------------------------
    # Stage 1: Exact (file_path, qualname) alignment
    # ------------------------------------------------------------------
    base_by_key: dict[tuple[str, str], CaseIR] = {_case_key(c): c for c in ordered_base}
    head_by_key: dict[tuple[str, str], CaseIR] = {_case_key(c): c for c in ordered_head}
    exact_keys = sorted(set(base_by_key.keys()) & set(head_by_key.keys()))
    exact_key_set = set(exact_keys)

    for key in exact_keys:
        aligned.append(
            AlignedCasePair(
                match_kind="exact",
                base_cases=(base_by_key[key],),
                head_cases=(head_by_key[key],),
            )
        )

    rem_base = [c for c in ordered_base if _case_key(c) not in exact_key_set]
    rem_head = [c for c in ordered_head if _case_key(c) not in exact_key_set]

    # ------------------------------------------------------------------
    # Stage 2a: Exact canonical AST SHA-256 or cross-file same-qualname move
    # ------------------------------------------------------------------
    used_base_2a: set[int] = set()
    used_head_2a: set[int] = set()

    for b_idx, b in enumerate(rem_base):
        for h_idx, h in enumerate(rem_head):
            if h_idx in used_head_2a:
                continue
            if b.canonical_ast_sha256 and b.canonical_ast_sha256 == h.canonical_ast_sha256:
                kind = "moved" if b.file_path != h.file_path else "renamed"
                aligned.append(AlignedCasePair(match_kind=kind, base_cases=(b,), head_cases=(h,)))
                used_base_2a.add(b_idx)
                used_head_2a.add(h_idx)
                break

    for b_idx, b in enumerate(rem_base):
        if b_idx in used_base_2a:
            continue
        for h_idx, h in enumerate(rem_head):
            if h_idx in used_head_2a:
                continue
            if b.qualname == h.qualname and b.file_path != h.file_path:
                aligned.append(
                    AlignedCasePair(match_kind="moved", base_cases=(b,), head_cases=(h,))
                )
                used_base_2a.add(b_idx)
                used_head_2a.add(h_idx)
                break

    rem_base_2b = [c for idx, c in enumerate(rem_base) if idx not in used_base_2a]
    rem_head_2b = [c for idx, c in enumerate(rem_head) if idx not in used_head_2a]

    # ------------------------------------------------------------------
    # Stage 2b & Stage 3: Distinguish N-to-1 @parametrize consolidation FIRST
    # before greedy 1-to-1 rename matching steals one member of a consolidated group!
    # ------------------------------------------------------------------
    consumed_base_3: set[int] = set()
    consumed_head_3: set[int] = set()

    for h_idx, h in enumerate(rem_head_2b):
        if h.effective_case_count < 2:
            continue
        h_exp_keys = {_expectation_key(e) for e in h.expectations}
        h_sut_shorts = {s.split(".")[-1] for s in h.called_sut_symbols}
        h_ops = {(a.kind, a.operator) for a in h.assertions}

        matched_b_indices: list[int] = []
        for b_idx, b in enumerate(rem_base_2b):
            if b_idx in consumed_base_3:
                continue
            b_exp_keys = {_expectation_key(e) for e in b.expectations}
            b_sut_shorts = {s.split(".")[-1] for s in b.called_sut_symbols}
            b_ops = {(a.kind, a.operator) for a in b.assertions}

            if b_exp_keys and h_exp_keys and b_exp_keys.issubset(h_exp_keys):
                matched_b_indices.append(b_idx)
            elif (
                b_sut_shorts
                and b_sut_shorts.issubset(h_sut_shorts)
                and b_ops
                and b_ops.issubset(h_ops)
            ):
                matched_b_indices.append(b_idx)

        if len(matched_b_indices) >= 2:
            aligned.append(
                AlignedCasePair(
                    match_kind="parametrized_consolidation",
                    base_cases=tuple(rem_base_2b[i] for i in matched_b_indices),
                    head_cases=(h,),
                )
            )
            consumed_base_3.update(matched_b_indices)
            consumed_head_3.add(h_idx)

    rem_base_2c = [c for idx, c in enumerate(rem_base_2b) if idx not in consumed_base_3]
    rem_head_2c = [c for idx, c in enumerate(rem_head_2b) if idx not in consumed_head_3]

    # ------------------------------------------------------------------
    # Stage 2c: Deterministic highest-score bipartite rename/move alignment
    # ------------------------------------------------------------------
    candidate_scores: list[tuple[float, str, str, int, int]] = []
    base_sigs = [_case_signature(b) for b in rem_base_2c]
    head_sigs = [_case_signature(h) for h in rem_head_2c]

    for b_idx, b in enumerate(rem_base_2c):
        b_assertions = {a.canonical_expr for a in b.assertions}
        for h_idx, h in enumerate(rem_head_2c):
            h_assertions = {a.canonical_expr for a in h.assertions}
            if b_assertions and b_assertions == h_assertions:
                score = 0.95
            else:
                score = _jaccard(base_sigs[b_idx], head_sigs[h_idx])
            if score >= _SIMILARITY_THRESHOLD:
                candidate_scores.append((-score, b.nodeid, h.nodeid, b_idx, h_idx))

    candidate_scores.sort()
    used_base_2c: set[int] = set()
    used_head_2c: set[int] = set()

    for _neg_score, _b_id, _h_id, b_idx, h_idx in candidate_scores:
        if b_idx in used_base_2c or h_idx in used_head_2c:
            continue
        b = rem_base_2c[b_idx]
        h = rem_head_2c[h_idx]
        kind = "moved" if b.file_path != h.file_path else "renamed"
        aligned.append(AlignedCasePair(match_kind=kind, base_cases=(b,), head_cases=(h,)))
        used_base_2c.add(b_idx)
        used_head_2c.add(h_idx)

    deleted_base_cases = tuple(
        c for idx, c in enumerate(rem_base_2c) if idx not in used_base_2c
    )
    added_head_cases = tuple(
        _mark_all_expectations_new(c)
        for idx, c in enumerate(rem_head_2c)
        if idx not in used_head_2c
    )

    # ------------------------------------------------------------------
    # Provenance tagging: preserve from_base_ref=True only for Base expectations
    # ------------------------------------------------------------------
    all_base_exp_keys = {
        _expectation_key(e) for b_case in ordered_base for e in b_case.expectations
    }
    updated_head_by_key: dict[tuple[str, str], CaseIR] = {
        _case_key(c): c for c in added_head_cases
    }

    rebuilt_aligned: list[AlignedCasePair] = []
    for pair in aligned:
        pair_base_exp_keys = {
            _expectation_key(e) for b_case in pair.base_cases for e in b_case.expectations
        } | all_base_exp_keys
        updated_heads: list[CaseIR] = []
        for h_case in pair.head_cases:
            new_exps = tuple(
                dataclasses.replace(
                    e,
                    from_base_ref=(_expectation_key(e) in pair_base_exp_keys),
                )
                for e in h_case.expectations
            )
            updated_h = dataclasses.replace(h_case, expectations=new_exps)
            updated_heads.append(updated_h)
            updated_head_by_key[_case_key(updated_h)] = updated_h

        rebuilt_aligned.append(
            AlignedCasePair(
                match_kind=pair.match_kind,
                base_cases=pair.base_cases,
                head_cases=tuple(updated_heads),
            )
        )

    rebuilt_aligned.sort(
        key=lambda p: (
            p.head_cases[0].file_path if p.head_cases else p.base_cases[0].file_path,
            p.head_cases[0].start_line if p.head_cases else p.base_cases[0].start_line,
            p.head_cases[0].qualname if p.head_cases else p.base_cases[0].qualname,
        )
    )
    updated_all_head = tuple(
        updated_head_by_key.get(_case_key(c), c) for c in ordered_head
    )

    return (
        tuple(rebuilt_aligned),
        deleted_base_cases,
        added_head_cases,
        updated_all_head,
    )


__all__ = ["align_cases"]
