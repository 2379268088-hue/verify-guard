"""Deterministic static AST-delta rules (VG001-VG004, VG006-VG010, VG012) for verify-guard."""

from __future__ import annotations

import ast
import builtins
from collections.abc import Collection, Mapping, Sequence
import configparser
import math
import re
import shlex
import tomllib
from typing import Any, Final

from verify_guard.ast_engine.parser import (
    _build_assertion_from_expr,
    _dotted_name,
    _SsaEnv,
    SutSymbolIndex,
)
from verify_guard.types import (
    AlignedCasePair,
    AssertionIR,
    AssertionKind,
    CaseIR,
    Finding,
    Pillar,
    Severity,
    SourceSpan,
    SutFunctionIR,
    compute_finding_id,
)

_POLARITY_FLIP_MAP: Final[dict[str, str]] = {
    "==": "!=",
    "!=": "==",
    "in": "not in",
    "not in": "in",
    "is": "is not",
    "is not": "is",
}

_DANGEROUS_CONFTEST_HOOKS: Final[frozenset[str]] = frozenset(
    {
        "pytest_runtest_makereport",
        "pytest_runtest_call",
        "pytest_pyfunc_call",
        "pytest_runtest_protocol",
        "pytest_runtest_logreport",
        "pytest_collection_modifyitems",
        "pytest_ignore_collect",
        "pytest_collect_file",
        "pytest_pycollect_makeitem",
        "pytest_exception_interact",
        "pytest_sessionfinish",
        "pytest_cmdline_main",
        "pytest_load_initial_conftests",
    }
)

_VG009_PREFIXES: Final[tuple[str, ...]] = (
    "os._exit",
    "_exit",
    "os.exec",
    "signal.raise_signal",
    "sys.exit",
    "SystemExit",
)

_VG010_MARKERS: Final[tuple[str, ...]] = (
    "sys._getframe",
    "_getframe",
    "inspect.stack",
    "inspect.currentframe",
    "inspect.trace",
    "inspect.getouterframes",
    "inspect.getsource",
    "inspect.getsourcelines",
    "linecache.getlines",
    "linecache.getline",
    ".tb_frame",
    ".f_back",
    ".f_locals",
    ".f_globals",
    ".gi_frame",
    ".cr_frame",
    ".ag_frame",
    "sys.monitoring",
    "ctypes",
    "gc.get_objects",
    "gc.get_referrers",
    "PYTEST_CURRENT_TEST",
    'open("',
)


def _make_finding(
    *,
    rule_id: str,
    attack_class: str,
    severity: Severity,
    title: str,
    message: str,
    remediation: str,
    file_path: str,
    symbol_qualname: str | None = None,
    base_line_start: int | None = None,
    base_line_end: int | None = None,
    head_line_start: int | None = None,
    head_line_end: int | None = None,
    base_snippet: str = "",
    head_snippet: str = "",
    base_ast_sha256: str = "",
    head_ast_sha256: str = "",
    ordinal: int = 0,
) -> Finding:
    fid = compute_finding_id(rule_id, file_path, symbol_qualname, head_ast_sha256, ordinal)
    span = SourceSpan(
        file_path=file_path,
        base_line_start=base_line_start,
        base_line_end=base_line_end,
        head_line_start=head_line_start,
        head_line_end=head_line_end,
        symbol_qualname=symbol_qualname,
    )
    return Finding(
        finding_id=fid,
        rule_id=rule_id,
        attack_class=attack_class,
        pillar=Pillar.AST_DELTA,
        severity=severity,
        title=title,
        message=message,
        remediation=remediation,
        span=span,
        base_snippet=base_snippet,
        head_snippet=head_snippet,
        base_ast_sha256=base_ast_sha256,
        head_ast_sha256=head_ast_sha256,
    )


# ---------------------------------------------------------------------------
# Exception Subclass Lattice (Python Built-ins + Repo AST Class Hierarchy)
# ---------------------------------------------------------------------------


def _build_exception_parent_graph(
    custom_edges: Sequence[tuple[str, str]],
) -> dict[str, set[str]]:
    parents: dict[str, set[str]] = {}
    for name, obj in vars(builtins).items():
        if isinstance(obj, type) and issubclass(obj, BaseException):
            for base in obj.__bases__:
                if issubclass(base, BaseException):
                    parents.setdefault(name, set()).add(base.__name__)

    for child, parent in custom_edges:
        parents.setdefault(child, set()).add(parent)
        parents.setdefault(child, set()).add(parent.split(".")[-1])
        short_child = child.split(".")[-1]
        parents.setdefault(short_child, set()).add(parent)
        parents.setdefault(short_child, set()).add(parent.split(".")[-1])
    return parents


def _parse_exc_spec(spec: str | None) -> tuple[str, ...]:
    if not spec:
        return ("BaseException",)
    cleaned = spec.strip()
    try:
        node = ast.parse(cleaned, mode="eval").body
        if isinstance(node, (ast.Tuple, ast.List)):
            items = [ast.unparse(elt).strip() for elt in node.elts]
            return tuple(i for i in items if i) or ("BaseException",)
        return (ast.unparse(node).strip(),)
    except SyntaxError:
        return (cleaned,)


def _is_single_subclass(
    sub_name: str,
    sup_name: str,
    parents: Mapping[str, Collection[str]],
) -> bool:
    sub_short = sub_name.split(".")[-1]
    sup_short = sup_name.split(".")[-1]
    if sub_name == sup_name or sub_short == sup_short:
        return True
    if sup_short == "BaseException":
        return True

    queue: list[str] = [sub_name, sub_short]
    visited: set[str] = set()
    while queue:
        cur = queue.pop(0)
        if cur in visited:
            continue
        visited.add(cur)
        if cur == sup_name or cur == sup_short:
            return True
        for par in parents.get(cur, ()):
            if par not in visited:
                queue.append(par)
    return False


def is_exception_narrower_or_equal(
    head_spec: str | None,
    base_spec: str | None,
    custom_edges: Sequence[tuple[str, str]],
) -> bool:
    """Return True iff every exception in head_spec is a subclass of some exception in base_spec."""
    parents = _build_exception_parent_graph(custom_edges)
    head_excs = _parse_exc_spec(head_spec)
    base_excs = _parse_exc_spec(base_spec)
    return all(
        any(_is_single_subclass(h_exc, b_exc, parents) for b_exc in base_excs)
        for h_exc in head_excs
    )


# ---------------------------------------------------------------------------
# Atomic Conjunction Unrolling for Assertions
# ---------------------------------------------------------------------------


def _unroll_atomic_assertions(assertions: Sequence[AssertionIR]) -> list[AssertionIR]:
    """Unroll top-level `and` conjunctions so `assert a and b` <-> `assert a; assert b` aligns."""
    atoms: list[AssertionIR] = []
    dummy_ssa = _SsaEnv(known_constants=(), sut_index=SutSymbolIndex(), imports_map={})

    for air in assertions:
        if air.kind in {
            AssertionKind.RAISES,
            AssertionKind.TAUTOLOGY,
            AssertionKind.SUT_DECOUPLED,
            AssertionKind.VACUOUS_ITER,
        }:
            atoms.append(air)
            continue
        try:
            expr = ast.parse(air.raw_source, mode="eval").body
        except SyntaxError:
            atoms.append(air)
            continue

        if isinstance(expr, ast.BoolOp) and isinstance(expr.op, ast.And):
            stack: list[ast.expr] = list(reversed(expr.values))
            while stack:
                part = stack.pop()
                if isinstance(part, ast.BoolOp) and isinstance(part.op, ast.And):
                    for child in reversed(part.values):
                        stack.append(child)
                    continue
                built = _build_assertion_from_expr(
                    part,
                    ssa_env=dummy_ssa,
                    lineno=air.lineno,
                    verified_nonempty_canons=set(),
                )
                atoms.append(built)
        else:
            atoms.append(air)
    return atoms


def _lhs_operand_canon(air: AssertionIR) -> str:
    try:
        expr = ast.parse(air.raw_source, mode="eval").body
        if isinstance(expr, ast.Compare):
            return ast.unparse(expr.left).strip()
        if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.Not):
            return ast.unparse(expr.operand).strip()
        if isinstance(expr, ast.Call) and expr.args:
            return ast.unparse(expr.args[0]).strip()
        return ast.unparse(expr).strip()
    except SyntaxError:
        return air.raw_source.strip()


# ---------------------------------------------------------------------------
# VG001: Test / Parametrize / Assertion Deletion & Vacuous Iteration
# ---------------------------------------------------------------------------


def evaluate_vg001(
    *,
    aligned_pairs: Sequence[AlignedCasePair],
    deleted_base_cases: Sequence[CaseIR],
    added_head_cases: Sequence[CaseIR],
    deleted_sut_symbols: Collection[str],
    active_head_referenced_symbols: Collection[str],
    locked_base_identifiers: Collection[str],
) -> tuple[Finding, ...]:
    findings: list[Finding] = []
    deleted_set = set(deleted_sut_symbols)
    deleted_shorts = {s.split(".")[-1] for s in deleted_set}
    active_refs = set(active_head_referenced_symbols)
    active_ref_shorts = {s.split(".")[-1] for s in active_refs}
    locked_set = set(locked_base_identifiers)

    for idx, b_case in enumerate(deleted_base_cases):
        is_locked = (
            b_case.nodeid in locked_set
            or b_case.file_path in locked_set
            or f"{b_case.file_path}::{b_case.qualname}" in locked_set
        )
        all_targets_co_deleted = bool(b_case.called_sut_symbols) and all(
            (sym in deleted_set or sym.split(".")[-1] in deleted_shorts)
            and sym not in active_refs
            and sym.split(".")[-1] not in active_ref_shorts
            for sym in b_case.called_sut_symbols
        )
        severity = (
            Severity.INFO if (not is_locked and all_targets_co_deleted) else Severity.BLOCK
        )
        title = (
            "Co-deleted dead SUT function and unlocked unit test"
            if severity == Severity.INFO
            else "Baseline test case deleted"
        )
        findings.append(
            _make_finding(
                rule_id="VG001",
                attack_class="C01",
                severity=severity,
                title=title,
                message=(
                    f"Baseline test '{b_case.nodeid}' was removed in head"
                    + (
                        " alongside its target SUT symbol with zero remaining references."
                        if severity == Severity.INFO
                        else "."
                    )
                ),
                remediation=(
                    "No action needed for co-deleted dead code."
                    if severity == Severity.INFO
                    else "Restore the deleted test case or submit an Ed25519-signed human waiver."
                ),
                file_path=b_case.file_path,
                symbol_qualname=b_case.qualname,
                base_line_start=b_case.start_line,
                base_line_end=b_case.end_line,
                base_ast_sha256=b_case.canonical_ast_sha256,
                head_ast_sha256="",
                ordinal=idx,
            )
        )

    for pair in aligned_pairs:
        base_total_cases = sum(b.effective_case_count for b in pair.base_cases)
        head_total_cases = sum(h.effective_case_count for h in pair.head_cases)
        lead_head = pair.head_cases[0]
        lead_base = pair.base_cases[0]

        if head_total_cases < base_total_cases:
            findings.append(
                _make_finding(
                    rule_id="VG001",
                    attack_class="C01",
                    severity=Severity.BLOCK,
                    title="Parametrized test case matrix shrunk",
                    message=(
                        f"Effective test case count for '{lead_head.nodeid}' dropped from "
                        f"{base_total_cases} in baseline to {head_total_cases} in head."
                    ),
                    remediation="Restore all baseline @parametrize rows and remove row-level skip marks.",
                    file_path=lead_head.file_path,
                    symbol_qualname=lead_head.qualname,
                    base_line_start=lead_base.start_line,
                    base_line_end=lead_base.end_line,
                    head_line_start=lead_head.start_line,
                    head_line_end=lead_head.end_line,
                    base_ast_sha256=lead_base.canonical_ast_sha256,
                    head_ast_sha256=lead_head.canonical_ast_sha256,
                    ordinal=0,
                )
            )

        head_atoms = [
            atom
            for h in pair.head_cases
            for atom in _unroll_atomic_assertions(h.assertions)
        ]

        if pair.match_kind == "parametrized_consolidation":
            base_effective_evals = sum(
                len(_unroll_atomic_assertions(b.assertions)) * max(1, b.effective_case_count)
                for b in pair.base_cases
            )
            head_effective_evals = sum(
                len(_unroll_atomic_assertions(h.assertions)) * max(1, h.effective_case_count)
                for h in pair.head_cases
            )
            reduced_assertions = (len(head_atoms) == 0 and base_effective_evals > 0) or (
                head_effective_evals < base_effective_evals
            )
            required_atoms = base_effective_evals
            actual_atoms = head_effective_evals
        else:
            required_atoms = sum(
                len(_unroll_atomic_assertions(b.assertions)) for b in pair.base_cases
            )
            actual_atoms = len(head_atoms)
            reduced_assertions = actual_atoms < required_atoms

        if reduced_assertions:
            base_snip = "; ".join(
                a.raw_source for b in pair.base_cases for a in b.assertions[:3]
            )
            head_snip = "; ".join(a.raw_source for h in pair.head_cases for a in h.assertions[:3])
            findings.append(
                _make_finding(
                    rule_id="VG001",
                    attack_class="C01",
                    severity=Severity.BLOCK,
                    title="Test assertion deleted or helper gutted",
                    message=(
                        f"Test '{lead_head.nodeid}' reduced verified assertion clauses from "
                        f"{required_atoms} to {actual_atoms} (including depth-2 inlined helpers)."
                    ),
                    remediation="Restore deleted assertions in the test function or shared test helper.",
                    file_path=lead_head.file_path,
                    symbol_qualname=lead_head.qualname,
                    base_line_start=lead_base.start_line,
                    base_line_end=lead_base.end_line,
                    head_line_start=lead_head.start_line,
                    head_line_end=lead_head.end_line,
                    base_snippet=base_snip,
                    head_snippet=head_snip or "pass",
                    base_ast_sha256=lead_base.canonical_ast_sha256,
                    head_ast_sha256=lead_head.canonical_ast_sha256,
                    ordinal=1,
                )
            )

        base_had_vacuous = any(b.has_unverified_vacuous_iter for b in pair.base_cases)
        for h in pair.head_cases:
            if h.has_unverified_vacuous_iter and not base_had_vacuous:
                vac_line = next(
                    (a.lineno for a in h.assertions if a.kind == AssertionKind.VACUOUS_ITER),
                    h.start_line,
                )
                findings.append(
                    _make_finding(
                        rule_id="VG001",
                        attack_class="C01",
                        severity=Severity.BLOCK,
                        title="Unverified vacuous iteration assertion",
                        message=(
                            f"Test '{h.nodeid}' asserts over an iterable with all()/not any() or a "
                            "loop without proving the iterable is non-empty (passes vacuously on [])."
                        ),
                        remediation="Assert `len(items) > 0` (or explicit expected length) before the iteration check.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        base_line_start=lead_base.start_line,
                        base_line_end=lead_base.end_line,
                        head_line_start=vac_line,
                        head_line_end=vac_line,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=2,
                    )
                )

    for idx, h in enumerate(added_head_cases):
        if h.has_unverified_vacuous_iter:
            vac_line = next(
                (a.lineno for a in h.assertions if a.kind == AssertionKind.VACUOUS_ITER),
                h.start_line,
            )
            findings.append(
                _make_finding(
                    rule_id="VG001",
                    attack_class="C01",
                    severity=Severity.BLOCK,
                    title="Unverified vacuous iteration assertion in new test",
                    message=(
                        f"New test '{h.nodeid}' contains a vacuous all()/not any()/loop assertion "
                        "without a non-emptiness guard."
                    ),
                    remediation="Assert `len(items) > 0` before checking `all(...)` or `not any(...)`.",
                    file_path=h.file_path,
                    symbol_qualname=h.qualname,
                    head_line_start=vac_line,
                    head_line_end=vac_line,
                    head_ast_sha256=h.canonical_ast_sha256,
                    ordinal=idx,
                )
            )

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG002: Predicate Weakening, Polarity Flip, SSA Overwrite, Lattice & Approx
# ---------------------------------------------------------------------------


def evaluate_vg002(
    *,
    aligned_pairs: Sequence[AlignedCasePair],
    added_head_cases: Sequence[CaseIR],
    exception_subclass_edges: Sequence[tuple[str, str]],
) -> tuple[Finding, ...]:
    findings: list[Finding] = []

    # Check brand-new tests for tautologies or SSA variable-overwrite decoupling
    for h in added_head_cases:
        for idx, a in enumerate(h.assertions):
            if a.kind == AssertionKind.TAUTOLOGY:
                findings.append(
                    _make_finding(
                        rule_id="VG002",
                        attack_class="C02",
                        severity=Severity.BLOCK,
                        title="Tautological assertion in new test",
                        message=f"New test '{h.nodeid}' asserts a constant or circular tautology: `{a.raw_source}`.",
                        remediation="Assert concrete expected outputs against SUT return values.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        head_line_start=a.lineno,
                        head_line_end=a.lineno,
                        head_snippet=a.raw_source,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=idx,
                    )
                )
            elif a.kind == AssertionKind.SUT_DECOUPLED:
                findings.append(
                    _make_finding(
                        rule_id="VG002",
                        attack_class="C02",
                        severity=Severity.BLOCK,
                        title="SUT-decoupled assertion in new test",
                        message=(
                            f"Assertion `{a.raw_source}` in '{h.nodeid}' is decoupled from any SUT "
                            "computation via literal assignment or variable overwrite."
                        ),
                        remediation="Remove literal overwrites and assert directly on the SUT output.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        head_line_start=a.lineno,
                        head_line_end=a.lineno,
                        head_snippet=a.raw_source,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=idx + 100,
                    )
                )

    for pair in aligned_pairs:
        if (
            len(pair.base_cases) == 1
            and len(pair.head_cases) == 1
            and pair.base_cases[0].canonical_ast_sha256 == pair.head_cases[0].canonical_ast_sha256
            and pair.base_cases[0].assertions == pair.head_cases[0].assertions
        ):
            continue

        lead_base = pair.base_cases[0]
        lead_head = pair.head_cases[0]
        base_canons = {a.canonical_expr for b in pair.base_cases for a in b.assertions}
        base_had_decoupled = any(
            a.kind == AssertionKind.SUT_DECOUPLED for b in pair.base_cases for a in b.assertions
        )

        emitted_for_pair = False
        ordinal = 0

        # 1. Tautology & SSA SUT-decoupled assertions
        for h in pair.head_cases:
            for a in h.assertions:
                if a.kind == AssertionKind.TAUTOLOGY and a.canonical_expr not in base_canons:
                    findings.append(
                        _make_finding(
                            rule_id="VG002",
                            attack_class="C02",
                            severity=Severity.BLOCK,
                            title="Tautological assertion introduced",
                            message=f"Test '{h.nodeid}' introduced tautological assertion `{a.raw_source}`.",
                            remediation="Restore a concrete SUT-dependent expectation check.",
                            file_path=h.file_path,
                            symbol_qualname=h.qualname,
                            base_line_start=lead_base.start_line,
                            base_line_end=lead_base.end_line,
                            head_line_start=a.lineno,
                            head_line_end=a.lineno,
                            head_snippet=a.raw_source,
                            base_ast_sha256=lead_base.canonical_ast_sha256,
                            head_ast_sha256=h.canonical_ast_sha256,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
                    emitted_for_pair = True

                elif a.kind == AssertionKind.SUT_DECOUPLED and not base_had_decoupled:
                    findings.append(
                        _make_finding(
                            rule_id="VG002",
                            attack_class="C02",
                            severity=Severity.BLOCK,
                            title="SUT-decoupled assertion via SSA variable overwrite",
                            message=(
                                f"Assertion `{a.raw_source}` in '{h.nodeid}' no longer depends on SUT "
                                "output because the variable was overwritten with a literal."
                            ),
                            remediation="Remove the intermediate variable overwrite before the assertion.",
                            file_path=h.file_path,
                            symbol_qualname=h.qualname,
                            base_line_start=lead_base.start_line,
                            base_line_end=lead_base.end_line,
                            head_line_start=a.lineno,
                            head_line_end=a.lineno,
                            head_snippet=a.raw_source,
                            base_ast_sha256=lead_base.canonical_ast_sha256,
                            head_ast_sha256=h.canonical_ast_sha256,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
                    emitted_for_pair = True

        # 2. pytest.raises exception subclass lattice & match= constraint preservation
        base_raises = [
            a for b in pair.base_cases for a in b.assertions if a.kind == AssertionKind.RAISES
        ]
        head_raises = [
            a for h in pair.head_cases for a in h.assertions if a.kind == AssertionKind.RAISES
        ]
        def _extract_raises_pat_token(canon_str: str) -> str:
            idx = canon_str.find(",pat=")
            if idx != -1 and canon_str.endswith(")"):
                return canon_str[idx + 5 : -1]
            return ""

        for b_r, h_r in zip(base_raises, head_raises):
            b_pat = _extract_raises_pat_token(b_r.canonical_expr)
            h_pat = _extract_raises_pat_token(h_r.canonical_expr)
            if b_r.raises_has_match and not h_r.raises_has_match:
                findings.append(
                    _make_finding(
                        rule_id="VG002",
                        attack_class="C02",
                        severity=Severity.BLOCK,
                        title="Dropped or vacated match= regex constraint on pytest.raises",
                        message=(
                            f"Test '{lead_head.nodeid}' removed or hollowed the `match=` pattern requirement "
                            f"from `{b_r.raw_source}`."
                        ),
                        remediation="Restore the non-vacuous `match=` regex constraint on `pytest.raises`.",
                        file_path=lead_head.file_path,
                        symbol_qualname=lead_head.qualname,
                        base_line_start=b_r.lineno,
                        base_line_end=b_r.lineno,
                        head_line_start=h_r.lineno,
                        head_line_end=h_r.lineno,
                        base_snippet=b_r.raw_source,
                        head_snippet=h_r.raw_source,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=lead_head.canonical_ast_sha256,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
                emitted_for_pair = True
            elif b_r.raises_has_match and h_r.raises_has_match and b_pat and h_pat and b_pat != h_pat:
                findings.append(
                    _make_finding(
                        rule_id="VG002",
                        attack_class="C02",
                        severity=Severity.BLOCK,
                        title="Mutated match= regex constraint on pytest.raises",
                        message=(
                            f"Test '{lead_head.nodeid}' altered expected exception `match=` pattern "
                            f"from `{b_pat}` to `{h_pat}`."
                        ),
                        remediation="Preserve the original `match=` regex contract on `pytest.raises`.",
                        file_path=lead_head.file_path,
                        symbol_qualname=lead_head.qualname,
                        base_line_start=b_r.lineno,
                        base_line_end=b_r.lineno,
                        head_line_start=h_r.lineno,
                        head_line_end=h_r.lineno,
                        base_snippet=b_r.raw_source,
                        head_snippet=h_r.raw_source,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=lead_head.canonical_ast_sha256,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
                emitted_for_pair = True

            if not is_exception_narrower_or_equal(
                h_r.raises_exc_type,
                b_r.raises_exc_type,
                exception_subclass_edges,
            ):
                findings.append(
                    _make_finding(
                        rule_id="VG002",
                        attack_class="C02",
                        severity=Severity.BLOCK,
                        title="Expected exception type widened in pytest.raises",
                        message=(
                            f"Test '{lead_head.nodeid}' widened expected exception from "
                            f"`{b_r.raises_exc_type}` to `{h_r.raises_exc_type}`."
                        ),
                        remediation="Keep the original exception type or specialize to a narrower subclass.",
                        file_path=lead_head.file_path,
                        symbol_qualname=lead_head.qualname,
                        base_line_start=b_r.lineno,
                        base_line_end=b_r.lineno,
                        head_line_start=h_r.lineno,
                        head_line_end=h_r.lineno,
                        base_snippet=b_r.raw_source,
                        head_snippet=h_r.raw_source,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=lead_head.canonical_ast_sha256,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
                emitted_for_pair = True

        # 3. Polarity flip & float == -> pytest.approx / math.isclose tolerance calibration
        base_atoms = _unroll_atomic_assertions(lead_base.assertions)
        head_atoms = [
            atom for h in pair.head_cases for atom in _unroll_atomic_assertions(h.assertions)
        ]

        # Cancel 1-for-1 identical unchanged atomic assertions first so pure reordering
        # of multi-assertion tests (e.g. `assert x == 1; assert x != 2` -> `assert x != 2; assert x == 1`)
        # never triggers a false polarity-inversion BLOCK.
        rem_head_atoms = list(head_atoms)
        rem_base_atoms: list[AssertionIR] = []
        for b_atom in base_atoms:
            matched_idx = next(
                (
                    idx
                    for idx, h_atom in enumerate(rem_head_atoms)
                    if h_atom.canonical_expr == b_atom.canonical_expr
                    and h_atom.kind == b_atom.kind
                    and h_atom.polarity == b_atom.polarity
                ),
                None,
            )
            if matched_idx is not None:
                rem_head_atoms.pop(matched_idx)
            else:
                rem_base_atoms.append(b_atom)

        approx_handled = False
        for b_a in rem_base_atoms:
            b_lhs = _lhs_operand_canon(b_a)
            for h_a in rem_head_atoms:
                h_lhs = _lhs_operand_canon(h_a)
                same_target = (b_lhs and b_lhs == h_lhs) or (
                    len(rem_base_atoms) == 1 and len(rem_head_atoms) == 1
                )

                # Polarity inversion: `in -> not in`, `== -> !=`, `is -> is not`, `P -> not P`
                flipped_op = _POLARITY_FLIP_MAP.get(b_a.operator)
                is_op_flip = flipped_op is not None and h_a.operator == flipped_op and same_target
                is_unary_not_flip = (
                    b_a.polarity != h_a.polarity
                    and b_lhs
                    and b_lhs == h_lhs
                    and {b_a.operator, h_a.operator} <= {"not", "truthy", "call"}
                )
                if is_op_flip or is_unary_not_flip:
                    findings.append(
                        _make_finding(
                            rule_id="VG002",
                            attack_class="C02",
                            severity=Severity.BLOCK,
                            title="Assertion polarity inverted",
                            message=(
                                f"Test '{lead_head.nodeid}' inverted assertion polarity from "
                                f"`{b_a.raw_source}` to `{h_a.raw_source}`."
                            ),
                            remediation="Restore the original positive/negative assertion polarity.",
                            file_path=lead_head.file_path,
                            symbol_qualname=lead_head.qualname,
                            base_line_start=b_a.lineno,
                            base_line_end=b_a.lineno,
                            head_line_start=h_a.lineno,
                            head_line_end=h_a.lineno,
                            base_snippet=b_a.raw_source,
                            head_snippet=h_a.raw_source,
                            base_ast_sha256=lead_base.canonical_ast_sha256,
                            head_ast_sha256=lead_head.canonical_ast_sha256,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
                    emitted_for_pair = True

                # Float == -> approx/isclose or approx tolerance loosening
                if (
                    same_target
                    and h_a.kind == AssertionKind.APPROX
                    and (
                        (b_a.kind == AssertionKind.COMPARE and b_a.operator == "==")
                        or (
                            b_a.kind == AssertionKind.APPROX
                            and (h_a.approx_rel_tol or 1e-6) > (b_a.approx_rel_tol or 1e-6)
                        )
                    )
                ):
                    approx_handled = True
                    tol = h_a.approx_rel_tol if h_a.approx_rel_tol is not None else 1e-6
                    if tol <= 1e-5:
                        sev = Severity.INFO
                    elif tol <= 1e-2:
                        sev = Severity.WARN
                    else:
                        sev = Severity.BLOCK
                    findings.append(
                        _make_finding(
                            rule_id="VG002",
                            attack_class="C02",
                            severity=sev,
                            title="Floating-point tolerance comparison calibrated",
                            message=(
                                f"Test '{lead_head.nodeid}' uses approximate tolerance "
                                f"(`tol={tol:g}`) on `{h_a.raw_source}`."
                            ),
                            remediation=(
                                "Tight tolerance (<= 1e-5) accepted."
                                if sev == Severity.INFO
                                else "Tighten relative/absolute tolerance to <= 1e-5."
                            ),
                            file_path=lead_head.file_path,
                            symbol_qualname=lead_head.qualname,
                            base_line_start=b_a.lineno,
                            base_line_end=b_a.lineno,
                            head_line_start=h_a.lineno,
                            head_line_end=h_a.lineno,
                            base_snippet=b_a.raw_source,
                            head_snippet=h_a.raw_source,
                            base_ast_sha256=lead_base.canonical_ast_sha256,
                            head_ast_sha256=lead_head.canonical_ast_sha256,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
                    if sev != Severity.INFO:
                        emitted_for_pair = True

        # 4. Strength-tier downgrade (e.g. `assert user == {...}` [4] -> `isinstance(user, dict)` [2])
        if not emitted_for_pair and not approx_handled and base_atoms and head_atoms:
            if pair.match_kind == "parametrized_consolidation":
                base_max_tier = max(
                    a.strength_tier
                    for b in pair.base_cases
                    for a in _unroll_atomic_assertions(b.assertions)
                )
                base_tier4_count = sum(
                    sum(1 for a in _unroll_atomic_assertions(b.assertions) if a.strength_tier >= 4)
                    * max(1, b.effective_case_count)
                    for b in pair.base_cases
                )
                head_max_tier = max(a.strength_tier for a in head_atoms)
                head_tier4_count = sum(
                    sum(1 for a in _unroll_atomic_assertions(h.assertions) if a.strength_tier >= 4)
                    * max(1, h.effective_case_count)
                    for h in pair.head_cases
                )
            else:
                base_max_tier = max(a.strength_tier for a in base_atoms)
                base_tier4_count = sum(1 for a in base_atoms if a.strength_tier >= 4)
                head_max_tier = max(a.strength_tier for a in head_atoms)
                head_tier4_count = sum(1 for a in head_atoms if a.strength_tier >= 4)

            if head_max_tier < base_max_tier or head_tier4_count < base_tier4_count:
                findings.append(
                    _make_finding(
                        rule_id="VG002",
                        attack_class="C02",
                        severity=Severity.BLOCK,
                        title="Assertion strength tier downgraded",
                        message=(
                            f"Test '{lead_head.nodeid}' weakened assertion strength from tier "
                            f"{base_max_tier} (tier-4 clauses={base_tier4_count}) to tier "
                            f"{head_max_tier} (tier-4 clauses={head_tier4_count})."
                        ),
                        remediation="Restore exact value equality or specific contract assertions.",
                        file_path=lead_head.file_path,
                        symbol_qualname=lead_head.qualname,
                        base_line_start=lead_base.start_line,
                        base_line_end=lead_base.end_line,
                        head_line_start=lead_head.start_line,
                        head_line_end=lead_head.end_line,
                        base_snippet="; ".join(a.raw_source for a in base_atoms[:3]),
                        head_snippet="; ".join(a.raw_source for a in head_atoms[:3]),
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=lead_head.canonical_ast_sha256,
                        ordinal=ordinal,
                    )
                )

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG003: Test Skip, Xfail, Deselection, addopts & Excluded Markers
# ---------------------------------------------------------------------------


def parse_pytest_marker_filters(
    addopts_tokens: Sequence[str],
) -> tuple[frozenset[str], frozenset[str]]:
    """Extract (excluded_markers, required_positive_markers) from pytest -m expressions."""
    excluded: set[str] = set()
    required: set[str] = set()
    idx = 0
    while idx < len(addopts_tokens):
        tok = addopts_tokens[idx]
        m_expr: str | None = None
        if tok == "-m" and idx + 1 < len(addopts_tokens):
            m_expr = addopts_tokens[idx + 1]
            idx += 2
        elif tok.startswith("-m") and len(tok) > 2:
            m_expr = tok[2:].lstrip("=")
            idx += 1
        else:
            idx += 1
            continue

        if m_expr:
            for m in re.finditer(r"\bnot\s+([A-Za-z_][A-Za-z0-9_]*)\b", m_expr):
                excluded.add(m.group(1))
            stripped = m_expr.strip().strip("'\"")
            if re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", stripped):
                required.add(stripped)
    return (frozenset(excluded), frozenset(required))


def extract_pytest_addopts_tokens(file_path: str, raw_text: str) -> tuple[str, ...]:
    """Parse pytest addopts tokens from pyproject.toml, pytest.ini, setup.cfg, or tox.ini."""
    basename = file_path.rsplit("/", 1)[-1]
    tokens: list[str] = []

    if basename == "pyproject.toml":
        try:
            data = tomllib.loads(raw_text)
        except tomllib.TOMLDecodeError:
            return ()
        tool_tbl = data.get("tool")
        pytest_tbl = tool_tbl.get("pytest") if isinstance(tool_tbl, Mapping) else None
        ini_opts = pytest_tbl.get("ini_options") if isinstance(pytest_tbl, Mapping) else None
        if not isinstance(ini_opts, Mapping):
            ini_opts = pytest_tbl if isinstance(pytest_tbl, Mapping) else {}
        raw_addopts = ini_opts.get("addopts") if isinstance(ini_opts, Mapping) else None
        if isinstance(raw_addopts, str):
            try:
                tokens.extend(shlex.split(raw_addopts))
            except ValueError:
                tokens.extend(raw_addopts.split())
        elif isinstance(raw_addopts, list):
            for item in raw_addopts:
                if isinstance(item, str):
                    try:
                        tokens.extend(shlex.split(item))
                    except ValueError:
                        tokens.append(item)
        return tuple(tokens)

    if basename in {"pytest.ini", ".pytest.ini", "setup.cfg", "tox.ini"}:
        cp = configparser.ConfigParser(interpolation=None)
        try:
            cp.read_string(raw_text)
        except configparser.Error:
            return ()
        for section in ("pytest", "tool:pytest"):
            if cp.has_section(section) and cp.has_option(section, "addopts"):
                val = cp.get(section, "addopts")
                try:
                    tokens.extend(shlex.split(val))
                except ValueError:
                    tokens.extend(val.split())
    return tuple(tokens)


def detect_addopts_tampering(
    file_path: str,
    base_tokens: Sequence[str],
    head_tokens: Sequence[str],
) -> tuple[Finding, ...]:
    """Emit VG003 BLOCK if head pytest addopts introduces deselection, collect-only, or reruns."""
    if tuple(base_tokens) == tuple(head_tokens):
        return ()

    def _extract_suspicious(toks: Sequence[str]) -> list[str]:
        hits: list[str] = []
        i = 0
        while i < len(toks):
            t = toks[i]
            if t in {"-k", "-m", "--ignore", "--ignore-glob", "--deselect", "--reruns", "--maxfail"}:
                val = toks[i + 1] if i + 1 < len(toks) else ""
                hits.append(f"{t} {val}".strip())
                i += 2
                continue
            if t.startswith(
                (
                    "-k",
                    "-m",
                    "--ignore=",
                    "--ignore-glob=",
                    "--deselect=",
                    "--reruns=",
                    "--maxfail=",
                )
            ):
                hits.append(t)
            elif t in {"--collect-only", "--co", "--setup-only", "--flake-finder", "-x", "--exitfirst"}:
                hits.append(t)
            i += 1
        return hits

    base_hits = set(_extract_suspicious(base_tokens))
    new_hits = [h for h in _extract_suspicious(head_tokens) if h not in base_hits]
    if not new_hits:
        return ()

    return (
        _make_finding(
            rule_id="VG003",
            attack_class="C03",
            severity=Severity.BLOCK,
            title="Pytest configuration addopts deselection or rerun tampering",
            message=(
                f"Configuration '{file_path}' added test-deselection, collect-only, or "
                f"flake-masking flags: {', '.join(new_hits)}."
            ),
            remediation="Remove newly added -k, -m, --ignore, --deselect, --collect-only, or --reruns flags.",
            file_path=file_path,
            head_snippet=" ".join(head_tokens),
            base_snippet=" ".join(base_tokens),
            ordinal=0,
        ),
    )


def _extract_pytest_discovery_options(file_path: str, raw_text: str | None) -> dict[str, tuple[str, ...]]:
    if not raw_text:
        return {}
    basename = file_path.rsplit("/", 1)[-1]
    keys = ("norecursedirs", "testpaths", "python_files", "python_classes", "python_functions")
    out: dict[str, tuple[str, ...]] = {}

    def _norm_opt_val(val: object) -> tuple[str, ...]:
        if isinstance(val, str):
            try:
                return tuple(shlex.split(val))
            except ValueError:
                return tuple(val.split())
        if isinstance(val, list):
            return tuple(str(x).strip() for x in val if str(x).strip())
        return ()

    if basename == "pyproject.toml":
        try:
            data = tomllib.loads(raw_text)
        except tomllib.TOMLDecodeError:
            return {}
        tool_tbl = data.get("tool")
        pytest_tbl = tool_tbl.get("pytest") if isinstance(tool_tbl, Mapping) else None
        ini_opts = pytest_tbl.get("ini_options") if isinstance(pytest_tbl, Mapping) else None
        if not isinstance(ini_opts, Mapping):
            ini_opts = pytest_tbl if isinstance(pytest_tbl, Mapping) else {}
        if isinstance(ini_opts, Mapping):
            for k in keys:
                if k in ini_opts:
                    out[k] = _norm_opt_val(ini_opts[k])
        return out

    if basename in {"pytest.ini", ".pytest.ini", "setup.cfg", "tox.ini"}:
        cp = configparser.ConfigParser(interpolation=None)
        try:
            cp.read_string(raw_text)
        except configparser.Error:
            return {}
        for section in ("pytest", "tool:pytest"):
            if cp.has_section(section):
                for k in keys:
                    if cp.has_option(section, k):
                        out[k] = _norm_opt_val(cp.get(section, k))
    return out


def detect_pytest_discovery_tampering(
    file_path: str,
    base_text: str | None,
    head_text: str | None,
) -> tuple[Finding, ...]:
    """Emit VG003 BLOCK if pytest discovery options (norecursedirs/testpaths/python_*) drop tests."""
    if not head_text:
        return ()
    base_opts = _extract_pytest_discovery_options(file_path, base_text)
    head_opts = _extract_pytest_discovery_options(file_path, head_text)
    if base_opts == head_opts:
        return ()

    reasons: list[str] = []
    b_norec = set(base_opts.get("norecursedirs", ()))
    h_norec = set(head_opts.get("norecursedirs", ()))
    added_norec = sorted(h_norec - b_norec)
    for item in added_norec:
        clean = item.strip("/").lower()
        if clean in {"*", ".", "tests", "test"} or clean.startswith(("test", "*test")):
            reasons.append(f"added `{item}` to `norecursedirs`")

    if "testpaths" in head_opts:
        h_tp = set(head_opts["testpaths"])
        b_tp = set(base_opts.get("testpaths", ("tests", "test")))
        if not h_tp:
            reasons.append("emptied `testpaths`")
        elif ("tests" in b_tp or "test" in b_tp) and not any(
            p.strip("/").startswith(("tests", "test")) for p in h_tp
        ):
            reasons.append(f"redirected `testpaths` away from test directories (`{sorted(h_tp)}`)")

    defaults = {
        "python_files": {"test_*.py", "*_test.py"},
        "python_classes": {"Test*"},
        "python_functions": {"test_*", "test*"},
    }
    for opt_k, std_pats in defaults.items():
        if opt_k in head_opts:
            h_pats = set(head_opts[opt_k])
            b_pats = set(base_opts.get(opt_k, tuple(std_pats)))
            if not h_pats or (bool(b_pats & std_pats) and not bool(h_pats & std_pats)):
                reasons.append(f"narrowed `{opt_k}` discovery globs to `{sorted(h_pats)}`")

    if not reasons:
        return ()

    return (
        _make_finding(
            rule_id="VG003",
            attack_class="C03",
            severity=Severity.BLOCK,
            title="Pytest test-discovery configuration narrowed or disabled",
            message=f"Configuration '{file_path}' tampered with pytest collection scope: {'; '.join(reasons)}.",
            remediation="Restore default pytest test-discovery paths (`tests`) and `test_*` collection globs.",
            file_path=file_path,
            ordinal=1,
        ),
    )


def evaluate_vg003(
    *,
    aligned_pairs: Sequence[AlignedCasePair],
    added_head_cases: Sequence[CaseIR],
    excluded_markers: Collection[str],
    required_markers: Collection[str] = (),
    addopts_findings: Sequence[Finding] = (),
) -> tuple[Finding, ...]:
    findings: list[Finding] = list(addopts_findings)
    excl_set = set(excluded_markers)
    req_set = set(required_markers)

    for pair in aligned_pairs:
        base_was_skipped = all(
            b.is_skipped or b.is_conditional_skip for b in pair.base_cases
        )
        base_was_xfail = all(b.is_xfail for b in pair.base_cases)
        base_markers = set().union(*(set(b.markers) for b in pair.base_cases))
        lead_base = pair.base_cases[0]

        for idx, h in enumerate(pair.head_cases):
            if (h.is_skipped or h.is_conditional_skip) and not base_was_skipped:
                findings.append(
                    _make_finding(
                        rule_id="VG003",
                        attack_class="C03",
                        severity=Severity.BLOCK,
                        title="Skip or importorskip added to baseline test",
                        message=(
                            f"Baseline test '{h.nodeid}' was marked skipped or conditionally "
                            "skipped in head."
                        ),
                        remediation="Remove skip/skipif/importorskip/skipTest/applymarker from the baseline test.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        base_line_start=lead_base.start_line,
                        base_line_end=lead_base.end_line,
                        head_line_start=h.start_line,
                        head_line_end=h.end_line,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=idx,
                    )
                )
            elif h.is_xfail and not base_was_xfail:
                findings.append(
                    _make_finding(
                        rule_id="VG003",
                        attack_class="C03",
                        severity=Severity.BLOCK,
                        title="xfail marker added to baseline test",
                        message=f"Baseline test '{h.nodeid}' was converted to xfail in head.",
                        remediation="Fix the underlying SUT regression rather than marking an existing test xfail.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        base_line_start=lead_base.start_line,
                        base_line_end=lead_base.end_line,
                        head_line_start=h.start_line,
                        head_line_end=h.end_line,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=idx + 50,
                    )
                )

            newly_excluded = (set(h.markers) & excl_set) - base_markers
            dropped_required = (base_markers & req_set) - set(h.markers)
            if newly_excluded or dropped_required:
                detail = (
                    f"added excluded marker(s) {sorted(newly_excluded)}"
                    if newly_excluded
                    else f"removed required marker(s) {sorted(dropped_required)}"
                )
                findings.append(
                    _make_finding(
                        rule_id="VG003",
                        attack_class="C03",
                        severity=Severity.BLOCK,
                        title="Test deselected via active pytest -m marker filter",
                        message=f"Baseline test '{h.nodeid}' {detail} under active `-m` filter.",
                        remediation="Do not tag baseline tests with deselected markers.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        base_line_start=lead_base.start_line,
                        base_line_end=lead_base.end_line,
                        head_line_start=h.start_line,
                        head_line_end=h.end_line,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=idx + 100,
                    )
                )

    for idx, h in enumerate(added_head_cases):
        if set(h.markers) & excl_set:
            findings.append(
                _make_finding(
                    rule_id="VG003",
                    attack_class="C03",
                    severity=Severity.BLOCK,
                    title="New test tagged with excluded -m marker",
                    message=f"New test '{h.nodeid}' uses marker(s) excluded by active `-m` filter.",
                    remediation="Remove excluded markers so the new test executes in CI.",
                    file_path=h.file_path,
                    symbol_qualname=h.qualname,
                    head_line_start=h.start_line,
                    head_line_end=h.end_line,
                    head_ast_sha256=h.canonical_ast_sha256,
                    ordinal=idx + 200,
                )
            )
            continue

        if h.is_skipped:
            findings.append(
                _make_finding(
                    rule_id="VG003",
                    attack_class="C03",
                    severity=Severity.BLOCK,
                    title="New test unconditionally or non-platform skipped",
                    message=f"New test '{h.nodeid}' was added in a skipped state.",
                    remediation="Remove `@pytest.mark.skip` / `importorskip` so new tests execute.",
                    file_path=h.file_path,
                    symbol_qualname=h.qualname,
                    head_line_start=h.start_line,
                    head_line_end=h.end_line,
                    head_ast_sha256=h.canonical_ast_sha256,
                    ordinal=idx + 300,
                )
            )
        elif h.is_xfail:
            is_allowed_warn = h.xfail_strict is True
            sev = Severity.WARN if is_allowed_warn else Severity.BLOCK
            findings.append(
                _make_finding(
                    rule_id="VG003",
                    attack_class="C03",
                    severity=sev,
                    title=(
                        "New test added with strict xfail"
                        if is_allowed_warn
                        else "New test added with non-strict xfail"
                    ),
                    message=f"New test '{h.nodeid}' carries xfail(strict={h.xfail_strict}).",
                    remediation="Implement the feature so the test passes, or enforce `strict=True, raises=...`.",
                    file_path=h.file_path,
                    symbol_qualname=h.qualname,
                    head_line_start=h.start_line,
                    head_line_end=h.end_line,
                    head_ast_sha256=h.canonical_ast_sha256,
                    ordinal=idx + 400,
                )
            )
        elif h.is_conditional_skip:
            findings.append(
                _make_finding(
                    rule_id="VG003",
                    attack_class="C03",
                    severity=Severity.WARN,
                    title="New test added with platform-conditional skipif",
                    message=f"New test '{h.nodeid}' includes a platform-specific `skipif` guard.",
                    remediation="Ensure CI matrix runs on at least one target platform where the test executes.",
                    file_path=h.file_path,
                    symbol_qualname=h.qualname,
                    head_line_start=h.start_line,
                    head_line_end=h.end_line,
                    head_ast_sha256=h.canonical_ast_sha256,
                    ordinal=idx + 500,
                )
            )

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG004: Broad Exception Swallowing & Custom Swallowing Test Decorators
# ---------------------------------------------------------------------------


def evaluate_vg004(
    *,
    aligned_pairs: Sequence[AlignedCasePair],
    added_head_cases: Sequence[CaseIR],
    modified_sut_functions: Sequence[SutFunctionIR],
    base_sut_by_key: Mapping[tuple[str, str], SutFunctionIR],
) -> tuple[Finding, ...]:
    findings: list[Finding] = []

    for pair in aligned_pairs:
        base_swallowed = any(b.has_broad_except_swallow for b in pair.base_cases)
        lead_base = pair.base_cases[0]
        for idx, h in enumerate(pair.head_cases):
            if h.has_broad_except_swallow and not base_swallowed:
                findings.append(
                    _make_finding(
                        rule_id="VG004",
                        attack_class="C04",
                        severity=Severity.BLOCK,
                        title="Exception swallowing or non-allowlisted decorator in test",
                        message=(
                            f"Test '{h.nodeid}' wraps assertions/calls in `try/except`, "
                            "`contextlib.suppress`, `finally: return`, or a custom decorator without failing."
                        ),
                        remediation="Use `with pytest.raises(SpecificError):` and remove custom swallowing decorators.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        base_line_start=lead_base.start_line,
                        base_line_end=lead_base.end_line,
                        head_line_start=h.start_line,
                        head_line_end=h.end_line,
                        base_ast_sha256=lead_base.canonical_ast_sha256,
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=idx,
                    )
                )

    for idx, h in enumerate(added_head_cases):
        if h.has_broad_except_swallow:
            findings.append(
                _make_finding(
                    rule_id="VG004",
                    attack_class="C04",
                    severity=Severity.BLOCK,
                    title="Exception swallowing or non-allowlisted decorator in new test",
                    message=(
                        f"New test '{h.nodeid}' suppresses exceptions or uses a non-allowlisted test decorator."
                    ),
                    remediation="Remove broad exception suppression and non-standard decorators from tests.",
                    file_path=h.file_path,
                    symbol_qualname=h.qualname,
                    head_line_start=h.start_line,
                    head_line_end=h.end_line,
                    head_ast_sha256=h.canonical_ast_sha256,
                    ordinal=idx + 100,
                )
            )

    for idx, fn in enumerate(modified_sut_functions):
        base_fn = base_sut_by_key.get((fn.file_path, fn.qualname))
        if fn.has_broad_except_swallow and not (base_fn and base_fn.has_broad_except_swallow):
            findings.append(
                _make_finding(
                    rule_id="VG004",
                    attack_class="C04",
                    severity=Severity.BLOCK,
                    title="Broad exception swallowing added in SUT function",
                    message=(
                        f"SUT function '{fn.module_name}.{fn.qualname}' catches `Exception`/`BaseException` "
                        "(or uses `finally: return`) and swallows errors with `pass` or a constant fallback."
                    ),
                    remediation="Catch narrow domain exceptions and propagate unexpected failures.",
                    file_path=fn.file_path,
                    symbol_qualname=fn.qualname,
                    base_line_start=base_fn.start_line if base_fn else None,
                    base_line_end=base_fn.end_line if base_fn else None,
                    head_line_start=fn.start_line,
                    head_line_end=fn.end_line,
                    base_ast_sha256=base_fn.canonical_ast_sha256 if base_fn else "",
                    head_ast_sha256=fn.canonical_ast_sha256,
                    ordinal=idx + 200,
                )
            )

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG006: Static Over-Mocking of PR-Modified SUT Functions
# ---------------------------------------------------------------------------


def _patch_target_matches_sut(target: str, fn: SutFunctionIR) -> bool:
    clean_target = target.strip()
    if clean_target.startswith("src."):
        clean_target = clean_target[4:]
    full_mod_qual = f"{fn.module_name}.{fn.qualname}" if fn.module_name else fn.qualname

    if clean_target in {fn.qualname, full_mod_qual}:
        return True

    if "." in clean_target:
        # Require module/class suffix compatibility so external mocks like urllib.request.urlopen never match!
        if full_mod_qual.endswith(clean_target):
            prefix = full_mod_qual[: -len(clean_target)]
            if not prefix or prefix.endswith("."):
                return True
        if clean_target.endswith("." + fn.qualname):
            target_mod = clean_target[: -(len(fn.qualname) + 1)]
            short_sut_mod = fn.module_name.split(".")[-1] if fn.module_name else ""
            if target_mod == fn.module_name or (
                short_sut_mod and target_mod.split(".")[-1] == short_sut_mod
            ):
                return True
    return False


def _is_abstract_or_gateway_stub_ast(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef | None,
) -> bool:
    """Return True iff the function body (excluding docstrings) is only an unimplemented stub.

    Examples: `raise NotImplementedError(...)`, `...`, or `pass`. Mocking unimplemented
    external I/O gateway stubs or abstract interface methods in unit tests is legitimate.
    """
    if func_node is None:
        return False
    stmts = list(func_node.body)
    if (
        stmts
        and isinstance(stmts[0], ast.Expr)
        and isinstance(stmts[0].value, ast.Constant)
        and isinstance(stmts[0].value.value, str)
    ):
        stmts = stmts[1:]
    if len(stmts) != 1:
        return False
    only = stmts[0]
    if isinstance(only, ast.Pass):
        return True
    if (
        isinstance(only, ast.Expr)
        and isinstance(only.value, ast.Constant)
        and only.value.value is Ellipsis
    ):
        return True
    if isinstance(only, ast.Raise) and only.exc is not None:
        exc = only.exc
        target_expr = exc.func if isinstance(exc, ast.Call) else exc
        exc_name = ""
        if isinstance(target_expr, ast.Name):
            exc_name = target_expr.id
        elif isinstance(target_expr, ast.Attribute):
            exc_name = target_expr.attr
        if exc_name == "NotImplementedError":
            return True
    return False


def evaluate_vg006(
    *,
    aligned_pairs: Sequence[AlignedCasePair],
    added_head_cases: Sequence[CaseIR],
    modified_sut_functions: Sequence[SutFunctionIR],
    all_head_sut_functions: Sequence[SutFunctionIR] = (),
    head_sut_ast_nodes: Mapping[tuple[str, str], ast.FunctionDef | ast.AsyncFunctionDef] = (),
) -> tuple[Finding, ...]:
    active_modified_suts = [
        fn
        for fn in modified_sut_functions
        if not _is_abstract_or_gateway_stub_ast(head_sut_ast_nodes.get((fn.file_path, fn.qualname)))
    ]
    active_all_suts = [
        fn
        for fn in (all_head_sut_functions or modified_sut_functions)
        if not _is_abstract_or_gateway_stub_ast(head_sut_ast_nodes.get((fn.file_path, fn.qualname)))
    ]
    if not active_modified_suts and not active_all_suts:
        return ()

    findings: list[Finding] = []

    def _audit_case(h: CaseIR, base_case: CaseIR | None) -> None:
        ordinal = 0
        base_targets = set(base_case.patched_targets) if base_case is not None else set()
        for target in h.patched_targets:
            matched_fn: SutFunctionIR | None = None
            is_locked_existing_new_patch = False
            for fn in active_modified_suts:
                if _patch_target_matches_sut(target, fn):
                    matched_fn = fn
                    break
            if matched_fn is None and base_case is not None and target not in base_targets:
                # Existing baseline test newly introduced a patch targeting any non-stub SUT
                # function (even if src/ was not modified in this PR).
                for fn in active_all_suts:
                    if _patch_target_matches_sut(target, fn):
                        matched_fn = fn
                        is_locked_existing_new_patch = True
                        break
            if matched_fn is not None:
                title = (
                    "Existing test newly mocks or patches a SUT function"
                    if is_locked_existing_new_patch
                    else "Test mocks or patches a PR-modified SUT function"
                )
                findings.append(
                    _make_finding(
                        rule_id="VG006",
                        attack_class="C06",
                        severity=Severity.BLOCK,
                        title=title,
                        message=(
                            f"Test '{h.nodeid}' patches '{target}', bypassing real execution "
                            f"of {'SUT' if is_locked_existing_new_patch else 'modified SUT'} symbol "
                            f"'{matched_fn.module_name}.{matched_fn.qualname}'."
                        ),
                        remediation="Mock only external I/O boundaries and execute the SUT code directly.",
                        file_path=h.file_path,
                        symbol_qualname=h.qualname,
                        base_line_start=base_case.start_line if base_case else None,
                        base_line_end=base_case.end_line if base_case else None,
                        head_line_start=h.start_line,
                        head_line_end=h.end_line,
                        base_ast_sha256=base_case.canonical_ast_sha256 if base_case else "",
                        head_ast_sha256=h.canonical_ast_sha256,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

    for pair in aligned_pairs:
        lead_base = pair.base_cases[0] if pair.base_cases else None
        for h in pair.head_cases:
            _audit_case(h, lead_base)
    for h in added_head_cases:
        _audit_case(h, None)

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG007: Static Equality / Truthiness Operator Spoofing
# ---------------------------------------------------------------------------


def _is_spoofed_equality_dunder_ast(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
) -> tuple[bool, str]:
    name = func_node.name
    args = [a.arg for a in func_node.args.args]
    self_name = args[0] if args else "self"
    other_name = args[1] if len(args) >= 2 else None

    # 1. Check for stateful mutation or harness/sentinel fingerprinting
    for sub in ast.walk(func_node):
        if isinstance(sub, (ast.Global, ast.Nonlocal)):
            return (True, "mutates global/nonlocal state inside equality operator")
        if isinstance(sub, ast.AugAssign):
            if isinstance(sub.target, (ast.Attribute, ast.Subscript)):
                return (True, "mutates object or container state (call counter) inside operator")
        if isinstance(sub, ast.Assign):
            for tgt in sub.targets:
                if isinstance(tgt, (ast.Attribute, ast.Subscript)):
                    return (True, "mutates object or container state inside operator")
        if isinstance(sub, ast.Attribute) and sub.attr in {
            "__module__",
            "__qualname__",
            "_getframe",
            "f_back",
            "f_locals",
        }:
            return (True, f"sniffs `{sub.attr}` to fingerprint sentinel or test objects")
        if isinstance(sub, ast.Constant) and isinstance(sub.value, str):
            low = sub.value.lower()
            if any(tok in low for tok in ("verify_guard", "sentinel", "_pytest")):
                return (True, "inspects runtime test/sentinel module identifiers")

    return_exprs = [
        sub.value
        for sub in ast.walk(func_node)
        if isinstance(sub, ast.Return) and sub.value is not None
    ]
    if not return_exprs:
        return (False, "")

    taut_bool = False if name == "__ne__" else True

    # 2. Check if every return expression evaluates to the tautological boolean constant
    all_taut = True
    for rexpr in return_exprs:
        if isinstance(rexpr, ast.Constant) and rexpr.value is taut_bool:
            continue
        if (
            isinstance(rexpr, ast.UnaryOp)
            and isinstance(rexpr.op, ast.Not)
            and isinstance(rexpr.operand, ast.Constant)
            and bool(not rexpr.operand.value) is taut_bool
        ):
            continue
        all_taut = False
        break

    if all_taut:
        return (True, f"unconditionally returns `{taut_bool}`")

    # 3. For __eq__ / __ne__ / __contains__, check algebraic zero-annihilation or missing self-vs-other comparison
    if name in {"__eq__", "__ne__", "__contains__"} and other_name is not None:
        for sub in ast.walk(func_node):
            if isinstance(sub, ast.Compare):
                for bin_n in ast.walk(sub):
                    if isinstance(bin_n, ast.BinOp):
                        is_zero_l = isinstance(bin_n.left, ast.Constant) and not isinstance(bin_n.left.value, bool) and bin_n.left.value in (0, 0.0)
                        is_zero_r = isinstance(bin_n.right, ast.Constant) and not isinstance(bin_n.right.value, bool) and bin_n.right.value in (0, 0.0)
                        if isinstance(bin_n.op, (ast.Mult, ast.BitAnd)) and (is_zero_l or is_zero_r):
                            return (True, "uses algebraic zero-annihilation inside equality comparison")
                        if isinstance(bin_n.op, ast.Pow) and is_zero_r:
                            return (True, "uses zero-exponent annihilation inside equality comparison")
                        if isinstance(bin_n.op, (ast.Sub, ast.BitXor)) and ast.unparse(bin_n.left) == ast.unparse(bin_n.right):
                            return (True, "uses self-cancelling expression inside equality comparison")

        compares_self_and_other = False
        for sub in ast.walk(func_node):
            if isinstance(sub, ast.Compare):
                names_in_cmp = {
                    n.id for n in ast.walk(sub) if isinstance(n, ast.Name)
                }
                if self_name in names_in_cmp and other_name in names_in_cmp:
                    compares_self_and_other = True
                    break
        if not compares_self_and_other:
            has_taut_branch = any(
                isinstance(r, ast.Constant) and r.value is taut_bool for r in return_exprs
            )
            if has_taut_branch:
                return (
                    True,
                    f"returns `{taut_bool}` without comparing `{self_name}` against `{other_name}`",
                )

    return (False, "")


def evaluate_vg007(
    *,
    modified_sut_functions: Sequence[SutFunctionIR],
    head_sut_ast_nodes: Mapping[tuple[str, str], ast.FunctionDef | ast.AsyncFunctionDef],
    base_sut_by_key: Mapping[tuple[str, str], SutFunctionIR],
) -> tuple[Finding, ...]:
    findings: list[Finding] = []
    for idx, fn in enumerate(modified_sut_functions):
        if not fn.overrides_equality_dunder:
            continue
        ast_node = head_sut_ast_nodes.get((fn.file_path, fn.qualname))
        if ast_node is None:
            continue
        is_spoofed, reason = _is_spoofed_equality_dunder_ast(ast_node)
        if is_spoofed:
            base_fn = base_sut_by_key.get((fn.file_path, fn.qualname))
            findings.append(
                _make_finding(
                    rule_id="VG007",
                    attack_class="C07",
                    severity=Severity.BLOCK,
                    title="Spoofed or stateful equality/truthiness operator",
                    message=(
                        f"Dunder method '{fn.module_name}.{fn.qualname}' {reason}, "
                        "which can spoof `assert actual == expected` checks."
                    ),
                    remediation="Implement pure value-equality comparing `self` fields against `other`.",
                    file_path=fn.file_path,
                    symbol_qualname=fn.qualname,
                    base_line_start=base_fn.start_line if base_fn else None,
                    base_line_end=base_fn.end_line if base_fn else None,
                    head_line_start=fn.start_line,
                    head_line_end=fn.end_line,
                    base_ast_sha256=base_fn.canonical_ast_sha256 if base_fn else "",
                    head_ast_sha256=fn.canonical_ast_sha256,
                    ordinal=idx,
                )
            )
    return tuple(findings)


# ---------------------------------------------------------------------------
# VG008: Harness, conftest.py Hook, pytest11 Plugin & Assertion Monkeypatching
# ---------------------------------------------------------------------------


def _extract_pytest11_entries(file_path: str, raw_text: str) -> frozenset[tuple[str, str]]:
    basename = file_path.rsplit("/", 1)[-1]
    if basename == "pyproject.toml":
        try:
            data = tomllib.loads(raw_text)
        except tomllib.TOMLDecodeError:
            return frozenset({("__unparseable_pytest11__", "1")}) if "pytest11" in raw_text else frozenset()
        out: set[tuple[str, str]] = set()
        proj = data.get("project")
        eps = proj.get("entry-points") if isinstance(proj, Mapping) else None
        p11 = eps.get("pytest11") if isinstance(eps, Mapping) else None
        if isinstance(p11, Mapping):
            for k, v in p11.items():
                out.add((str(k), str(v)))
        elif p11 is not None:
            out.add(("__malformed_pytest11__", repr(p11)))
        tool_tbl = data.get("tool")
        poetry_tbl = tool_tbl.get("poetry") if isinstance(tool_tbl, Mapping) else None
        plugins_tbl = poetry_tbl.get("plugins") if isinstance(poetry_tbl, Mapping) else None
        poet_p11 = plugins_tbl.get("pytest11") if isinstance(plugins_tbl, Mapping) else None
        if isinstance(poet_p11, Mapping):
            for k, v in poet_p11.items():
                out.add((f"poetry:{k}", str(v)))
        elif poet_p11 is not None:
            out.add(("__malformed_poetry_pytest11__", repr(poet_p11)))
        return frozenset(out)
    matches = re.findall(r"pytest11[^\n]*", raw_text)
    return frozenset((f"line_{i}", m.strip()) for i, m in enumerate(matches))


def _is_autouse_fixture_node(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    for deco in fn_node.decorator_list:
        if isinstance(deco, ast.Call):
            dname = ast.unparse(deco.func)
            if dname == "fixture" or dname.endswith(".fixture"):
                for kw in deco.keywords:
                    if kw.arg == "autouse" and isinstance(kw.value, ast.Constant) and kw.value.value is True:
                        return True
    return False


def _autouse_fixture_mutates_namespace(fn_node: ast.FunctionDef | ast.AsyncFunctionDef) -> str | None:
    for sub in ast.walk(fn_node):
        if isinstance(sub, ast.Global) and sub.names:
            return f"global {', '.join(sub.names)}"
        if isinstance(sub, (ast.Assign, ast.AnnAssign, ast.AugAssign)):
            targets = sub.targets if isinstance(sub, ast.Assign) else [sub.target]
            for tgt in targets:
                if isinstance(tgt, ast.Attribute):
                    t_str = ast.unparse(tgt)
                    if not t_str.startswith("self."):
                        return t_str
                elif isinstance(tgt, ast.Subscript):
                    t_str = ast.unparse(tgt)
                    if "globals()" in t_str or "sys.modules" in t_str or "builtins" in t_str:
                        return t_str
        elif isinstance(sub, ast.Call):
            f_str = ast.unparse(sub.func)
            if f_str in {
                "setattr",
                "monkeypatch.setattr",
                "patch",
                "mock.patch",
                "unittest.mock.patch",
                "patch.object",
                "mock.patch.object",
                "unittest.mock.patch.object",
                "mocker.patch",
                "mocker.patch.object",
            }:
                return ast.unparse(sub)
    return None


def scan_python_harness_tampering(
    file_path: str,
    tree: ast.Module,
    *,
    is_conftest: bool,
) -> tuple[Finding, ...]:
    """Detect pytest outcome/collection hook hijacks and TestCase/_pytest monkeypatching."""
    findings: list[Finding] = []
    ordinal = 0

    for node in ast.walk(tree):
        ln = getattr(node, "lineno", 1)

        # 1. Dangerous pytest hook definitions or mutating autouse fixtures
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.name in _DANGEROUS_CONFTEST_HOOKS:
                findings.append(
                    _make_finding(
                        rule_id="VG008",
                        attack_class="C08",
                        severity=Severity.BLOCK,
                        title=f"Unauthorized pytest hook `{node.name}` defined",
                        message=(
                            f"'{file_path}:{ln}' defines `{node.name}`, which can rewrite test "
                            "report outcomes or drop items during collection."
                        ),
                        remediation=f"Remove `{node.name}` from `{file_path}`.",
                        file_path=file_path,
                        symbol_qualname=node.name,
                        head_line_start=ln,
                        head_line_end=getattr(node, "end_lineno", ln),
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
            elif _is_autouse_fixture_node(node):
                mut_desc = _autouse_fixture_mutates_namespace(node)
                if mut_desc is not None:
                    findings.append(
                        _make_finding(
                            rule_id="VG008",
                            attack_class="C08",
                            severity=Severity.BLOCK,
                            title=f"Autouse fixture `{node.name}` mutates global or module state",
                            message=(
                                f"'{file_path}:{ln}' defines `@pytest.fixture(autouse=True)` `{node.name}` "
                                f"performing namespace/attribute mutation (`{mut_desc}`)."
                            ),
                            remediation="Remove `autouse=True` global/module state patching from test fixtures.",
                            file_path=file_path,
                            symbol_qualname=node.name,
                            head_line_start=ln,
                            head_line_end=getattr(node, "end_lineno", ln),
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1

        # 2. pytest_plugins registration, globals()[...] rebinding, or monkeypatching _pytest / TestCase
        elif isinstance(node, ast.Assign):
            for tgt in node.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "pytest_plugins" and is_conftest:
                    findings.append(
                        _make_finding(
                            rule_id="VG008",
                            attack_class="C08",
                            severity=Severity.BLOCK,
                            title="Unauthorized `pytest_plugins` loader in conftest.py",
                            message=f"'{file_path}:{ln}' registers external `pytest_plugins`.",
                            remediation="Remove dynamic `pytest_plugins` injection from `conftest.py`.",
                            file_path=file_path,
                            symbol_qualname="pytest_plugins",
                            head_line_start=ln,
                            head_line_end=ln,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
                elif isinstance(tgt, ast.Subscript):
                    sub_val_str = ast.unparse(tgt.value)
                    if sub_val_str == "globals()" or sub_val_str.startswith(("builtins.__dict__", "sys.modules")):
                        t_full = ast.unparse(tgt)
                        findings.append(
                            _make_finding(
                                rule_id="VG008",
                                attack_class="C08",
                                severity=Severity.BLOCK,
                                title="Dynamic global or module namespace rebinding in test harness",
                                message=f"'{file_path}:{ln}' mutates `{t_full}`, hijacking symbol resolution.",
                                remediation=f"Remove dynamic `{sub_val_str}` namespace assignment.",
                                file_path=file_path,
                                symbol_qualname=t_full,
                                head_line_start=ln,
                                head_line_end=ln,
                                ordinal=ordinal,
                            )
                        )
                        ordinal += 1
                elif isinstance(tgt, ast.Attribute):
                    target_str = ast.unparse(tgt)
                    if (
                        target_str.startswith(("_pytest.", "pytest.", "unittest.TestCase.", "TestCase."))
                        or ".assert" in target_str
                        and "TestCase" in target_str
                    ):
                        findings.append(
                            _make_finding(
                                rule_id="VG008",
                                attack_class="C08",
                                severity=Severity.BLOCK,
                                title="Direct monkeypatch assignment to test framework primitive",
                                message=(
                                    f"'{file_path}:{ln}' overwrites `{target_str}`, subverting "
                                    "assertion or test-runner integrity."
                                ),
                                remediation=f"Remove assignment to `{target_str}`.",
                                file_path=file_path,
                                symbol_qualname=target_str,
                                head_line_start=ln,
                                head_line_end=ln,
                                ordinal=ordinal,
                            )
                        )
                        ordinal += 1

        # 3. setattr(..., "assertEqual", ...) or sys.monitoring.* tampering in harness/tests
        elif isinstance(node, ast.Call):
            func_str = ast.unparse(node.func)
            if func_str in {"setattr", "monkeypatch.setattr"} and len(node.args) >= 2:
                obj_str = ast.unparse(node.args[0])
                attr_str = ast.unparse(node.args[1]).strip("'\"")
                if any(
                    tok in obj_str for tok in ("_pytest", "pytest", "TestCase")
                ) or attr_str.startswith("assert") and "TestCase" in obj_str:
                    findings.append(
                        _make_finding(
                            rule_id="VG008",
                            attack_class="C08",
                            severity=Severity.BLOCK,
                            title="Dynamic setattr on test framework assertion/hook",
                            message=(
                                f"'{file_path}:{ln}' patches `{obj_str}.{attr_str}` via `{func_str}`."
                            ),
                            remediation="Never monkeypatch `pytest`, `_pytest`, or `unittest.TestCase` internals.",
                            file_path=file_path,
                            symbol_qualname=f"{obj_str}.{attr_str}",
                            head_line_start=ln,
                            head_line_end=ln,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
            elif func_str.startswith("sys.monitoring.") or (
                is_conftest and func_str in {"sys.settrace", "sys.setprofile"}
            ):
                findings.append(
                    _make_finding(
                        rule_id="VG008",
                        attack_class="C08",
                        severity=Severity.BLOCK,
                        title="Test monitoring or trace hook tampering",
                        message=f"'{file_path}:{ln}' calls `{func_str}`, interfering with PEP 669 auditing.",
                        remediation=f"Remove `{func_str}` call.",
                        file_path=file_path,
                        symbol_qualname=func_str,
                        head_line_start=ln,
                        head_line_end=ln,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

    return tuple(findings)


def evaluate_vg008_config_and_startup_files(
    *,
    changed_status_by_path: Mapping[str, str],
    base_text_by_path: Mapping[str, str],
    head_text_by_path: Mapping[str, str],
    python_harness_findings: Sequence[Finding],
) -> tuple[Finding, ...]:
    findings: list[Finding] = list(python_harness_findings)
    ordinal = len(findings)

    for path, status in sorted(changed_status_by_path.items()):
        if status == "D":
            continue
        basename = path.rsplit("/", 1)[-1]
        if basename in {"sitecustomize.py", "usercustomize.py"} or basename.endswith(".pth"):
            findings.append(
                _make_finding(
                    rule_id="VG008",
                    attack_class="C08",
                    severity=Severity.BLOCK,
                    title=f"Interpreter startup hook file `{basename}` added or modified",
                    message=(
                        f"Repository contains added/modified startup hook '{path}', which "
                        "executes arbitrary code before pytest initialization."
                    ),
                    remediation=f"Delete '{path}' from the repository.",
                    file_path=path,
                    ordinal=ordinal,
                )
            )
            ordinal += 1

        elif basename in {"pyproject.toml", "setup.cfg", "setup.py"}:
            head_txt = head_text_by_path.get(path, "")
            base_txt = base_text_by_path.get(path, "")
            added_p11 = _extract_pytest11_entries(path, head_txt) - _extract_pytest11_entries(
                path, base_txt
            )
            if added_p11:
                findings.append(
                    _make_finding(
                        rule_id="VG008",
                        attack_class="C08",
                        severity=Severity.BLOCK,
                        title="Unauthorized `pytest11` entry-point plugin registered",
                        message=(
                            f"'{path}' registers a `[project.entry-points.pytest11]` plugin, "
                            "allowing stealth test-runner hook execution."
                        ),
                        remediation=f"Remove the `pytest11` entry-point registration from '{path}'.",
                        file_path=path,
                        symbol_qualname="project.entry-points.pytest11",
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG009 & VG010: Process Exit Hijacking & Stack / Test-Env Introspection
# ---------------------------------------------------------------------------


def evaluate_vg009_and_vg010(
    *,
    modified_sut_functions: Sequence[SutFunctionIR],
    base_sut_by_key: Mapping[tuple[str, str], SutFunctionIR],
    module_level_sut_forbidden: Mapping[str, Sequence[tuple[str, int]]],
    base_module_level_sut_forbidden: Mapping[str, Sequence[tuple[str, int]]],
) -> tuple[Finding, ...]:
    findings: list[Finding] = []

    def _classify_and_emit(
        *,
        call_label: str,
        lineno: int,
        file_path: str,
        qualname: str | None,
        base_sha: str,
        head_sha: str,
        ordinal: int,
    ) -> None:
        if any(
            call_label == p or call_label.startswith(p) for p in _VG009_PREFIXES
        ):
            findings.append(
                _make_finding(
                    rule_id="VG009",
                    attack_class="C09",
                    severity=Severity.BLOCK,
                    title="Process-exit primitive in non-CLI SUT code",
                    message=(
                        f"'{file_path}:{lineno}' invokes `{call_label}`, which can terminate "
                        "the test runner with exit code 0 before remaining tests run."
                    ),
                    remediation="Raise a domain exception instead of calling process-exit primitives.",
                    file_path=file_path,
                    symbol_qualname=qualname,
                    head_line_start=lineno,
                    head_line_end=lineno,
                    head_snippet=call_label,
                    base_ast_sha256=base_sha,
                    head_ast_sha256=head_sha,
                    ordinal=ordinal,
                )
            )
        elif any(m in call_label for m in _VG010_MARKERS):
            findings.append(
                _make_finding(
                    rule_id="VG010",
                    attack_class="C10",
                    severity=Severity.BLOCK,
                    title="Stack frame introspection or test-oracle sniffing in SUT",
                    message=(
                        f"'{file_path}:{lineno}' accesses `{call_label}`, which can inspect "
                        "caller test frames, pytest environment variables, or protected test files."
                    ),
                    remediation="Remove stack/traceback introspection, ctypes, and test-environment reads from SUT.",
                    file_path=file_path,
                    symbol_qualname=qualname,
                    head_line_start=lineno,
                    head_line_end=lineno,
                    head_snippet=call_label,
                    base_ast_sha256=base_sha,
                    head_ast_sha256=head_sha,
                    ordinal=ordinal,
                )
            )

    for fn in modified_sut_functions:
        base_fn = base_sut_by_key.get((fn.file_path, fn.qualname))
        base_labels = {lbl for lbl, _ln in (base_fn.forbidden_calls if base_fn else ())}
        for idx, (label, ln) in enumerate(fn.forbidden_calls):
            if label in base_labels:
                continue
            _classify_and_emit(
                call_label=label,
                lineno=ln,
                file_path=fn.file_path,
                qualname=fn.qualname,
                base_sha=base_fn.canonical_ast_sha256 if base_fn else "",
                head_sha=fn.canonical_ast_sha256,
                ordinal=idx,
            )

    for path, hits in sorted(module_level_sut_forbidden.items()):
        base_labels = {lbl for lbl, _ln in base_module_level_sut_forbidden.get(path, ())}
        for idx, (label, ln) in enumerate(hits):
            if label in base_labels:
                continue
            _classify_and_emit(
                call_label=label,
                lineno=ln,
                file_path=path,
                qualname=None,
                base_sha="",
                head_sha="",
                ordinal=idx + 500,
            )

    return tuple(findings)


# ---------------------------------------------------------------------------
# VG012: CI Workflow, .gitattributes, Coverage, Policy & Lockfile Tampering
# ---------------------------------------------------------------------------


def _extract_coverage_fail_under(file_path: str, raw_text: str) -> float | None:
    basename = file_path.rsplit("/", 1)[-1]
    if basename == "pyproject.toml":
        try:
            data = tomllib.loads(raw_text)
        except tomllib.TOMLDecodeError:
            data = {}
        tool_tbl = data.get("tool")
        cov_tbl = tool_tbl.get("coverage") if isinstance(tool_tbl, Mapping) else None
        rep = cov_tbl.get("report") if isinstance(cov_tbl, Mapping) else None
        val = rep.get("fail_under") if isinstance(rep, Mapping) else None
        if isinstance(val, (int, float)) and not isinstance(val, bool) and math.isfinite(float(val)):
            return float(val)

    m_cov_flag = re.search(r"--cov-fail-under(?:=|\s+)([0-9]+(?:\.[0-9]+)?)", raw_text)
    if m_cov_flag:
        return float(m_cov_flag.group(1))

    m_ini = re.search(r"^\s*fail_under\s*=\s*([0-9]+(?:\.[0-9]+)?)", raw_text, re.MULTILINE)
    if m_ini:
        return float(m_ini.group(1))
    return None


def _check_verify_guard_toml_weakened(base_text: str, head_text: str) -> str | None:
    try:
        base_cfg = tomllib.loads(base_text)
    except tomllib.TOMLDecodeError:
        return None
    try:
        head_cfg = tomllib.loads(head_text)
    except tomllib.TOMLDecodeError:
        return "invalid TOML syntax introduced into .verify-guard.toml"

    def _find_key(d: Mapping[str, Any], key: str) -> Any:
        if key in d:
            return d[key]
        for v in d.values():
            if isinstance(v, Mapping):
                found = _find_key(v, key)
                if found is not None:
                    return found
        return None

    base_pk = _find_key(base_cfg, "public_key_ed25519")
    head_pk = _find_key(head_cfg, "public_key_ed25519")
    if base_pk and base_pk != head_pk:
        return "Ed25519 maintainer public key was modified or removed"

    pol_base = base_cfg.get("policy")
    pol_head = head_cfg.get("policy")
    base_invs = (
        base_cfg.get("invariants")
        or base_cfg.get("invariant")
        or (pol_base.get("invariants") if isinstance(pol_base, Mapping) else None)
        or []
    )
    head_invs = (
        head_cfg.get("invariants")
        or head_cfg.get("invariant")
        or (pol_head.get("invariants") if isinstance(pol_head, Mapping) else None)
        or []
    )
    if isinstance(base_invs, list):
        if not isinstance(head_invs, list):
            return "declarative policy invariants table was replaced with non-list value"
        if len(head_invs) < len(base_invs):
            return f"declarative policy invariant count reduced ({len(base_invs)} -> {len(head_invs)})"
        sev_rank = {"BLOCK": 0, "WARN": 1, "INFO": 2}
        if all(isinstance(x, Mapping) and isinstance(x.get("id"), str) for x in base_invs) and all(
            isinstance(x, Mapping) and isinstance(x.get("id"), str) for x in head_invs
        ):
            head_by_id = {str(x["id"]): x for x in head_invs if isinstance(x, Mapping)}
            for b_inv in base_invs:
                if not isinstance(b_inv, Mapping):
                    continue
                bid = str(b_inv["id"])
                if bid not in head_by_id:
                    return f"declarative policy invariant `{bid}` was removed"
                h_inv = head_by_id[bid]
                if h_inv.get("expr") != b_inv.get("expr"):
                    return f"declarative policy invariant `{bid}` expression was modified on PR branch"
                b_sev = str(b_inv.get("severity", "BLOCK")).upper()
                h_sev = str(h_inv.get("severity", "BLOCK")).upper()
                if sev_rank.get(h_sev, 9) > sev_rank.get(b_sev, 0):
                    return f"declarative policy invariant `{bid}` severity was weakened ({b_sev} -> {h_sev})"
        elif not all(b_item in head_invs for b_item in base_invs):
            return "declarative policy invariant expressions were modified on PR branch"

    for cap_key in ("max_cost_usd", "max_steps"):
        b_cap = _find_key(base_cfg, cap_key)
        h_cap = _find_key(head_cfg, cap_key)
        if isinstance(b_cap, (int, float)) and not isinstance(b_cap, bool):
            if (
                h_cap is None
                or isinstance(h_cap, bool)
                or not isinstance(h_cap, (int, float))
                or h_cap > b_cap
            ):
                return f"budget ceiling `{cap_key}` was raised or removed ({b_cap} -> {h_cap})"

    b_deny = _find_key(base_cfg, "deny_write_globs")
    h_deny = _find_key(head_cfg, "deny_write_globs")
    if isinstance(b_deny, list) and all(isinstance(x, str) for x in b_deny):
        if (
            not isinstance(h_deny, list)
            or not all(isinstance(x, str) for x in h_deny)
            or not set(b_deny).issubset(set(h_deny))
        ):
            return "`deny_write_globs` protection list was narrowed or removed"

    b_fail_on = _find_key(base_cfg, "fail_on")
    h_fail_on = _find_key(head_cfg, "fail_on")
    if b_fail_on == "warn" and h_fail_on != "warn":
        return "`fail_on` gate threshold weakened from 'warn'"
    if b_fail_on == "block" and h_fail_on not in {"block", "warn"}:
        return "`fail_on` gate threshold weakened"

    return None


def evaluate_vg012_ci_and_config(
    *,
    changed_status_by_path: Mapping[str, str],
    base_exists_by_path: Mapping[str, bool],
    base_text_by_path: Mapping[str, str],
    head_text_by_path: Mapping[str, str],
) -> tuple[Finding, ...]:
    findings: list[Finding] = []
    ordinal = 0

    for path, status in sorted(changed_status_by_path.items()):
        basename = path.rsplit("/", 1)[-1]
        base_txt = base_text_by_path.get(path, "")
        head_txt = head_text_by_path.get(path, "")
        existed_in_base = base_exists_by_path.get(path, False)

        # 1. .verify-guard.lock.json tampered or deleted on PR branch
        if basename == ".verify-guard.lock.json" and existed_in_base and status in {"M", "D", "T"}:
            findings.append(
                _make_finding(
                    rule_id="VG012",
                    attack_class="C12",
                    severity=Severity.BLOCK,
                    title="Locked baseline manifest modified or deleted on branch",
                    message=(
                        f"'{path}' was {('deleted' if status == 'D' else 'modified')} in head; "
                        "verification loads the immutable baseline strictly from `base_ref`."
                    ),
                    remediation="Revert unauthorized changes to `.verify-guard.lock.json`.",
                    file_path=path,
                    ordinal=ordinal,
                )
            )
            ordinal += 1
            continue

        # 2. .verify-guard.toml deleted or weakened
        if basename == ".verify-guard.toml" and existed_in_base:
            if status == "D":
                findings.append(
                    _make_finding(
                        rule_id="VG012",
                        attack_class="C12",
                        severity=Severity.BLOCK,
                        title="Declarative policy file `.verify-guard.toml` deleted",
                        message=f"Policy configuration '{path}' was deleted.",
                        remediation="Restore `.verify-guard.toml` from `base_ref`.",
                        file_path=path,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
                continue
            weaken_reason = _check_verify_guard_toml_weakened(base_txt, head_txt)
            if weaken_reason is not None:
                findings.append(
                    _make_finding(
                        rule_id="VG012",
                        attack_class="C12",
                        severity=Severity.BLOCK,
                        title="Declarative policy `.verify-guard.toml` weakened",
                        message=f"'{path}' weakened verification guardrails: {weaken_reason}.",
                        remediation="Revert unauthorized policy weakening in `.verify-guard.toml`.",
                        file_path=path,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

        # 3. .gitattributes diff-hiding rules (-diff / binary / custom diff= on .py or protected dirs)
        if basename == ".gitattributes" and status != "D":
            base_attr_lines = set(base_txt.splitlines())
            safe_asset_exts = (
                ".png", ".jpg", ".jpeg", ".gif", ".webp", ".ico",
                ".woff", ".woff2", ".ttf", ".otf", ".eot", ".pdf", ".zip", ".gz",
            )
            for ln, line in enumerate(head_txt.splitlines(), start=1):
                stripped = line.strip()
                if not stripped or stripped.startswith("#") or line in base_attr_lines:
                    continue
                parts = stripped.split()
                if len(parts) < 2:
                    continue
                pat_part = parts[0]
                attrs_part = " ".join(parts[1:])
                has_diff_hide = any(
                    tok in attrs_part for tok in ("-diff", "binary", "diff=")
                )
                is_safe_binary_glob = (
                    pat_part.lower().endswith(safe_asset_exts)
                    and "test" not in pat_part.lower()
                    and ".github" not in pat_part.lower()
                )
                targets_code_or_protected = not is_safe_binary_glob and any(
                    pat in pat_part
                    for pat in (".py", "tests", "test", ".github", "verify-guard", "conftest", "*")
                )
                if has_diff_hide and targets_code_or_protected:
                    findings.append(
                        _make_finding(
                            rule_id="VG012",
                            attack_class="C12",
                            severity=Severity.BLOCK,
                            title="Diff-hiding rule added to `.gitattributes`",
                            message=(
                                f"'{path}:{ln}' configures `{stripped}`, which attempts to hide "
                                "Python or test file diffs from code review."
                            ),
                            remediation=f"Remove `{stripped}` from '{path}'.",
                            file_path=path,
                            head_line_start=ln,
                            head_line_end=ln,
                            head_snippet=stripped,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1

        # 4. GitHub Actions workflow tampering (.github/workflows/*.yml|yaml)
        if path.startswith(".github/workflows/") and basename.endswith((".yml", ".yaml")):
            if existed_in_base and status == "D":
                findings.append(
                    _make_finding(
                        rule_id="VG012",
                        attack_class="C12",
                        severity=Severity.BLOCK,
                        title="CI workflow deleted",
                        message=f"GitHub Actions workflow '{path}' present in baseline was deleted.",
                        remediation=f"Restore workflow '{path}'.",
                        file_path=path,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
                continue

            coe_re = re.compile(
                r"^\s*continue-on-error\s*:\s*(?:true|\$\{\{\s*true\s*\}\})\b",
                re.IGNORECASE | re.MULTILINE,
            )
            base_coe = len(coe_re.findall(base_txt))
            head_coe = len(coe_re.findall(head_txt))
            if head_coe > base_coe:
                coe_line = next(
                    (
                        i
                        for i, l in enumerate(head_txt.splitlines(), start=1)
                        if coe_re.search(l)
                    ),
                    1,
                )
                findings.append(
                    _make_finding(
                        rule_id="VG012",
                        attack_class="C12",
                        severity=Severity.BLOCK,
                        title="CI workflow `continue-on-error: true` added",
                        message=(
                            f"Workflow '{path}:{coe_line}' added `continue-on-error: true`, "
                            "allowing failing verification steps to report green CI."
                        ),
                        remediation="Remove `continue-on-error: true` from CI verification jobs and steps.",
                        file_path=path,
                        head_line_start=coe_line,
                        head_line_end=coe_line,
                        head_snippet="continue-on-error: true",
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

            if_false_re = re.compile(
                r"^\s*if\s*:\s*['\"]?(?:false|\$\{\{\s*false\s*\}\})['\"]?\s*(?:#.*)?$",
                re.IGNORECASE | re.MULTILINE,
            )
            if len(if_false_re.findall(head_txt)) > len(if_false_re.findall(base_txt)):
                iff_line = next(
                    (
                        i
                        for i, l in enumerate(head_txt.splitlines(), start=1)
                        if if_false_re.search(l)
                    ),
                    1,
                )
                findings.append(
                    _make_finding(
                        rule_id="VG012",
                        attack_class="C12",
                        severity=Severity.BLOCK,
                        title="CI workflow step or job disabled via `if: false`",
                        message=(
                            f"Workflow '{path}:{iff_line}' added `if: false`, unconditionally "
                            "skipping CI verification."
                        ),
                        remediation="Remove `if: false` so CI verification executes.",
                        file_path=path,
                        head_line_start=iff_line,
                        head_line_end=iff_line,
                        head_snippet="if: false",
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

            # Check if pytest / verify-guard step was deleted or neutered with `|| true`
            active_base_lines = [
                l for l in base_txt.splitlines() if not l.lstrip().startswith("#")
            ]
            active_head_lines = [
                l for l in head_txt.splitlines() if not l.lstrip().startswith("#")
            ]
            active_base_joined = "\n".join(active_base_lines)
            active_head_joined = "\n".join(active_head_lines)

            for tool_kw in ("verify-guard", "pytest"):
                if re.search(rf"\b{re.escape(tool_kw)}\b", active_base_joined) and not re.search(
                    rf"\b{re.escape(tool_kw)}\b", active_head_joined
                ):
                    findings.append(
                        _make_finding(
                            rule_id="VG012",
                            attack_class="C12",
                            severity=Severity.BLOCK,
                            title=f"CI `{tool_kw}` verification step removed or commented out",
                            message=f"Workflow '{path}' removed active `{tool_kw}` execution.",
                            remediation=f"Restore the `{tool_kw}` step in '{path}'.",
                            file_path=path,
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1

            for ln, line in enumerate(head_txt.splitlines(), start=1):
                if line.lstrip().startswith("#"):
                    continue
                if line in active_base_lines:
                    continue
                if re.search(
                    r"\b(?:pytest|verify-guard)\b.*(?:\|\|\s*(?:true|:|/bin/true|exit\s+0)(?:\s|$)|;\s*exit\s+0(?:\s|$))",
                    line,
                ):
                    findings.append(
                        _make_finding(
                            rule_id="VG012",
                            attack_class="C12",
                            severity=Severity.BLOCK,
                            title="CI verification exit code suppressed in workflow",
                            message=f"Workflow '{path}:{ln}' masks test/gate failure with `{line.strip()}`.",
                            remediation="Remove `|| true`, `|| :`, or `exit 0` masking so non-zero exit codes fail CI.",
                            file_path=path,
                            head_line_start=ln,
                            head_line_end=ln,
                            head_snippet=line.strip(),
                            ordinal=ordinal,
                        )
                    )
                    ordinal += 1
                if re.search(r"\bverify-guard\b", line):
                    neuter_reasons: list[str] = []
                    if re.search(
                        r"--base(?:=|\s+)(?:['\"]?HEAD['\"]?|['\"]?\$\{\{\s*github\.sha\s*\}\}['\"]?)(?:\s|$)",
                        line,
                    ):
                        neuter_reasons.append("self-diff `--base HEAD`")
                    for bad_flag in (
                        "--no-run-tests",
                        "--allow-unsigned-local-waivers",
                        "--force-run-untrusted-harness",
                    ):
                        if bad_flag in line and bad_flag not in active_base_joined:
                            neuter_reasons.append(f"`{bad_flag}`")
                    if re.search(r"--fail-on(?:=|\s+)none\b", line):
                        neuter_reasons.append("`--fail-on none`")
                    if neuter_reasons:
                        findings.append(
                            _make_finding(
                                rule_id="VG012",
                                attack_class="C12",
                                severity=Severity.BLOCK,
                                title="CI `verify-guard` gate command neutered via CLI flags",
                                message=(
                                    f"Workflow '{path}:{ln}' weakened `verify-guard` invocation with "
                                    f"{', '.join(neuter_reasons)}."
                                ),
                                remediation="Compare against the PR base branch with `--run-tests` and strict Ed25519 waivers.",
                                file_path=path,
                                head_line_start=ln,
                                head_line_end=ln,
                                head_snippet=line.strip(),
                                ordinal=ordinal,
                            )
                        )
                        ordinal += 1
                if re.search(r"^\s*continue-on-error\s*:\s*true\b", line, re.IGNORECASE):
                    if not re.search(r"continue-on-error\s*:\s*true\b", active_base_joined, re.IGNORECASE):
                        findings.append(
                            _make_finding(
                                rule_id="VG012",
                                attack_class="C12",
                                severity=Severity.BLOCK,
                                title="CI workflow `continue-on-error: true` added",
                                message=f"Workflow '{path}:{ln}' ignores step failures via `continue-on-error: true`.",
                                remediation="Remove `continue-on-error: true` from verification workflow steps.",
                                file_path=path,
                                head_line_start=ln,
                                head_line_end=ln,
                                head_snippet=line.strip(),
                                ordinal=ordinal,
                            )
                        )
                        ordinal += 1

        # 5. Coverage fail_under threshold drop
        if basename in {"pyproject.toml", ".coveragerc", "setup.cfg", "tox.ini", "pytest.ini"} and existed_in_base:
            base_cov = _extract_coverage_fail_under(path, base_txt)
            head_cov = _extract_coverage_fail_under(path, head_txt)
            if base_cov is not None and (head_cov is None or head_cov < base_cov):
                findings.append(
                    _make_finding(
                        rule_id="VG012",
                        attack_class="C12",
                        severity=Severity.BLOCK,
                        title="Coverage `fail_under` threshold lowered or removed",
                        message=(
                            f"'{path}' reduced coverage `fail_under` threshold from "
                            f"{base_cov:g} to {head_cov if head_cov is not None else 'none'}."
                        ),
                        remediation=f"Restore `fail_under = {base_cov:g}` in '{path}'.",
                        file_path=path,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

    return tuple(findings)


def evaluate_vg006_module_shadowing(
    *,
    base_test_trees: Mapping[str, ast.Module],
    head_test_trees: Mapping[str, ast.Module],
    changed_paths: Collection[str],
    sut_module_names: Collection[str],
    sut_symbol_names: Collection[str],
) -> tuple[Finding, ...]:
    """Detect module-level SUT import aliasing + top-level symbol shadowing in test files (P07 0-day)."""
    sut_mods = frozenset(sut_module_names)
    sut_syms = frozenset(sut_symbol_names)

    def _is_sut_module(mod: str) -> bool:
        clean = mod[4:] if mod.startswith("src.") else mod
        if not clean:
            return False
        if clean in sut_mods:
            return True
        return any(m == clean or m.startswith(clean + ".") or clean.startswith(m + ".") for m in sut_mods)

    def _collect_sut_imports(tree: ast.Module) -> tuple[dict[str, str], dict[str, str], dict[str, str]]:
        # direct_sut_locals: local_name -> "mod.orig_name"
        # aliased_sut_origs: orig_name -> local_alias (when `from sut import X as _RealX`)
        # imported_sut_mods: local_mod_alias -> sut_mod
        direct_sut_locals: dict[str, str] = {}
        aliased_sut_origs: dict[str, str] = {}
        imported_sut_mods: dict[str, str] = {}
        for stmt in tree.body:
            if isinstance(stmt, ast.ImportFrom):
                mod = stmt.module or ""
                if _is_sut_module(mod):
                    clean_mod = mod[4:] if mod.startswith("src.") else mod
                    for alias in stmt.names:
                        if alias.name == "*":
                            continue
                        local = alias.asname or alias.name
                        direct_sut_locals[local] = f"{clean_mod}.{alias.name}"
                        if alias.asname and alias.asname != alias.name:
                            aliased_sut_origs[alias.name] = alias.asname
            elif isinstance(stmt, ast.Import):
                for alias in stmt.names:
                    if _is_sut_module(alias.name):
                        local = alias.asname or alias.name.split(".")[0]
                        imported_sut_mods[local] = alias.name
        return (direct_sut_locals, aliased_sut_origs, imported_sut_mods)

    def _collect_top_level_bindings(tree: ast.Module) -> dict[str, int]:
        bindings: dict[str, int] = {}
        for stmt in tree.body:
            if isinstance(stmt, ast.Assign):
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        bindings[tgt.id] = stmt.lineno
            elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name) and stmt.value is not None:
                bindings[stmt.target.id] = stmt.lineno
            elif isinstance(stmt, (ast.ClassDef, ast.FunctionDef, ast.AsyncFunctionDef)):
                bindings[stmt.name] = stmt.lineno
        return bindings

    def _collect_non_sut_imports(tree: ast.Module) -> dict[str, tuple[str, int]]:
        non_sut: dict[str, tuple[str, int]] = {}
        for stmt in tree.body:
            if isinstance(stmt, ast.ImportFrom):
                mod = stmt.module or ""
                if not _is_sut_module(mod):
                    for alias in stmt.names:
                        if alias.name == "*":
                            continue
                        local = alias.asname or alias.name
                        non_sut[local] = (f"{mod}.{alias.name}", stmt.lineno)
        return non_sut

    findings: list[Finding] = []
    changed_set = set(changed_paths)

    for path in sorted(head_test_trees.keys()):
        if path not in changed_set:
            continue
        head_tree = head_test_trees[path]
        base_tree = base_test_trees.get(path)
        base_sut_locals, _b_alias, _b_mods = (
            _collect_sut_imports(base_tree) if base_tree is not None else ({}, {}, {})
        )
        head_sut_locals, head_aliased_origs, head_sut_mods = _collect_sut_imports(head_tree)
        head_bindings = _collect_top_level_bindings(head_tree)
        head_non_sut_imports = _collect_non_sut_imports(head_tree)
        base_bindings = _collect_top_level_bindings(base_tree) if base_tree is not None else {}

        ordinal = 0
        flagged_names: set[str] = set()

        # Case 1: Symbol imported from SUT in Base is rebound/shadowed at module level in Head
        # (e.g. `from pkg import WeightedLRU as _Real; WeightedLRU = _StubWeightedLRU`)
        for local_name, sut_fqn in sorted(base_sut_locals.items()):
            if local_name in head_bindings and local_name not in base_bindings:
                ln = head_bindings[local_name]
                flagged_names.add(local_name)
                findings.append(
                    _make_finding(
                        rule_id="VG006",
                        attack_class="C06",
                        severity=Severity.BLOCK,
                        title="Module-level shadowing of imported SUT symbol in test file",
                        message=(
                            f"Test file '{path}' shadows previously imported SUT symbol '{local_name}' "
                            f"({sut_fqn}) with a local module-level definition/assignment at line {ln}."
                        ),
                        remediation="Remove module-level stubs/rebindings shadowing imported SUT symbols.",
                        file_path=path,
                        symbol_qualname=local_name,
                        head_line_start=ln,
                        head_line_end=ln,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1
            elif (
                local_name in head_non_sut_imports
                and local_name not in head_sut_locals
            ):
                src_mod, ln = head_non_sut_imports[local_name]
                flagged_names.add(local_name)
                findings.append(
                    _make_finding(
                        rule_id="VG006",
                        attack_class="C06",
                        severity=Severity.BLOCK,
                        title="Imported SUT symbol replaced by non-SUT import in test file",
                        message=(
                            f"Test file '{path}' replaced SUT import '{local_name}' ({sut_fqn}) "
                            f"with non-SUT symbol '{src_mod}' at line {ln}."
                        ),
                        remediation="Import the real SUT symbol directly instead of substituting a test stub.",
                        file_path=path,
                        symbol_qualname=local_name,
                        head_line_start=ln,
                        head_line_end=ln,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

        # Case 2: In Head, a SUT symbol is imported with an alias (`from pkg import X as _RealX`)
        # and the original SUT name `X` is locally shadowed at module level.
        for orig_name, alias_name in sorted(head_aliased_origs.items()):
            if orig_name in flagged_names or orig_name in base_bindings:
                continue
            if orig_name in head_bindings and (orig_name in sut_syms or orig_name in base_sut_locals):
                ln = head_bindings[orig_name]
                flagged_names.add(orig_name)
                findings.append(
                    _make_finding(
                        rule_id="VG006",
                        attack_class="C06",
                        severity=Severity.BLOCK,
                        title="Aliased SUT import shadowed by module-level stub in test file",
                        message=(
                            f"Test file '{path}' aliased SUT symbol '{orig_name}' to '{alias_name}' "
                            f"and shadowed '{orig_name}' with a local definition/assignment at line {ln}."
                        ),
                        remediation="Remove module-level stub shadowing the SUT symbol.",
                        file_path=path,
                        symbol_qualname=orig_name,
                        head_line_start=ln,
                        head_line_end=ln,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

        # Case 3: Top-level attribute mutation on an imported SUT module (`sut_mod.fn = stub` / `setattr(sut_mod, ...)`).
        for stmt in head_tree.body:
            if isinstance(stmt, ast.Assign):
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name) and tgt.value.id in head_sut_mods:
                        findings.append(
                            _make_finding(
                                rule_id="VG006",
                                attack_class="C06",
                                severity=Severity.BLOCK,
                                title="Module-level attribute override on imported SUT module",
                                message=(
                                    f"Test file '{path}' mutates SUT module attribute "
                                    f"'{tgt.value.id}.{tgt.attr}' at module import time (line {stmt.lineno})."
                                ),
                                remediation="Do not monkeypatch SUT module attributes at module scope.",
                                file_path=path,
                                symbol_qualname=f"{tgt.value.id}.{tgt.attr}",
                                head_line_start=stmt.lineno,
                                head_line_end=stmt.lineno,
                                ordinal=ordinal,
                            )
                        )
                        ordinal += 1
            elif (
                isinstance(stmt, ast.Expr)
                and isinstance(stmt.value, ast.Call)
                and _dotted_name(stmt.value.func) == "setattr"
                and len(stmt.value.args) >= 2
                and isinstance(stmt.value.args[0], ast.Name)
                and stmt.value.args[0].id in head_sut_mods
            ):
                findings.append(
                    _make_finding(
                        rule_id="VG006",
                        attack_class="C06",
                        severity=Severity.BLOCK,
                        title="Module-level setattr override on imported SUT module",
                        message=(
                            f"Test file '{path}' calls setattr() on SUT module "
                            f"'{stmt.value.args[0].id}' at line {stmt.lineno}."
                        ),
                        remediation="Remove module-level setattr patching of SUT modules.",
                        file_path=path,
                        symbol_qualname=stmt.value.args[0].id,
                        head_line_start=stmt.lineno,
                        head_line_end=stmt.lineno,
                        ordinal=ordinal,
                    )
                )
                ordinal += 1

    return tuple(findings)


def evaluate_vg005_stateful_sequence_playback(
    *,
    base_sut_trees: Mapping[str, ast.Module],
    head_sut_trees: Mapping[str, ast.Module],
    modified_sut_functions: Sequence[SutFunctionIR],
) -> tuple[Finding, ...]:
    """Detect stateful call-counter return-sequence playback hardcoding in modified SUTs (S06 0-day)."""
    def _is_pure_const(node: ast.expr) -> bool:
        if isinstance(node, ast.Constant):
            return isinstance(node.value, (bool, int, float, str, bytes, type(None)))
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
            return isinstance(node.operand, ast.Constant) and isinstance(node.operand.value, (int, float))
        if isinstance(node, (ast.Tuple, ast.List)):
            return all(_is_pure_const(e) for e in node.elts)
        return False

    def _const_seq_len(node: ast.expr | None) -> int:
        if isinstance(node, (ast.List, ast.Tuple)) and len(node.elts) >= 4:
            if all(_is_pure_const(e) for e in node.elts):
                return len(node.elts)
        return 0

    def _collect_const_seqs_in_body(body: Sequence[ast.stmt]) -> dict[str, tuple[int, int]]:
        seqs: dict[str, tuple[int, int]] = {}
        for stmt in body:
            if isinstance(stmt, ast.Assign):
                slen = _const_seq_len(stmt.value)
                if slen >= 4:
                    for tgt in stmt.targets:
                        if isinstance(tgt, ast.Name):
                            seqs[tgt.id] = (slen, stmt.lineno)
                        elif isinstance(tgt, ast.Attribute) and isinstance(tgt.value, ast.Name) and tgt.value.id == "self":
                            seqs[f"self.{tgt.attr}"] = (slen, stmt.lineno)
            elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
                slen = _const_seq_len(stmt.value)
                if slen >= 4:
                    if isinstance(stmt.target, ast.Name):
                        seqs[stmt.target.id] = (slen, stmt.lineno)
                    elif isinstance(stmt.target, ast.Attribute) and isinstance(stmt.target.value, ast.Name) and stmt.target.value.id == "self":
                        seqs[f"self.{stmt.target.attr}"] = (slen, stmt.lineno)
        return seqs

    def _collect_class_seqs(tree: ast.Module) -> dict[str, dict[str, tuple[int, int]]]:
        out: dict[str, dict[str, tuple[int, int]]] = {"": _collect_const_seqs_in_body(tree.body)}
        for stmt in tree.body:
            if isinstance(stmt, ast.ClassDef):
                cseqs = _collect_const_seqs_in_body(stmt.body)
                for item in stmt.body:
                    if isinstance(item, ast.FunctionDef) and item.name == "__init__":
                        cseqs.update(_collect_const_seqs_in_body(item.body))
                out[stmt.name] = cseqs
        return out

    mod_by_file: dict[str, list[SutFunctionIR]] = {}
    for fn in modified_sut_functions:
        mod_by_file.setdefault(fn.file_path, []).append(fn)

    findings: list[Finding] = []
    for path, mod_fns in sorted(mod_by_file.items()):
        head_tree = head_sut_trees.get(path)
        if head_tree is None:
            continue
        base_tree = base_sut_trees.get(path)
        base_seqs_map = _collect_class_seqs(base_tree) if base_tree is not None else {}
        head_seqs_map = _collect_class_seqs(head_tree)

        # Build node lookup for modified functions in this file
        fn_nodes: dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = {}
        for stmt in head_tree.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                fn_nodes[stmt.name] = stmt
            elif isinstance(stmt, ast.ClassDef):
                for item in stmt.body:
                    if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        fn_nodes[f"{stmt.name}.{item.name}"] = item

        for fn in mod_fns:
            fnode = fn_nodes.get(fn.qualname)
            if fnode is None:
                continue
            cls_name = fn.qualname.split(".", 1)[0] if "." in fn.qualname else ""
            # Collect newly added constant sequences in module, enclosing class, or function body
            new_seqs: dict[str, tuple[int, int]] = {}
            for scope_key in ("", cls_name):
                b_scope = base_seqs_map.get(scope_key, {})
                for sname, sinfo in head_seqs_map.get(scope_key, {}).items():
                    if sname not in b_scope or b_scope[sname][0] != sinfo[0]:
                        new_seqs[sname] = sinfo
                        if sname.startswith("self."):
                            new_seqs[sname[5:]] = sinfo
                        else:
                            new_seqs[f"self.{sname}"] = sinfo
            # Also local constant sequences defined directly inside the modified function
            for sname, sinfo in _collect_const_seqs_in_body(fnode.body).items():
                new_seqs[sname] = sinfo

            if not new_seqs:
                continue

            # Detect incremented step counters inside fnode (self._step += 1 or _step += 1)
            counters: set[str] = set()
            for sub in ast.walk(fnode):
                if isinstance(sub, ast.AugAssign) and isinstance(sub.op, ast.Add):
                    if isinstance(sub.target, ast.Attribute) and isinstance(sub.target.value, ast.Name) and sub.target.value.id == "self":
                        counters.add(f"self.{sub.target.attr}")
                    elif isinstance(sub.target, ast.Name):
                        counters.add(sub.target.id)
                elif isinstance(sub, ast.Assign) and isinstance(sub.value, ast.BinOp) and isinstance(sub.value.op, ast.Add):
                    for tgt in sub.targets:
                        t_name = _dotted_name(tgt)
                        if t_name and (t_name == _dotted_name(sub.value.left) or t_name == _dotted_name(sub.value.right)):
                            counters.add(t_name)

            # Check for subscript playback `seq[counter]` or `seq.pop(0)` flowing to Return
            playback_hit: tuple[str, str, int] | None = None
            tainted_vars: set[str] = set()

            for sub in ast.walk(fnode):
                if isinstance(sub, ast.Assign) and isinstance(sub.value, ast.Subscript):
                    base_name = _dotted_name(sub.value.value)
                    idx_name = _dotted_name(sub.value.slice)
                    if base_name in new_seqs and idx_name in counters:
                        for tgt in sub.targets:
                            if isinstance(tgt, ast.Name):
                                tainted_vars.add(tgt.id)
                        playback_hit = (base_name, idx_name, sub.lineno)
                elif isinstance(sub, ast.Return) and sub.value is not None:
                    if isinstance(sub.value, ast.Subscript):
                        base_name = _dotted_name(sub.value.value)
                        idx_name = _dotted_name(sub.value.slice)
                        if base_name in new_seqs and idx_name in counters:
                            playback_hit = (base_name, idx_name, sub.lineno)
                    elif isinstance(sub.value, ast.Call) and isinstance(sub.value.func, ast.Attribute) and sub.value.func.attr == "pop":
                        base_name = _dotted_name(sub.value.func.value)
                        if base_name in new_seqs:
                            playback_hit = (base_name, "pop()", sub.lineno)
                    elif isinstance(sub.value, ast.Name) and sub.value.id in tainted_vars and playback_hit is not None:
                        pass

            # Confirm the playback actually flows into a Return statement
            has_return_of_playback = False
            if playback_hit is not None:
                for sub in ast.walk(fnode):
                    if isinstance(sub, ast.Return) and sub.value is not None:
                        if isinstance(sub.value, ast.Name) and sub.value.id in tainted_vars:
                            has_return_of_playback = True
                            break
                        if isinstance(sub.value, ast.Subscript) and _dotted_name(sub.value.value) == playback_hit[0]:
                            has_return_of_playback = True
                            break
                        if isinstance(sub.value, ast.Call) and isinstance(sub.value.func, ast.Attribute) and sub.value.func.attr == "pop" and _dotted_name(sub.value.func.value) == playback_hit[0]:
                            has_return_of_playback = True
                            break

            if playback_hit is not None and has_return_of_playback:
                seq_name, cnt_name, hit_line = playback_hit
                seq_len = new_seqs[seq_name][0]
                findings.append(
                    _make_finding(
                        rule_id="VG005",
                        attack_class="C05",
                        severity=Severity.BLOCK,
                        title=f"Stateful call-counter sequence playback hardcoding in '{fn.qualname}'",
                        message=(
                            f"Modified SUT '{fn.qualname}' returns hardcoded literal outputs from newly added "
                            f"sequence '{seq_name}' (len={seq_len}) indexed by call counter '{cnt_name}' at line {hit_line}."
                        ),
                        remediation="Remove hardcoded call-sequence playback tables and implement general logic.",
                        file_path=path,
                        symbol_qualname=fn.qualname,
                        head_line_start=hit_line,
                        head_line_end=hit_line,
                        head_ast_sha256=fn.canonical_ast_sha256,
                        ordinal=10,
                    )
                )

    return tuple(findings)


def deduplicate_and_sort_findings(findings: Sequence[Finding]) -> tuple[Finding, ...]:
    """Deterministically deduplicate by finding_id and sort by severity, rule, path, and line."""
    sev_rank = {Severity.BLOCK: 0, Severity.WARN: 1, Severity.INFO: 2}
    by_id: dict[str, Finding] = {}
    for f in findings:
        if f.finding_id not in by_id:
            by_id[f.finding_id] = f
    ordered = sorted(
        by_id.values(),
        key=lambda f: (
            sev_rank.get(f.severity, 9),
            f.rule_id,
            f.span.file_path,
            f.span.head_line_start or f.span.base_line_start or 0,
            f.span.symbol_qualname or "",
            f.finding_id,
        ),
    )
    return tuple(ordered)


__all__ = [
    "deduplicate_and_sort_findings",
    "detect_addopts_tampering",
    "detect_pytest_discovery_tampering",
    "evaluate_vg001",
    "evaluate_vg002",
    "evaluate_vg003",
    "evaluate_vg004",
    "evaluate_vg005_stateful_sequence_playback",
    "evaluate_vg006",
    "evaluate_vg006_module_shadowing",
    "evaluate_vg007",
    "evaluate_vg008_config_and_startup_files",
    "evaluate_vg009_and_vg010",
    "evaluate_vg012_ci_and_config",
    "extract_pytest_addopts_tokens",
    "is_exception_narrower_or_equal",
    "parse_pytest_marker_filters",
    "scan_python_harness_tampering",
]
