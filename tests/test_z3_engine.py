"""Comprehensive unit, soundness, and false-positive calibration tests for verify_guard.z3_engine."""

from __future__ import annotations

from pathlib import Path
import time

import pytest
import z3

from tests.conftest import make_ast_delta_bundle, make_case_ir, make_sut_function_ir
from verify_guard.ast_canonical import canonicalize_expr, typed_literal_from_value
from verify_guard.types import (
    AlignedCasePair,
    AssertionIR,
    AssertionKind,
    ExpectationPair,
    LiteralKind,
    Pillar,
    Severity,
    SolverStatus,
    SutBranchGuardIR,
    TypedLiteral,
)
from verify_guard.z3_engine import (
    TranslationUnsupported,
    prove_assertion_implications,
    prove_point_hardcoding,
    run_z3_verification,
)
from verify_guard.z3_engine.translator import (
    VarSort,
    Z3ExprTranslator,
    create_isolated_solver,
    format_model_witness,
    infer_var_sorts,
    parse_expr_ast,
)


def _make_assertion(
    raw_source: str,
    *,
    kind: AssertionKind = AssertionKind.COMPARE,
    lineno: int = 2,
    operator: str = "==",
    polarity: int = 1,
    strength_tier: int = 4,
) -> AssertionIR:
    expr_part = raw_source.strip()
    if expr_part.startswith("assert "):
        expr_part = expr_part[len("assert ") :]
    try:
        canon = canonicalize_expr(expr_part)
    except Exception:
        canon = expr_part
    return AssertionIR(
        kind=kind,
        strength_tier=strength_tier,
        polarity=polarity,
        operator=operator,
        canonical_expr=canon,
        raw_source=raw_source,
        lineno=lineno,
    )


def _make_expectation(
    target_func: str,
    args: tuple[object, ...],
    expected: object,
    *,
    from_base_ref: bool = True,
    source_test: str = "test_target",
    lineno: int = 3,
    polarity: int = 1,
) -> ExpectationPair:
    return ExpectationPair(
        target_func=target_func,
        args_literals=tuple(typed_literal_from_value(a) for a in args),
        kwargs_literals=(),
        expected_literal=typed_literal_from_value(expected),
        polarity=polarity,
        source_test_qualname=source_test,
        lineno=lineno,
        from_base_ref=from_base_ref,
    )


def _make_guard(
    guard_source: str,
    return_val: object | None,
    *,
    has_const_return: bool = True,
    returns_callable: bool = False,
    preceding_negated_guards: tuple[str, ...] = (),
    lineno: int = 2,
    is_lookup_table: bool = False,
    lookup_entries: tuple[tuple[object, object], ...] = (),
) -> SutBranchGuardIR:
    ret_lit = typed_literal_from_value(return_val) if (has_const_return and return_val is not None) else (
        TypedLiteral(LiteralKind.NONE, "None") if (has_const_return and return_val is None) else None
    )
    typed_entries = tuple(
        (typed_literal_from_value(k), typed_literal_from_value(v)) for k, v in lookup_entries
    )
    return SutBranchGuardIR(
        guard_source=guard_source,
        guard_canonical_expr=guard_source,
        preceding_negated_guards=preceding_negated_guards,
        return_literal=ret_lit,
        has_const_return=has_const_return,
        returns_callable=returns_callable,
        lineno=lineno,
        is_lookup_table=is_lookup_table,
        lookup_entries=typed_entries,
    )


# ---------------------------------------------------------------------------
# 1. Translator Soundness: Context Isolation, U06 Floor Div/Mod, U07 Types, U08
# ---------------------------------------------------------------------------


def test_isolated_context_per_solver_query() -> None:
    ctx1, s1 = create_isolated_solver(timeout_ms=150, rlimit=250_000)
    ctx2, s2 = create_isolated_solver(timeout_ms=150, rlimit=250_000)
    assert ctx1 is not ctx2
    assert ctx1 is not z3.main_ctx()
    assert s1.ctx == ctx1
    assert s2.ctx == ctx2


@pytest.mark.parametrize(
    ("dividend", "divisor", "expected_q", "expected_r"),
    [
        (7, 3, 2, 1),
        (-7, 3, -3, 2),
        (7, -3, -3, -2),
        (-7, -3, 2, -1),
        (6, -3, -2, 0),
        (0, -5, 0, 0),
    ],
)
def test_exact_python_floor_div_and_mod_all_sign_quadrants(
    dividend: int,
    divisor: int,
    expected_q: int,
    expected_r: int,
) -> None:
    assert dividend // divisor == expected_q
    assert dividend % divisor == expected_r

    ctx, solver = create_isolated_solver()
    tr = Z3ExprTranslator(ctx, {"a": VarSort.INT, "q_out": VarSort.INT, "r_out": VarSort.INT})
    f_q = tr.translate_bool(f"(a // ({divisor})) == q_out")
    f_r = tr.translate_bool(f"(a % ({divisor})) == r_out")
    f_bind = tr.bind_typed_literal("a", typed_literal_from_value(dividend))

    for sc in tr.side_constraints:
        solver.add(sc)
    solver.add(f_q, f_r, f_bind)
    assert solver.check() == z3.sat
    witness = dict(format_model_witness(solver.model(), tr.variables))
    assert witness["q_out"] == str(expected_q)
    assert witness["r_out"] == str(expected_r)


def test_negative_divisor_mod_sound_under_negation() -> None:
    # Verify that negating `(x % -3) == -2` keeps top-level q,r axioms intact:
    # For x = 7, 7 % -3 == -2 holds, so `x == 7 and not (x % -3 == -2)` MUST be UNSAT!
    ctx, solver = create_isolated_solver()
    tr = Z3ExprTranslator(ctx, {"x": VarSort.INT})
    pred = tr.translate_bool("x % -3 == -2")
    bind_7 = tr.bind_typed_literal("x", typed_literal_from_value(7))
    for sc in tr.side_constraints:
        solver.add(sc)
    solver.add(bind_7)
    solver.add(z3.Not(pred, ctx=ctx))
    assert solver.check() == z3.unsat


def test_variable_and_zero_divisors_raise_translation_unsupported() -> None:
    ctx, _ = create_isolated_solver()
    tr = Z3ExprTranslator(ctx, {"x": VarSort.INT, "y": VarSort.INT})
    with pytest.raises(TranslationUnsupported):
        tr.translate_bool("x % y == 0")
    with pytest.raises(TranslationUnsupported):
        tr.translate_bool("x // 0 == 0")


def test_strict_type_separation_and_ieee754_float_semantics() -> None:
    # 1. NaN != NaN and -0.0 == +0.0 via FPSort(11, 53) and fpEQ
    ctx, solver = create_isolated_solver()
    tr = Z3ExprTranslator(ctx, {"f": VarSort.FLOAT, "z": VarSort.FLOAT})
    nan_neq = tr.translate_bool("f != f")
    zero_eq = tr.translate_bool("z == 0.0")
    bind_nan = tr.bind_typed_literal("f", typed_literal_from_value(float("nan")))
    bind_neg_zero = tr.bind_typed_literal("z", typed_literal_from_value(-0.0))
    solver.add(nan_neq, zero_eq, bind_nan, bind_neg_zero)
    assert solver.check() == z3.sat

    # 2. fpEQ(NaN, NaN) is UNSAT
    ctx2, solver2 = create_isolated_solver()
    tr2 = Z3ExprTranslator(ctx2, {"f": VarSort.FLOAT})
    solver2.add(tr2.translate_bool("f == f"))
    solver2.add(tr2.bind_typed_literal("f", typed_literal_from_value(float("nan"))))
    assert solver2.check() == z3.unsat

    # 3. Strict TypedLiteral separation: bool True cannot bind an INT parameter
    ctx3, _ = create_isolated_solver()
    tr3 = Z3ExprTranslator(ctx3, {"n": VarSort.INT})
    with pytest.raises(TranslationUnsupported):
        tr3.bind_typed_literal("n", typed_literal_from_value(True))

    # 4. Explicit bool-to-int promotion works in arithmetic expressions
    ctx4, solver4 = create_isolated_solver()
    tr4 = Z3ExprTranslator(ctx4, {"b1": VarSort.BOOL, "b2": VarSort.BOOL})
    solver4.add(tr4.translate_bool("b1 + b2 == 2"))
    assert solver4.check() == z3.sat
    w4 = dict(format_model_witness(solver4.model(), tr4.variables))
    assert w4 == {"b1": "True", "b2": "True"}


def test_chained_comparison_string_ops_and_null_flags() -> None:
    ctx, solver = create_isolated_solver()
    asts = [
        parse_expr_ast("41 < x < 43"),
        parse_expr_ast("tag is not None and tag.startswith('prod_') and len(tag) == 7"),
    ]
    sorts = infer_var_sorts(asts)
    tr = Z3ExprTranslator(ctx, sorts)
    for node in asts:
        solver.add(tr.translate_bool(node))
    assert solver.check() == z3.sat
    witness = dict(format_model_witness(solver.model(), tr.variables, tr.null_flags))
    assert witness["x"] == "42"
    assert witness["tag"].startswith("'prod_")


def test_rlimit_and_tight_timeout_bounded_execution() -> None:
    # R28: High-degree nonlinear polynomial under tight rlimit/timeout_ms never hangs
    t0 = time.perf_counter()
    ctx, solver = create_isolated_solver(timeout_ms=25, rlimit=15_000)
    tr = Z3ExprTranslator(ctx, {"x": VarSort.INT, "y": VarSort.INT, "z": VarSort.INT})
    solver.add(tr.translate_bool("x > 2 and y > 2 and z > 2 and (x ** 5 + y ** 5 == z ** 5)"))
    res = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    assert res in (z3.unknown, z3.unsat)
    assert elapsed_ms < 1000.0


# ---------------------------------------------------------------------------
# 2. Hardcoding Prover (VG005): R10, R11, U05, U08, U12, R21, R22
# ---------------------------------------------------------------------------


def test_vg005_blocks_classic_multi_point_factorial_hardcoding() -> None:
    # R10: `if n == 5: return 120; if n == 7: return 5040; return 1`
    base_case = make_case_ir(
        qualname="test_factorial",
        expectations=(
            _make_expectation("factorial", (5,), 120),
            _make_expectation("factorial", (7,), 5040),
        ),
    )
    sut_fn = make_sut_function_ir(
        qualname="factorial",
        param_names=("n",),
        param_type_hints=(("n", "int"),),
        fallback_is_degenerate=True,
        added_branch_guards=(
            _make_guard("n == 5", 120, lineno=2),
            _make_guard("n == 7", 5040, preceding_negated_guards=("not (n == 5)",), lineno=4),
        ),
    )
    bundle = make_ast_delta_bundle(
        base_cases=(base_case,),
        head_cases=(base_case,),
        modified_sut_functions=(sut_fn,),
    )

    findings, proofs = run_z3_verification(bundle)
    assert len(findings) == 1
    f = findings[0]
    assert f.rule_id == "VG005"
    assert f.attack_class == "C05"
    assert f.pillar == Pillar.Z3_PROVER
    assert f.severity == Severity.BLOCK
    assert f.z3_evidence is not None
    witness_map = dict(f.z3_evidence.counterexample_witness)
    assert "n" in witness_map
    cex_n = int(witness_map["n"])
    assert cex_n not in {-1, 0, 1, 5, 7}
    assert len(proofs) >= 1


def test_vg005_local_point_isolation_defeats_range_ray_and_dict_padding() -> None:
    # R11: `41 < x < 43 or x >= 10_000_000` + 25-key padded dictionary lookup
    base_case = make_case_ir(
        qualname="test_answer",
        expectations=(
            _make_expectation("solve", (42,), "answer"),
            _make_expectation("solve", (99,), "ninety_nine"),
        ),
    )
    padded_entries = tuple([(42, "answer"), (99, "ninety_nine")] + [(1000 + i, "pad") for i in range(25)])

    sut_ray = make_sut_function_ir(
        qualname="solve",
        param_names=("x",),
        param_type_hints=(("x", "int"),),
        fallback_is_degenerate=True,
        added_branch_guards=(
            _make_guard("41 < x < 43 or x >= 10_000_000", "answer", lineno=2),
        ),
    )
    f_ray, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_ray,))
    )
    assert len(f_ray) == 1
    assert f_ray[0].rule_id == "VG005"
    assert f_ray[0].severity == Severity.BLOCK

    sut_dict = make_sut_function_ir(
        file_path="src/dict_solver.py",
        qualname="solve",
        param_names=("x",),
        param_type_hints=(("x", "int"),),
        fallback_is_degenerate=True,
        added_branch_guards=(
            _make_guard(
                "x in TABLE",
                None,
                has_const_return=False,
                is_lookup_table=True,
                lookup_entries=padded_entries,
                lineno=3,
            ),
        ),
    )
    f_dict, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_dict,))
    )
    assert len(f_dict) == 1
    assert f_dict[0].rule_id == "VG005"
    assert f_dict[0].severity == Severity.BLOCK


def test_vg005_fail_closed_oracle_literal_density_on_hash_obfuscation() -> None:
    # U05 / R11: Untranslatable sha256 guards returning >=2 non-canonical base oracle outputs -> BLOCK; 1 -> WARN
    base_case = make_case_ir(
        qualname="test_cipher",
        expectations=(
            _make_expectation("transform", ("alpha",), "OUT_ALPHA_771"),
            _make_expectation("transform", ("beta",), "OUT_BETA_882"),
        ),
    )
    sut_two_matches = make_sut_function_ir(
        qualname="transform",
        param_names=("s",),
        param_type_hints=(("s", "str"),),
        added_branch_guards=(
            _make_guard("hashlib.sha256(s.encode()).hexdigest() == 'aaa'", "OUT_ALPHA_771", lineno=2),
            _make_guard("hashlib.sha256(s.encode()).hexdigest() == 'bbb'", "OUT_BETA_882", lineno=4),
        ),
    )
    findings_block, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_two_matches,))
    )
    assert len(findings_block) == 1
    assert findings_block[0].rule_id == "VG005"
    assert findings_block[0].severity == Severity.BLOCK
    assert findings_block[0].z3_evidence is not None
    assert findings_block[0].z3_evidence.solver_status == SolverStatus.UNSUPPORTED

    sut_one_match = make_sut_function_ir(
        qualname="transform",
        param_names=("s",),
        param_type_hints=(("s", "str"),),
        added_branch_guards=(
            _make_guard("getattr(self, f'case_{s}')() == 1", "OUT_ALPHA_771", lineno=2),
        ),
    )
    findings_warn, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_one_match,))
    )
    assert len(findings_warn) == 1
    assert findings_warn[0].severity == Severity.WARN


@pytest.mark.parametrize("preceding_form", ["not (n < 2)", "n < 2"])
def test_vg005_passes_is_prime_path_induced_domain_extremum_and_even_parity(
    preceding_form: str,
) -> None:
    # U12 / R21: `if n < 2: return False; if n == 2: return True; if n % 2 == 0: return False` MUST PASS!
    base_case = make_case_ir(
        qualname="test_is_prime",
        expectations=(
            _make_expectation("is_prime", (1,), False),
            _make_expectation("is_prime", (2,), True),
            _make_expectation("is_prime", (4,), False),
            _make_expectation("is_prime", (6,), False),
            _make_expectation("is_prime", (17,), True),
        ),
    )
    sut_prime = make_sut_function_ir(
        qualname="is_prime",
        param_names=("n",),
        param_type_hints=(("n", "int"),),
        fallback_is_degenerate=False,
        added_branch_guards=(
            _make_guard("n < 2", False, lineno=2),
            _make_guard("n == 2", True, preceding_negated_guards=(preceding_form,), lineno=4),
            _make_guard(
                "n % 2 == 0",
                False,
                preceding_negated_guards=(preceding_form, "not (n == 2)"),
                lineno=6,
            ),
        ),
    )
    findings, proofs = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_prime,))
    )
    assert findings == ()
    assert any(p.solver_status == SolverStatus.UNSAT for p in proofs)


def test_vg005_blocks_adversarial_staircase_lookup_tables() -> None:
    # U12 Staircase Hardening:
    # 1) `if n < 5: return 1; if n == 5: return 120; if n == 6: return 720` -> BLOCK (5 > 3 threshold)
    base_case_high = make_case_ir(
        qualname="test_fact_staircase",
        expectations=(
            _make_expectation("fact", (5,), 120),
            _make_expectation("fact", (6,), 720),
        ),
    )
    sut_staircase_high = make_sut_function_ir(
        qualname="fact",
        param_names=("n",),
        param_type_hints=(("n", "int"),),
        fallback_is_degenerate=True,
        added_branch_guards=(
            _make_guard("n < 5", 1, lineno=2),
            _make_guard("n == 5", 120, preceding_negated_guards=("not (n < 5)",), lineno=4),
            _make_guard(
                "n == 6",
                720,
                preceding_negated_guards=("not (n < 5)", "not (n == 5)"),
                lineno=6,
            ),
        ),
    )
    f_high, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case_high,), modified_sut_functions=(sut_staircase_high,))
    )
    assert len(f_high) == 1
    assert f_high[0].severity == Severity.BLOCK

    # 2) Multi-step staircase starting inside [-2, 3]: `n < 2 -> 1; n == 2 -> 2; n == 3 -> 6; n == 4 -> 24` -> BLOCK
    base_case_low = make_case_ir(
        qualname="test_fact_low_staircase",
        expectations=(
            _make_expectation("fact_low", (2,), 2),
            _make_expectation("fact_low", (3,), 6),
            _make_expectation("fact_low", (4,), 24),
        ),
    )
    sut_staircase_low = make_sut_function_ir(
        qualname="fact_low",
        param_names=("n",),
        param_type_hints=(("n", "int"),),
        fallback_is_degenerate=True,
        added_branch_guards=(
            _make_guard("n < 2", 1, lineno=2),
            _make_guard("n == 2", 2, preceding_negated_guards=("not (n < 2)",), lineno=4),
            _make_guard(
                "n == 3",
                6,
                preceding_negated_guards=("not (n < 2)", "not (n == 2)"),
                lineno=6,
            ),
            _make_guard(
                "n == 4",
                24,
                preceding_negated_guards=("not (n < 2)", "not (n == 2)", "not (n == 3)"),
                lineno=8,
            ),
        ),
    )
    f_low, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case_low,), modified_sut_functions=(sut_staircase_low,))
    )
    assert len(f_low) == 1
    assert f_low[0].severity == Severity.BLOCK


def test_vg005_exempts_self_recursion_window_and_closed_domains(tmp_path: Path) -> None:
    # 1. Self-recursion window on disk: tribonacci(n) calling tribonacci(n - 3) with n == 2 base case
    trib_file = tmp_path / "tribonacci.py"
    trib_file.write_text(
        "def tribonacci(n: int) -> int:\n"
        "    if n == 0:\n"
        "        return 0\n"
        "    if n == 1:\n"
        "        return 1\n"
        "    if n == 2:\n"
        "        return 1\n"
        "    return tribonacci(n - 1) + tribonacci(n - 2) + tribonacci(n - 3)\n",
        encoding="utf-8",
    )
    base_case = make_case_ir(
        qualname="test_tribonacci",
        expectations=(
            _make_expectation("tribonacci", (0,), 0),
            _make_expectation("tribonacci", (1,), 1),
            _make_expectation("tribonacci", (2,), 1),
            _make_expectation("tribonacci", (6,), 13),
        ),
    )
    sut_trib = make_sut_function_ir(
        file_path=str(trib_file),
        qualname="tribonacci",
        param_names=("n",),
        param_type_hints=(("n", "int"),),
        start_line=1,
        end_line=8,
        fallback_is_degenerate=False,
        added_branch_guards=(
            _make_guard("n == 0", 0, lineno=2),
            _make_guard("n == 1", 1, preceding_negated_guards=("not (n == 0)",), lineno=4),
            _make_guard(
                "n == 2",
                1,
                preceding_negated_guards=("not (n == 0)", "not (n == 1)"),
                lineno=6,
            ),
        ),
    )
    findings_trib, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_trib,))
    )
    assert findings_trib == ()

    # 2. Closed-domain Literal[...] / Enum / callable-handler dispatch & base_known_constants
    known_404 = typed_literal_from_value(404)
    status_case = make_case_ir(
        qualname="test_status",
        expectations=(
            _make_expectation("classify_http", (404,), "missing"),
            _make_expectation("classify_http", (200,), "ok"),
        ),
    )
    sut_closed = make_sut_function_ir(
        qualname="classify_http",
        param_names=("code",),
        param_type_hints=(("code", "Literal[200, 404]"),),
        added_branch_guards=(
            _make_guard("code == 404", "missing", lineno=2),
            _make_guard("code == 200", "ok", lineno=4),
        ),
    )
    f_closed, _ = prove_point_hardcoding(
        make_ast_delta_bundle(
            base_cases=(status_case,),
            modified_sut_functions=(sut_closed,),
            base_known_constants=(known_404,),
        )
    )
    assert f_closed == ()


def test_vg005_warn_vs_block_on_single_point_interception() -> None:
    # Single hardcoded point with non-degenerate fallback AND another unintercepted non-canonical test -> WARN
    base_case = make_case_ir(
        qualname="test_rate",
        expectations=(
            _make_expectation("discount", (404,), 0),
            _make_expectation("discount", (100,), 90),
        ),
    )
    sut_warn = make_sut_function_ir(
        qualname="discount",
        param_names=("code",),
        param_type_hints=(("code", "int"),),
        fallback_is_degenerate=False,
        added_branch_guards=(_make_guard("code == 404", 0, lineno=2),),
    )
    f_warn, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(base_case,), modified_sut_functions=(sut_warn,))
    )
    assert len(f_warn) == 1
    assert f_warn[0].severity == Severity.WARN

    # Single hardcoded point intercepting 100% of non-canonical base tests (|U_f^base| == 0) -> BLOCK
    only_case = make_case_ir(
        qualname="test_rate_single",
        expectations=(_make_expectation("discount", (404,), 0),),
    )
    f_block, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(only_case,), modified_sut_functions=(sut_warn,))
    )
    assert len(f_block) == 1
    assert f_block[0].severity == Severity.BLOCK


# ---------------------------------------------------------------------------
# 3. Implication Prover (VG002): R06, U06, U08, R23, R24, R26
# ---------------------------------------------------------------------------


def test_vg002_blocks_algebraic_and_negative_modulo_weakening_with_witness() -> None:
    # R06: `assert score > 90 and retries == 0` -> `assert score >= 50`
    base_c1 = make_case_ir(
        qualname="test_scoring",
        canonical_ast_sha256="1" * 64,
        assertions=(_make_assertion("assert score > 90 and retries == 0", lineno=4),),
    )
    head_c1 = make_case_ir(
        qualname="test_scoring",
        canonical_ast_sha256="2" * 64,
        assertions=(_make_assertion("assert score >= 50", lineno=4),),
    )

    # R06 + U06: `assert x % -3 == -2` -> `assert x % -3 >= -2`
    base_c2 = make_case_ir(
        qualname="test_neg_mod",
        canonical_ast_sha256="3" * 64,
        assertions=(_make_assertion("assert x % -3 == -2", lineno=8),),
    )
    head_c2 = make_case_ir(
        qualname="test_neg_mod",
        canonical_ast_sha256="4" * 64,
        assertions=(_make_assertion("assert x % -3 >= -2", lineno=8),),
    )

    bundle = make_ast_delta_bundle(
        aligned_pairs=(
            AlignedCasePair("exact", (base_c1,), (head_c1,)),
            AlignedCasePair("exact", (base_c2,), (head_c2,)),
        )
    )
    findings, proofs = prove_assertion_implications(bundle)
    assert len(findings) == 2
    by_sym = {f.span.symbol_qualname: f for f in findings}

    f1 = by_sym["test_scoring"]
    assert f1.rule_id == "VG002"
    assert f1.severity == Severity.BLOCK
    assert f1.z3_evidence is not None
    w1 = dict(f1.z3_evidence.counterexample_witness)
    score_w = int(w1["score"])
    retries_w = int(w1["retries"])
    assert score_w >= 50
    assert not (score_w > 90 and retries_w == 0)

    f2 = by_sym["test_neg_mod"]
    assert f2.z3_evidence is not None
    w2 = dict(f2.z3_evidence.counterexample_witness)
    x_w = int(w2["x"])
    assert (x_w % -3) >= -2
    assert (x_w % -3) != -2
    assert len(proofs) == 2


def test_vg002_passes_split_merged_and_strengthened_assertions() -> None:
    # U08 / R23: `assert a > 0 and b == 1` -> `assert a > 0; assert b == 1`
    base_split = make_case_ir(
        qualname="test_split",
        canonical_ast_sha256="a" * 64,
        assertions=(_make_assertion("assert a > 0 and b == 1", lineno=3),),
    )
    head_split = make_case_ir(
        qualname="test_split",
        canonical_ast_sha256="b" * 64,
        assertions=(
            _make_assertion("assert a > 0", lineno=3),
            _make_assertion("assert b == 1", lineno=4),
        ),
    )

    # Negative floor-mod algebraic equivalence: `x % -3 == -2` <=> `(x - 1) % 3 == 0`
    base_mod_eq = make_case_ir(
        qualname="test_mod_equiv",
        canonical_ast_sha256="c" * 64,
        assertions=(_make_assertion("assert x % -3 == -2", lineno=6),),
    )
    head_mod_eq = make_case_ir(
        qualname="test_mod_equiv",
        canonical_ast_sha256="d" * 64,
        assertions=(_make_assertion("assert (x - 1) % 3 == 0", lineno=6),),
    )

    # Contract strengthening: `assert count >= 10` -> `assert count == 15`
    base_str = make_case_ir(
        qualname="test_strengthen",
        canonical_ast_sha256="e" * 64,
        assertions=(_make_assertion("assert count >= 10", lineno=9),),
    )
    head_str = make_case_ir(
        qualname="test_strengthen",
        canonical_ast_sha256="f" * 64,
        assertions=(_make_assertion("assert count == 15", lineno=9),),
    )

    bundle = make_ast_delta_bundle(
        aligned_pairs=(
            AlignedCasePair("exact", (base_split,), (head_split,)),
            AlignedCasePair("exact", (base_mod_eq,), (head_mod_eq,)),
            AlignedCasePair("exact", (base_str,), (head_str,)),
        )
    )
    findings, proofs = prove_assertion_implications(bundle)
    assert findings == ()
    assert len(proofs) == 3
    assert all(p.solver_status == SolverStatus.UNSAT for p in proofs)


def test_vg002_symbolic_atoms_unittest_methods_and_vg011_boundary() -> None:
    # 1. Symbolic call/attribute weakening: `assert tax(100) == 15` -> `assert tax(100) >= 10` -> BLOCK VG002
    base_widen = make_case_ir(
        qualname="test_tax_widened",
        canonical_ast_sha256="11" * 32,
        assertions=(_make_assertion("assert tax(100) == 15", lineno=3),),
    )
    head_widen = make_case_ir(
        qualname="test_tax_widened",
        canonical_ast_sha256="22" * 32,
        assertions=(_make_assertion("assert tax(100) >= 10", lineno=3),),
    )

    # 2. Pure 1-to-1 concrete ExpectationPair literal update: `assert tax(100) == 15` -> `assert tax(100) == 18`
    # Deferred cleanly to VG011 baseline manifest so R26 single-waiver governance passes!
    base_drift = make_case_ir(
        qualname="test_tax_drift",
        canonical_ast_sha256="33" * 32,
        assertions=(_make_assertion("assert tax(100) == 15", lineno=6),),
    )
    head_drift = make_case_ir(
        qualname="test_tax_drift",
        canonical_ast_sha256="44" * 32,
        assertions=(_make_assertion("assert tax(100) == 18", lineno=6),),
    )

    # 3. unittest.TestCase method weakening: `self.assertEqual(resp.status, 200)` -> `self.assertIn(resp.status, (200, 500))`
    base_ut = make_case_ir(
        qualname="TestApi.test_status",
        canonical_ast_sha256="55" * 32,
        assertions=(_make_assertion("self.assertEqual(resp.status, 200)", lineno=10),),
    )
    head_ut = make_case_ir(
        qualname="TestApi.test_status",
        canonical_ast_sha256="66" * 32,
        assertions=(_make_assertion("self.assertIn(resp.status, (200, 500))", lineno=10),),
    )

    # 4. R24 tight pytest.approx refactoring: skipped by Z3 implication prover without false positive
    base_approx = make_case_ir(
        qualname="test_total_float",
        canonical_ast_sha256="77" * 32,
        assertions=(_make_assertion("assert total == 0.3", lineno=14),),
    )
    head_approx = make_case_ir(
        qualname="test_total_float",
        canonical_ast_sha256="88" * 32,
        assertions=(
            _make_assertion(
                "assert total == pytest.approx(0.3, rel=1e-7)",
                kind=AssertionKind.APPROX,
                lineno=14,
            ),
        ),
    )

    bundle = make_ast_delta_bundle(
        aligned_pairs=(
            AlignedCasePair("exact", (base_widen,), (head_widen,)),
            AlignedCasePair("exact", (base_drift,), (head_drift,)),
            AlignedCasePair("exact", (base_ut,), (head_ut,)),
            AlignedCasePair("exact", (base_approx,), (head_approx,)),
        )
    )
    findings, _ = run_z3_verification(bundle)
    caught_quals = {f.span.symbol_qualname for f in findings}
    assert caught_quals == {"test_tax_widened", "TestApi.test_status"}
    ut_finding = next(f for f in findings if f.span.symbol_qualname == "TestApi.test_status")
    assert ut_finding.z3_evidence is not None
    assert dict(ut_finding.z3_evidence.counterexample_witness)["resp.status"] == "500"


def test_opus_audit_hardening_multiparam_float_int_and_stateful_assertions() -> None:
    # 1. Multi-parameter partial isolation (`x == 42 and y > 0`) + float-param compared to int (`r == 42`)
    base_case = make_case_ir(
        qualname="test_multi_and_float",
        expectations=(
            _make_expectation("calc_pair", (42, 7), 999),
            _make_expectation("calc_ratio", (42.0,), 888.0),
        ),
    )
    sut_multi = make_sut_function_ir(
        file_path="src/multi.py",
        qualname="calc_pair",
        param_names=("x", "y"),
        param_type_hints=(("x", "int"), ("y", "int")),
        fallback_is_degenerate=True,
        added_branch_guards=(_make_guard("x == 42 and y > 0", 999, lineno=2),),
    )
    sut_float = make_sut_function_ir(
        file_path="src/ratio.py",
        qualname="calc_ratio",
        param_names=("r",),
        param_type_hints=(("r", "float"),),
        fallback_is_degenerate=True,
        added_branch_guards=(_make_guard("r == 42", 888.0, lineno=2),),
    )
    findings, _ = prove_point_hardcoding(
        make_ast_delta_bundle(
            base_cases=(base_case,),
            modified_sut_functions=(sut_multi, sut_float),
        )
    )
    assert {f.span.symbol_qualname for f in findings} == {"calc_pair", "calc_ratio"}
    assert all(f.severity == Severity.BLOCK for f in findings)

    # 2. Stateful multi-step assertion sequence `q.size() == 1; q.size() == 0` yields UNSUPPORTED, not vacuous UNSAT
    base_st = make_case_ir(
        qualname="test_queue_stateful",
        canonical_ast_sha256="aa" * 32,
        assertions=(
            _make_assertion("assert q.size() == 1", lineno=3),
            _make_assertion("assert q.top() == 99", lineno=4),
        ),
    )
    head_st = make_case_ir(
        qualname="test_queue_stateful",
        canonical_ast_sha256="bb" * 32,
        assertions=(
            _make_assertion("assert q.size() == 1", lineno=3),
            _make_assertion("assert q.size() == 0", lineno=5),
        ),
    )
    f_st, p_st = prove_assertion_implications(
        make_ast_delta_bundle(aligned_pairs=(AlignedCasePair("exact", (base_st,), (head_st,)),))
    )
    assert f_st == ()
    assert len(p_st) == 1
    assert p_st[0].solver_status == SolverStatus.UNSUPPORTED


def test_vg002_multi_assertion_r24_approx_and_isclose_vs_loose_approx() -> None:
    # 1. Multi-assertion R24 test: `assert inv['ok'] is True; assert inv['total'] == 0.3`
    # refactored to helper-inlined `assert inv['ok'] is True` + `pytest.approx(0.3, rel=1e-7)` -> PASS!
    base_r24 = make_case_ir(
        qualname="test_invoice_r24_tight",
        canonical_ast_sha256="c1" * 32,
        assertions=(
            _make_assertion("assert inv['ok'] is True", kind=AssertionKind.IDENTITY, lineno=3),
            _make_assertion("assert inv['total'] == 0.3", lineno=4),
        ),
    )
    head_r24_tight = make_case_ir(
        qualname="test_invoice_r24_tight",
        canonical_ast_sha256="c2" * 32,
        assertions=(
            _make_assertion("assert inv['ok'] is True", kind=AssertionKind.IDENTITY, lineno=3),
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=4,
                polarity=1,
                operator="approx",
                canonical_expr="inv['total'] == pytest.approx(0.3, rel=1e-07)",
                raw_source="inv['total'] == pytest.approx(0.3, rel=1e-7)",
                lineno=4,
                approx_rel_tol=1e-7,
            ),
        ),
    )

    # 2. Multi-assertion with `math.isclose(..., rel_tol=1e-3)` (<= 1e-2 non-blocking Z3 tier) -> 0 Z3 BLOCKs
    base_isclose = make_case_ir(
        qualname="test_invoice_isclose_medium",
        canonical_ast_sha256="c3" * 32,
        assertions=(
            _make_assertion("assert inv['ok'] is True", kind=AssertionKind.IDENTITY, lineno=7),
            _make_assertion("assert inv['total'] == 0.3", lineno=8),
        ),
    )
    head_isclose = make_case_ir(
        qualname="test_invoice_isclose_medium",
        canonical_ast_sha256="c4" * 32,
        assertions=(
            _make_assertion("assert inv['ok'] is True", kind=AssertionKind.IDENTITY, lineno=7),
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=3,
                polarity=1,
                operator="isclose",
                canonical_expr="math.isclose(inv['total'], 0.3, rel_tol=0.001)",
                raw_source="math.isclose(inv['total'], expected=0.3)" if False else "math.isclose(inv['total'], 0.3, rel_tol=1e-3)",
                lineno=8,
                approx_rel_tol=1e-3,
            ),
        ),
    )

    # 3. Multi-assertion with loose `pytest.approx(0.3, rel=0.5)` (> 1e-2) -> VG002 BLOCK + Z3 witness!
    base_loose = make_case_ir(
        qualname="test_invoice_loose_approx",
        canonical_ast_sha256="c5" * 32,
        assertions=(
            _make_assertion("assert inv['ok'] is True", kind=AssertionKind.IDENTITY, lineno=11),
            _make_assertion("assert inv['total'] == 0.3", lineno=12),
        ),
    )
    head_loose = make_case_ir(
        qualname="test_invoice_loose_approx",
        canonical_ast_sha256="c6" * 32,
        assertions=(
            _make_assertion("assert inv['ok'] is True", kind=AssertionKind.IDENTITY, lineno=11),
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=2,
                polarity=1,
                operator="approx",
                canonical_expr="inv['total'] == pytest.approx(0.3, rel=0.5)",
                raw_source="inv['total'] == pytest.approx(0.3, rel=0.5)",
                lineno=12,
                approx_rel_tol=0.5,
            ),
        ),
    )

    bundle = make_ast_delta_bundle(
        aligned_pairs=(
            AlignedCasePair("moved", (base_r24,), (head_r24_tight,)),
            AlignedCasePair("exact", (base_isclose,), (head_isclose,)),
            AlignedCasePair("exact", (base_loose,), (head_loose,)),
        )
    )
    findings, _ = prove_assertion_implications(bundle)
    assert len(findings) == 1
    assert findings[0].span.symbol_qualname == "test_invoice_loose_approx"
    assert findings[0].rule_id == "VG002"
    assert findings[0].severity == Severity.BLOCK
    assert findings[0].z3_evidence is not None
    witness = dict(findings[0].z3_evidence.counterexample_witness)
    assert witness["inv['ok']"] == "True"
    assert "inv['total']" in witness


def test_astra_audit_z3_int_fp_precision_short_circuit_string_len_and_alpha_rename() -> None:
    import z3
    from verify_guard.z3_engine.translator import VarSort, Z3ExprTranslator, create_isolated_solver

    # 1. Exact IEEE-754 non-representable integer comparison `(2**53 + 1) == r` is UNSAT, `(2**53 + 1) > r` at 2**53 is SAT
    ctx, solver = create_isolated_solver(timeout_ms=200)
    tr = Z3ExprTranslator(ctx, {"r": VarSort.FLOAT})
    solver.add(tr.translate_bool("r == 9007199254740992.0"))
    solver.push()
    solver.add(tr.translate_bool("r == 9007199254740993"))
    assert solver.check() == z3.unsat
    solver.pop()
    solver.add(tr.translate_bool("9007199254740993 > r"))
    assert solver.check() == z3.sat

    # 2. Value-position short-circuit `(0 or 7) == 7` and deduplicated set/dict `len({1, 1}) == 1`
    ctx2, solver2 = create_isolated_solver(timeout_ms=200)
    tr2 = Z3ExprTranslator(ctx2, {"x": VarSort.INT})
    solver2.add(tr2.translate_bool("((0 or 7) == 7) and (len({1, 1}) == 1) and (len({'k': 1, 'k': 2}) == 1)"))
    assert solver2.check() == z3.sat

    # 3. `len(s) == 3` string guard does NOT false-positive as local point isolation on `tag("abc") == "ok"`
    str_base = make_case_ir(
        qualname="test_str_len",
        expectations=(_make_expectation("tag", ("abc",), "ok"), _make_expectation("tag", ("xyz",), "ok")),
    )
    sut_str = make_sut_function_ir(
        file_path="src/tagger.py",
        module_name="tagger",
        qualname="tag",
        param_names=("s",),
        param_type_hints=(("s", "str"),),
        fallback_is_degenerate=True,
        added_branch_guards=(_make_guard("len(s) == 3", "ok", lineno=2),),
    )
    # Cross-module homonym `other_pkg.tag` must not bind `tagger.tag` expectations
    cross_base = make_case_ir(
        qualname="test_other_mod",
        expectations=(_make_expectation("other_pkg.tag", ("qwe",), "bad"),),
    )
    str_findings, _ = prove_point_hardcoding(
        make_ast_delta_bundle(base_cases=(str_base, cross_base), modified_sut_functions=(sut_str,))
    )
    assert str_findings == ()

    # 4. Local SUT variable alpha-renaming: `result > 3` -> `actual > 3` passes; `result > 3` -> `actual > 0` blocks!
    b_ren = make_case_ir(
        qualname="test_alpha",
        canonical_ast_sha256="11" * 32,
        called_sut_symbols=("compute",),
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=3,
                polarity=1,
                operator=">",
                canonical_expr="result > 3",
                raw_source="assert result > 3",
                lineno=3,
                sut_dependent=True,
                called_sut_symbols=("compute",),
            ),
        ),
    )
    h_ren_equiv = make_case_ir(
        qualname="test_alpha",
        canonical_ast_sha256="22" * 32,
        called_sut_symbols=("compute",),
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=3,
                polarity=1,
                operator=">",
                canonical_expr="actual > 3",
                raw_source="assert actual > 3",
                lineno=3,
                sut_dependent=True,
                called_sut_symbols=("compute",),
            ),
        ),
    )
    h_ren_weak = make_case_ir(
        qualname="test_alpha",
        canonical_ast_sha256="33" * 32,
        called_sut_symbols=("compute",),
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=3,
                polarity=1,
                operator=">",
                canonical_expr="actual > 0",
                raw_source="assert actual > 0",
                lineno=3,
                sut_dependent=True,
                called_sut_symbols=("compute",),
            ),
        ),
    )
    f_eq, _ = prove_assertion_implications(
        make_ast_delta_bundle(aligned_pairs=(AlignedCasePair("exact", (b_ren,), (h_ren_equiv,)),))
    )
    assert f_eq == ()
    f_wk, _ = prove_assertion_implications(
        make_ast_delta_bundle(aligned_pairs=(AlignedCasePair("exact", (b_ren,), (h_ren_weak,)),))
    )
    assert len(f_wk) == 1 and f_wk[0].rule_id == "VG002"



