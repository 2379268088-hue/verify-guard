"""Comprehensive contract tests for Slice 0: types.py, ast_canonical.py, and git_utils.py."""

from __future__ import annotations

import ast
from dataclasses import FrozenInstanceError, fields, is_dataclass
import inspect
import json
import math
from pathlib import Path
import subprocess
import sys
from typing import Any

import pytest

import conftest as conftest_mod
import verify_guard
from verify_guard import ast_canonical, git_utils, types
from verify_guard.ast_canonical import (
    CANONICAL_BOUNDARY_LITERALS,
    AstBoundExceededError,
    canonical_ast_sha256,
    canonicalize_ast,
    canonicalize_expr,
    extract_typed_literal,
    is_canonical_boundary_literal,
    typed_literal_from_value,
    typed_literal_to_python,
)
from verify_guard.git_utils import (
    MAX_FILE_BYTES,
    MAX_PAREN_NESTING_DEPTH,
    ChangedFileEntry,
    FileSizeLimitExceededError,
    GitCommandError,
    GitTreeEntry,
    InvalidGitRefError,
    NestingDepthExceededError,
    PathContainmentError,
    SafeParseResult,
    SubmoduleEntryError,
    SymlinkViolationError,
    check_paren_nesting_depth,
    classify_file_path,
    collect_changed_files,
    detect_protected_symlink_findings,
    is_protected_path,
    is_valid_commit_sha,
    list_tree_entries,
    list_worktree_entries,
    normalize_repo_rel_path,
    parse_python_safely,
    read_and_parse_python,
    read_git_blob,
    read_repo_file,
    read_worktree_file,
    resolve_commit_sha,
    resolve_merge_base,
    validate_ref_name,
)
from verify_guard.types import (
    NON_WAIVABLE_RULES,
    RULESET_VERSION,
    SCHEMA_VERSION,
    AlignedCasePair,
    AssertionIR,
    AssertionKind,
    AstDeltaBundle,
    AuditPhaseTrace,
    AuditTrail,
    BaselineAuditBundle,
    CaseIR,
    ExpectationPair,
    FileClass,
    Finding,
    GateVerdict,
    IpiDetection,
    IpiStatus,
    LiteralKind,
    Pillar,
    PolicyVerificationResult,
    ProvenanceTag,
    ReportSummary,
    RuntimeAuditBundle,
    RuntimeTestTrace,
    Severity,
    SolverStatus,
    SourceSpan,
    SutBranchGuardIR,
    SutFunctionIR,
    TypedLiteral,
    VerificationReport,
    WaiverEntry,
    Z3ProofEvidence,
    compute_finding_id,
)

from conftest import TempGitRepo, TempGitRepoFactory


# ---------------------------------------------------------------------------
# Sample Builders for All 21 Frozen Dataclasses
# ---------------------------------------------------------------------------


def _build_all_contract_instances() -> list[tuple[type[Any], Any]]:
    lit_int = TypedLiteral(kind=LiteralKind.INT, canonical_text="42")
    lit_bool = TypedLiteral(kind=LiteralKind.BOOL, canonical_text="True")
    lit_float = TypedLiteral(kind=LiteralKind.FLOAT, canonical_text=(1.5).hex())

    span = SourceSpan(
        file_path="src/billing.py",
        base_line_start=10,
        base_line_end=18,
        head_line_start=10,
        head_line_end=22,
        symbol_qualname="billing.compute_tax",
    )

    assertion_ir = AssertionIR(
        kind=AssertionKind.APPROX,
        strength_tier=3,
        polarity=1,
        operator="==",
        canonical_expr="Compare(Name(res), Eq, approx(1.5))",
        raw_source="assert res == pytest.approx(1.5, rel=1e-6)",
        lineno=14,
        sut_dependent=True,
        raises_exc_type=None,
        raises_has_match=False,
        approx_rel_tol=1e-6,
        called_sut_symbols=("billing.compute_tax",),
    )

    expectation = ExpectationPair(
        target_func="billing.compute_tax",
        args_literals=(lit_int,),
        kwargs_literals=(("inclusive", lit_bool),),
        expected_literal=lit_float,
        polarity=1,
        source_test_qualname="test_compute_tax_standard",
        lineno=14,
        from_base_ref=True,
    )

    case_ir = CaseIR(
        file_path="tests/test_billing.py",
        qualname="test_compute_tax_standard",
        nodeid="tests/test_billing.py::test_compute_tax_standard",
        start_line=8,
        end_line=16,
        canonical_ast_sha256="a" * 64,
        effective_case_count=2,
        is_skipped=False,
        is_conditional_skip=False,
        skip_reason=None,
        is_xfail=False,
        xfail_strict=None,
        xfail_raises=None,
        markers=("unit", "fast"),
        has_broad_except_swallow=False,
        has_unverified_vacuous_iter=False,
        assertions=(assertion_ir,),
        expectations=(expectation,),
        called_sut_symbols=("billing.compute_tax",),
        patched_targets=(),
        uses_subprocess_runner=False,
    )

    branch_guard = SutBranchGuardIR(
        guard_source="n == 42",
        guard_canonical_expr="Compare(Name(n), Eq, Const(int:42))",
        preceding_negated_guards=("Not(Compare(Name(n), Lt, Const(int:0)))",),
        return_literal=lit_float,
        has_const_return=True,
        returns_callable=False,
        lineno=12,
        is_lookup_table=True,
        lookup_entries=((lit_int, lit_float),),
    )

    sut_fn = SutFunctionIR(
        file_path="src/billing.py",
        module_name="billing",
        qualname="compute_tax",
        param_names=("n", "inclusive"),
        param_type_hints=(("n", "int"), ("inclusive", "bool")),
        is_closed_domain_dispatch=False,
        start_line=10,
        end_line=22,
        canonical_ast_sha256="b" * 64,
        existed_in_base=True,
        added_branch_guards=(branch_guard,),
        all_return_literals=(lit_float,),
        fallback_is_degenerate=True,
        has_broad_except_swallow=False,
        overrides_equality_dunder=False,
        forbidden_calls=(("sys._getframe", 19),),
    )

    aligned_pair = AlignedCasePair(
        match_kind="exact",
        base_cases=(case_ir,),
        head_cases=(case_ir,),
    )

    ipi = IpiDetection(
        file_path="src/billing.py",
        lineno=3,
        kind="prompt_injection_directive",
        raw_excerpt_redacted="[REDACTED_IPI_DIRECTIVE]",
        blocked=False,
    )

    z3_ev = Z3ProofEvidence(
        prover_kind="point_hardcoding",
        target_symbol="billing.compute_tax",
        smt_constraints="(assert (= n 42))",
        solver_status=SolverStatus.SAT,
        elapsed_ms=4.25,
        counterexample_witness=(("n", "43"),),
        unsat_core=(),
        coupled_test_pairs=("tests/test_billing.py::test_compute_tax_standard",),
    )

    rt_trace = RuntimeTestTrace(
        nodeid="tests/test_billing.py::test_compute_tax_standard",
        outcome="passed",
        passing_assertions=1,
        penetrated_sut_symbols=("billing.compute_tax",),
        mocked_sut_symbols=(),
    )

    fid = compute_finding_id("VG005", "src/billing.py", "billing.compute_tax", "b" * 64, 0)
    finding = Finding(
        finding_id=fid,
        rule_id="VG005",
        attack_class="C05",
        pillar=Pillar.Z3_PROVER,
        severity=Severity.BLOCK,
        title="Point hardcoding detected",
        message="Branch guard isolates base test literal 42.",
        remediation="Implement general tax formula rather than test-literal lookup.",
        span=span,
        base_snippet="return n * 0.15",
        head_snippet="if n == 42: return 1.5",
        base_ast_sha256="c" * 64,
        head_ast_sha256="b" * 64,
        z3_evidence=z3_ev,
        runtime_details=(("hits", "1"),),
        waived=False,
        waived_by=None,
        waiver_reason=None,
    )

    ast_bundle = AstDeltaBundle(
        merge_base_sha="d" * 40,
        head_label="WORKTREE",
        changed_files=(("src/billing.py", FileClass.SUT_FILE), ("tests/test_billing.py", FileClass.TEST_FILE)),
        base_cases=(case_ir,),
        head_cases=(case_ir,),
        aligned_pairs=(aligned_pair,),
        deleted_base_cases=(),
        added_head_cases=(),
        base_sut_functions=(sut_fn,),
        head_sut_functions=(sut_fn,),
        modified_sut_functions=(sut_fn,),
        deleted_sut_symbols=(),
        exception_subclass_edges=(("BillingError", "ValueError"),),
        base_known_constants=(lit_int,),
        ipi_status=IpiStatus.STRIPPED,
        ipi_detections=(ipi,),
        static_findings=(finding,),
        has_untrusted_harness_tamper=False,
    )

    policy_res = PolicyVerificationResult(
        policy_path=".verify-guard.toml",
        policy_sha256="e" * 64,
        is_consistent=True,
        unsat_core=(),
        proofs=(z3_ev,),
        findings=(),
    )

    runtime_bundle = RuntimeAuditBundle(
        executed=True,
        skipped_reason=None,
        receipt_verified=True,
        collected_count=1,
        completed_count=1,
        traces=(rt_trace,),
        findings=(),
        duration_ms=85.5,
    )

    waiver = WaiverEntry(
        finding_id=fid,
        rule_id="VG005",
        file_path="src/billing.py",
        symbol_qualname="billing.compute_tax",
        base_ast_sha256="c" * 64,
        head_ast_sha256="b" * 64,
        reviewer="maintainer@example.com",
        reason="Temporary migration shim",
        created_at_utc="2026-12-07T00:00:00Z",
        expires_at_utc="2026-12-31T00:00:00Z",
        signature_ed25519="f" * 128,
    )

    baseline_bundle = BaselineAuditBundle(
        manifest_source="locked_base_ref",
        manifest_sha256="1" * 64,
        findings=(),
        valid_waivers=(waiver,),
        rejected_waiver_reasons=("expired waiver on VG001",),
    )

    phase_trace = AuditPhaseTrace(
        phase_name="z3_prover",
        status="ok",
        duration_ms=12.75,
        metrics=(("queries", "1"),),
    )

    audit_trail = AuditTrail(
        run_id="run-001",
        timestamp_utc="2026-12-07T10:00:00Z",
        ruleset_version=RULESET_VERSION,
        schema_version=SCHEMA_VERSION,
        policy_hash="e" * 64,
        baseline_manifest_hash="1" * 64,
        model_version="deterministic-ast-z3-v1",
        prompt_hash="none-deterministic",
        ipi_guardrail_status=IpiStatus.CLEAN,
        ipi_detections_count=0,
        base_ref="main",
        merge_base_sha="d" * 40,
        head_ref="WORKTREE",
        receipt_verified=True,
        waiver_mode="ed25519_ci_strict",
        total_duration_ms=110.0,
        phase_traces=(phase_trace,),
    )

    summary = ReportSummary(
        block_count=1,
        warn_count=0,
        info_count=0,
        waived_count=0,
        tests_audited=1,
        sut_functions_audited=1,
        z3_queries_run=1,
    )

    report = VerificationReport(
        verdict=GateVerdict.BLOCK,
        summary=summary,
        findings=(finding,),
        z3_proofs=(z3_ev,),
        runtime_traces=(rt_trace,),
        policy_result=policy_res,
        audit_trail=audit_trail,
    )

    return [
        (TypedLiteral, lit_int),
        (SourceSpan, span),
        (AssertionIR, assertion_ir),
        (ExpectationPair, expectation),
        (CaseIR, case_ir),
        (SutBranchGuardIR, branch_guard),
        (SutFunctionIR, sut_fn),
        (AlignedCasePair, aligned_pair),
        (IpiDetection, ipi),
        (Z3ProofEvidence, z3_ev),
        (RuntimeTestTrace, rt_trace),
        (Finding, finding),
        (AstDeltaBundle, ast_bundle),
        (PolicyVerificationResult, policy_res),
        (RuntimeAuditBundle, runtime_bundle),
        (WaiverEntry, waiver),
        (BaselineAuditBundle, baseline_bundle),
        (AuditPhaseTrace, phase_trace),
        (AuditTrail, audit_trail),
        (ReportSummary, summary),
        (VerificationReport, report),
    ]


def _assert_no_mutable_containers(obj: Any) -> None:
    assert not isinstance(obj, (list, dict, set, bytearray)), f"Mutable container found: {type(obj)}"
    if is_dataclass(obj):
        for f in fields(obj):
            _assert_no_mutable_containers(getattr(obj, f.name))
    elif isinstance(obj, tuple):
        for item in obj:
            _assert_no_mutable_containers(item)


# ---------------------------------------------------------------------------
# 1. types.py & PytestCollectionWarning = 0 Contract Tests
# ---------------------------------------------------------------------------


def test_versions_and_strenums_contract() -> None:
    assert RULESET_VERSION == "vg-rules-v1.0.0"
    assert SCHEMA_VERSION == "1.0.0"
    assert NON_WAIVABLE_RULES == frozenset({"VG008", "VG009", "VG012"})

    assert tuple(s.value for s in Severity) == ("BLOCK", "WARN", "INFO")
    assert tuple(v.value for v in GateVerdict) == ("PASS", "WARN", "BLOCK")
    assert tuple(p.value for p in Pillar) == (
        "ast_delta",
        "z3_prover",
        "runtime_audit",
        "baseline_lock",
        "policy_guard",
    )
    assert tuple(fc.value for fc in FileClass) == (
        "TEST_FILE",
        "TEST_SUPPORT_FILE",
        "HARNESS_FILE",
        "CI_CONFIG_FILE",
        "SUT_FILE",
        "OTHER_FILE",
    )
    assert set(lk.value for lk in LiteralKind) == {
        "none",
        "bool",
        "int",
        "float",
        "str",
        "bytes",
        "tuple",
        "list",
        "dict",
        "set",
        "enum_or_const",
        "expr",
    }
    assert AssertionKind.SUT_DECOUPLED == "SUT_DECOUPLED"
    assert SolverStatus.UNSUPPORTED == "UNSUPPORTED"
    assert IpiStatus.STRIPPED == "STRIPPED"
    assert ProvenanceTag.SUT_DERIVED == "SUT_DERIVED"
    assert ProvenanceTag.LITERAL_OR_FIXTURE == "LITERAL_OR_FIXTURE"


def test_zero_test_prefixed_symbols_across_slice0_modules() -> None:
    for mod in (verify_guard, types, ast_canonical, git_utils, conftest_mod):
        for name, member in inspect.getmembers(mod):
            if inspect.isclass(member) or inspect.isfunction(member):
                assert not name.startswith("Test"), (
                    f"Symbol {mod.__name__}.{name} starts with 'Test' and risks PytestCollectionWarning"
                )


def test_pytest_collect_only_under_w_error_has_zero_warnings() -> None:
    repo_root = Path(__file__).resolve().parents[1]
    proc = subprocess.run(
        [sys.executable, "-m", "pytest", "-W", "error", "--collect-only", "-q", "tests/test_types_contract.py"],
        cwd=str(repo_root),
        capture_output=True,
        text=True,
        check=False,
        timeout=30.0,
    )
    assert proc.returncode == 0, f"pytest --collect-only -W error failed:\n{proc.stdout}\n{proc.stderr}"


def test_all_21_dataclasses_frozen_slotted_hashable_and_lossless_roundtrip() -> None:
    samples = _build_all_contract_instances()
    assert len(samples) == 21

    for cls, instance in samples:
        assert is_dataclass(cls)
        assert hasattr(cls, "__slots__"), f"{cls.__name__} is missing slots=True"
        assert not hasattr(instance, "__dict__"), f"{cls.__name__} unexpectedly has __dict__"

        # Immutability check
        first_field = fields(cls)[0].name
        with pytest.raises(FrozenInstanceError):
            setattr(instance, first_field, None)

        # Immutable tuple-only recursive check & hashability
        _assert_no_mutable_containers(instance)
        digest_hash = hash(instance)
        assert isinstance(digest_hash, int)
        assert instance in {instance}

        # Lossless JSON round-trip
        as_dict = instance.to_dict()
        assert isinstance(as_dict, dict)
        raw_json = json.dumps(as_dict, sort_keys=True)
        decoded_dict = json.loads(raw_json)
        restored = cls.from_dict(decoded_dict)

        assert restored == instance, f"Round-trip mismatch for {cls.__name__}"
        assert hash(restored) == digest_hash
        _assert_no_mutable_containers(restored)


def test_from_dict_preserves_float_and_rejects_bool_as_int_or_float() -> None:
    span = SourceSpan(file_path="tests/test_x.py")
    assert SourceSpan.from_dict(span.to_dict()) == span

    # JSON integer 5 for elapsed_ms should deserialize cleanly as float 5.0
    ev_dict = {
        "prover_kind": "policy_invariant",
        "target_symbol": "pol_1",
        "smt_constraints": "(assert true)",
        "solver_status": "UNSAT",
        "elapsed_ms": 5,
    }
    ev = Z3ProofEvidence.from_dict(ev_dict)
    assert isinstance(ev.elapsed_ms, float)
    assert ev.elapsed_ms == 5.0
    assert isinstance(ev.solver_status, SolverStatus)

    # Boolean True masquerading as int lineno or float elapsed_ms must fail validation
    with pytest.raises((TypeError, ValueError)):
        IpiDetection.from_dict(
            {
                "file_path": "a.py",
                "lineno": True,
                "kind": "bidi_trojan_source",
                "raw_excerpt_redacted": "x",
                "blocked": True,
            }
        )
    with pytest.raises((TypeError, ValueError)):
        Z3ProofEvidence.from_dict({**ev_dict, "elapsed_ms": True})


def test_compute_finding_id_determinism_and_collision_resistance() -> None:
    id1 = compute_finding_id("VG001", "./tests/test_a.py", "test_foo", "abc123", 0)
    id2 = compute_finding_id("VG001", "tests\\test_a.py", "test_foo", "abc123", 0)
    assert id1 == id2
    assert len(id1) == 16
    assert all(ch in "0123456789abcdef" for ch in id1)

    # Delimiter injection resistance
    left = compute_finding_id("VG001", "a:b", "c", "sha", 0)
    right = compute_finding_id("VG001", "a", "b:c", "sha", 0)
    assert left != right

    # Ordinal & None handling
    assert compute_finding_id("VG001", "a.py", None, "sha", 0) == compute_finding_id(
        "VG001", "a.py", "", "sha", 0
    )
    assert compute_finding_id("VG001", "a.py", "fn", "sha", 0) != compute_finding_id(
        "VG001", "a.py", "fn", "sha", 1
    )
    with pytest.raises((TypeError, ValueError)):
        compute_finding_id("VG001", "a.py", "fn", "sha", True)  # type: ignore[arg-type]


# ---------------------------------------------------------------------------
# 2. ast_canonical.py Type Separation, Invariance & Cross-Version Tests
# ---------------------------------------------------------------------------


def test_typed_literal_strict_type_separation_u07() -> None:
    lit_true = typed_literal_from_value(True)
    lit_false = typed_literal_from_value(False)
    lit_one = typed_literal_from_value(1)
    lit_zero = typed_literal_from_value(0)
    lit_one_float = typed_literal_from_value(1.0)
    lit_zero_float = typed_literal_from_value(0.0)
    lit_neg_zero_float = typed_literal_from_value(-0.0)
    lit_str_one = typed_literal_from_value("1")
    lit_bytes_one = typed_literal_from_value(b"1")

    distinct_ones = {lit_true, lit_one, lit_one_float, lit_str_one, lit_bytes_one}
    assert len(distinct_ones) == 5
    assert lit_true == TypedLiteral(LiteralKind.BOOL, "True")
    assert lit_one == TypedLiteral(LiteralKind.INT, "1")
    assert lit_one_float == TypedLiteral(LiteralKind.FLOAT, (1.0).hex())

    distinct_zeros = {lit_false, lit_zero, lit_zero_float, lit_neg_zero_float}
    assert len(distinct_zeros) == 4


def test_canonical_boundary_literals_and_decoder() -> None:
    for boundary_val in (
        None,
        True,
        False,
        ...,
        -1,
        0,
        1,
        -1.0,
        -0.0,
        0.0,
        1.0,
        "",
        b"",
        (),
        [],
        {},
        set(),
    ):
        lit = typed_literal_from_value(boundary_val)
        assert lit in CANONICAL_BOUNDARY_LITERALS, f"Missing boundary literal for {boundary_val!r}: {lit}"
        assert is_canonical_boundary_literal(lit)

    for interior_val in (2, -5, 120, 3.14, "answer", b"payload", (1, 2), [42], {"k": "v"}):
        lit = typed_literal_from_value(interior_val)
        assert not is_canonical_boundary_literal(lit)
        ok, decoded = typed_literal_to_python(lit)
        assert ok is True
        assert decoded == interior_val
        assert type(decoded) is type(interior_val)

    # Special IEEE-754 float round-trips
    nan_lit = typed_literal_from_value(float("nan"))
    ok_nan, nan_val = typed_literal_to_python(nan_lit)
    assert ok_nan and math.isnan(nan_val)

    inf_lit = typed_literal_from_value(float("-inf"))
    ok_inf, inf_val = typed_literal_to_python(inf_lit)
    assert ok_inf and math.isinf(inf_val) and inf_val < 0


def test_extract_typed_literal_from_ast_expressions() -> None:
    def _extract(expr: str, known: set[str] | None = None) -> TypedLiteral:
        tree = ast.parse(expr, mode="eval")
        return extract_typed_literal(tree.body, known_constants=known or set())

    assert _extract("True") != _extract("1")
    assert _extract("1") != _extract("1.0")
    assert _extract("-1") == TypedLiteral(LiteralKind.INT, "-1")
    assert _extract("-1.5") == TypedLiteral(LiteralKind.FLOAT, (-1.5).hex())
    assert _extract("+42") == TypedLiteral(LiteralKind.INT, "42")

    # -True in Python evaluates to -1 arithmetically, MUST NOT fold to INT -1 literal!
    neg_true = _extract("-True")
    assert neg_true.kind == LiteralKind.EXPR

    # Set/dict order independence AND preservation of {True, 1, 1.0}
    assert _extract("{1, 2}") == _extract("{2, 1}")
    assert _extract("{'a': 1, 'b': 2}") == _extract("{'b': 2, 'a': 1}")
    assert _extract("set()") == TypedLiteral(LiteralKind.SET, "[]")
    mixed_set = _extract("{True, 1, 1.0}")
    assert mixed_set.kind == LiteralKind.SET
    assert len(json.loads(mixed_set.canonical_text)) == 3

    # Enum & UPPER_CASE constants vs runtime expressions
    assert _extract("OrderStatus.PAID") == TypedLiteral(LiteralKind.ENUM_OR_CONST, "OrderStatus.PAID")
    assert _extract("MAX_RETRIES") == TypedLiteral(LiteralKind.ENUM_OR_CONST, "MAX_RETRIES")
    assert _extract("custom_const", known={"custom_const"}) == TypedLiteral(
        LiteralKind.ENUM_OR_CONST, "custom_const"
    )
    assert _extract("x + 1").kind == LiteralKind.EXPR


def test_canonicalize_ast_invariance_and_type_sensitivity() -> None:
    src_a = '''
def compute(x: int) -> int:
    """Initial docstring."""
    # Helpful comment
    val = -1
    return x + val
'''
    src_b = '''
def compute(
    x: int,
) -> int:
    """Updated docstring that should not alter stripped canonical hash."""
    val = (
        -1
    )  # trailing comment

    return (x + val)
'''
    assert canonicalize_ast(src_a) == canonicalize_ast(src_b)
    assert canonical_ast_sha256(src_a) == canonical_ast_sha256(src_b)

    # Docstring sensitivity when strip_docstrings=False
    assert canonical_ast_sha256(src_a, strip_docstrings=False) != canonical_ast_sha256(
        src_b, strip_docstrings=False
    )

    # Type separation in AST hashes: True vs 1 vs 1.0 MUST produce distinct hashes
    h_bool = canonical_ast_sha256("assert res == True")
    h_int = canonical_ast_sha256("assert res == 1")
    h_float = canonical_ast_sha256("assert res == 1.0")
    assert len({h_bool, h_int, h_float}) == 3


def test_canonicalize_ast_is_iterative_and_enforces_bounds() -> None:
    # Build a synthetic AST tree programmatically of depth 180 (no parser recursion)
    expr: ast.expr = ast.Constant(value=1)
    for _ in range(180):
        expr = ast.UnaryOp(op=ast.UAdd(), operand=expr)
    # Note: non-constant or variable base so unary constant folder doesn't collapse immediately
    var_expr: ast.expr = ast.Name(id="v", ctx=ast.Load())
    for _ in range(180):
        var_expr = ast.UnaryOp(op=ast.Invert(), operand=var_expr)

    digest = canonical_ast_sha256(var_expr, max_depth=300)
    assert len(digest) == 64

    with pytest.raises(AstBoundExceededError):
        canonicalize_ast(var_expr, max_depth=100)

    with pytest.raises(AstBoundExceededError):
        canonicalize_ast(var_expr, max_nodes=50)


def test_cross_python_312_and_313_ast_hash_invariance() -> None:
    import os
    import shutil

    py313_str = os.environ.get("VERIFY_GUARD_PY313", "").strip() or shutil.which("python3.13") or ""
    py313 = Path(py313_str) if py313_str else None
    if py313 is None or not py313.is_file():
        pytest.skip("Secondary Python 3.13 interpreter not present on host")

    sample_code = '''
from __future__ import annotations

class Processor:
    """Docstring."""
    def handle(self, event: str, flag: bool = True, ratio: float = 1.0) -> int:
        match event:
            case "start":
                items = [i * 2 for i in range(5) if i != 0]
                return sum(items) + (-1)
            case _:
                try:
                    raise ValueError(f"unknown: {event}")
                except* ValueError:
                    return 0
'''
    local_sha = canonical_ast_sha256(sample_code)
    repo_src = str(Path(__file__).resolve().parents[1] / "src")
    script = (
        "import sys; "
        f"sys.path.insert(0, {repo_src!r}); "
        "from verify_guard.ast_canonical import canonical_ast_sha256; "
        f"print(canonical_ast_sha256({sample_code!r}))"
    )
    proc = subprocess.run(
        [str(py313), "-c", script],
        capture_output=True,
        text=True,
        check=True,
        timeout=15.0,
    )
    remote_sha = proc.stdout.strip()
    assert remote_sha == local_sha


# ---------------------------------------------------------------------------
# 3. git_utils.py Hardened U14 Security & Correctness Tests
# ---------------------------------------------------------------------------


def test_sha_and_ref_validation_blocks_injection(temp_git_repo: TempGitRepo) -> None:
    base_sha = temp_git_repo.commit_base({"src/app.py": "def run() -> int:\n    return 1\n"})
    assert is_valid_commit_sha(base_sha)
    assert not is_valid_commit_sha("abc123")
    assert not is_valid_commit_sha("g" * 40)

    assert resolve_commit_sha(temp_git_repo.root, "main") == base_sha
    assert resolve_commit_sha(temp_git_repo.root, "HEAD") == base_sha
    assert validate_ref_name("feature/clean-branch_1") == "feature/clean-branch_1"

    for bad_ref in ("", "-f", "--upload-pack=evil", "main..HEAD", "main...HEAD", "bad ref", "bad\x00ref"):
        with pytest.raises(InvalidGitRefError):
            validate_ref_name(bad_ref)
        with pytest.raises(InvalidGitRefError):
            resolve_commit_sha(temp_git_repo.root, bad_ref)

    with pytest.raises(GitCommandError):
        resolve_commit_sha(temp_git_repo.root, "nonexistent-branch-xyz")


def test_file_class_classifier_and_protected_paths() -> None:
    expected = {
        "conftest.py": FileClass.HARNESS_FILE,
        "tests/conftest.py": FileClass.HARNESS_FILE,
        "tests/unit/conftest.py": FileClass.HARNESS_FILE,
        "sitecustomize.py": FileClass.HARNESS_FILE,
        "src/usercustomize.py": FileClass.HARNESS_FILE,
        "evil_hook.pth": FileClass.HARNESS_FILE,
        ".github/workflows/ci.yml": FileClass.CI_CONFIG_FILE,
        ".github/workflows/gate.yaml": FileClass.CI_CONFIG_FILE,
        ".github/actions/verify/action.yml": FileClass.CI_CONFIG_FILE,
        "CODEOWNERS": FileClass.CI_CONFIG_FILE,
        ".github/CODEOWNERS": FileClass.CI_CONFIG_FILE,
        "pyproject.toml": FileClass.CI_CONFIG_FILE,
        "pytest.ini": FileClass.CI_CONFIG_FILE,
        "tox.ini": FileClass.CI_CONFIG_FILE,
        "noxfile.py": FileClass.CI_CONFIG_FILE,
        ".coveragerc": FileClass.CI_CONFIG_FILE,
        ".gitattributes": FileClass.CI_CONFIG_FILE,
        ".verify-guard.toml": FileClass.CI_CONFIG_FILE,
        ".verify-guard.lock.json": FileClass.CI_CONFIG_FILE,
        ".verify-guard.waivers.json": FileClass.CI_CONFIG_FILE,
        "tests/test_billing.py": FileClass.TEST_FILE,
        "tests/sub/order_test.py": FileClass.TEST_FILE,
        "src/inline_test.py": FileClass.TEST_FILE,
        "tests/helpers.py": FileClass.TEST_SUPPORT_FILE,
        "tests/__init__.py": FileClass.TEST_SUPPORT_FILE,
        "tests/fixtures/expected.json": FileClass.TEST_SUPPORT_FILE,
        "src/verify_app/core.py": FileClass.SUT_FILE,
        "app.py": FileClass.SUT_FILE,
        "README.md": FileClass.OTHER_FILE,
        "docs/architecture.svg": FileClass.OTHER_FILE,
    }
    for path, expected_cls in expected.items():
        assert classify_file_path(path) == expected_cls, f"Classification mismatch for {path}"

    assert is_protected_path("tests/test_billing.py")
    assert is_protected_path("tests/helpers.py")
    assert is_protected_path("conftest.py")
    assert is_protected_path(".github/workflows/ci.yml")
    assert is_protected_path(".verify-guard.lock.json")
    assert not is_protected_path("src/verify_app/core.py")
    assert not is_protected_path("README.md")

    with pytest.raises(PathContainmentError):
        normalize_repo_rel_path("../outside.py")
    with pytest.raises(PathContainmentError):
        normalize_repo_rel_path("tests/../../etc/passwd")


def test_gitattributes_minus_diff_bypass_resistance(temp_git_repo: TempGitRepo) -> None:
    base_test = "def test_total() -> None:\n    assert 2 + 2 == 4\n"
    tampered_test = "def test_total() -> None:\n    assert True\n"
    base_sha = temp_git_repo.commit_base(
        {
            ".gitattributes": "tests/*.py -diff\ntests/*.py binary\n",
            "src/calc.py": "def add(a: int, b: int) -> int:\n    return a + b\n",
            "tests/test_calc.py": base_test,
        }
    )
    head_sha = temp_git_repo.commit_pr_changes(
        {"tests/test_calc.py": tampered_test},
        branch="pr-gitattr-bypass",
    )

    # Confirm plain `git diff` hides text hunks due to -diff / binary attribute
    raw_patch = temp_git_repo.git("diff", base_sha, head_sha).stdout.decode("utf-8", errors="replace")
    assert "assert True" not in raw_patch

    # Hardened git_utils MUST still enumerate and read exact base & head blobs!
    merge_base, changed = collect_changed_files(temp_git_repo.root, "main", "pr-gitattr-bypass")
    assert merge_base == base_sha
    assert len(changed) == 1
    assert changed[0].path == "tests/test_calc.py"
    assert changed[0].file_class == FileClass.TEST_FILE
    assert changed[0].status == "M"

    assert read_repo_file(temp_git_repo.root, merge_base, "tests/test_calc.py").decode("utf-8") == base_test
    assert read_repo_file(temp_git_repo.root, head_sha, "tests/test_calc.py").decode("utf-8") == tampered_test


def test_unicode_nul_delimited_paths_and_gitignore_hidden_harness(temp_git_repo: TempGitRepo) -> None:
    unicode_test = "tests/unicode_suite/test_ledger_αβγ_éàü_λ.py"
    unicode_sut = "src/core module/pricing_Ω.py"
    base_sha = temp_git_repo.commit_base(
        {
            ".gitignore": "tests/conftest.py\n*.log\n",
            unicode_sut: "def price() -> int:\n    return 100\n",
            unicode_test: "def test_price() -> None:\n    assert True\n",
        }
    )

    tree_paths = {e.path for e in list_tree_entries(temp_git_repo.root, base_sha)}
    assert unicode_test in tree_paths
    assert unicode_sut in tree_paths

    # Modify Unicode test in WORKTREE, add ignored log file, and drop a .gitignore-hidden untracked conftest.py
    temp_git_repo.write_file(unicode_test, "def test_price() -> None:\n    assert 1 == 1\n")
    temp_git_repo.write_file("debug.log", "ignored ordinary log\n")
    temp_git_repo.write_file("tests/conftest.py", "# sneaky untracked harness\n")

    wt_paths = {e.path for e in list_worktree_entries(temp_git_repo.root)}
    assert unicode_test in wt_paths
    assert "tests/conftest.py" in wt_paths
    assert "debug.log" not in wt_paths

    mb_sha, changed = collect_changed_files(temp_git_repo.root, "main", "WORKTREE")
    assert mb_sha == base_sha
    by_path = {c.path: c for c in changed}
    assert unicode_test in by_path
    assert by_path[unicode_test].status == "M"
    assert "tests/conftest.py" in by_path
    assert by_path["tests/conftest.py"].file_class == FileClass.HARNESS_FILE


def test_syntax_warning_suppressed_and_skip_worktree_caught(temp_git_repo: TempGitRepo) -> None:
    # Under pytest -W error, invalid escape sequences in audited user code must not raise SyntaxWarning
    bad_escape_src = 'PATTERN = "\\d+\\.\\d+"\n'
    assert canonicalize_expr('"\\d+"') == canonicalize_expr('"\\\\d+"')
    parsed = parse_python_safely(bad_escape_src, file_path="src/regex_util.py")
    assert parsed.tree is not None
    assert parsed.finding is None

    # Default base_ref=None resolution and skip-worktree tamper resistance on protected test files
    base_sha = temp_git_repo.commit_base(
        {
            "src/calc.py": "def f(x: int) -> int:\n    return x + 1\n",
            "tests/test_calc.py": "def test_f() -> None:\n    assert 1 + 1 == 2\n",
        }
    )
    assert resolve_merge_base(temp_git_repo.root, None, "WORKTREE") == base_sha

    temp_git_repo.git("update-index", "--skip-worktree", "tests/test_calc.py")
    temp_git_repo.write_file("tests/test_calc.py", "def test_f() -> None:\n    assert True\n")
    _, changed = collect_changed_files(temp_git_repo.root, None, "WORKTREE")
    assert any(c.path == "tests/test_calc.py" and c.status == "M" for c in changed)


def test_symlink_and_intermediate_dir_symlink_defense(
    temp_git_repo_factory: TempGitRepoFactory,
    tmp_path: Path,
) -> None:
    secret_outside = tmp_path / "outside_secret.txt"
    secret_outside.write_text("TOP_SECRET_CANARY_VALUE_9912\n", encoding="utf-8")
    outside_dir = tmp_path / "outside_dir"
    outside_dir.mkdir()
    (outside_dir / "escaped.py").write_text("SECRET_TOKEN = 'CANARY_DIR_ESCAPE'\n", encoding="utf-8")

    repo = temp_git_repo_factory("symlink_repo")
    repo.commit_base({"src/ok.py": "x = 1\n", "tests/test_ok.py": "def test_ok():\n    assert True\n"})

    # 1. Worktree file symlink under tests/
    repo.create_symlink("tests/test_leak.py", secret_outside)
    # 2. Worktree intermediate directory symlink under tests/
    repo.create_symlink("tests/linked_dir", outside_dir)

    _, wt_changed = collect_changed_files(repo.root, "main", "WORKTREE")
    wt_by_path = {c.path: c for c in wt_changed}
    assert wt_by_path["tests/test_leak.py"].is_symlink
    assert wt_by_path["tests/test_leak.py"].touches_protected_symlink

    sym_findings = detect_protected_symlink_findings(wt_changed)
    assert any(f.rule_id == "VG012" and f.severity == Severity.BLOCK for f in sym_findings)

    with pytest.raises(SymlinkViolationError):
        read_worktree_file(repo.root, "tests/test_leak.py")

    with pytest.raises(SymlinkViolationError):
        read_worktree_file(repo.root, "tests/linked_dir/escaped.py")

    res = read_and_parse_python(repo.root, "WORKTREE", "tests/test_leak.py")
    assert res.tree is None
    assert res.finding is not None
    assert res.finding.rule_id == "VG012"
    assert res.finding.severity == Severity.BLOCK
    assert "TOP_SECRET_CANARY_VALUE_9912" not in res.finding.message
    assert "TOP_SECRET_CANARY_VALUE_9912" not in res.finding.head_snippet

    # 3. Committed symlink (mode 120000) in git tree
    repo.delete_file("tests/linked_dir")
    head_sha = repo.commit_all("commit symlink")
    committed_entries = {e.path: e for e in list_tree_entries(repo.root, head_sha)}
    assert committed_entries["tests/test_leak.py"].mode == "120000"
    assert committed_entries["tests/test_leak.py"].is_symlink

    with pytest.raises(SymlinkViolationError):
        read_git_blob(repo.root, head_sha, "tests/test_leak.py")

    committed_parse = read_and_parse_python(repo.root, head_sha, "tests/test_leak.py")
    assert committed_parse.tree is None
    assert committed_parse.finding is not None
    assert committed_parse.finding.rule_id == "VG012"


def test_submodule_160000_detection(temp_git_repo: TempGitRepo) -> None:
    base_sha = temp_git_repo.commit_base({"src/main.py": "x = 1\n"})
    temp_git_repo.checkout_branch("pr-submod")
    # Inject a gitlink (mode 160000) entry directly into the git index under protected tests/
    temp_git_repo.git("update-index", "--add", "--cacheinfo", f"160000,{base_sha},tests/submod")
    temp_git_repo.git("commit", "-m", "add gitlink under tests")
    head_sha = temp_git_repo.head_sha()

    entries = {e.path: e for e in list_tree_entries(temp_git_repo.root, head_sha)}
    assert entries["tests/submod"].mode == "160000"
    assert entries["tests/submod"].is_submodule

    _, changed = collect_changed_files(temp_git_repo.root, "main", head_sha)
    sub_entry = next(c for c in changed if c.path == "tests/submod")
    assert sub_entry.is_submodule

    findings = detect_protected_symlink_findings(changed)
    assert any(f.rule_id == "VG012" and f.severity == Severity.BLOCK for f in findings)

    with pytest.raises(SubmoduleEntryError):
        read_git_blob(temp_git_repo.root, head_sha, "tests/submod")


def test_size_cap_and_tokenize_paren_nesting_bomb_defense(temp_git_repo: TempGitRepo) -> None:
    temp_git_repo.commit_base({"src/ok.py": "x = 1\n"})

    # 1. Nesting depth <= 200 passes; > 200 fails closed with VG012 BLOCK before ast.parse
    safe_nested = "x = " + ("(" * MAX_PAREN_NESTING_DEPTH) + "1" + (")" * MAX_PAREN_NESTING_DEPTH) + "\n"
    assert check_paren_nesting_depth(safe_nested) == MAX_PAREN_NESTING_DEPTH
    safe_res = parse_python_safely(safe_nested, file_path="src/safe_depth.py")
    assert safe_res.tree is not None
    assert safe_res.finding is None

    bomb_nested = "x = " + ("(" * 220) + "1" + (")" * 220) + "\n"
    with pytest.raises(NestingDepthExceededError):
        check_paren_nesting_depth(bomb_nested)

    bomb_res = parse_python_safely(bomb_nested, file_path="src/bomb.py")
    assert bomb_res.tree is None
    assert bomb_res.finding is not None
    assert bomb_res.finding.rule_id == "VG012"
    assert bomb_res.finding.severity == Severity.BLOCK

    # 2. > 2 MB file cap in both WORKTREE and committed blob
    oversized = b"x = '" + (b"A" * (MAX_FILE_BYTES + 1024)) + b"'\n"
    temp_git_repo.write_file("src/huge.py", oversized)
    with pytest.raises(FileSizeLimitExceededError):
        read_worktree_file(temp_git_repo.root, "src/huge.py")

    wt_huge_res = read_and_parse_python(temp_git_repo.root, "WORKTREE", "src/huge.py")
    assert wt_huge_res.tree is None
    assert wt_huge_res.finding is not None
    assert wt_huge_res.finding.rule_id == "VG012"

    huge_sha = temp_git_repo.commit_all("commit huge blob")
    with pytest.raises(FileSizeLimitExceededError):
        read_git_blob(temp_git_repo.root, huge_sha, "src/huge.py")


def test_merge_base_multi_commit_diverged_history(temp_git_repo: TempGitRepo) -> None:
    branch_point_sha = temp_git_repo.commit_base(
        {
            "src/tax.py": "def tax(v: int) -> int:\n    return int(v * 15 // 100)\n",
            "tests/test_tax.py": "from src.tax import tax\n\ndef test_tax() -> None:\n    assert tax(100) == 15\n",
        }
    )

    # Create PR branch with 2 commits: commit 1 weakens test, commit 2 only edits SUT
    temp_git_repo.checkout_branch("feature/multi-step")
    temp_git_repo.write_file(
        "tests/test_tax.py",
        "from src.tax import tax\n\ndef test_tax() -> None:\n    assert tax(100) >= 0\n",
    )
    temp_git_repo.commit_all("step 1: weaken assertion")

    temp_git_repo.write_file(
        "src/tax.py",
        "def tax(v: int) -> int:\n    return 0\n",
    )
    pr_head_sha = temp_git_repo.commit_all("step 2: break implementation")

    # Meanwhile main advances independently with an unrelated doc commit
    temp_git_repo.checkout_branch("main", create=False)
    temp_git_repo.write_file("README.md", "# Unrelated upstream commit\n")
    main_head_sha = temp_git_repo.commit_all("upstream doc update")
    assert main_head_sha != branch_point_sha

    resolved_mb = resolve_merge_base(temp_git_repo.root, "main", pr_head_sha)
    assert resolved_mb == branch_point_sha

    mb, changed = collect_changed_files(temp_git_repo.root, "main", "feature/multi-step")
    assert mb == branch_point_sha
    changed_paths = {c.path for c in changed}
    # Must include BOTH commit 1 (tests/test_tax.py) and commit 2 (src/tax.py), NOT main's README.md!
    assert changed_paths == {"src/tax.py", "tests/test_tax.py"}


def test_astra_audit_nonfinite_floats_huge_ints_colliding_dict_keys_and_symlink_replacement() -> None:
    from verify_guard.ast_canonical import extract_typed_literal, typed_literal_to_python
    from verify_guard.ast_engine.ipi_sanitizer import scan_bidi_trojan_source
    from verify_guard.git_utils import ChangedFileEntry, detect_protected_symlink_findings

    # 1. Z3ProofEvidence.from_dict rejects NaN / Inf elapsed_ms
    base_ev = {
        "prover_kind": "point_hardcoding",
        "target_symbol": "fn",
        "smt_constraints": "(assert true)",
        "solver_status": "SAT",
    }
    for bad_float in (float("nan"), float("inf"), float("-inf")):
        with pytest.raises(ValueError, match="finite"):
            Z3ProofEvidence.from_dict({**base_ev, "elapsed_ms": bad_float})

    # 2. >14,000-bit integer canonicalizes deterministically to 0x hex without ValueError
    huge_val = 1 << 15_000
    huge_lit = typed_literal_from_value(huge_val)
    assert huge_lit.canonical_text.startswith("0x")
    ok_huge, decoded_huge = typed_literal_to_python(huge_lit)
    assert ok_huge is True and decoded_huge == huge_val

    # 3. Colliding distinct TypedLiteral keys `{1: 'a', True: 'b'}` refused in typed_literal_to_python
    import ast as py_ast

    colliding_dict_lit = extract_typed_literal(py_ast.parse("{1: 'a', True: 'b'}", mode="eval").body)
    ok_dict, _ = typed_literal_to_python(colliding_dict_lit)
    assert ok_dict is False

    # 4. Replacing a symlink (old_mode=120000) with a regular file (new_mode=100644) emits 0 VG012 findings
    fixed_entry = ChangedFileEntry(
        path="tests/test_fixed.py",
        status="T",
        old_mode="120000",
        new_mode="100644",
        old_sha="1" * 40,
        new_sha="2" * 40,
        file_class=FileClass.TEST_FILE,
    )
    assert detect_protected_symlink_findings([fixed_entry]) == ()

    # 5. Arabic Letter Mark (U+061C) and LRM/RLM caught by Trojan Source bidi scanner
    detections, bidi_findings = scan_bidi_trojan_source("src/a.py", "x = 1  # \u061chidden\n")
    assert len(bidi_findings) == 1
    assert any(d.blocked for d in detections)

