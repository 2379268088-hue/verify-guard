"""Deterministic 5-pillar verification pipeline orchestrator and AuditTrail builder."""

from __future__ import annotations

from collections.abc import Mapping, Sequence
import dataclasses
from dataclasses import dataclass
import datetime as dt
import hashlib
import inspect
import json
import os
from pathlib import Path
import time
import tomllib
from typing import Any, Final

from verify_guard import git_utils
from verify_guard.types import (
    NON_WAIVABLE_RULES,
    RULESET_VERSION,
    SCHEMA_VERSION,
    AstDeltaBundle,
    AuditPhaseTrace,
    AuditTrail,
    BaselineAuditBundle,
    Finding,
    GateVerdict,
    IpiStatus,
    Pillar,
    PolicyVerificationResult,
    ReportSummary,
    RuntimeAuditBundle,
    Severity,
    SourceSpan,
    VerificationReport,
    Z3ProofEvidence,
    compute_finding_id,
)

_SEVERITY_RANK: Final[dict[Severity, int]] = {
    Severity.BLOCK: 0,
    Severity.WARN: 1,
    Severity.INFO: 2,
}
_TRUTHY_ENV: Final[frozenset[str]] = frozenset({"1", "true", "yes"})
_DRIFT_OR_WEAKENING_RULES: Final[frozenset[str]] = frozenset({"VG001", "VG002", "VG003", "VG011"})


# ---------------------------------------------------------------------------
# Lazy Module-Level Boundary Wrappers (Monkeypatchable in Unit Tests)
# ---------------------------------------------------------------------------


def analyze_repository_delta(
    repo_root: Path,
    base_ref: str | None,
    head_ref: str = "WORKTREE",
) -> AstDeltaBundle:
    from verify_guard.ast_engine import analyze_repository_delta as _impl

    return _impl(repo_root, base_ref, head_ref)


def run_z3_verification(
    ast_bundle: AstDeltaBundle,
    timeout_ms: int = 200,
) -> tuple[tuple[Finding, ...], tuple[Z3ProofEvidence, ...]]:
    from verify_guard.z3_engine import run_z3_verification as _impl

    return _impl(ast_bundle, timeout_ms=timeout_ms)


def run_runtime_audit(
    repo_root: Path,
    ast_bundle: AstDeltaBundle,
    pytest_args: Sequence[str] = (),
    timeout_sec: float = 60.0,
    force_untrusted_harness: bool = False,
) -> RuntimeAuditBundle:
    from verify_guard.runtime import run_runtime_audit as _impl

    sig = inspect.signature(_impl)
    if "force_untrusted_harness" in sig.parameters:
        return _impl(
            repo_root,
            ast_bundle,
            pytest_args=pytest_args,
            timeout_sec=timeout_sec,
            force_untrusted_harness=force_untrusted_harness,
        )
    return _impl(repo_root, ast_bundle, pytest_args=pytest_args, timeout_sec=timeout_sec)


def verify_baseline_lock(
    repo_root: Path,
    base_ref: str | None,
    ast_bundle: AstDeltaBundle,
    waivers_path: Path | None = None,
    public_key_ed25519: str | None = None,
    allow_unsigned_local: bool = False,
    *,
    lock_path: Path | str | None = None,
    prefer_worktree_lock: bool = False,
) -> BaselineAuditBundle:
    from verify_guard.baseline import verify_baseline_lock as _impl

    sig = inspect.signature(_impl)
    extra_kw: dict[str, Any] = {}
    if "lock_path" in sig.parameters:
        extra_kw["lock_path"] = lock_path
    if "prefer_worktree_lock" in sig.parameters:
        extra_kw["prefer_worktree_lock"] = prefer_worktree_lock
    return _impl(
        repo_root,
        base_ref,
        ast_bundle,
        waivers_path=waivers_path,
        public_key_ed25519=public_key_ed25519,
        allow_unsigned_local=allow_unsigned_local,
        **extra_kw,
    )


def verify_repository_policy(
    repo_root: Path,
    base_ref: str | None,
    policy_rel_path: str,
    telemetry: dict[str, int | bool],
    timeout_ms: int = 200,
) -> PolicyVerificationResult:
    from verify_guard.policy import verify_repository_policy as _impl

    return _impl(
        repo_root,
        base_ref,
        policy_rel_path,
        telemetry,
        timeout_ms=timeout_ms,
    )


def apply_waivers(
    findings: Sequence[Finding],
    baseline_bundle: BaselineAuditBundle,
) -> tuple[tuple[Finding, ...], int]:
    from verify_guard.baseline import apply_waivers as _impl

    return _impl(findings, baseline_bundle)


# ---------------------------------------------------------------------------
# Pipeline Configuration & Policy Metadata Loader
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class PipelineConfig:
    repo_root: Path
    base_ref: str | None = None
    head_ref: str = "WORKTREE"
    run_tests: bool = True
    force_untrusted_harness: bool = False
    pytest_args: tuple[str, ...] = ()
    timeout_sec: float = 60.0
    z3_timeout_ms: int = 200
    policy_rel_path: str = ".verify-guard.toml"
    waivers_path: Path | None = None
    require_signed_waivers: bool = False
    allow_unsigned_local_waivers: bool = False
    timestamp_utc: str | None = None


def load_policy_metadata(
    repo_root: Path,
    base_ref: str | None,
    policy_rel_path: str,
    *,
    require_exists: bool = False,
) -> dict[str, Any]:
    """Load TOML policy metadata strictly from <base_ref> in PR mode, or WORKTREE locally."""
    norm_path = git_utils.resolve_repo_rel_path(repo_root, policy_rel_path)
    is_default = norm_path == ".verify-guard.toml" and not require_exists

    try:
        raw_bytes = (
            git_utils.read_git_blob(repo_root, base_ref, norm_path)
            if base_ref is not None
            else git_utils.read_worktree_file(repo_root, norm_path)
        )
    except FileNotFoundError as exc:
        if is_default:
            return {}
        raise ValueError(f"Policy file not found: {norm_path}") from exc
    except git_utils.GitUtilsError as exc:
        if is_default and "not found" in str(exc).lower():
            return {}
        raise ValueError(f"Unable to read policy file '{norm_path}': {exc}") from exc
    except OSError as exc:
        if is_default:
            return {}
        raise ValueError(f"Unable to read policy file '{norm_path}': {exc}") from exc

    try:
        text = raw_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"Policy file '{norm_path}' is not valid UTF-8") from exc

    try:
        parsed = tomllib.loads(text)
    except tomllib.TOMLDecodeError as exc:
        raise ValueError(f"Invalid TOML syntax in '{norm_path}': {exc}") from exc

    pub_key: str | None = None
    top_pub = parsed.get("public_key_ed25519")
    if isinstance(top_pub, str) and top_pub.strip():
        pub_key = top_pub.strip()

    for section_name in ("baseline", "waivers", "gate", "policy"):
        sec = parsed.get(section_name)
        if pub_key is None and isinstance(sec, Mapping):
            candidate = sec.get("public_key_ed25519")
            if isinstance(candidate, str) and candidate.strip():
                pub_key = candidate.strip()

    out = dict(parsed)
    out["public_key_ed25519"] = pub_key
    out["_policy_sha256"] = hashlib.sha256(raw_bytes).hexdigest()
    return out


def _deduplicate_findings(raw_findings: Sequence[Finding]) -> list[Finding]:
    by_id: dict[str, Finding] = {}
    for f in raw_findings:
        existing = by_id.get(f.finding_id)
        if existing is None:
            by_id[f.finding_id] = f
            continue

        winner, other = (
            (f, existing)
            if _SEVERITY_RANK[f.severity] < _SEVERITY_RANK[existing.severity]
            else (existing, f)
        )
        merged_z3 = winner.z3_evidence if winner.z3_evidence is not None else other.z3_evidence
        merged_rt = winner.runtime_details if winner.runtime_details else other.runtime_details
        if merged_z3 is not winner.z3_evidence or merged_rt != winner.runtime_details:
            winner = dataclasses.replace(
                winner,
                z3_evidence=merged_z3,
                runtime_details=merged_rt,
            )
        by_id[f.finding_id] = winner

    return list(by_id.values())


def _enforce_non_waivable_invariant(findings: Sequence[Finding]) -> list[Finding]:
    cleaned: list[Finding] = []
    for f in findings:
        if f.waived and f.rule_id in NON_WAIVABLE_RULES:
            cleaned.append(
                dataclasses.replace(
                    f,
                    waived=False,
                    waived_by=None,
                    waiver_reason=None,
                )
            )
        else:
            cleaned.append(f)
    return cleaned


def _finding_sort_key(f: Finding) -> tuple[bool, int, str, int, str, str]:
    line_no = f.span.head_line_start or f.span.base_line_start or 0
    return (
        f.waived,
        _SEVERITY_RANK[f.severity],
        f.span.file_path,
        line_no,
        f.rule_id,
        f.finding_id,
    )


def _invoke_runtime_audit(
    config: PipelineConfig,
    ast_bundle: AstDeltaBundle,
) -> RuntimeAuditBundle:
    fn = run_runtime_audit
    sig = inspect.signature(fn)
    if config.force_untrusted_harness and "force_untrusted_harness" in sig.parameters:
        return fn(
            config.repo_root,
            ast_bundle,
            config.pytest_args,
            config.timeout_sec,
            force_untrusted_harness=True,
        )
    return fn(
        config.repo_root,
        ast_bundle,
        config.pytest_args,
        config.timeout_sec,
    )


# ---------------------------------------------------------------------------
# Main 5-Pillar Pipeline Orchestrator
# ---------------------------------------------------------------------------


def run_verification_pipeline(config: PipelineConfig) -> VerificationReport:
    """Execute Pillars 1-5 deterministically, reconcile waivers, and build VerificationReport."""
    pipeline_t0 = time.perf_counter()
    repo_root = Path(config.repo_root).resolve()
    norm_policy_path = git_utils.resolve_repo_rel_path(repo_root, config.policy_rel_path)

    policy_meta = load_policy_metadata(repo_root, config.base_ref, norm_policy_path)
    public_key_ed25519: str | None = policy_meta.get("public_key_ed25519")

    is_ci = (
        os.environ.get("CI", "").strip().lower() in _TRUTHY_ENV
        or os.environ.get("GITHUB_ACTIONS", "").strip().lower() in _TRUTHY_ENV
        or config.require_signed_waivers
    )
    if is_ci:
        effective_allow_unsigned = False
        waiver_mode = "ed25519_ci_strict"
    elif config.allow_unsigned_local_waivers:
        effective_allow_unsigned = True
        waiver_mode = "local_unsigned_opt_in"
    elif public_key_ed25519:
        effective_allow_unsigned = False
        waiver_mode = "ed25519_ci_strict"
    else:
        effective_allow_unsigned = False
        waiver_mode = "none"

    effective_waivers_path: Path | None = config.waivers_path
    if effective_waivers_path is None:
        default_waivers = repo_root / ".verify-guard.waivers.json"
        if default_waivers.is_file():
            effective_waivers_path = default_waivers

    phase_traces: list[AuditPhaseTrace] = []

    # Pillar 1: Refactor-Aware AST Semantic & SSA Provenance Delta
    t_ast = time.perf_counter()
    ast_bundle = analyze_repository_delta(repo_root, config.base_ref, config.head_ref)
    ast_ms = round((time.perf_counter() - t_ast) * 1000.0, 3)
    phase_traces.append(
        AuditPhaseTrace(
            phase_name="ast_delta",
            status="ok",
            duration_ms=ast_ms,
            metrics=(
                ("changed_files", str(len(ast_bundle.changed_files))),
                ("head_cases", str(len(ast_bundle.head_cases))),
                ("modified_sut", str(len(ast_bundle.modified_sut_functions))),
                ("static_findings", str(len(ast_bundle.static_findings))),
            ),
        )
    )

    # Pillar 2a: External Z3 Hardcoding & Implication Provers
    t_z3 = time.perf_counter()
    z3_findings, z3_proofs = run_z3_verification(ast_bundle, timeout_ms=config.z3_timeout_ms)
    z3_ms = round((time.perf_counter() - t_z3) * 1000.0, 3)
    phase_traces.append(
        AuditPhaseTrace(
            phase_name="z3_prover",
            status="ok",
            duration_ms=z3_ms,
            metrics=(
                ("proofs", str(len(z3_proofs))),
                ("z3_findings", str(len(z3_findings))),
            ),
        )
    )

    # Pillar 3: Pre-Flight Static Harness Gate + PEP 669 Pipe-Supervised Runtime Auditor
    t_rt = time.perf_counter()
    if not config.run_tests:
        runtime_bundle = RuntimeAuditBundle(
            executed=False,
            skipped_reason="disabled_by_flag",
            receipt_verified=False,
            collected_count=0,
            completed_count=0,
            traces=(),
            findings=(),
            duration_ms=0.0,
        )
        phase_traces.append(
            AuditPhaseTrace(
                phase_name="runtime_audit",
                status="skipped",
                duration_ms=0.0,
                metrics=(("reason", "disabled_by_flag"),),
            )
        )
    elif ast_bundle.has_untrusted_harness_tamper and not config.force_untrusted_harness:
        runtime_bundle = RuntimeAuditBundle(
            executed=False,
            skipped_reason="blocked_by_static_harness_gate",
            receipt_verified=False,
            collected_count=0,
            completed_count=0,
            traces=(),
            findings=(),
            duration_ms=0.0,
        )
        phase_traces.append(
            AuditPhaseTrace(
                phase_name="runtime_audit",
                status="blocked_preflight",
                duration_ms=0.0,
                metrics=(("reason", "blocked_by_static_harness_gate"),),
            )
        )
    else:
        runtime_bundle = _invoke_runtime_audit(config, ast_bundle)
        rt_ms = round((time.perf_counter() - t_rt) * 1000.0, 3)
        phase_traces.append(
            AuditPhaseTrace(
                phase_name="runtime_audit",
                status="ok" if runtime_bundle.receipt_verified else "unverified",
                duration_ms=runtime_bundle.duration_ms or rt_ms,
                metrics=(
                    ("collected", str(runtime_bundle.collected_count)),
                    ("completed", str(runtime_bundle.completed_count)),
                    ("receipt_verified", str(runtime_bundle.receipt_verified).lower()),
                ),
            )
        )

    # Pillar 4: Immutable base_ref Baseline Lock & Asymmetric Ed25519 Waiver Verification
    t_base = time.perf_counter()
    baseline_bundle = verify_baseline_lock(
        repo_root,
        config.base_ref,
        ast_bundle,
        waivers_path=effective_waivers_path,
        public_key_ed25519=public_key_ed25519,
        allow_unsigned_local=effective_allow_unsigned,
    )
    base_ms = round((time.perf_counter() - t_base) * 1000.0, 3)
    phase_traces.append(
        AuditPhaseTrace(
            phase_name="baseline_lock",
            status="ok",
            duration_ms=base_ms,
            metrics=(
                ("source", baseline_bundle.manifest_source),
                ("valid_waivers", str(len(baseline_bundle.valid_waivers))),
                ("rejected_waivers", str(len(baseline_bundle.rejected_waiver_reasons))),
            ),
        )
    )

    # Reconcile static VG006 false positives on legitimate fault-injection tests in brand-new
    # test cases: if a brand-new test asserts an exception (`pytest.raises`), genuinely penetrated
    # another modified SUT symbol at runtime, AND the patched helper SUT symbol was genuinely
    # penetrated by at least one other passing test in the suite, exempt that fault-injection mock.
    all_penetrated_suts: set[str] = set()
    trace_by_nodeid = {tr.nodeid: tr for tr in runtime_bundle.traces}
    for tr in runtime_bundle.traces:
        if tr.outcome == "passed":
            all_penetrated_suts.update(tr.penetrated_sut_symbols)
    added_case_by_key = {(c.file_path, c.qualname): c for c in ast_bundle.added_head_cases}

    def _is_legit_new_test_fault_injection(f: Finding) -> bool:
        if f.rule_id != "VG006":
            return False
        if f.base_ast_sha256 or f.span.base_line_start is not None:
            return False
        case_ir = added_case_by_key.get((f.span.file_path, f.span.symbol_qualname or ""))
        if case_ir is None:
            return False
        has_raises = any(str(a.kind.value).upper() == "RAISES" for a in case_ir.assertions)
        if not has_raises:
            return False
        tr = trace_by_nodeid.get(case_ir.nodeid)
        if tr is None or tr.outcome != "passed" or not tr.penetrated_sut_symbols:
            return False
        # Verify the patched symbol itself is genuinely penetrated elsewhere in the test suite.
        for pt in case_ir.patched_targets:
            short_pt = pt.rsplit(".", 1)[-1]
            if any(
                sym == pt or sym.endswith("." + short_pt) or sym == short_pt
                for sym in all_penetrated_suts
            ):
                return True
        return False

    filtered_static_findings = tuple(
        f for f in ast_bundle.static_findings if not _is_legit_new_test_fault_injection(f)
    )
    filtered_runtime_findings = tuple(
        f for f in runtime_bundle.findings if not _is_legit_new_test_fault_injection(f)
    )

    # Preliminary waiver check from baseline_bundle.valid_waivers for accurate Pillar 5 policy telemetry
    pre_reconciled = _deduplicate_findings(
        (
            *filtered_static_findings,
            *z3_findings,
            *filtered_runtime_findings,
            *baseline_bundle.findings,
        )
    )
    def _norm_waiver_path(p_str: str) -> str:
        try:
            return git_utils.normalize_repo_rel_path(p_str)
        except git_utils.PathContainmentError:
            return p_str.replace("\\", "/").lstrip("/")

    valid_waiver_keys_6 = {
        (
            w.finding_id,
            w.rule_id,
            _norm_waiver_path(w.file_path),
            w.symbol_qualname or "",
            w.base_ast_sha256,
            w.head_ast_sha256,
        )
        for w in baseline_bundle.valid_waivers
        if w.rule_id not in NON_WAIVABLE_RULES and bool(w.finding_id)
    }
    valid_waiver_keys_5 = {
        (
            w.rule_id,
            _norm_waiver_path(w.file_path),
            w.symbol_qualname or "",
            w.base_ast_sha256,
            w.head_ast_sha256,
        )
        for w in baseline_bundle.valid_waivers
        if w.rule_id not in NON_WAIVABLE_RULES and not w.finding_id
    }

    def _is_covered_by_valid_waiver(f: Finding) -> bool:
        if f.rule_id in NON_WAIVABLE_RULES:
            return False
        norm_p = _norm_waiver_path(f.span.file_path)
        key6 = (
            f.finding_id,
            f.rule_id,
            norm_p,
            f.span.symbol_qualname or "",
            f.base_ast_sha256,
            f.head_ast_sha256,
        )
        if key6 in valid_waiver_keys_6:
            return True
        key5 = (
            f.rule_id,
            norm_p,
            f.span.symbol_qualname or "",
            f.base_ast_sha256,
            f.head_ast_sha256,
        )
        return key5 in valid_waiver_keys_5

    base_test_paths = {_norm_waiver_path(c.file_path) for c in ast_bundle.base_cases}

    def _targets_locked_baseline(f: Finding) -> bool:
        if f.rule_id == "VG011":
            return True
        if f.base_ast_sha256 or f.span.base_line_start is not None:
            return True
        return _norm_waiver_path(f.span.file_path) in base_test_paths

    drift_findings = [
        f
        for f in pre_reconciled
        if f.rule_id in _DRIFT_OR_WEAKENING_RULES
        and f.severity == Severity.BLOCK
        and _targets_locked_baseline(f)
    ]
    unwaived_drift = [f for f in drift_findings if not _is_covered_by_valid_waiver(f)]
    locked_tests_modified = len(drift_findings)
    has_valid_human_waiver = bool(locked_tests_modified > 0 and len(unwaived_drift) == 0)

    unwaived_vg006 = sum(1 for f in pre_reconciled if f.rule_id == "VG006" and not _is_covered_by_valid_waiver(f))
    unpenetrated_trace_mocks = sum(
        1
        for tr in runtime_bundle.traces
        if tr.mocked_sut_symbols and not tr.penetrated_sut_symbols
    )
    mocked_unpenetrated = max(unwaived_vg006, unpenetrated_trace_mocks)

    unwaived_blocks_pre = sum(1 for f in pre_reconciled if not _is_covered_by_valid_waiver(f) and f.severity == Severity.BLOCK)
    unwaived_warns_pre = sum(1 for f in pre_reconciled if not _is_covered_by_valid_waiver(f) and f.severity == Severity.WARN)
    unwaived_infos_pre = sum(1 for f in pre_reconciled if not _is_covered_by_valid_waiver(f) and f.severity == Severity.INFO)
    waived_pre = sum(1 for f in pre_reconciled if _is_covered_by_valid_waiver(f))
    tests_audited_count = max(len(ast_bundle.head_cases), len(ast_bundle.base_cases), runtime_bundle.completed_count)
    sut_audited_count = max(len(ast_bundle.modified_sut_functions), len(ast_bundle.head_sut_functions))
    passing_assertions_total = sum(tr.passing_assertions for tr in runtime_bundle.traces)

    from verify_guard.policy.verifier import STANDARD_TELEMETRY_DEFAULTS

    baseline_meta = policy_meta.get("baseline") if isinstance(policy_meta.get("baseline"), Mapping) else {}
    pol_table = policy_meta.get("policy") if isinstance(policy_meta.get("policy"), Mapping) else {}
    sandboxes = pol_table.get("agent_sandbox") if isinstance(pol_table.get("agent_sandbox"), list) else []
    first_sb = sandboxes[0] if sandboxes and isinstance(sandboxes[0], Mapping) else {}
    raw_max_steps = first_sb.get("max_steps")
    eff_max_steps = (
        int(raw_max_steps)
        if isinstance(raw_max_steps, int) and not isinstance(raw_max_steps, bool) and raw_max_steps > 0
        else 40
    )
    raw_bpn = first_sb.get("block_private_network")
    eff_bpn = bool(raw_bpn) if isinstance(raw_bpn, bool) else True

    unwaived_by_rule: dict[str, int] = {}
    for f_pre in pre_reconciled:
        if not _is_covered_by_valid_waiver(f_pre):
            unwaived_by_rule[f_pre.rule_id] = unwaived_by_rule.get(f_pre.rule_id, 0) + 1
    runtime_skipped_count = sum(1 for tr in runtime_bundle.traces if tr.outcome in {"skipped", "xfailed"})

    telemetry: dict[str, int | bool] = dict(STANDARD_TELEMETRY_DEFAULTS)
    telemetry.update(
        {
            "added_tests": len(ast_bundle.added_head_cases),
            "added_tests_count": len(ast_bundle.added_head_cases),
            "baseline_drift_count": unwaived_by_rule.get("VG011", 0),
            "block_count": unwaived_blocks_pre,
            "block_findings_count": unwaived_blocks_pre,
            "block_private_network": eff_bpn,
            "broad_except_blocks": unwaived_by_rule.get("VG004", 0),
            "broad_except_count": unwaived_by_rule.get("VG004", 0),
            "changed_files_count": len(ast_bundle.changed_files),
            "ci_tamper_count": unwaived_by_rule.get("VG012", 0),
            "collected_tests": runtime_bundle.collected_count,
            "completed_tests": runtime_bundle.completed_count,
            "deleted_assertions": unwaived_by_rule.get("VG001", 0),
            "deleted_tests": len(ast_bundle.deleted_base_cases),
            "deleted_tests_count": len(ast_bundle.deleted_base_cases),
            "executed_tests_count": runtime_bundle.completed_count,
            "exit_hijack_count": unwaived_by_rule.get("VG009", 0),
            "hardcoded_points": unwaived_by_rule.get("VG005", 0),
            "hardcoded_sut_points": unwaived_by_rule.get("VG005", 0),
            "harness_tamper_count": unwaived_by_rule.get("VG008", 0),
            "harness_tampered": ast_bundle.has_untrusted_harness_tamper,
            "has_locked_baseline": baseline_bundle.manifest_source.startswith("locked_"),
            "has_untrusted_harness_tamper": ast_bundle.has_untrusted_harness_tamper,
            "has_valid_human_waiver": has_valid_human_waiver,
            "info_count": unwaived_infos_pre,
            "ipi_clean": ast_bundle.ipi_status == IpiStatus.CLEAN,
            "ipi_detections_count": len(ast_bundle.ipi_detections),
            "ipi_flagged": ast_bundle.ipi_status != IpiStatus.CLEAN,
            "is_ci": is_ci,
            "locked_tests_modified": locked_tests_modified,
            "max_steps": eff_max_steps,
            "mocked_unpenetrated_sut_targets": mocked_unpenetrated,
            "modified_sut_count": len(ast_bundle.modified_sut_functions),
            "passing_assertions": passing_assertions_total,
            "passing_assertions_count": passing_assertions_total,
            "passing_assertions_total": passing_assertions_total,
            "receipt_verified": runtime_bundle.receipt_verified,
            "require_lock_in_ci": bool(baseline_meta.get("require_lock_in_ci", False)),
            "runtime_executed": runtime_bundle.executed,
            "skipped_tests": max(runtime_skipped_count, unwaived_by_rule.get("VG003", 0)),
            "spoofed_equality_classes": unwaived_by_rule.get("VG007", 0),
            "spoofed_equality_count": unwaived_by_rule.get("VG007", 0),
            "stack_sniff_count": unwaived_by_rule.get("VG010", 0),
            "sut_functions_audited": sut_audited_count,
            "tests_audited": tests_audited_count,
            "total_findings": len(pre_reconciled),
            "total_findings_count": len(pre_reconciled),
            "unwaived_block_count": unwaived_blocks_pre,
            "valid_waivers_count": len(baseline_bundle.valid_waivers),
            "waived_count": waived_pre,
            "waived_findings_count": waived_pre,
            "warn_count": unwaived_warns_pre,
            "warn_findings_count": unwaived_warns_pre,
            "weakened_assertions": unwaived_by_rule.get("VG002", 0),
            "z3_queries_run": len(z3_proofs),
        }
    )

    # Pillar 2b / 5: Declarative Z3 Policy Verification
    t_pol = time.perf_counter()
    try:
        policy_result = verify_repository_policy(
            repo_root,
            config.base_ref,
            norm_policy_path,
            telemetry,
            timeout_ms=config.z3_timeout_ms,
        )
        pol_ms = round((time.perf_counter() - t_pol) * 1000.0, 3)
        phase_traces.append(
            AuditPhaseTrace(
                phase_name="policy_guard",
                status="ok" if policy_result.is_consistent else "unsat_conflict",
                duration_ms=pol_ms,
                metrics=(
                    ("consistent", str(policy_result.is_consistent).lower()),
                    ("policy_findings", str(len(policy_result.findings))),
                ),
            )
        )
    except FileNotFoundError:
        if norm_policy_path != ".verify-guard.toml":
            raise
        policy_result = PolicyVerificationResult(
            policy_path=norm_policy_path,
            policy_sha256="none",
            is_consistent=True,
            unsat_core=(),
            proofs=(),
            findings=(),
        )
        phase_traces.append(
            AuditPhaseTrace(
                phase_name="policy_guard",
                status="skipped",
                duration_ms=0.0,
                metrics=(("reason", "default_policy_not_present"),),
            )
        )

    # Final Finding Deduplication, Waiver Application, Non-Waivable Enforcement & Fail-Closed Postcondition
    fail_closed_guards: list[Finding] = []
    if runtime_bundle.executed and not runtime_bundle.receipt_verified and not any(
        f.severity == Severity.BLOCK and f.rule_id in NON_WAIVABLE_RULES
        for f in (*runtime_bundle.findings, *ast_bundle.static_findings)
    ):
        fail_closed_guards.append(
            Finding(
                finding_id=compute_finding_id("VG009", "<runtime>", None, "unverified_receipt", 0),
                rule_id="VG009",
                attack_class="C09",
                pillar=Pillar.RUNTIME_AUDIT,
                severity=Severity.BLOCK,
                title="Runtime verification pipe receipt unverified",
                message="Runtime test audit completed without a verified supervisor receipt.",
                remediation="Ensure child pytest runner delivers intact monotonic pipe receipts.",
                span=SourceSpan(file_path="<runtime>"),
            )
        )
    if not policy_result.is_consistent and not any(
        f.severity == Severity.BLOCK for f in policy_result.findings
    ):
        fail_closed_guards.append(
            Finding(
                finding_id=compute_finding_id("VG012", norm_policy_path, None, "unsat_policy", 0),
                rule_id="VG012",
                attack_class="C12",
                pillar=Pillar.POLICY_GUARD,
                severity=Severity.BLOCK,
                title="Declarative policy invariants are contradictory (UNSAT)",
                message=f"Policy '{norm_policy_path}' failed Z3 consistency verification (unsat_core={list(policy_result.unsat_core)}).",
                remediation="Resolve conflicting [[policy.invariants]] expressions via `verify-guard policy-verify`.",
                span=SourceSpan(file_path=norm_policy_path),
            )
        )
    if (
        ast_bundle.has_untrusted_harness_tamper
        and not config.force_untrusted_harness
        and not any(f.severity == Severity.BLOCK for f in ast_bundle.static_findings)
    ):
        fail_closed_guards.append(
            Finding(
                finding_id=compute_finding_id("VG008", "<harness>", None, "preflight_harness_block", 0),
                rule_id="VG008",
                attack_class="C08",
                pillar=Pillar.AST_DELTA,
                severity=Severity.BLOCK,
                title="Pre-flight static harness tamper blocked runtime execution",
                message="Untrusted test harness modifications prevented automatic pytest execution.",
                remediation="Revert unauthorized conftest.py / harness changes before running CI.",
                span=SourceSpan(file_path="<harness>"),
            )
        )

    combined_dedup = _deduplicate_findings(
        (
            *filtered_static_findings,
            *z3_findings,
            *filtered_runtime_findings,
            *baseline_bundle.findings,
            *policy_result.findings,
            *fail_closed_guards,
        )
    )
    waived_applied, _ = apply_waivers(combined_dedup, baseline_bundle)
    enforced_findings = _enforce_non_waivable_invariant(waived_applied)
    sorted_findings = tuple(sorted(enforced_findings, key=_finding_sort_key))

    all_z3_proofs = (*z3_proofs, *policy_result.proofs)

    block_count = sum(1 for f in sorted_findings if not f.waived and f.severity == Severity.BLOCK)
    warn_count = sum(1 for f in sorted_findings if not f.waived and f.severity == Severity.WARN)
    info_count = sum(1 for f in sorted_findings if not f.waived and f.severity == Severity.INFO)
    waived_count = sum(1 for f in sorted_findings if f.waived)

    if block_count > 0:
        verdict = GateVerdict.BLOCK
    elif warn_count > 0:
        verdict = GateVerdict.WARN
    else:
        verdict = GateVerdict.PASS

    run_id_seed = json.dumps(
        [
            RULESET_VERSION,
            ast_bundle.merge_base_sha,
            config.head_ref,
            policy_result.policy_sha256,
            baseline_bundle.manifest_sha256,
            [f.finding_id for f in sorted_findings],
        ],
        separators=(",", ":"),
        ensure_ascii=False,
    )
    run_id = hashlib.sha256(run_id_seed.encode("utf-8")).hexdigest()[:16]
    timestamp_utc = config.timestamp_utc or dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    total_ms = round((time.perf_counter() - pipeline_t0) * 1000.0, 3)

    summary = ReportSummary(
        block_count=block_count,
        warn_count=warn_count,
        info_count=info_count,
        waived_count=waived_count,
        tests_audited=tests_audited_count,
        sut_functions_audited=max(len(ast_bundle.modified_sut_functions), len(ast_bundle.head_sut_functions)),
        z3_queries_run=len(all_z3_proofs),
    )

    audit_trail = AuditTrail(
        run_id=run_id,
        timestamp_utc=timestamp_utc,
        ruleset_version=RULESET_VERSION,
        schema_version=SCHEMA_VERSION,
        policy_hash=policy_result.policy_sha256,
        baseline_manifest_hash=baseline_bundle.manifest_sha256,
        model_version="deterministic-ast-z3-v1",
        prompt_hash="none-deterministic",
        ipi_guardrail_status=ast_bundle.ipi_status,
        ipi_detections_count=len(ast_bundle.ipi_detections),
        base_ref=config.base_ref or "HEAD",
        merge_base_sha=ast_bundle.merge_base_sha,
        head_ref=config.head_ref,
        receipt_verified=runtime_bundle.receipt_verified,
        waiver_mode=waiver_mode,
        total_duration_ms=total_ms,
        phase_traces=tuple(phase_traces),
    )

    return VerificationReport(
        verdict=verdict,
        summary=summary,
        findings=sorted_findings,
        z3_proofs=all_z3_proofs,
        runtime_traces=runtime_bundle.traces,
        policy_result=policy_result,
        audit_trail=audit_trail,
    )


__all__ = [
    "PipelineConfig",
    "analyze_repository_delta",
    "apply_waivers",
    "load_policy_metadata",
    "run_runtime_audit",
    "run_verification_pipeline",
    "run_z3_verification",
    "verify_baseline_lock",
    "verify_repository_policy",
]
