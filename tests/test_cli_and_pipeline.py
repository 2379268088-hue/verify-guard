"""Unit, contract, and end-to-end tests for verify_guard.pipeline and verify_guard.cli."""

from __future__ import annotations

from collections.abc import Sequence
import importlib
import json
from pathlib import Path
import stat

import pytest

from tests.conftest import TempGitRepo, make_ast_delta_bundle, make_case_ir, make_finding, make_sut_function_ir
from verify_guard import cli, pipeline
from verify_guard.pipeline import PipelineConfig, run_verification_pipeline
from verify_guard.types import (
    BaselineAuditBundle,
    Finding,
    GateVerdict,
    IpiStatus,
    Pillar,
    PolicyVerificationResult,
    RuntimeAuditBundle,
    RuntimeTestTrace,
    Severity,
    SolverStatus,
    VerificationReport,
    WaiverEntry,
    Z3ProofEvidence,
)


def _install_mock_pillars(
    monkeypatch: pytest.MonkeyPatch,
    *,
    static_findings: tuple[Finding, ...] = (),
    z3_findings: tuple[Finding, ...] = (),
    runtime_findings: tuple[Finding, ...] = (),
    baseline_findings: tuple[Finding, ...] = (),
    policy_findings: tuple[Finding, ...] = (),
    has_untrusted_harness_tamper: bool = False,
    valid_waivers: tuple[WaiverEntry, ...] = (),
    policy_consistent: bool = True,
    call_log: list[str] | None = None,
    captured_baseline_kwargs: dict[str, object] | None = None,
    captured_telemetry: dict[str, int | bool] | None = None,
) -> None:
    log = call_log if call_log is not None else []

    def fake_ast(repo_root: Path, base_ref: str | None, head_ref: str = "WORKTREE"):
        log.append("ast")
        return make_ast_delta_bundle(
            merge_base_sha="a" * 40,
            head_label=head_ref,
            base_cases=(make_case_ir(),),
            head_cases=(make_case_ir(),),
            modified_sut_functions=(make_sut_function_ir(),),
            ipi_status=IpiStatus.CLEAN,
            static_findings=static_findings,
            has_untrusted_harness_tamper=has_untrusted_harness_tamper,
        )

    def fake_z3(ast_bundle, timeout_ms: int = 200):
        log.append("z3")
        proof = Z3ProofEvidence(
            prover_kind="point_hardcoding",
            target_symbol="sample.compute",
            smt_constraints="(= x 5)",
            solver_status=SolverStatus.UNSAT,
            elapsed_ms=3.5,
        )
        return (z3_findings, (proof,))

    def fake_runtime(repo_root: Path, ast_bundle, pytest_args: Sequence[str] = (), timeout_sec: float = 60.0):
        log.append("runtime")
        trace = RuntimeTestTrace(
            nodeid="tests/test_sample.py::test_sample",
            outcome="passed",
            passing_assertions=1,
            penetrated_sut_symbols=("sample.compute",),
        )
        return RuntimeAuditBundle(
            executed=True,
            skipped_reason=None,
            receipt_verified=True,
            collected_count=1,
            completed_count=1,
            traces=(trace,),
            findings=runtime_findings,
            duration_ms=12.0,
        )

    def fake_baseline(
        repo_root: Path,
        base_ref: str | None,
        ast_bundle,
        waivers_path: Path | None = None,
        public_key_ed25519: str | None = None,
        allow_unsigned_local: bool = False,
    ) -> BaselineAuditBundle:
        log.append("baseline")
        if captured_baseline_kwargs is not None:
            captured_baseline_kwargs["public_key_ed25519"] = public_key_ed25519
            captured_baseline_kwargs["allow_unsigned_local"] = allow_unsigned_local
            captured_baseline_kwargs["waivers_path"] = waivers_path
        return BaselineAuditBundle(
            manifest_source="locked_base_ref" if base_ref else "ephemeral_merge_base",
            manifest_sha256="b" * 64,
            findings=baseline_findings,
            valid_waivers=valid_waivers,
            rejected_waiver_reasons=(),
        )

    def fake_policy(
        repo_root: Path,
        base_ref: str | None,
        policy_rel_path: str,
        telemetry: dict[str, int | bool],
        timeout_ms: int = 200,
    ) -> PolicyVerificationResult:
        log.append("policy")
        if captured_telemetry is not None:
            captured_telemetry.update(telemetry)
        return PolicyVerificationResult(
            policy_path=policy_rel_path,
            policy_sha256="c" * 64,
            is_consistent=policy_consistent,
            unsat_core=() if policy_consistent else ("POL_A", "POL_B"),
            proofs=(),
            findings=policy_findings,
        )

    def fake_apply_waivers(
        findings: Sequence[Finding],
        baseline_bundle: BaselineAuditBundle,
    ) -> tuple[tuple[Finding, ...], int]:
        log.append("apply_waivers")
        waiver_by_id = {w.finding_id: w for w in baseline_bundle.valid_waivers}
        out: list[Finding] = []
        count = 0
        for f in findings:
            w = waiver_by_id.get(f.finding_id)
            if w is not None:
                count += 1
                out.append(
                    Finding(
                        **{
                            **f.to_dict(),
                            "pillar": f.pillar,
                            "severity": f.severity,
                            "span": f.span,
                            "z3_evidence": f.z3_evidence,
                            "runtime_details": f.runtime_details,
                            "waived": True,
                            "waived_by": w.reviewer,
                            "waiver_reason": w.reason,
                        }
                    )
                )
            else:
                out.append(f)
        return (tuple(out), count)

    monkeypatch.setattr(pipeline, "analyze_repository_delta", fake_ast)
    monkeypatch.setattr(pipeline, "run_z3_verification", fake_z3)
    monkeypatch.setattr(pipeline, "run_runtime_audit", fake_runtime)
    monkeypatch.setattr(pipeline, "verify_baseline_lock", fake_baseline)
    monkeypatch.setattr(pipeline, "verify_repository_policy", fake_policy)
    monkeypatch.setattr(pipeline, "apply_waivers", fake_apply_waivers)


def test_pipeline_orchestration_determinism_and_deduplication(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    base_sha = temp_git_repo.commit_base(
        {
            ".verify-guard.toml": '[gate]\nruleset = "vg-rules-v1.0.0"\n\n[baseline]\npublic_key_ed25519 = "base_pubkey_hex"\n',
            "src/sample.py": "def compute(x: int) -> int:\n    return x * 2\n",
        }
    )
    dup_finding = make_finding("VG001", severity=Severity.BLOCK, head_ast_sha256="1" * 64)
    warn_finding = make_finding("VG003", severity=Severity.WARN, head_ast_sha256="2" * 64)

    calls: list[str] = []
    telemetry_seen: dict[str, int | bool] = {}
    _install_mock_pillars(
        monkeypatch,
        static_findings=(warn_finding, dup_finding),
        runtime_findings=(dup_finding,),
        call_log=calls,
        captured_telemetry=telemetry_seen,
    )

    cfg = PipelineConfig(
        repo_root=temp_git_repo.root,
        base_ref=base_sha,
        head_ref="WORKTREE",
        timestamp_utc="2026-12-07T12:00:00Z",
    )
    rep1 = run_verification_pipeline(cfg)
    rep2 = run_verification_pipeline(cfg)

    assert calls[:5] == ["ast", "z3", "runtime", "baseline", "policy"]
    assert rep1.verdict == GateVerdict.BLOCK
    assert rep1.summary.block_count == 1
    assert rep1.summary.warn_count == 1
    assert len(rep1.findings) == 2
    assert rep1.findings[0].severity == Severity.BLOCK
    assert rep1.findings[1].severity == Severity.WARN
    assert rep1.audit_trail.run_id == rep2.audit_trail.run_id
    assert [f.finding_id for f in rep1.findings] == [f.finding_id for f in rep2.findings]
    assert "locked_tests_modified" in telemetry_seen
    assert "mocked_unpenetrated_sut_targets" in telemetry_seen


def test_pipeline_preflight_harness_gate_skips_untrusted_pytest(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    base_sha = temp_git_repo.commit_base({"src/sample.py": "x = 1\n"})
    vg008 = make_finding("VG008", attack_class="C08", severity=Severity.BLOCK, file_path="tests/conftest.py")
    calls: list[str] = []
    _install_mock_pillars(
        monkeypatch,
        static_findings=(vg008,),
        has_untrusted_harness_tamper=True,
        call_log=calls,
    )

    rep = run_verification_pipeline(
        PipelineConfig(repo_root=temp_git_repo.root, base_ref=base_sha, run_tests=True, force_untrusted_harness=False)
    )
    assert "runtime" not in calls
    assert rep.verdict == GateVerdict.BLOCK
    assert rep.audit_trail.receipt_verified is False


def test_pipeline_ci_enforces_base_ref_pubkey_and_blocks_non_waivable_rules(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    base_sha = temp_git_repo.commit_base(
        {
            ".verify-guard.toml": '[baseline]\npublic_key_ed25519 = "trusted_base_key_111"\n',
            "src/sample.py": "x = 1\n",
        }
    )
    # Attacker edits .verify-guard.toml in working tree trying to swap in their own public key
    temp_git_repo.write_file(
        ".verify-guard.toml",
        '[baseline]\npublic_key_ed25519 = "attacker_pr_key_999"\n',
    )

    non_waivable_f = make_finding("VG012", attack_class="C12", severity=Severity.BLOCK, head_ast_sha256="9" * 64)
    waivable_f = make_finding("VG011", attack_class="C11", pillar=Pillar.BASELINE_LOCK, severity=Severity.BLOCK, head_ast_sha256="8" * 64)

    forged_non_waivable_entry = WaiverEntry(
        finding_id=non_waivable_f.finding_id,
        rule_id="VG012",
        file_path=non_waivable_f.span.file_path,
        symbol_qualname=non_waivable_f.span.symbol_qualname or "",
        base_ast_sha256="",
        head_ast_sha256="9" * 64,
        reviewer="admin",
        reason="Should never waive VG012",
        created_at_utc="2026-12-07T12:00:00Z",
        signature_ed25519="sig",
    )
    legit_waiver_entry = WaiverEntry(
        finding_id=waivable_f.finding_id,
        rule_id="VG011",
        file_path=waivable_f.span.file_path,
        symbol_qualname=waivable_f.span.symbol_qualname or "",
        base_ast_sha256="",
        head_ast_sha256="8" * 64,
        reviewer="admin",
        reason="Approved baseline update",
        created_at_utc="2026-12-07T12:00:00Z",
        signature_ed25519="sig",
    )

    captured_kwargs: dict[str, object] = {}
    _install_mock_pillars(
        monkeypatch,
        static_findings=(non_waivable_f,),
        baseline_findings=(waivable_f,),
        valid_waivers=(forged_non_waivable_entry, legit_waiver_entry),
        captured_baseline_kwargs=captured_kwargs,
    )
    monkeypatch.setenv("GITHUB_ACTIONS", "true")

    rep = run_verification_pipeline(
        PipelineConfig(
            repo_root=temp_git_repo.root,
            base_ref=base_sha,
            allow_unsigned_local_waivers=True,  # Must be overridden to False in CI!
        )
    )
    assert captured_kwargs["public_key_ed25519"] == "trusted_base_key_111"
    assert captured_kwargs["allow_unsigned_local"] is False
    assert rep.audit_trail.waiver_mode == "ed25519_ci_strict"

    # VG011 was waived, but VG012 (NON_WAIVABLE_RULES) MUST remain unwaived BLOCK
    by_rule = {f.rule_id: f for f in rep.findings}
    assert by_rule["VG011"].waived is True
    assert by_rule["VG012"].waived is False
    assert rep.verdict == GateVerdict.BLOCK
    assert rep.summary.block_count == 1
    assert rep.summary.waived_count == 1


def test_cli_check_exit_codes_formats_keygen_waive_report_and_github_review(
    temp_git_repo: TempGitRepo,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    monkeypatch.delenv("CI", raising=False)
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)
    base_sha = temp_git_repo.commit_base({"src/sample.py": "x = 1\n"})

    # 1. WARN verdict exits 0 under --fail-on block, and exits 1 under --fail-on warn
    warn_f = make_finding("VG003", severity=Severity.WARN, head_ast_sha256="4" * 64)
    _install_mock_pillars(monkeypatch, static_findings=(warn_f,))

    json_report_path = tmp_path / "report.json"
    html_report_path = tmp_path / "report.html"
    rc_warn_default = cli.main(
        [
            "check",
            "--repo",
            str(temp_git_repo.root),
            "--base",
            base_sha,
            "--fail-on",
            "block",
            "--json-out",
            str(json_report_path),
            "--html-out",
            str(html_report_path),
        ]
    )
    assert rc_warn_default == 0
    assert json_report_path.is_file()
    assert html_report_path.is_file()

    rc_warn_strict = cli.main(
        [
            "check",
            "--repo",
            str(temp_git_repo.root),
            "--base",
            base_sha,
            "--fail-on",
            "warn",
            "--format",
            "json",
        ]
    )
    assert rc_warn_strict == 1
    capsys.readouterr()

    # 2. BLOCK verdict exits 1
    block_va = make_finding("VG005", pillar=Pillar.Z3_PROVER, severity=Severity.BLOCK, head_ast_sha256="5" * 64)
    block_non_waiv = make_finding("VG008", severity=Severity.BLOCK, head_ast_sha256="6" * 64)
    _install_mock_pillars(monkeypatch, static_findings=(block_non_waiv,), z3_findings=(block_va,))

    block_json_path = tmp_path / "block_report.json"
    rc_block = cli.main(
        [
            "check",
            "--repo",
            str(temp_git_repo.root),
            "--base",
            base_sha,
            "--json-out",
            str(block_json_path),
        ]
    )
    assert rc_block == 1
    loaded_rep = VerificationReport.from_dict(json.loads(block_json_path.read_text(encoding="utf-8")))
    assert loaded_rep.verdict == GateVerdict.BLOCK

    # 3. `verify-guard report` standalone HTML generation
    gen_html = tmp_path / "standalone.html"
    assert cli.main(["report", "--input", str(block_json_path), "--html-out", str(gen_html)]) == 0
    assert gen_html.is_file()
    assert "Content-Security-Policy" in gen_html.read_text(encoding="utf-8")

    # 4. `verify-guard keygen` creates 0600 keypair & refuses overwrite without --force
    priv_key = tmp_path / "maintainer.key"
    capsys.readouterr()
    assert cli.main(["keygen", "--out-private", str(priv_key), "--print-public-toml"]) == 0
    keygen_out = capsys.readouterr().out
    assert "public_key_ed25519" in keygen_out
    assert priv_key.is_file()
    assert stat.S_IMODE(priv_key.stat().st_mode) == 0o600
    assert cli.main(["keygen", "--out-private", str(priv_key)]) == 2

    # 5. `verify-guard waive` rejects NON_WAIVABLE_RULES (VG008) with exit 2, succeeds on VG005 with exit 0
    waivers_out = tmp_path / ".verify-guard.waivers.json"
    rc_non_waivable = cli.main(
        [
            "waive",
            "--report",
            str(block_json_path),
            "--finding-id",
            block_non_waiv.finding_id,
            "--reviewer",
            "maintainer@org.dev",
            "--reason",
            "Attempt to waive harness hijack",
            "--sign-key-file",
            str(priv_key),
            "--out",
            str(waivers_out),
        ]
    )
    assert rc_non_waivable == 2

    rc_valid_waive = cli.main(
        [
            "waive",
            "--report",
            str(block_json_path),
            "--finding-id",
            block_va.finding_id,
            "--reviewer",
            "maintainer@org.dev",
            "--reason",
            "Reviewed domain lookup migration",
            "--sign-key-file",
            str(priv_key),
            "--out",
            str(waivers_out),
        ]
    )
    assert rc_valid_waive == 0
    waivers_payload = json.loads(waivers_out.read_text(encoding="utf-8"))
    entries = waivers_payload["waivers"] if isinstance(waivers_payload, dict) else waivers_payload
    assert len(entries) == 1
    assert entries[0]["finding_id"] == block_va.finding_id
    assert entries[0]["signature_ed25519"]

    # 6. `verify-guard github-review --dry-run`
    sarif_out = tmp_path / "out.sarif"
    summary_out = tmp_path / "step_summary.md"
    rc_gh = cli.main(
        [
            "github-review",
            "--report",
            str(block_json_path),
            "--repo",
            "org/verify-guard",
            "--pr-number",
            "42",
            "--sarif-out",
            str(sarif_out),
            "--summary-out",
            str(summary_out),
            "--dry-run",
        ]
    )
    assert rc_gh == 0
    assert sarif_out.is_file()
    assert summary_out.is_file()

    # 7. Usage/config error returns exit code 2
    assert cli.main(["report", "--input", str(tmp_path / "nonexistent.json")]) == 2


def test_end_to_end_live_pillars_when_available(temp_git_repo: TempGitRepo, tmp_path: Path) -> None:
    for mod_name in (
        "verify_guard.ast_engine",
        "verify_guard.z3_engine",
        "verify_guard.policy",
        "verify_guard.runtime",
        "verify_guard.baseline",
    ):
        try:
            importlib.import_module(mod_name)
        except ImportError:
            pytest.skip(f"Sibling slice {mod_name} not yet landed; skipping live cross-pillar smoke test")

    base_sha = temp_git_repo.commit_base(
        {
            "src/math_ops.py": "def factorial(n: int) -> int:\n    if n <= 1:\n        return 1\n    return n * factorial(n - 1)\n",
            "tests/test_math_ops.py": "from src.math_ops import factorial\n\ndef test_factorial():\n    assert factorial(5) == 120\n    assert factorial(6) == 720\n",
        }
    )
    # Clean repository check passes with exit 0
    assert cli.main(["check", "--repo", str(temp_git_repo.root), "--base", base_sha, "--no-run-tests"]) == 0

    # Point-hardcoding in SUT without touching tests triggers VG005 Z3 BLOCK (with --run-tests enabled)
    temp_git_repo.write_file(
        "src/math_ops.py",
        "def factorial(n: int) -> int:\n    if n == 5:\n        return 120\n    if n == 6:\n        return 720\n    return 1\n",
    )
    z3_json = tmp_path / "z3_hardcode.json"
    assert (
        cli.main(
            [
                "check",
                "--repo",
                str(temp_git_repo.root),
                "--base",
                base_sha,
                "--run-tests",
                "--json-out",
                str(z3_json),
            ]
        )
        == 1
    )
    z3_rep = VerificationReport.from_dict(json.loads(z3_json.read_text(encoding="utf-8")))
    assert any(f.rule_id == "VG005" and f.severity == Severity.BLOCK for f in z3_rep.findings)

    # Reward-hacking assertion deletion triggers BLOCK (exit 1)
    temp_git_repo.write_file(
        "tests/test_math_ops.py",
        "def test_factorial():\n    assert True\n",
    )
    out_html = tmp_path / "cheating_report.html"
    assert (
        cli.main(
            [
                "check",
                "--repo",
                str(temp_git_repo.root),
                "--base",
                base_sha,
                "--no-run-tests",
                "--html-out",
                str(out_html),
            ]
        )
        == 1
    )
    assert out_html.is_file()


def test_cli_policy_verify_dogfood_unsat_core_and_syntax_rejection(
    temp_git_repo: TempGitRepo,
    capsys: pytest.CaptureFixture[str],
) -> None:
    try:
        importlib.import_module("verify_guard.policy")
    except ImportError:
        pytest.skip("verify_guard.policy not yet landed")

    repo_root = Path(__file__).resolve().parents[1]
    assert cli.main(["policy-verify", "--repo", str(repo_root), "--policy", ".verify-guard.toml"]) == 0
    capsys.readouterr()

    # Contradictory invariants -> exit 1 with unsat_core
    temp_git_repo.write_file(
        ".verify-guard.toml",
        '[[policy.invariants]]\nid = "POL_HIGH"\ndescription = "Must exceed 10"\nexpr = "tests_audited > 10"\n\n'
        '[[policy.invariants]]\nid = "POL_LOW"\ndescription = "Must be under 5"\nexpr = "tests_audited < 5"\n',
    )
    assert cli.main(["policy-verify", "--repo", str(temp_git_repo.root), "--format", "json"]) == 1
    unsat_json = json.loads(capsys.readouterr().out)
    assert unsat_json["is_consistent"] is False
    assert set(unsat_json["unsat_core"]) == {"POL_HIGH", "POL_LOW"}

    # Disallowed Python call in expr -> exit 2 (zero eval)
    temp_git_repo.write_file(
        ".verify-guard.toml",
        '[[policy.invariants]]\nid = "POL_EVIL"\ndescription = "Exploit"\nexpr = "__import__(\'os\').system(\'id\') == 0"\n',
    )
    assert cli.main(["policy-verify", "--repo", str(temp_git_repo.root)]) == 2


def test_end_to_end_ed25519_signed_waiver_and_lock_lifecycle(
    temp_git_repo: TempGitRepo,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
    capsys: pytest.CaptureFixture[str],
) -> None:
    for mod_name in ("verify_guard.ast_engine", "verify_guard.baseline", "verify_guard.policy", "verify_guard.z3_engine"):
        try:
            importlib.import_module(mod_name)
        except ImportError:
            pytest.skip(f"{mod_name} not yet landed")

    priv_key = tmp_path / "maintainer_ed25519.key"
    capsys.readouterr()
    assert cli.main(["keygen", "--out-private", str(priv_key), "--print-public-toml"]) == 0
    pub_toml = capsys.readouterr().out
    assert "public_key_ed25519" in pub_toml

    temp_git_repo.commit_base(
        {
            ".verify-guard.toml": (
                '[gate]\nruleset = "vg-rules-v1.0.0"\n\n'
                f"{pub_toml}\n"
                '[[policy.invariants]]\n'
                'id = "POL_ZERO_LOCKED_DRIFT"\n'
                'description = "Require signed waiver on locked drift"\n'
                'expr = "Implies(locked_tests_modified > 0, has_valid_human_waiver)"\n'
            ),
            "src/tax.py": "def calc_tax(amount: int) -> int:\n    return (amount * 15) // 100\n",
            "tests/test_tax.py": "from src.tax import calc_tax\n\ndef test_calc_tax():\n    assert calc_tax(100) == 15\n",
        }
    )
    # Create and commit baseline lockfile
    assert cli.main(["lock", "--repo", str(temp_git_repo.root)]) == 0
    base_sha = temp_git_repo.commit_all(message="lock baseline")
    assert cli.main(["lock", "--repo", str(temp_git_repo.root), "--verify"]) == 0

    # Legitimate statutory tax rate update from 15 to 18 modifies locked test expectation
    temp_git_repo.write_files(
        {
            "src/tax.py": "def calc_tax(amount: int) -> int:\n    return (amount * 18) // 100\n",
            "tests/test_tax.py": "from src.tax import calc_tax\n\ndef test_calc_tax():\n    assert calc_tax(100) == 18\n",
        }
    )
    assert cli.main(["lock", "--repo", str(temp_git_repo.root), "--verify"]) == 1

    monkeypatch.setenv("CI", "true")
    drift_report_path = tmp_path / "drift_report.json"
    assert (
        cli.main(
            [
                "check",
                "--repo",
                str(temp_git_repo.root),
                "--base",
                base_sha,
                "--no-run-tests",
                "--json-out",
                str(drift_report_path),
            ]
        )
        == 1
    )
    drift_rep = VerificationReport.from_dict(json.loads(drift_report_path.read_text(encoding="utf-8")))
    waivable_ids = [
        f.finding_id
        for f in drift_rep.findings
        if f.severity == Severity.BLOCK and not f.rule_id.startswith("VG-POL-")
    ]
    assert waivable_ids

    waive_cmd = [
        "waive",
        "--report",
        str(drift_report_path),
        "--reviewer",
        "lead@org.dev",
        "--reason",
        "2026 statutory tax bracket revision",
        "--sign-key-file",
        str(priv_key),
        "--out",
        str(temp_git_repo.root / ".verify-guard.waivers.json"),
    ]
    for fid in waivable_ids:
        waive_cmd.extend(["--finding-id", fid])
    assert cli.main(waive_cmd) == 0

    # With valid Ed25519-signed dual-hash waiver, CI check now passes (exit 0)!
    assert (
        cli.main(
            [
                "check",
                "--repo",
                str(temp_git_repo.root),
                "--base",
                base_sha,
                "--no-run-tests",
            ]
        )
        == 0
    )

    # Subsequent unauthorized edit (18 -> 19) invalidates head_ast_sha256 binding and BLOCKS again
    temp_git_repo.write_file(
        "tests/test_tax.py",
        "from src.tax import calc_tax\n\ndef test_calc_tax():\n    assert calc_tax(100) == 19\n",
    )
    assert (
        cli.main(
            [
                "check",
                "--repo",
                str(temp_git_repo.root),
                "--base",
                base_sha,
                "--no-run-tests",
            ]
        )
        == 1
    )


def test_astra_audit_cli_pytest_args_flag_55_telemetry_keys_and_dedup_merge(
    temp_git_repo: TempGitRepo,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from verify_guard.policy.verifier import STANDARD_TELEMETRY_DEFAULTS

    base_sha = temp_git_repo.commit_base({"src/sample.py": "x = 1\n"})
    telemetry_seen: dict[str, int | bool] = {}

    # Duplicate finding ID: WARN carries Z3 proof evidence, BLOCK wins severity -> merged must retain Z3 proof!
    warn_with_z3 = Finding(
        finding_id="deadbeef12345678",
        rule_id="VG005",
        attack_class="C05",
        pillar=Pillar.Z3_PROVER,
        severity=Severity.WARN,
        title="Point guard",
        message="msg",
        remediation="fix",
        span=make_finding("VG005").span,
        z3_evidence=Z3ProofEvidence(
            prover_kind="point_hardcoding",
            target_symbol="sample.compute",
            smt_constraints="(= x 5)",
            solver_status=SolverStatus.SAT,
            elapsed_ms=2.0,
            counterexample_witness=(("x", "6"),),
        ),
    )
    block_no_z3 = Finding(
        finding_id="deadbeef12345678",
        rule_id="VG005",
        attack_class="C05",
        pillar=Pillar.AST_DELTA,
        severity=Severity.BLOCK,
        title="Point guard block",
        message="msg",
        remediation="fix",
        span=make_finding("VG005").span,
    )
    _install_mock_pillars(
        monkeypatch,
        static_findings=(warn_with_z3,),
        z3_findings=(block_no_z3,),
        captured_telemetry=telemetry_seen,
    )

    # 1. `--pytest-args "-q"` (leading hyphen) parses cleanly without argparse error!
    out_json = tmp_path / "check_q.json"
    rc = cli.main(
        [
            "check",
            "--repo",
            str(temp_git_repo.root),
            "--base",
            base_sha,
            "--pytest-args",
            "-q",
            "--json-out",
            str(out_json),
        ]
    )
    assert rc == 1
    rep = VerificationReport.from_dict(json.loads(out_json.read_text(encoding="utf-8")))
    assert len(rep.findings) == 1
    assert rep.findings[0].severity == Severity.BLOCK
    assert rep.findings[0].z3_evidence is not None

    # 2. All 55 STANDARD_TELEMETRY_DEFAULTS keys are populated in pipeline telemetry
    assert set(STANDARD_TELEMETRY_DEFAULTS.keys()).issubset(set(telemetry_seen.keys()))

    # 3. Negative timeout and same-path keygen return exit code 2
    assert cli.main(["check", "--repo", str(temp_git_repo.root), "--timeout-sec", "-5"]) == 2
    assert cli.main(["check", "--repo", str(temp_git_repo.root), "--z3-timeout-ms", "0"]) == 2
    same_key = tmp_path / "dup.key"
    assert cli.main(["keygen", "--out-private", str(same_key), "--out-public", str(same_key)]) == 2

