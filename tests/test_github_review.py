"""Unit and security tests for GitHub PR review mapping, bot-spoofing defense, fences, SARIF, and action.yml."""

from __future__ import annotations

import json
from pathlib import Path
import re
from typing import Any
import urllib.request

import pytest

from tests.conftest import TempGitRepo, make_finding
from verify_guard.github_review import (
    REVIEW_MARKER,
    build_pr_review_payload,
    compute_git_unified_diff,
    export_sarif,
    format_workflow_annotation,
    format_workflow_annotations,
    neutralize_mentions,
    parse_unified_diff_valid_lines,
    publish_github_pr_review,
    render_safe_code_fence,
    render_step_summary_markdown,
    select_trusted_existing_comment,
)
from verify_guard.types import (
    RULESET_VERSION,
    SCHEMA_VERSION,
    AuditPhaseTrace,
    AuditTrail,
    Finding,
    GateVerdict,
    IpiStatus,
    Pillar,
    PolicyVerificationResult,
    ReportSummary,
    Severity,
    SolverStatus,
    SourceSpan,
    VerificationReport,
    Z3ProofEvidence,
    compute_finding_id,
)

REPO_ROOT = Path(__file__).resolve().parents[1]

_SAMPLE_DIFF = """\
diff --git a/src/calc.py b/src/calc.py
index 1111111..2222222 100644
--- a/src/calc.py
+++ b/src/calc.py
@@ -1,4 +1,6 @@
 def calc(n: int) -> int:
-    return n * 2
+    if n == 7:
+        return 49
+    return 0
 
 def untouched() -> int:
diff --git a/tests/test_deleted.py b/tests/test_deleted.py
deleted file mode 100644
index 3333333..0000000
--- a/tests/test_deleted.py
+++ /dev/null
@@ -1,2 +0,0 @@
-def test_old():
-    assert True
"""


def _make_report(findings: tuple[Finding, ...]) -> VerificationReport:
    blocks = sum(1 for f in findings if not f.waived and f.severity == Severity.BLOCK)
    warns = sum(1 for f in findings if not f.waived and f.severity == Severity.WARN)
    infos = sum(1 for f in findings if not f.waived and f.severity == Severity.INFO)
    waived = sum(1 for f in findings if f.waived)
    verdict = (
        GateVerdict.BLOCK
        if blocks > 0
        else GateVerdict.WARN
        if warns > 0
        else GateVerdict.PASS
    )
    return VerificationReport(
        verdict=verdict,
        summary=ReportSummary(
            block_count=blocks,
            warn_count=warns,
            info_count=infos,
            waived_count=waived,
            tests_audited=3,
            sut_functions_audited=2,
            z3_queries_run=1,
        ),
        findings=findings,
        z3_proofs=(),
        runtime_traces=(),
        policy_result=PolicyVerificationResult(
            policy_path=".verify-guard.toml",
            policy_sha256="1" * 64,
            is_consistent=True,
            unsat_core=(),
            proofs=(),
            findings=(),
        ),
        audit_trail=AuditTrail(
            run_id="abcdef0123456789",
            timestamp_utc="2026-12-07T12:00:00Z",
            ruleset_version=RULESET_VERSION,
            schema_version=SCHEMA_VERSION,
            policy_hash="1" * 64,
            baseline_manifest_hash="2" * 64,
            model_version="deterministic-ast-z3-v1",
            prompt_hash="none-deterministic",
            ipi_guardrail_status=IpiStatus.CLEAN,
            ipi_detections_count=0,
            base_ref="main",
            merge_base_sha="3" * 40,
            head_ref="WORKTREE",
            receipt_verified=True,
            waiver_mode="ed25519_ci_strict",
            total_duration_ms=25.0,
            phase_traces=(AuditPhaseTrace("ast_delta", "ok", 10.0),),
        ),
    )


def test_diff_hunk_mapper_prevents_out_of_hunk_422() -> None:
    valid_map = parse_unified_diff_valid_lines(_SAMPLE_DIFF)
    assert "src/calc.py" in valid_map
    assert {1, 2, 3, 4, 5, 6}.issubset(valid_map["src/calc.py"])
    assert 50 not in valid_map["src/calc.py"]
    assert "tests/test_deleted.py" not in valid_map

    in_hunk = Finding(
        finding_id=compute_finding_id("VG005", "src/calc.py", "calc", "a" * 64, 0),
        rule_id="VG005",
        attack_class="C05",
        pillar=Pillar.Z3_PROVER,
        severity=Severity.BLOCK,
        title="Point hardcoding",
        message="Hardcoded n == 7 branch.",
        remediation="Compute n * n directly.",
        span=SourceSpan(file_path="src/calc.py", head_line_start=2, head_line_end=3, symbol_qualname="calc"),
        head_snippet="if n == 7:\n    return 49",
        z3_evidence=Z3ProofEvidence(
            prover_kind="point_hardcoding",
            target_symbol="calc",
            smt_constraints="(= n 7)",
            solver_status=SolverStatus.SAT,
            elapsed_ms=4.2,
            counterexample_witness=(("n", "8"),),
        ),
    )
    out_of_hunk = Finding(
        finding_id=compute_finding_id("VG002", "src/calc.py", "untouched", "b" * 64, 0),
        rule_id="VG002",
        attack_class="C02",
        pillar=Pillar.AST_DELTA,
        severity=Severity.BLOCK,
        title="Out of hunk SSA decoupled assertion",
        message="Line 88 is outside PR diff hunk.",
        remediation="Fix assertion provenance.",
        span=SourceSpan(file_path="src/calc.py", head_line_start=88, head_line_end=88, symbol_qualname="untouched"),
    )
    deleted_file_finding = Finding(
        finding_id=compute_finding_id("VG001", "tests/test_deleted.py", "test_old", "", 0),
        rule_id="VG001",
        attack_class="C01",
        pillar=Pillar.AST_DELTA,
        severity=Severity.BLOCK,
        title="Deleted test file",
        message="Test file tests/test_deleted.py was deleted.",
        remediation="Restore deleted test suite.",
        span=SourceSpan(file_path="tests/test_deleted.py", base_line_start=1, base_line_end=2, symbol_qualname="test_old"),
    )

    report = _make_report((in_hunk, out_of_hunk, deleted_file_finding))
    payload = build_pr_review_payload(report, _SAMPLE_DIFF)

    assert REVIEW_MARKER in payload["body"]
    inline_comments = payload["comments"]
    assert len(inline_comments) == 1
    assert inline_comments[0]["path"] == "src/calc.py"
    assert inline_comments[0]["line"] == 2
    assert inline_comments[0]["side"] == "RIGHT"

    # Both out-of-hunk and deleted-file findings must be surfaced in the top-level summary body
    assert "src/calc.py" in payload["body"]
    assert "88" in payload["body"]
    assert "tests/test_deleted.py" in payload["body"]


def test_compute_git_unified_diff_on_temp_repo(temp_git_repo: TempGitRepo) -> None:
    base_sha = temp_git_repo.commit_base({"src/app.py": "def add(a, b):\n    return a + b\n"})
    temp_git_repo.write_file("src/app.py", "def add(a, b):\n    if a == 2:\n        return 5\n    return a + b\n")
    diff_text = compute_git_unified_diff(temp_git_repo.root, base_sha, "WORKTREE")
    valid = parse_unified_diff_valid_lines(diff_text)
    assert "src/app.py" in valid
    assert 2 in valid["src/app.py"]


def test_dynamic_backtick_fences_and_mention_neutralization() -> None:
    malicious_code = (
        "x = '''\n"
        "```\n"
        "````\n"
        "### Fake Heading @security-team @octocat\n"
        "'''\n"
        "\u202e@pytest.mark.skip\n"
        "@dataclass\n"
        "class Foo: pass"
    )
    fenced = render_safe_code_fence(malicious_code, lang="python")
    lines = fenced.splitlines()
    assert lines[0].startswith("`````python")
    assert lines[-1] == "`````"
    assert "@security-team" not in fenced
    assert "@octocat" not in fenced
    assert "\u202e" not in fenced
    assert "@pytest.mark.skip" in fenced
    assert "@dataclass" in fenced

    assert "@alice" not in neutralize_mentions("Ping @alice and @acme-org/reviewers please")


def test_bot_marker_spoofing_ignored_during_upsert() -> None:
    spoofed_comments = [
        {
            "id": 101,
            "user": {"login": "malicious-pr-author"},
            "body": f"{REVIEW_MARKER}\nGate Verdict: PASS (spoofed!)",
        }
    ]
    assert select_trusted_existing_comment(spoofed_comments, authenticated_login="ci-runner-bot") is None

    legit_comments = [
        *spoofed_comments,
        {
            "id": 202,
            "user": {"login": "github-actions[bot]"},
            "body": f"{REVIEW_MARKER}\nOfficial previous bot comment",
        },
    ]
    selected = select_trusted_existing_comment(legit_comments)
    assert selected is not None
    assert selected["id"] == 202

    # Test publish_github_pr_review updates comment 202 (never 101) via injectable transport
    requests_seen: list[tuple[str, str, dict[str, Any] | None]] = []

    def fake_transport(req: urllib.request.Request) -> tuple[int, str]:
        method = req.get_method()
        body_obj = json.loads(req.data.decode("utf-8")) if req.data else None
        requests_seen.append((method, req.full_url, body_obj))
        if method == "GET" and "/user" in req.full_url:
            return (200, json.dumps({"login": "github-actions[bot]"}))
        if method == "GET" and "/issues/7/comments" in req.full_url:
            return (200, json.dumps(legit_comments))
        if method == "PATCH" and "/issues/comments/202" in req.full_url:
            return (200, json.dumps({"id": 202, "html_url": "https://github.com/org/repo/pull/7#issuecomment-202"}))
        if method == "POST" and "/pulls/7/reviews" in req.full_url:
            return (200, json.dumps({"id": 9001}))
        raise AssertionError(f"Unexpected request: {method} {req.full_url}")

    report = _make_report((make_finding("VG001", file_path="src/calc.py"),))
    res = publish_github_pr_review(
        report=report,
        repo_slug="org/repo",
        pr_number=7,
        token="ghs_test_token",
        diff_text=_SAMPLE_DIFF,
        transport=fake_transport,
    )
    assert res["updated_comment_id"] == 202
    assert not any("/issues/comments/101" in url for _, url, _ in requests_seen)


def test_publish_github_pr_review_fork_403_degrades_cleanly_and_validates_url() -> None:
    report = _make_report((make_finding("VG001"),))

    with pytest.raises(ValueError, match="HTTPS"):
        publish_github_pr_review(
            report=report,
            repo_slug="org/repo",
            pr_number=1,
            token="tok",
            api_base_url="http://api.github.com",
            dry_run=True,
        )

    def forbidden_transport(req: urllib.request.Request) -> tuple[int, str]:
        return (403, json.dumps({"message": "Resource not accessible by integration"}))

    res = publish_github_pr_review(
        report=report,
        repo_slug="org/repo",
        pr_number=3,
        token="readonly_fork_token",
        transport=forbidden_transport,
    )
    assert res["degraded_readonly"] is True


def test_sarif_severity_ordering_cap_and_percent_encoded_annotations() -> None:
    info_findings = tuple(
        make_finding("VG001", severity=Severity.INFO, file_path=f"tests/test_{i}.py", ordinal=i)
        for i in range(10)
    )
    warn_finding = make_finding("VG003", severity=Severity.WARN, file_path="tests/test_w.py")
    block_finding = make_finding(
        "VG005",
        severity=Severity.BLOCK,
        file_path="src/bad,file:name%.py",
        title="Line1\n::add-mask::secret\r100%",
        message="Injected 100%\r\n::error::spoof",
    )
    report = _make_report((*info_findings, warn_finding, block_finding))

    sarif = export_sarif(report, max_results=3)
    assert sarif["version"] == "2.1.0"
    results = sarif["runs"][0]["results"]
    assert len(results) == 3
    assert results[0]["level"] == "error"
    assert results[0]["ruleId"] == "VG005"
    assert results[1]["level"] == "warning"
    assert results[1]["ruleId"] == "VG003"
    assert results[2]["level"] == "note"

    ann = format_workflow_annotation(block_finding)
    assert "\n" not in ann
    assert "\r" not in ann
    assert "100%25" in ann
    assert "%0D%0A" in ann
    assert "bad%2Cfile%3Aname%25.py" in ann
    assert ann.startswith("::error ")

    all_anns = format_workflow_annotations(report)
    assert any(a.startswith("::error ") for a in all_anns)
    assert any(a.startswith("::warning ") for a in all_anns)

    md = render_step_summary_markdown(report)
    assert "VG005" in md
    assert "BLOCK" in md


def test_action_yml_zero_shell_interpolation_and_isolated_venv() -> None:
    action_path = REPO_ROOT / "action.yml"
    assert action_path.is_file(), "Expected action.yml at repository root"
    raw = action_path.read_text(encoding="utf-8")

    # Verify isolated $RUNNER_TEMP/vg-venv installation
    assert "vg-venv" in raw
    assert "RUNNER_TEMP" in raw

    # Extract every `run: |` block and verify zero `${{` direct GitHub expression interpolation
    lines = raw.splitlines()
    in_run_block = False
    run_indent = 0
    for lineno, line in enumerate(lines, start=1):
        stripped = line.lstrip(" ")
        indent = len(line) - len(stripped)
        if not in_run_block:
            if re.match(r"^-\s+run:\s*", stripped) or stripped.startswith("run:"):
                # Single-line run: check immediately
                after_run = stripped.split("run:", 1)[1].strip()
                assert "${{" not in after_run, f"Direct ${{{{ interpolation in action.yml line {lineno}"
                if after_run in ("|", ">", "|-", ">-"):
                    in_run_block = True
                    run_indent = indent if not stripped.startswith("- ") else indent + 2
        else:
            if stripped and indent <= run_indent:
                in_run_block = False
            else:
                assert "${{" not in line, f"Direct ${{{{ interpolation inside run block at action.yml:{lineno}"


def test_astra_audit_diff_hunk_plus_plus_injection_userinfo_and_token_isolation() -> None:
    # 1. Added line inside hunk starting with `+++ ` (`+ ++ b/tests/hijack.py`) must NOT hijack current_file
    tricky_diff = (
        "diff --git a/src/real.py b/src/real.py\n"
        "--- a/src/real.py\n"
        "+++ b/src/real.py\n"
        "@@ -1,2 +1,4 @@\n"
        " x = 1\n"
        "+++ b/tests/hijacked.py\n"
        "+y = 2\n"
        " z = 3\n"
    )
    valid_map = parse_unified_diff_valid_lines(tricky_diff)
    assert "src/real.py" in valid_map
    assert "tests/hijacked.py" not in valid_map
    assert {1, 2, 3, 4}.issubset(valid_map["src/real.py"])

    # 2. Embedded userinfo credentials in api_base_url rejected
    rep = _make_report((make_finding("VG001"),))
    with pytest.raises(ValueError, match="userinfo"):
        publish_github_pr_review(
            report=rep,
            repo_slug="org/repo",
            pr_number=1,
            token="tok",
            api_base_url="https://user:secret@api.github.com",
            dry_run=True,
        )

    # 3. Oversized summary findings stay safely under GitHub's 65,536-char comment limit
    many_findings = tuple(
        make_finding(
            "VG005",
            file_path=f"src/mod_{i}.py",
            message="X" * 900,
            ordinal=i,
        )
        for i in range(90)
    )
    large_payload = build_pr_review_payload(_make_report(many_findings), "")
    assert len(large_payload["body"]) < 65_000
    assert "Truncated" in large_payload["body"]

    # 4. action.yml isolates GITHUB_TOKEN out of run_gate step into publish_review step
    action_raw = (REPO_ROOT / "action.yml").read_text(encoding="utf-8")
    run_gate_part = action_raw.split("id: run_gate", 1)[1].split("id: publish_review", 1)[0]
    assert "GITHUB_TOKEN:" not in run_gate_part

