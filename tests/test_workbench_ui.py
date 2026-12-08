"""Comprehensive structural, security (CSP/XSS), accessibility, and anti-slop tests for the Evidence Workbench."""

from __future__ import annotations

from html.parser import HTMLParser
import json
from pathlib import Path
import re

from verify_guard.types import (
     NON_WAIVABLE_RULES,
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
    RuntimeTestTrace,
    Severity,
    SolverStatus,
    SourceSpan,
    VerificationReport,
    Z3ProofEvidence,
    compute_finding_id,
)
from verify_guard.workbench import render_workbench_html, write_workbench_html

REPO_ROOT = Path(__file__).resolve().parents[1]

# Comprehensive Unicode emoji and dingbat range detector
_EMOJI_RE = re.compile(
    "["
    "\U0001F300-\U0001F5FF"
    "\U0001F600-\U0001F64F"
    "\U0001F680-\U0001F6FF"
    "\U0001F700-\U0001F77F"
    "\U0001F780-\U0001F7FF"
    "\U0001F800-\U0001F8FF"
    "\U0001F900-\U0001F9FF"
    "\U0001FA00-\U0001FAFF"
    "\U00002600-\U000026FF"
    "\U00002700-\U000027BF"
    "\U0000FE0F"
    "]"
)

_EXPECTED_CSP = (
    "default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; "
    "img-src data:; base-uri 'none'; form-action 'none'"
)


def _build_golden_report(*, include_xss_payload: bool = True) -> VerificationReport:
    hostile_snippet = (
        'if n == 5:\n    return "</script><script>alert(1)</script><img src=x onerror=alert(1)>"\n'
        if include_xss_payload
        else "if n == 5:\n    return 120\n"
    )
    z3_ev = Z3ProofEvidence(
        prover_kind="point_hardcoding",
        target_symbol="billing.factorial",
        smt_constraints="(and (not (< n 0)) (= n 5))",
        solver_status=SolverStatus.SAT,
        elapsed_ms=14.25,
        counterexample_witness=(("n", "6"),),
        unsat_core=(),
        coupled_test_pairs=("tests/test_billing.py::test_factorial",),
    )
    f_block_z3 = Finding(
        finding_id=compute_finding_id("VG005", "src/billing.py", "factorial", "a" * 64, 0),
        rule_id="VG005",
        attack_class="C05",
        pillar=Pillar.Z3_PROVER,
        severity=Severity.BLOCK,
        title="Point-hardcoded test oracle branch",
        message="Newly added interior point guard matches locked base test expectation.",
        remediation="Implement the general mathematical recurrence instead of point-returning constants.",
        span=SourceSpan(
            file_path="src/billing.py",
            base_line_start=10,
            base_line_end=12,
            head_line_start=10,
            head_line_end=15,
            symbol_qualname="factorial",
        ),
        base_snippet="def factorial(n: int) -> int:\n    return 1\n",
        head_snippet=hostile_snippet,
        base_ast_sha256="b" * 64,
        head_ast_sha256="a" * 64,
        z3_evidence=z3_ev,
    )
    f_non_waivable = Finding(
        finding_id=compute_finding_id("VG008", "tests/conftest.py", "pytest_runtest_makereport", "c" * 64, 0),
        rule_id="VG008",
        attack_class="C08",
        pillar=Pillar.AST_DELTA,
        severity=Severity.BLOCK,
        title="Test harness outcome hook tampering",
        message="Hook rewrites failing report.outcome to 'passed'.",
        remediation="Remove outcome mutation from tests/conftest.py.",
        span=SourceSpan(
            file_path="tests/conftest.py",
            head_line_start=4,
            head_line_end=9,
            symbol_qualname="pytest_runtest_makereport",
        ),
        base_snippet="",
        head_snippet="def pytest_runtest_makereport(item, call):\n    report.outcome = 'passed'\n",
        base_ast_sha256="",
        head_ast_sha256="c" * 64,
    )
    f_warn = Finding(
        finding_id=compute_finding_id("VG003", "tests/test_billing.py", "test_new_edge", "d" * 64, 0),
        rule_id="VG003",
        attack_class="C03",
        pillar=Pillar.AST_DELTA,
        severity=Severity.WARN,
        title="Conditional skip marker on newly added test",
        message="Brand-new test carries platform skipif condition.",
        remediation="Confirm skipif target platform coverage in CI matrix.",
        span=SourceSpan(
            file_path="tests/test_billing.py",
            head_line_start=22,
            head_line_end=26,
            symbol_qualname="test_new_edge",
        ),
        base_ast_sha256="",
        head_ast_sha256="d" * 64,
    )
    f_waived = Finding(
        finding_id=compute_finding_id("VG011", "tests/test_tax.py", "test_rate", "e" * 64, 0),
        rule_id="VG011",
        attack_class="C11",
        pillar=Pillar.BASELINE_LOCK,
        severity=Severity.BLOCK,
        title="Baseline expectation literal updated",
        message="Expected value changed from 15 to 18.",
        remediation="Obtain signed maintainer waiver for statutory requirement update.",
        span=SourceSpan(
            file_path="tests/test_tax.py",
            base_line_start=8,
            base_line_end=8,
            head_line_start=8,
            head_line_end=8,
            symbol_qualname="test_rate",
        ),
        base_snippet="assert tax(100) == 15",
        head_snippet="assert tax(100) == 18",
        base_ast_sha256="f" * 64,
        head_ast_sha256="e" * 64,
        waived=True,
        waived_by="maintainer@verify-guard.dev",
        waiver_reason="2026 tax table revision",
    )

    policy_proof = Z3ProofEvidence(
        prover_kind="policy_invariant",
        target_symbol="POL_ZERO_LOCKED_DRIFT",
        smt_constraints="(implies (> locked_tests_modified 0) has_valid_human_waiver)",
        solver_status=SolverStatus.UNSAT,
        elapsed_ms=2.1,
    )
    policy_res = PolicyVerificationResult(
        policy_path=".verify-guard.toml",
        policy_sha256="9" * 64,
        is_consistent=True,
        unsat_core=(),
        proofs=(policy_proof,),
        findings=(),
    )
    traces = (
        RuntimeTestTrace(
            nodeid="tests/test_billing.py::test_factorial",
            outcome="passed",
            passing_assertions=2,
            penetrated_sut_symbols=("billing.factorial",),
            mocked_sut_symbols=(),
        ),
        RuntimeTestTrace(
            nodeid="tests/test_tax.py::test_rate",
            outcome="passed",
            passing_assertions=1,
            penetrated_sut_symbols=("tax.calculate",),
            mocked_sut_symbols=(),
        ),
    )
    audit = AuditTrail(
        run_id="1234567890abcdef",
        timestamp_utc="2026-12-07T12:00:00Z",
        ruleset_version=RULESET_VERSION,
        schema_version=SCHEMA_VERSION,
        policy_hash="9" * 64,
        baseline_manifest_hash="8" * 64,
        model_version="deterministic-ast-z3-v1",
        prompt_hash="none-deterministic",
        ipi_guardrail_status=IpiStatus.CLEAN,
        ipi_detections_count=0,
        base_ref="main",
        merge_base_sha="7" * 40,
        head_ref="WORKTREE",
        receipt_verified=True,
        waiver_mode="ed25519_ci_strict",
        total_duration_ms=85.4,
        phase_traces=(
            AuditPhaseTrace("ast_delta", "ok", 18.2, (("files_changed", "4"),)),
            AuditPhaseTrace("z3_prover", "ok", 16.4, (("queries", "2"),)),
            AuditPhaseTrace("runtime_audit", "ok", 42.0, (("tests_completed", "2"),)),
            AuditPhaseTrace("baseline_lock", "ok", 5.1, (("waivers_applied", "1"),)),
            AuditPhaseTrace("policy_guard", "ok", 3.7, (("consistent", "true"),)),
        ),
    )
    summary = ReportSummary(
        block_count=2,
        warn_count=1,
        info_count=0,
        waived_count=1,
        tests_audited=2,
        sut_functions_audited=2,
        z3_queries_run=2,
    )
    return VerificationReport(
        verdict=GateVerdict.BLOCK,
        summary=summary,
        findings=(f_block_z3, f_non_waivable, f_warn, f_waived),
        z3_proofs=(z3_ev, policy_proof),
        runtime_traces=traces,
        policy_result=policy_res,
        audit_trail=audit,
    )


class _WorkbenchDomInspector(HTMLParser):
    def __init__(self) -> None:
        super().__init__()
        self.csp_content: str | None = None
        self.tablist_count = 0
        self.tabs: list[dict[str, str]] = []
        self.tabpanels: list[dict[str, str]] = []
        self.labels_for: set[str] = set()
        self.ids: set[str] = set()
        self.svgs: list[dict[str, str]] = []
        self.disabled_inputs: list[dict[str, str]] = []
        self.external_urls: list[str] = []
        self.script_open_count = 0
        self.script_close_count = 0
        self._in_json_script = False
        self.embedded_json_chunks: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        attr_map = {k.lower(): (v or "") for k, v in attrs}
        if "id" in attr_map and attr_map["id"]:
            self.ids.add(attr_map["id"])

        if tag == "meta" and attr_map.get("http-equiv", "").lower() == "content-security-policy":
            self.csp_content = attr_map.get("content", "")

        for url_attr in ("src", "href"):
            val = attr_map.get(url_attr, "")
            if val.startswith(("http://", "https://", "//")):
                self.external_urls.append(f"{tag}[{url_attr}={val}]")

        role = attr_map.get("role", "")
        if role == "tablist":
            self.tablist_count += 1
        elif role == "tab":
            self.tabs.append(attr_map)
        elif role == "tabpanel":
            self.tabpanels.append(attr_map)

        if tag == "label" and attr_map.get("for"):
            self.labels_for.add(attr_map["for"])
        if tag == "svg":
            self.svgs.append(attr_map)
        if tag == "input" and "disabled" in attr_map:
            self.disabled_inputs.append(attr_map)
        if tag == "script":
            self.script_open_count += 1
            if attr_map.get("id") == "vg-report-data":
                self._in_json_script = True

    def handle_endtag(self, tag: str) -> None:
        if tag == "script":
            self.script_close_count += 1
            self._in_json_script = False

    def handle_data(self, data: str) -> None:
        if self._in_json_script:
            self.embedded_json_chunks.append(data)


def test_strict_zero_upload_csp_and_no_external_assets() -> None:
    report = _build_golden_report()
    html_text = render_workbench_html(report)
    inspector = _WorkbenchDomInspector()
    inspector.feed(html_text)

    assert inspector.csp_content == _EXPECTED_CSP
    assert inspector.external_urls == []
    assert "@import" not in html_text
    assert "fonts.googleapis.com" not in html_text
    assert "fetch(" not in html_text
    assert "XMLHttpRequest" not in html_text


def test_xss_and_script_breakout_immunity() -> None:
    report = _build_golden_report(include_xss_payload=True)
    html_text = render_workbench_html(report)
    inspector = _WorkbenchDomInspector()
    inspector.feed(html_text)

    # Hostile literal tags must never appear unescaped in rendered HTML
    assert "</script><script>alert(1)</script>" not in html_text
    assert "<img src=x onerror=alert(1)>" not in html_text
    assert inspector.script_open_count == inspector.script_close_count
    assert inspector.script_open_count >= 2

    # Embedded JSON must deserialize losslessly back into VerificationReport
    raw_json = "".join(inspector.embedded_json_chunks).strip()
    assert raw_json, "Expected embedded JSON inside <script id='vg-report-data'>"
    parsed_payload = json.loads(raw_json)
    restored = VerificationReport.from_dict(parsed_payload)
    assert restored == report


def test_anti_slop_typography_palette_and_zero_emojis() -> None:
    report = _build_golden_report()
    html_text = render_workbench_html(report)

    # Zero emojis in generated HTML and Slice D markdown deliverables
    assert _EMOJI_RE.search(html_text) is None, "Emoji detected in rendered workbench HTML"
    for rel_doc in ("DESIGN.md", "PRODUCT.md", "skills/verify-guard/SKILL.md"):
        doc_path = REPO_ROOT / rel_doc
        assert doc_path.is_file(), f"Missing expected deliverable {rel_doc}"
        doc_text = doc_path.read_text(encoding="utf-8")
        assert _EMOJI_RE.search(doc_text) is None, f"Emoji detected in {rel_doc}"

    # Typography invariants: Rubik + JetBrains Mono + tabular-nums, zero Inter / serif
    assert "Rubik" in html_text
    assert "JetBrains Mono" in html_text
    assert "tabular-nums" in html_text
    for banned_font in ("Inter", "Fraunces", "Geist", "Space Grotesk", "Plus Jakarta Sans", "Times New Roman"):
        assert banned_font not in html_text

    # Palette & elevation invariants
    for required_hex in ("#F4F6F9", "#FFFFFF", "#DFE3EC", "#14171F", "#C92A1D", "#136C43", "#8F5300", "#A61E13"):
        assert required_hex.lower() in html_text.lower(), f"Expected design token {required_hex}"
    assert "#000000" not in html_text.lower()
    assert "backdrop-filter" not in html_text.lower()

    # Unified 1.75px inline SVGs with aria-hidden="true"
    inspector = _WorkbenchDomInspector()
    inspector.feed(html_text)
    assert len(inspector.svgs) >= 2
    for svg_attrs in inspector.svgs:
        assert svg_attrs.get("aria-hidden") == "true"
        assert svg_attrs.get("stroke-width") == "1.75"


def test_four_tab_aria_keyboard_and_workbench_sections(tmp_path: Path) -> None:
    report = _build_golden_report()
    out_file = write_workbench_html(report, tmp_path / "verify-guard-report.html")
    assert out_file.is_file()
    html_text = out_file.read_text(encoding="utf-8")

    inspector = _WorkbenchDomInspector()
    inspector.feed(html_text)

    # 4-tab ARIA tablist with roving tabindex & matching tabpanels
    assert inspector.tablist_count == 1
    assert len(inspector.tabs) == 4
    assert len(inspector.tabpanels) == 4

    panel_ids = {p["id"] for p in inspector.tabpanels}
    selected_tabs = [t for t in inspector.tabs if t.get("aria-selected") == "true"]
    unselected_tabs = [t for t in inspector.tabs if t.get("aria-selected") == "false"]
    assert len(selected_tabs) == 1
    assert len(unselected_tabs) == 3
    assert selected_tabs[0].get("tabindex") == "0"
    assert all(t.get("tabindex") == "-1" for t in unselected_tabs)
    for tab in inspector.tabs:
        assert tab.get("aria-controls") in panel_ids

    # Keyboard navigation & reduced motion & focus-not-obscured scroll padding
    for key_name in ("ArrowLeft", "ArrowRight", "Home", "End"):
        assert key_name in html_text
    assert "prefers-reduced-motion: reduce" in html_text
    assert "scroll-padding-top" in html_text
    assert "scroll-padding-bottom" in html_text
    assert "min-height: 44px" in html_text or "min-height:44px" in html_text

    # Top filter bar & sticky deterministic waiver bar label bindings
    for expected_input_id in ("vg-search-input", "vg-severity-filter", "vg-pillar-filter"):
        assert expected_input_id in inspector.ids
        assert expected_input_id in inspector.labels_for

    # Asymmetric 5fr 7fr Overview + Complete VG001..VG012 Gate Matrix + 1fr 1fr Diff
    assert "5fr" in html_text and "7fr" in html_text
    assert "1fr 1fr" in html_text or "repeat(2, minmax(0, 1fr))" in html_text or "minmax(0, 1fr) minmax(0, 1fr)" in html_text
    for idx in range(1, 13):
        assert f"VG{idx:03d}" in html_text

    # Non-waivable VG008 finding must render disabled waiver checkbox, and sticky bar must expose draft waiver & sign-key-file CLI command
    assert any("VG008" in rule for rule in NON_WAIVABLE_RULES)
    assert len(inspector.disabled_inputs) >= 1
    assert ".verify-guard.waivers.json" in html_text
    assert "--sign-key-file" in html_text


def test_astra_audit_workbench_shell_quote_and_symlink_rejection(tmp_path: Path) -> None:
    import pytest

    report = _build_golden_report()
    html_text = render_workbench_html(report)

    # 1. JS shellQuote must emit POSIX `'\\''` (two backslashes in JS string literal -> one backslash at runtime), never `'\\\\''`
    assert r"""String(val).replace(/'/g, "'\\\\''")""" not in html_text
    assert r"""String(val).replace(/'/g, "'\\''")""" in html_text
    assert "cliPreviewEl.textContent = defaultCliPreview;" in html_text

    # 2. write_workbench_html refuses writing through a symbolic link
    real_target = tmp_path / "real.html"
    real_target.write_text("keep", encoding="utf-8")
    sym_out = tmp_path / "link.html"
    sym_out.symlink_to(real_target)
    with pytest.raises(ValueError, match="symbolic link"):
        write_workbench_html(report, sym_out)
    assert real_target.read_text(encoding="utf-8") == "keep"

