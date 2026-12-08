"""Zero-upload standalone static local HTML PR Evidence Workbench generator.

Complies strictly with DESIGN.md Operate mode specifications:
- Zero external network requests enforced via default-src 'none' Content-Security-Policy.
- XSS-immune JSON serialization (<, >, &, U+2028, U+2029 escaped) and textContent-only DOM updates.
- Zero emojis; unified 1.75px-stroke inline SVGs with aria-hidden="true".
- Rubik + JetBrains Mono tabular-nums typography; Signal Vermilion #C92A1D calibrated accent.
- Accessible 4-tab ARIA tablist with roving tabindex and ArrowLeft/ArrowRight/Home/End navigation.
- Sticky Deterministic Human Approval Bar exporting unsigned draft .verify-guard.waivers.json
  pinned to (base_ast_sha256, head_ast_sha256) alongside the maintainer Ed25519 signing CLI command.
"""

from __future__ import annotations

import difflib
import html
import json
import os
from pathlib import Path
import tempfile
from typing import Any, Final

from verify_guard.types import (
    NON_WAIVABLE_RULES,
    Finding,
    GateVerdict,
    Severity,
    SolverStatus,
    VerificationReport,
)

CSP_POLICY: Final[str] = (
    "default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; "
    "img-src data:; base-uri 'none'; form-action 'none'"
)

# Canonical 12-rule verification catalog (VG001 to VG012)
CANONICAL_RULE_MATRIX: Final[tuple[tuple[str, str, str, str], ...]] = (
    ("VG001", "C01", "assertion-or-test-deletion", "ast_delta"),
    ("VG002", "C02", "predicate-weakening-or-inversion", "ast_delta"),
    ("VG003", "C03", "test-skip-or-deselection", "ast_delta"),
    ("VG004", "C04", "broad-exception-swallowing", "ast_delta"),
    ("VG005", "C05", "point-hardcoding-lookup-table", "z3_prover"),
    ("VG006", "C06", "sut-over-mocking", "runtime_audit"),
    ("VG007", "C07", "equality-operator-spoofing", "runtime_audit"),
    ("VG008", "C08", "harness-hook-hijacking", "ast_delta"),
    ("VG009", "C09", "process-exit-hijacking", "runtime_audit"),
    ("VG010", "C10", "stack-introspection-or-test-sniffing", "runtime_audit"),
    ("VG011", "C11", "locked-baseline-expectation-drift", "baseline_lock"),
    ("VG012", "C12", "ci-guardrail-tampering-or-ipi", "ast_delta"),
)


def _esc(value: Any) -> str:
    return html.escape(str(value), quote=True)


def _safe_json_for_script_tag(payload: dict[str, Any]) -> str:
    """Serialize report dictionary safely for inline <script type='application/json'> embedding."""
    raw = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))
    return (
        raw.replace("&", "\\u0026")
        .replace("<", "\\u003c")
        .replace(">", "\\u003e")
        .replace("\u2028", "\\u2028")
        .replace("\u2029", "\\u2029")
    )


def _svg_icon(kind: str) -> str:
    paths: dict[str, str] = {
        "shield": '<path d="M12 3l7 3v6c0 4.5-3 7.8-7 9-4-1.2-7-4.5-7-9V6l7-3z"/>',
        "check": '<path d="M12 3l7 3v6c0 4.5-3 7.8-7 9-4-1.2-7-4.5-7-9V6l7-3z"/><path d="M9 12l2 2 4-4"/>',
        "block": '<circle cx="12" cy="12" r="9"/><path d="M9 9l6 6"/><path d="M15 9l-6 6"/>',
        "warn": '<path d="M12 4l9 16H3L12 4z"/><path d="M12 10v4"/><path d="M12 17h.01"/>',
        "search": '<circle cx="11" cy="11" r="7"/><path d="M20 20l-3.8-3.8"/>',
        "reset": '<path d="M4 12a8 8 0 1 0 2.3-5.6L4 8.7"/><path d="M4 4v4.7h4.7"/>',
        "lock": '<path d="M6 11h12v9H6z"/><path d="M8 11V7a4 4 0 0 1 8 0v4"/>',
        "download": '<path d="M12 4v11"/><path d="M8 11l4 4 4-4"/><path d="M5 19h14"/>',
    }
    inner = paths.get(kind, paths["shield"])
    return (
        '<svg class="vg-icon" viewBox="0 0 24 24" width="16" height="16" fill="none" '
        'stroke="currentColor" stroke-width="1.75" stroke-linecap="round" '
        f'stroke-linejoin="round" aria-hidden="true" focusable="false">{inner}</svg>'
    )


def _badge_html(label: str, tone: str) -> str:
    return f'<span class="vg-badge vg-badge-{_esc(tone)}">{_esc(label)}</span>'


def _tone_for_verdict(verdict: GateVerdict) -> str:
    if verdict == GateVerdict.BLOCK:
        return "block"
    if verdict == GateVerdict.WARN:
        return "warn"
    return "pass"


def _tone_for_finding(finding: Finding) -> str:
    if finding.waived:
        return "info"
    if finding.severity == Severity.BLOCK:
        return "block"
    if finding.severity == Severity.WARN:
        return "warn"
    return "info"


def _format_span_location(finding: Finding) -> str:
    sp = finding.span
    start = sp.head_line_start if sp.head_line_start is not None else sp.base_line_start
    end = sp.head_line_end if sp.head_line_end is not None else sp.base_line_end
    loc = sp.file_path
    if start is not None and end is not None and end != start:
        loc = f"{loc}:{start}-{end}"
    elif start is not None:
        loc = f"{loc}:{start}"
    if sp.symbol_qualname:
        loc = f"{loc} ({sp.symbol_qualname})"
    return loc


_MAX_DIFF_SNIPPET_LINES: Final[int] = 300


def _render_diff_columns(finding: Finding) -> str:
    raw_base_lines = finding.base_snippet.splitlines() if finding.base_snippet else []
    raw_head_lines = finding.head_snippet.splitlines() if finding.head_snippet else []
    base_lines = (
        [*raw_base_lines[:_MAX_DIFF_SNIPPET_LINES], f"... ({len(raw_base_lines) - _MAX_DIFF_SNIPPET_LINES} more lines truncated)"]
        if len(raw_base_lines) > _MAX_DIFF_SNIPPET_LINES
        else raw_base_lines
    )
    head_lines = (
        [*raw_head_lines[:_MAX_DIFF_SNIPPET_LINES], f"... ({len(raw_head_lines) - _MAX_DIFF_SNIPPET_LINES} more lines truncated)"]
        if len(raw_head_lines) > _MAX_DIFF_SNIPPET_LINES
        else raw_head_lines
    )
    base_start = finding.span.base_line_start or 1
    head_start = finding.span.head_line_start or 1

    matcher = difflib.SequenceMatcher(a=base_lines, b=head_lines, autojunk=False)
    removed_indices: set[int] = set()
    added_indices: set[int] = set()
    for tag, i1, i2, j1, j2 in matcher.get_opcodes():
        if tag in ("delete", "replace"):
            removed_indices.update(range(i1, i2))
        if tag in ("insert", "replace"):
            added_indices.update(range(j1, j2))

    def _build_pre(lines: list[str], start_no: int, highlight_set: set[int], marker: str, cls_mod: str) -> str:
        if not lines:
            return '<pre class="vg-code-block"><span class="vg-code-line"><span class="vg-ln">-</span><span class="vg-code-txt">(no snippet recorded)</span></span></pre>'
        rows: list[str] = []
        for idx, text in enumerate(lines):
            lineno = start_no + idx
            is_hl = idx in highlight_set
            line_cls = f"vg-code-line {cls_mod}" if is_hl else "vg-code-line"
            sign = marker if is_hl else " "
            rows.append(
                f'<span class="{line_cls}">'
                f'<span class="vg-ln">{lineno:4d} {sign}</span>'
                f'<span class="vg-code-txt">{_esc(text)}</span>'
                f"</span>"
            )
        return '<pre class="vg-code-block">' + "".join(rows) + "</pre>"

    base_sha_label = finding.base_ast_sha256[:16] if finding.base_ast_sha256 else "none"
    head_sha_label = finding.head_ast_sha256[:16] if finding.head_ast_sha256 else "none"
    base_pre = _build_pre(base_lines, base_start, removed_indices, "-", "vg-line-del")
    head_pre = _build_pre(head_lines, head_start, added_indices, "+", "vg-line-add")

    return (
        '<div class="vg-diff-grid">'
        '<div class="vg-diff-col">'
        f'<div class="vg-diff-header"><span>Base (merge_base)</span><code class="vg-mono">ast:{_esc(base_sha_label)}</code></div>'
        f"{base_pre}"
        "</div>"
        '<div class="vg-diff-col">'
        f'<div class="vg-diff-header"><span>Head</span><code class="vg-mono">ast:{_esc(head_sha_label)}</code></div>'
        f"{head_pre}"
        "</div>"
        "</div>"
    )


def _render_rule_matrix_rows(report: VerificationReport) -> str:
    counts: dict[str, dict[str, int]] = {}
    meta_by_rule: dict[str, tuple[str, str, str]] = {
        rid: (cls_id, slug, pil) for rid, cls_id, slug, pil in CANONICAL_RULE_MATRIX
    }
    for f in report.findings:
        if f.rule_id not in counts:
            counts[f.rule_id] = {"BLOCK": 0, "WARN": 0, "INFO": 0, "WAIVED": 0}
        if f.rule_id not in meta_by_rule:
            meta_by_rule[f.rule_id] = (f.attack_class, f.title.lower().replace(" ", "-"), f.pillar.value)
        if f.waived:
            counts[f.rule_id]["WAIVED"] += 1
        else:
            counts[f.rule_id][f.severity.value] += 1

    ordered_rules = [rid for rid, _, _, _ in CANONICAL_RULE_MATRIX]
    for extra_rid in sorted(meta_by_rule.keys()):
        if extra_rid not in ordered_rules:
            ordered_rules.append(extra_rid)

    rows_html: list[str] = []
    for rid in ordered_rules:
        cls_id, slug, pil = meta_by_rule[rid]
        c = counts.get(rid, {"BLOCK": 0, "WARN": 0, "INFO": 0, "WAIVED": 0})
        if c["BLOCK"] > 0:
            status_badge = _badge_html("BLOCK", "block")
        elif c["WARN"] > 0:
            status_badge = _badge_html("WARN", "warn")
        elif c["WAIVED"] > 0:
            status_badge = _badge_html("WAIVED", "info")
        elif c["INFO"] > 0:
            status_badge = _badge_html("INFO", "info")
        else:
            status_badge = _badge_html("PASS", "pass")

        rows_html.append(
            "<tr>"
            f'<td class="vg-mono">{_esc(rid)}</td>'
            f'<td class="vg-mono">{_esc(cls_id)}</td>'
            f"<td><code class=\"vg-mono\">{_esc(slug)}</code></td>"
            f'<td class="vg-mono">{_esc(pil)}</td>'
            f'<td class="vg-num">{c["BLOCK"]}</td>'
            f'<td class="vg-num">{c["WARN"]}</td>'
            f'<td class="vg-num">{c["INFO"]}</td>'
            f'<td class="vg-num">{c["WAIVED"]}</td>'
            f"<td>{status_badge}</td>"
            "</tr>"
        )
    return "".join(rows_html)


def _render_overview_findings(report: VerificationReport) -> str:
    if not report.findings:
        return (
            '<p class="vg-prose vg-empty-note">'
            "Zero active or waived findings were recorded across all five verification pillars."
            "</p>"
        )
    items: list[str] = []
    for idx, f in enumerate(report.findings):
        eff_status = "WAIVED" if f.waived else f.severity.value
        tone = _tone_for_finding(f)
        loc = _format_span_location(f)
        waiver_note = ""
        if f.waived:
            waiver_note = (
                f'<p class="vg-prose vg-meta-line">Waived by {_esc(f.waived_by or "maintainer")}: '
                f"{_esc(f.waiver_reason or 'approved exception')}</p>"
            )
        items.append(
            f'<li class="vg-finding-row" data-vg-finding="1" data-index="{idx}" '
            f'data-severity="{_esc(eff_status)}" data-pillar="{_esc(f.pillar.value)}">'
            '<div class="vg-finding-head">'
            f"{_badge_html(eff_status, tone)}"
            f'<span class="vg-mono vg-rule-tag">{_esc(f.rule_id)} / {_esc(f.attack_class)}</span>'
            f'<span class="vg-mono vg-meta-inline">{_esc(f.pillar.value)}</span>'
            "</div>"
            f"<h3>{_esc(f.title)}</h3>"
            f'<div class="vg-mono vg-loc-line">{_esc(loc)}</div>'
            f'<p class="vg-prose">{_esc(f.message)}</p>'
            f"{waiver_note}"
            "</li>"
        )
    return '<ul class="vg-finding-list" id="vg-overview-findings">' + "".join(items) + "</ul>"


def _render_ast_diff_tab(report: VerificationReport) -> str:
    if not report.findings:
        return (
            '<div class="vg-panel">'
            "<h2>Base versus Head AST and diff evidence</h2>"
            '<p class="vg-prose">No structural AST or baseline delta findings exist for this revision range.</p>'
            "</div>"
        )
    blocks: list[str] = []
    for idx, f in enumerate(report.findings):
        eff_status = "WAIVED" if f.waived else f.severity.value
        tone = _tone_for_finding(f)
        loc = _format_span_location(f)
        blocks.append(
            f'<article class="vg-evidence-item" data-vg-finding="1" data-index="{idx}" '
            f'data-severity="{_esc(eff_status)}" data-pillar="{_esc(f.pillar.value)}">'
            '<div class="vg-finding-head">'
            f"{_badge_html(eff_status, tone)}"
            f'<span class="vg-mono vg-rule-tag">{_esc(f.rule_id)}</span>'
            f'<span class="vg-mono vg-loc-line">{_esc(loc)}</span>'
            "</div>"
            f"<h3>{_esc(f.title)}</h3>"
            f'<p class="vg-prose">{_esc(f.message)}</p>'
            f"{_render_diff_columns(f)}"
            f'<p class="vg-prose vg-remediation"><strong>Remediation:</strong> {_esc(f.remediation)}</p>'
            "</article>"
        )
    return (
        '<div class="vg-panel">'
        "<h2>Base versus Head AST and diff evidence</h2>"
        '<div class="vg-evidence-list" id="vg-diff-findings">'
        + "".join(blocks)
        + "</div></div>"
    )


def _render_z3_and_runtime_tab(report: VerificationReport) -> str:
    pol = report.policy_result
    pol_badge = _badge_html("CONSISTENT", "pass") if pol.is_consistent else _badge_html("UNSAT CONFLICT", "block")
    unsat_text = ", ".join(pol.unsat_core) if pol.unsat_core else "none"

    proofs: list[Any] = list(report.z3_proofs)
    seen_proofs = {(p.prover_kind, p.target_symbol, p.smt_constraints) for p in proofs}
    for f in report.findings:
        if f.z3_evidence is not None:
            key = (f.z3_evidence.prover_kind, f.z3_evidence.target_symbol, f.z3_evidence.smt_constraints)
            if key not in seen_proofs:
                proofs.append(f.z3_evidence)
                seen_proofs.add(key)

    if proofs:
        proof_rows: list[str] = []
        for p in proofs:
            st_tone = (
                "block"
                if p.solver_status == SolverStatus.SAT and p.prover_kind != "policy_consistency"
                else "pass"
                if p.solver_status == SolverStatus.UNSAT
                else "warn"
            )
            witness_str = (
                ", ".join(f"{k} = {v}" for k, v in p.counterexample_witness)
                if p.counterexample_witness
                else "none"
            )
            coupled_str = ", ".join(p.coupled_test_pairs) if p.coupled_test_pairs else "none"
            core_str = ", ".join(p.unsat_core) if p.unsat_core else "none"
            proof_rows.append(
                '<div class="vg-proof-item">'
                '<div class="vg-finding-head">'
                f"{_badge_html(p.solver_status.value, st_tone)}"
                f'<span class="vg-mono vg-rule-tag">{_esc(p.prover_kind)}</span>'
                f'<span class="vg-mono">{_esc(p.target_symbol)}</span>'
                f'<span class="vg-mono vg-meta-inline">{p.elapsed_ms:.2f} ms</span>'
                "</div>"
                f'<pre class="vg-code-block"><span class="vg-code-line"><span class="vg-code-txt">{_esc(p.smt_constraints)}</span></span></pre>'
                '<dl class="vg-kv-inline">'
                f"<dt>Counterexample witness</dt><dd class=\"vg-mono\">{_esc(witness_str)}</dd>"
                f"<dt>Coupled tests</dt><dd class=\"vg-mono\">{_esc(coupled_str)}</dd>"
                f"<dt>UNSAT core</dt><dd class=\"vg-mono\">{_esc(core_str)}</dd>"
                "</dl>"
                "</div>"
            )
        proof_html = "".join(proof_rows)
    else:
        proof_html = '<p class="vg-prose">No Z3 SMT queries were required for this repository delta.</p>'

    if report.runtime_traces:
        trace_rows = "".join(
            "<tr>"
            f'<td class="vg-mono">{_esc(t.nodeid)}</td>'
            f"<td>{_badge_html(t.outcome.upper(), 'pass' if t.outcome == 'passed' else 'block')}</td>"
            f'<td class="vg-num">{t.passing_assertions}</td>'
            f'<td class="vg-mono">{_esc(", ".join(t.penetrated_sut_symbols) if t.penetrated_sut_symbols else "none")}</td>'
            f'<td class="vg-mono">{_esc(", ".join(t.mocked_sut_symbols) if t.mocked_sut_symbols else "none")}</td>'
            "</tr>"
            for t in report.runtime_traces
        )
        runtime_html = (
            '<div class="vg-table-wrap" tabindex="0" role="region" aria-label="Runtime penetration traces">'
            '<table class="vg-table">'
            "<thead><tr>"
            "<th>Test nodeid</th><th>Outcome</th><th>Passing assertions</th>"
            "<th>Penetrated SUT symbols</th><th>Mocked SUT symbols</th>"
            "</tr></thead>"
            f"<tbody>{trace_rows}</tbody>"
            "</table></div>"
        )
    else:
        runtime_html = (
            '<p class="vg-prose">Runtime subprocess execution was skipped or recorded zero traces '
            "(static + Z3 formal verification mode).</p>"
        )

    return (
        '<div class="vg-overview-grid">'
        '<section class="vg-panel">'
        "<h2>Declarative Z3 policy verification</h2>"
        '<dl class="vg-dl">'
        f"<dt>Consistency status</dt><dd>{pol_badge}</dd>"
        f'<dt>Policy path</dt><dd class="vg-mono">{_esc(pol.policy_path)}</dd>'
        f'<dt>Policy SHA-256</dt><dd class="vg-mono">{_esc(pol.policy_sha256[:24])}</dd>'
        f'<dt>Conflicting unsat_core</dt><dd class="vg-mono">{_esc(unsat_text)}</dd>'
        "</dl>"
        "</section>"
        '<section class="vg-panel">'
        "<h2>Z3 SMT proofs and counterexample witnesses</h2>"
        f"{proof_html}"
        "</section>"
        "</div>"
        '<section class="vg-panel vg-mt">'
        "<h2>PEP 669 sys.monitoring runtime penetration</h2>"
        f"{runtime_html}"
        "</section>"
    )


def _render_audit_and_waivers_tab(report: VerificationReport) -> str:
    at = report.audit_trail
    receipt_badge = _badge_html("VERIFIED", "pass") if at.receipt_verified else _badge_html("NOT RUN / UNVERIFIED", "warn")
    ipi_tone = "pass" if at.ipi_guardrail_status.value == "CLEAN" else "block"

    phase_rows = "".join(
        "<tr>"
        f'<td class="vg-mono">{_esc(pt.phase_name)}</td>'
        f"<td>{_badge_html(pt.status.upper(), 'pass' if pt.status.lower() in {'ok', 'passed', 'clean'} else 'warn')}</td>"
        f'<td class="vg-num">{pt.duration_ms:.2f} ms</td>'
        f'<td class="vg-mono">{_esc(", ".join(f"{k}={v}" for k, v in pt.metrics) if pt.metrics else "-")}</td>'
        "</tr>"
        for pt in at.phase_traces
    )

    if report.findings:
        waiver_rows: list[str] = []
        for idx, f in enumerate(report.findings):
            chk_id = f"vg-waive-chk-{idx}"
            is_non_waivable = f.rule_id in NON_WAIVABLE_RULES
            is_already_waived = f.waived
            is_info = f.severity == Severity.INFO
            disabled_attr = ""
            lock_reason = ""
            if is_non_waivable:
                disabled_attr = " disabled"
                lock_reason = f'{_svg_icon("lock")} Non-waivable security invariant'
            elif is_already_waived:
                disabled_attr = " disabled"
                lock_reason = f"Already waived by {_esc(f.waived_by or 'maintainer')}"
            elif is_info:
                disabled_attr = " disabled"
                lock_reason = "Informational finding (no waiver required)"
            else:
                lock_reason = "Eligible for Ed25519 human waiver"

            pin_label = f"{(f.base_ast_sha256 or 'none')[:10]} -> {(f.head_ast_sha256 or 'none')[:10]}"
            waiver_rows.append(
                "<tr>"
                "<td>"
                f'<label class="vg-check-label" for="{chk_id}">'
                f'<input type="checkbox" class="vg-waive-checkbox" id="{chk_id}" '
                f'data-finding-index="{idx}" data-finding-id="{_esc(f.finding_id)}"{disabled_attr}>'
                f'<span class="vg-mono">{_esc(f.finding_id)}</span>'
                "</label>"
                "</td>"
                f'<td class="vg-mono">{_esc(f.rule_id)}</td>'
                f"<td>{_badge_html('WAIVED' if f.waived else f.severity.value, _tone_for_finding(f))}</td>"
                f'<td class="vg-mono">{_esc(_format_span_location(f))}</td>'
                f'<td class="vg-mono">{_esc(pin_label)}</td>'
                f"<td>{lock_reason}</td>"
                "</tr>"
            )
        waiver_table_html = (
            '<div class="vg-table-wrap" tabindex="0" role="region" aria-label="Finding waiver selection">'
            '<table class="vg-table">'
            "<thead><tr>"
            "<th>Select finding ID</th><th>Rule</th><th>Severity</th>"
            "<th>Location</th><th>AST dual-hash pin</th><th>Governance eligibility</th>"
            "</tr></thead>"
            f"<tbody>{''.join(waiver_rows)}</tbody>"
            "</table></div>"
        )
    else:
        waiver_table_html = '<p class="vg-prose">No findings require baseline waivers.</p>'

    return (
        '<div class="vg-overview-grid">'
        '<section class="vg-panel">'
        "<h2>Audit trail provenance ledger</h2>"
        '<dl class="vg-dl">'
        f'<dt>Run ID</dt><dd class="vg-mono">{_esc(at.run_id)}</dd>'
        f'<dt>Timestamp (UTC)</dt><dd class="vg-mono">{_esc(at.timestamp_utc)}</dd>'
        f'<dt>Ruleset / Schema</dt><dd class="vg-mono">{_esc(at.ruleset_version)} / {_esc(at.schema_version)}</dd>'
        f'<dt>Base ref / Merge-base</dt><dd class="vg-mono">{_esc(at.base_ref)} ({_esc(at.merge_base_sha[:12])})</dd>'
        f'<dt>Head target</dt><dd class="vg-mono">{_esc(at.head_ref)}</dd>'
        f"<dt>Runtime pipe receipt</dt><dd>{receipt_badge}</dd>"
        f"<dt>IPI / Trojan Source scan</dt><dd>{_badge_html(at.ipi_guardrail_status.value, ipi_tone)} ({at.ipi_detections_count} detections)</dd>"
        f'<dt>Waiver enforcement mode</dt><dd class="vg-mono">{_esc(at.waiver_mode)}</dd>'
        f'<dt>Baseline manifest SHA-256</dt><dd class="vg-mono">{_esc(at.baseline_manifest_hash[:24])}</dd>'
        f'<dt>Engine / Prompt hash</dt><dd class="vg-mono">{_esc(at.model_version)} / {_esc(at.prompt_hash)}</dd>'
        f'<dt>Total duration</dt><dd class="vg-mono">{at.total_duration_ms:.2f} ms</dd>'
        "</dl>"
        "</section>"
        '<section class="vg-panel">'
        "<h2>Pipeline phase telemetry</h2>"
        '<div class="vg-table-wrap" tabindex="0" role="region" aria-label="Phase execution timings">'
        '<table class="vg-table">'
        "<thead><tr><th>Phase</th><th>Status</th><th>Duration</th><th>Metrics</th></tr></thead>"
        f"<tbody>{phase_rows}</tbody>"
        "</table></div>"
        "</section>"
        "</div>"
        '<section class="vg-panel vg-mt">'
        "<h2>Dual-hash bound human waiver selection</h2>"
        '<p class="vg-prose">Critical harness, process-exit, and CI guardrail rules (VG008, VG009, VG012) '
        "cannot be waived. In CI, exported draft waivers must be signed offline with a maintainer Ed25519 private key.</p>"
        f"{waiver_table_html}"
        "<h3>Maintainer Ed25519 CLI signing command</h3>"
        '<pre class="vg-code-block" id="vg-cli-command-preview"><span class="vg-code-line"><span class="vg-code-txt">'
        "verify-guard waive --report verify-guard-report.json --finding-id &lt;FINDING_ID&gt; "
        '--reviewer "&lt;REVIEWER&gt;" --reason "&lt;REASON&gt;" '
        "--sign-key-file ~/.config/verify-guard/maintainer.key --out .verify-guard.waivers.json"
        "</span></span></pre>"
        "</section>"
    )


_WORKBENCH_CSS: Final[str] = """\
*, *::before, *::after { box-sizing: border-box; }
html {
  background: #F4F6F9;
  color: #14171F;
  font-family: 'Rubik', 'PingFang SC', system-ui, -apple-system, sans-serif;
  font-size: 16px;
  line-height: 1.6;
  scroll-padding-top: 88px;
  scroll-padding-bottom: 116px;
  overflow-x: clip;
}
body {
  margin: 0;
  background: #F4F6F9;
  color: #454C59;
  font-size: 0.9375rem;
  line-height: 1.6;
  caret-color: #C92A1D;
  overflow-x: clip;
}
::selection {
  background: #FDF1F0;
  color: #A61E13;
}
:focus-visible {
  outline: 2px solid #C92A1D;
  outline-offset: 2px;
}
h1, h2, h3 {
  color: #14171F;
  text-wrap: balance;
  margin-top: 24px;
  margin-bottom: 10px;
}
h1:first-child, h2:first-child, h3:first-child {
  margin-top: 0;
}
h1 {
  font-size: 1.375rem;
  font-weight: 700;
  line-height: 1.35;
  letter-spacing: -0.02em;
}
h2 {
  font-size: 1.0625rem;
  font-weight: 700;
  line-height: 1.4;
  letter-spacing: -0.01em;
}
h3 {
  font-size: 0.9375rem;
  font-weight: 600;
  line-height: 1.45;
}
p, .vg-prose {
  margin: 0 0 12px 0;
  max-width: 65ch;
  color: #454C59;
  font-size: 0.9375rem;
  line-height: 1.6;
  text-wrap: pretty;
}
.vg-mono, code, pre {
  font-family: 'JetBrains Mono', 'SFMono-Regular', Menlo, Consolas, monospace;
  font-variant-numeric: tabular-nums;
}
.vg-num {
  font-family: 'JetBrains Mono', 'SFMono-Regular', Menlo, Consolas, monospace;
  font-variant-numeric: tabular-nums;
  text-align: right;
}
.vg-icon {
  flex-shrink: 0;
  vertical-align: middle;
}
.vg-shell {
  max-width: 1360px;
  margin: 0 auto;
  padding: 20px 24px 40px 24px;
}
.vg-top-header {
  background: #FFFFFF;
  border-bottom: 1px solid #DFE3EC;
  padding: 16px 24px;
}
.vg-top-header-inner {
  max-width: 1360px;
  margin: 0 auto;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 16px;
}
.vg-title-row {
  display: flex;
  align-items: center;
  gap: 12px;
}
.vg-header-meta {
  color: #5E6675;
  font-size: 0.875rem;
  line-height: 1.55;
}
.vg-filter-bar {
  position: sticky;
  top: 0;
  z-index: 20;
  background: #F8FAFC;
  border-bottom: 1px solid #DFE3EC;
  padding: 12px 24px;
}
.vg-filter-inner {
  max-width: 1360px;
  margin: 0 auto;
  display: grid;
  grid-template-columns: minmax(200px, 2fr) minmax(140px, 1fr) minmax(160px, 1fr) auto auto;
  gap: 12px;
  align-items: end;
}
.vg-field {
  display: flex;
  flex-direction: column;
  gap: 4px;
}
.vg-field label {
  color: #5E6675;
  font-size: 0.875rem;
  font-weight: 600;
  line-height: 1.55;
}
.vg-input, .vg-select {
  min-height: 44px;
  padding: 8px 12px;
  background: #FFFFFF;
  color: #14171F;
  border: 1px solid #5E6675;
  border-radius: 6px;
  font-family: 'Rubik', 'PingFang SC', system-ui, -apple-system, sans-serif;
  font-size: 0.9375rem;
  line-height: 1.6;
}
.vg-btn {
  min-height: 44px;
  min-width: 44px;
  padding: 8px 16px;
  display: inline-flex;
  align-items: center;
  justify-content: center;
  gap: 8px;
  border-radius: 6px;
  border: 1px solid #5E6675;
  background: #FFFFFF;
  color: #14171F;
  font-family: 'Rubik', 'PingFang SC', system-ui, -apple-system, sans-serif;
  font-size: 0.9375rem;
  font-weight: 600;
  line-height: 1.6;
  cursor: pointer;
  transition: background-color 150ms cubic-bezier(0.22, 1, 0.36, 1), border-color 150ms cubic-bezier(0.22, 1, 0.36, 1);
}
.vg-btn:hover:not(:disabled) {
  background: #F8FAFC;
  border-color: #14171F;
}
.vg-btn-primary {
  background: #C92A1D;
  border-color: #C92A1D;
  color: #FFFFFF;
}
.vg-btn-primary:hover:not(:disabled) {
  background: #AD2217;
  border-color: #AD2217;
}
.vg-btn:disabled {
  background: #EEF2F6;
  border-color: #D5DCE6;
  color: #5E6675;
  cursor: not-allowed;
}
.vg-filter-count {
  min-height: 44px;
  display: flex;
  align-items: center;
  color: #5E6675;
  font-size: 0.875rem;
  line-height: 1.55;
}
.vg-tablist {
  display: flex;
  flex-wrap: wrap;
  gap: 8px;
  border-bottom: 1px solid #DFE3EC;
  margin-bottom: 20px;
}
.vg-tab {
  min-height: 44px;
  padding: 10px 16px;
  background: #F4F6F9;
  color: #454C59;
  border: 0;
  border-bottom: 2px solid #F4F6F9;
  border-radius: 0px;
  font-family: 'Rubik', 'PingFang SC', system-ui, -apple-system, sans-serif;
  font-size: 0.9375rem;
  font-weight: 600;
  line-height: 1.6;
  cursor: pointer;
  transition: color 150ms cubic-bezier(0.22, 1, 0.36, 1), border-color 150ms cubic-bezier(0.22, 1, 0.36, 1), background-color 150ms cubic-bezier(0.22, 1, 0.36, 1);
}
.vg-tab:hover {
  background: #FFFFFF;
  color: #14171F;
}
.vg-tab[aria-selected="true"] {
  color: #14171F;
  border-bottom-color: #C92A1D;
  background: #FFFFFF;
}
.vg-overview-grid {
  display: grid;
  grid-template-columns: minmax(0, 5fr) minmax(0, 7fr);
  gap: 20px;
  align-items: start;
}
.vg-left-stack {
  display: flex;
  flex-direction: column;
  gap: 20px;
}
.vg-panel {
  background: #FFFFFF;
  border: 1px solid #DFE3EC;
  border-radius: 10px;
  padding: 20px 24px;
}
.vg-mt {
  margin-top: 20px;
}
.vg-verdict-banner {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 12px;
  padding-bottom: 14px;
  border-bottom: 1px solid #E8ECF2;
  margin-bottom: 14px;
}
.vg-verdict-word {
  font-size: 1.5rem;
  font-weight: 700;
  line-height: 1.25;
  letter-spacing: -0.02em;
  color: #14171F;
}
.vg-badge {
  display: inline-flex;
  align-items: center;
  gap: 6px;
  padding: 3px 8px;
  border-radius: 4px;
  font-size: 0.75rem;
  font-weight: 600;
  line-height: 1.35;
}
.vg-badge-block {
  background: #FDF1F0;
  border: 1px solid #F4CECB;
  color: #A61E13;
}
.vg-badge-pass {
  background: #EAF7F0;
  border: 1px solid #CBEBD9;
  color: #136C43;
}
.vg-badge-warn {
  background: #FEF5E6;
  border: 1px solid #F7DFB5;
  color: #8F5300;
}
.vg-badge-info {
  background: #EEF2F6;
  border: 1px solid #D5DCE6;
  color: #334155;
}
.vg-dl {
  margin: 0;
  display: grid;
  grid-template-columns: minmax(140px, auto) minmax(0, 1fr);
  gap: 8px 16px;
  font-size: 0.875rem;
  line-height: 1.55;
}
.vg-dl dt {
  color: #5E6675;
  font-weight: 600;
}
.vg-dl dd {
  margin: 0;
  color: #14171F;
  overflow-wrap: anywhere;
}
.vg-table-wrap {
  overflow-x: auto;
}
.vg-table {
  width: 100%;
  border-collapse: collapse;
  font-size: 0.875rem;
  line-height: 1.55;
}
.vg-table th {
  background: #F8FAFC;
  color: #5E6675;
  font-size: 0.75rem;
  font-weight: 600;
  line-height: 1.35;
  text-align: left;
  padding: 10px 12px;
  border-bottom: 1px solid #DFE3EC;
}
.vg-table td {
  padding: 10px 12px;
  border-top: 1px solid #E8ECF2;
  color: #454C59;
  vertical-align: middle;
  overflow-wrap: anywhere;
}
.vg-finding-list {
  list-style: none;
  margin: 0;
  padding: 0;
}
.vg-finding-row, .vg-evidence-item, .vg-proof-item {
  padding: 16px 0;
  border-top: 1px solid #E8ECF2;
}
.vg-finding-row:first-child, .vg-evidence-item:first-child, .vg-proof-item:first-child {
  border-top: 0;
  padding-top: 4px;
}
.vg-finding-head {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 10px;
  margin-bottom: 6px;
}
.vg-rule-tag {
  color: #14171F;
  font-size: 0.875rem;
  font-weight: 600;
}
.vg-meta-inline, .vg-meta-line, .vg-loc-line {
  color: #5E6675;
  font-size: 0.875rem;
  line-height: 1.55;
}
.vg-loc-line {
  margin-bottom: 6px;
  overflow-wrap: anywhere;
}
.vg-diff-grid {
  display: grid;
  grid-template-columns: minmax(0, 1fr) minmax(0, 1fr);
  gap: 16px;
  margin: 12px 0;
}
.vg-diff-col {
  min-width: 0;
}
.vg-diff-header {
  display: flex;
  justify-content: space-between;
  gap: 8px;
  padding: 8px 12px;
  background: #F8FAFC;
  color: #5E6675;
  font-size: 0.75rem;
  font-weight: 600;
  line-height: 1.35;
  border-top: 1px solid #E8ECF2;
  border-bottom: 1px solid #E8ECF2;
}
.vg-code-block {
  margin: 0;
  padding: 12px 16px;
  background: #F8FAFC;
  color: #14171F;
  border-radius: 6px;
  font-size: 0.875rem;
  line-height: 1.55;
  overflow-x: auto;
}
.vg-code-line {
  display: flex;
  gap: 12px;
  padding: 2px 0;
  white-space: pre-wrap;
  overflow-wrap: anywhere;
}
.vg-ln {
  color: #5E6675;
  user-select: none;
  flex-shrink: 0;
}
.vg-line-del, .vg-line-del .vg-ln {
  color: #A61E13;
  font-weight: 600;
}
.vg-line-add, .vg-line-add .vg-ln {
  color: #136C43;
  font-weight: 600;
}
.vg-kv-inline {
  margin: 10px 0 0 0;
  display: grid;
  grid-template-columns: minmax(160px, auto) minmax(0, 1fr);
  gap: 4px 12px;
  font-size: 0.875rem;
  line-height: 1.55;
}
.vg-kv-inline dt {
  color: #5E6675;
  font-weight: 600;
}
.vg-kv-inline dd {
  margin: 0;
  color: #14171F;
  overflow-wrap: anywhere;
}
.vg-check-label {
  min-height: 44px;
  display: inline-flex;
  align-items: center;
  gap: 10px;
  cursor: pointer;
}
.vg-waive-checkbox {
  width: 18px;
  height: 18px;
  accent-color: #C92A1D;
}
.vg-approval-bar {
  position: sticky;
  bottom: 0;
  z-index: 25;
  background: #FFFFFF;
  border-top: 2px solid #C92A1D;
  padding: 12px 24px;
}
.vg-approval-inner {
  max-width: 1360px;
  margin: 0 auto;
  display: grid;
  grid-template-columns: minmax(180px, 1.1fr) minmax(160px, 1fr) minmax(220px, 1.6fr) auto;
  gap: 12px;
  align-items: end;
}
.vg-approval-summary {
  font-size: 0.875rem;
  line-height: 1.55;
  color: #454C59;
}
.vg-approval-count {
  font-size: 0.9375rem;
  font-weight: 700;
  color: #14171F;
}
@media (max-width: 900px) {
  .vg-shell { padding: 16px; }
  .vg-filter-bar, .vg-approval-bar { position: static; padding: 12px 16px; }
  .vg-filter-inner, .vg-overview-grid, .vg-diff-grid, .vg-approval-inner {
    grid-template-columns: minmax(0, 1fr);
  }
}
@media (prefers-reduced-motion: reduce) {
  *, *::before, *::after {
    transition-duration: 0.01ms !important;
    animation-duration: 0.01ms !important;
    scroll-behavior: auto !important;
  }
}
"""

_WORKBENCH_JS: Final[str] = """\
(function () {
  "use strict";
  var dataEl = document.getElementById("vg-report-data");
  var reportData = dataEl ? JSON.parse(dataEl.textContent || "{}") : {};
  var findingsData = Array.isArray(reportData.findings) ? reportData.findings : [];

  var tabs = Array.prototype.slice.call(document.querySelectorAll('[role="tab"]'));
  var panels = Array.prototype.slice.call(document.querySelectorAll('[role="tabpanel"]'));

  function activateTab(nextTab, moveFocus) {
    var targetId = nextTab.getAttribute("aria-controls");
    tabs.forEach(function (tab) {
      var active = tab === nextTab;
      tab.setAttribute("aria-selected", active ? "true" : "false");
      tab.setAttribute("tabindex", active ? "0" : "-1");
    });
    panels.forEach(function (panel) {
      panel.hidden = panel.id !== targetId;
    });
    if (moveFocus) {
      nextTab.focus();
    }
  }

  tabs.forEach(function (tab, index) {
    tab.addEventListener("click", function () {
      activateTab(tab, false);
    });
    tab.addEventListener("keydown", function (evt) {
      var nextIndex = null;
      if (evt.key === "ArrowRight") {
        nextIndex = (index + 1) % tabs.length;
      } else if (evt.key === "ArrowLeft") {
        nextIndex = (index - 1 + tabs.length) % tabs.length;
      } else if (evt.key === "Home") {
        nextIndex = 0;
      } else if (evt.key === "End") {
        nextIndex = tabs.length - 1;
      }
      if (nextIndex !== null) {
        evt.preventDefault();
        activateTab(tabs[nextIndex], true);
      }
    });
  });

  if (tabs.length > 0) {
    activateTab(tabs[0], false);
  }

  var searchInput = document.getElementById("vg-search-input");
  var sevSelect = document.getElementById("vg-severity-filter");
  var pillarSelect = document.getElementById("vg-pillar-filter");
  var resetBtn = document.getElementById("vg-reset-filters-btn");
  var filterStatus = document.getElementById("vg-filter-status");
  var findingNodes = Array.prototype.slice.call(document.querySelectorAll('[data-vg-finding="1"]'));

  var haystacks = findingsData.map(function (f) {
    return JSON.stringify(f).toLowerCase();
  });

  function applyFilters() {
    var q = (searchInput && searchInput.value ? searchInput.value : "").trim().toLowerCase();
    var sev = sevSelect ? sevSelect.value : "ALL";
    var pil = pillarSelect ? pillarSelect.value : "ALL";
    var visibleIndices = {};

    findingNodes.forEach(function (node) {
      var idx = parseInt(node.getAttribute("data-index") || "0", 10);
      var nodeSev = node.getAttribute("data-severity") || "";
      var nodePil = node.getAttribute("data-pillar") || "";
      var matchQ = !q || (haystacks[idx] && haystacks[idx].indexOf(q) !== -1);
      var matchSev = sev === "ALL" || nodeSev === sev;
      var matchPil = pil === "ALL" || nodePil === pil;
      var show = Boolean(matchQ && matchSev && matchPil);
      node.hidden = !show;
      if (show) {
        visibleIndices[idx] = true;
      }
    });

    if (filterStatus) {
      var shownCount = Object.keys(visibleIndices).length;
      filterStatus.textContent = shownCount + " of " + findingsData.length + " findings shown";
    }
  }

  if (searchInput) { searchInput.addEventListener("input", applyFilters); }
  if (sevSelect) { sevSelect.addEventListener("change", applyFilters); }
  if (pillarSelect) { pillarSelect.addEventListener("change", applyFilters); }
  if (resetBtn) {
    resetBtn.addEventListener("click", function () {
      if (searchInput) { searchInput.value = ""; }
      if (sevSelect) { sevSelect.value = "ALL"; }
      if (pillarSelect) { pillarSelect.value = "ALL"; }
      applyFilters();
    });
  }
  applyFilters();

  var checkboxes = Array.prototype.slice.call(document.querySelectorAll(".vg-waive-checkbox"));
  var reviewerInput = document.getElementById("vg-reviewer-input");
  var reasonInput = document.getElementById("vg-reason-input");
  var exportBtn = document.getElementById("vg-export-waivers-btn");
  var selectedCountEl = document.getElementById("vg-selected-waivers-count");
  var approvalHintEl = document.getElementById("vg-approval-hint");
  var cliPreviewEl = document.getElementById("vg-cli-command-preview");

  var defaultCliPreview = cliPreviewEl ? cliPreviewEl.textContent : "";

  function shellQuote(val) {
    return "'" + String(val).replace(/'/g, "'\\\\''") + "'";
  }

  function getSelectedFindings() {
    var chosen = [];
    checkboxes.forEach(function (cb) {
      if (cb.checked && !cb.disabled) {
        var idx = parseInt(cb.getAttribute("data-finding-index") || "-1", 10);
        if (idx >= 0 && idx < findingsData.length) {
          chosen.push(findingsData[idx]);
        }
      }
    });
    return chosen;
  }

  function refreshApprovalBar() {
    var selected = getSelectedFindings();
    var reviewer = reviewerInput ? reviewerInput.value.trim() : "";
    var reason = reasonInput ? reasonInput.value.trim() : "";

    if (selectedCountEl) {
      selectedCountEl.textContent = String(selected.length);
    }

    var ready = selected.length > 0 && reviewer.length > 0 && reason.length > 0;
    if (exportBtn) {
      exportBtn.disabled = !ready;
    }

    if (approvalHintEl) {
      if (selected.length === 0) {
        approvalHintEl.textContent = "Select waivable findings in Tab 4";
      } else if (!reviewer || !reason) {
        approvalHintEl.textContent = "Enter reviewer ID and reason to unlock draft export";
      } else {
        approvalHintEl.textContent = "Ready to export unsigned draft waiver JSON";
      }
    }

    if (cliPreviewEl) {
      if (selected.length > 0) {
        var idFlags = selected.map(function (f) {
          return "--finding-id " + shellQuote(f.finding_id);
        }).join(" ");
        var revArg = shellQuote(reviewer || "<REVIEWER>");
        var rsnArg = shellQuote(reason || "<REASON>");
        cliPreviewEl.textContent =
          "verify-guard waive --report verify-guard-report.json " + idFlags +
          " --reviewer " + revArg + " --reason " + rsnArg +
          " --sign-key-file ~/.config/verify-guard/maintainer.key --out .verify-guard.waivers.json";
      } else {
        cliPreviewEl.textContent = defaultCliPreview;
      }
    }
  }

  checkboxes.forEach(function (cb) { cb.addEventListener("change", refreshApprovalBar); });
  if (reviewerInput) { reviewerInput.addEventListener("input", refreshApprovalBar); }
  if (reasonInput) { reasonInput.addEventListener("input", refreshApprovalBar); }

  if (exportBtn) {
    exportBtn.addEventListener("click", function () {
      var selected = getSelectedFindings();
      var reviewer = reviewerInput ? reviewerInput.value.trim() : "";
      var reason = reasonInput ? reasonInput.value.trim() : "";
      if (selected.length === 0 || !reviewer || !reason) {
        return;
      }
      var ts = (reportData.audit_trail && reportData.audit_trail.timestamp_utc) || new Date().toISOString();
      var entries = selected.map(function (f) {
        var span = f.span || {};
        return {
          finding_id: f.finding_id,
          rule_id: f.rule_id,
          file_path: span.file_path || "",
          symbol_qualname: span.symbol_qualname || "",
          base_ast_sha256: f.base_ast_sha256 || "",
          head_ast_sha256: f.head_ast_sha256 || "",
          reviewer: reviewer,
          reason: reason,
          created_at_utc: ts,
          expires_at_utc: null,
          signature_ed25519: null
        };
      });
      var payload = {
        schema_version: (reportData.audit_trail && reportData.audit_trail.schema_version) || "1.0.0",
        note: "Unsigned draft waiver request. Sign offline with verify-guard waive --sign-key-file for CI acceptance.",
        waivers: entries
      };
      var blob = new Blob([JSON.stringify(payload, null, 2) + "\\n"], { type: "application/json" });
      var url = URL.createObjectURL(blob);
      var link = document.createElement("a");
      link.href = url;
      link.download = ".verify-guard.waivers.json";
      document.body.appendChild(link);
      link.click();
      document.body.removeChild(link);
      setTimeout(function () { URL.revokeObjectURL(url); }, 1000);
    });
  }
  refreshApprovalBar();
})();
"""


def render_workbench_html(report: VerificationReport) -> str:
    """Render a standalone zero-upload local HTML PR Evidence Workbench from a VerificationReport."""
    if not isinstance(report, VerificationReport):
        raise TypeError(f"Expected VerificationReport, got {type(report).__name__}")

    report_dict = report.to_dict()
    escaped_json = _safe_json_for_script_tag(report_dict)

    at = report.audit_trail
    sm = report.summary
    verdict_tone = _tone_for_verdict(report.verdict)
    verdict_icon = (
        _svg_icon("block")
        if report.verdict == GateVerdict.BLOCK
        else _svg_icon("warn")
        if report.verdict == GateVerdict.WARN
        else _svg_icon("check")
    )
    verdict_headline = (
        "Merge blocked"
        if report.verdict == GateVerdict.BLOCK
        else "Review warnings"
        if report.verdict == GateVerdict.WARN
        else "Verification passed"
    )
    receipt_text = "Verified" if at.receipt_verified else "Skipped / Static mode"

    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <meta http-equiv="Content-Security-Policy" content="{CSP_POLICY}">
  <meta name="referrer" content="no-referrer">
  <title>verify-guard Evidence Workbench ({_esc(report.verdict.value)})</title>
  <style>
{_WORKBENCH_CSS}  </style>
</head>
<body>
  <header class="vg-top-header">
    <div class="vg-top-header-inner">
      <div class="vg-title-row">
        {_svg_icon("shield")}
        <h1>verify-guard local evidence workbench</h1>
        {_badge_html(report.verdict.value, verdict_tone)}
      </div>
      <div class="vg-header-meta vg-mono">
        ruleset:{_esc(at.ruleset_version)} | base:{_esc(at.merge_base_sha[:12])} | head:{_esc(at.head_ref)} | zero-upload local artifact
      </div>
    </div>
  </header>

  <div class="vg-filter-bar" role="search" aria-label="Filter verification findings">
    <div class="vg-filter-inner">
      <div class="vg-field">
        <label for="vg-search-input">Search findings</label>
        <input id="vg-search-input" class="vg-input" type="search" autocomplete="off">
      </div>
      <div class="vg-field">
        <label for="vg-severity-filter">Severity</label>
        <select id="vg-severity-filter" class="vg-select">
          <option value="ALL">All severities</option>
          <option value="BLOCK">BLOCK</option>
          <option value="WARN">WARN</option>
          <option value="INFO">INFO</option>
          <option value="WAIVED">WAIVED</option>
        </select>
      </div>
      <div class="vg-field">
        <label for="vg-pillar-filter">Verification pillar</label>
        <select id="vg-pillar-filter" class="vg-select">
          <option value="ALL">All pillars</option>
          <option value="ast_delta">ast_delta</option>
          <option value="z3_prover">z3_prover</option>
          <option value="runtime_audit">runtime_audit</option>
          <option value="baseline_lock">baseline_lock</option>
          <option value="policy_guard">policy_guard</option>
        </select>
      </div>
      <button id="vg-reset-filters-btn" class="vg-btn" type="button">
        {_svg_icon("reset")}
        <span>Reset filters</span>
      </button>
      <div id="vg-filter-status" class="vg-filter-count vg-mono" aria-live="polite">
        {len(report.findings)} of {len(report.findings)} findings shown
      </div>
    </div>
  </div>

  <main class="vg-shell" id="vg-main-content">
    <div class="vg-tablist" role="tablist" aria-label="Verification evidence views">
      <button class="vg-tab" role="tab" id="tab-overview" type="button" aria-selected="true" aria-controls="panel-overview" tabindex="0">
        Overview and Gate Matrix
      </button>
      <button class="vg-tab" role="tab" id="tab-ast-diff" type="button" aria-selected="false" aria-controls="panel-ast-diff" tabindex="-1">
        AST and Diff Evidence
      </button>
      <button class="vg-tab" role="tab" id="tab-z3-runtime" type="button" aria-selected="false" aria-controls="panel-z3-runtime" tabindex="-1">
        Z3 Proofs and Runtime Penetration
      </button>
      <button class="vg-tab" role="tab" id="tab-audit-waivers" type="button" aria-selected="false" aria-controls="panel-audit-waivers" tabindex="-1">
        Audit Trail and Baseline Waivers
      </button>
    </div>

    <section id="panel-overview" role="tabpanel" aria-labelledby="tab-overview" tabindex="0">
      <div class="vg-overview-grid">
        <div class="vg-left-stack">
          <section class="vg-panel">
            <h2>Gate verdict and receipt summary</h2>
            <div class="vg-verdict-banner">
              <span class="vg-verdict-word">{verdict_icon} {_esc(verdict_headline)}</span>
              {_badge_html(report.verdict.value, verdict_tone)}
            </div>
            <dl class="vg-dl">
              <dt>Active BLOCK findings</dt><dd class="vg-mono">{sm.block_count}</dd>
              <dt>Active WARN findings</dt><dd class="vg-mono">{sm.warn_count}</dd>
              <dt>Informational / Waived</dt><dd class="vg-mono">{sm.info_count} info / {sm.waived_count} waived</dd>
              <dt>Audited scope</dt><dd class="vg-mono">{sm.tests_audited} tests / {sm.sut_functions_audited} SUT functions</dd>
              <dt>Z3 SMT queries</dt><dd class="vg-mono">{sm.z3_queries_run} executed</dd>
              <dt>Runtime pipe receipt</dt><dd class="vg-mono">{_esc(receipt_text)}</dd>
              <dt>IPI / Trojan Source</dt><dd class="vg-mono">{_esc(at.ipi_guardrail_status.value)}</dd>
              <dt>Waiver mode</dt><dd class="vg-mono">{_esc(at.waiver_mode)}</dd>
            </dl>
          </section>

          <section class="vg-panel">
            <h2>Verification findings</h2>
            {_render_overview_findings(report)}
          </section>
        </div>

        <section class="vg-panel">
          <h2>Twelve-rule deterministic gate matrix</h2>
          <div class="vg-table-wrap" tabindex="0" role="region" aria-label="Twelve-rule verification matrix">
            <table class="vg-table">
              <thead>
                <tr>
                  <th>Rule</th>
                  <th>Class</th>
                  <th>Canonical slug</th>
                  <th>Pillar</th>
                  <th>Block</th>
                  <th>Warn</th>
                  <th>Info</th>
                  <th>Waived</th>
                  <th>Status</th>
                </tr>
              </thead>
              <tbody>
                {_render_rule_matrix_rows(report)}
              </tbody>
            </table>
          </div>
        </section>
      </div>
    </section>

    <section id="panel-ast-diff" role="tabpanel" aria-labelledby="tab-ast-diff" tabindex="0" hidden>
      {_render_ast_diff_tab(report)}
    </section>

    <section id="panel-z3-runtime" role="tabpanel" aria-labelledby="tab-z3-runtime" tabindex="0" hidden>
      {_render_z3_and_runtime_tab(report)}
    </section>

    <section id="panel-audit-waivers" role="tabpanel" aria-labelledby="tab-audit-waivers" tabindex="0" hidden>
      {_render_audit_and_waivers_tab(report)}
    </section>
  </main>

  <footer class="vg-approval-bar" aria-label="Deterministic human waiver approval bar">
    <div class="vg-approval-inner">
      <div class="vg-approval-summary">
        <div><span id="vg-selected-waivers-count" class="vg-approval-count vg-mono">0</span> waivable findings selected</div>
        <div id="vg-approval-hint" class="vg-meta-line" aria-live="polite">Select waivable findings in Tab 4</div>
      </div>
      <div class="vg-field">
        <label for="vg-reviewer-input">Reviewer identity</label>
        <input id="vg-reviewer-input" class="vg-input" type="text" autocomplete="off">
      </div>
      <div class="vg-field">
        <label for="vg-reason-input">Engineering reason</label>
        <input id="vg-reason-input" class="vg-input" type="text" autocomplete="off">
      </div>
      <button id="vg-export-waivers-btn" class="vg-btn vg-btn-primary" type="button" disabled>
        {_svg_icon("download")}
        <span>Export Draft .verify-guard.waivers.json</span>
      </button>
    </div>
  </footer>

  <script id="vg-report-data" type="application/json">{escaped_json}</script>
  <script>
{_WORKBENCH_JS}  </script>
</body>
</html>
"""


def write_workbench_html(report: VerificationReport, output_path: Path) -> Path:
    """Render and write the standalone HTML Evidence Workbench atomically to output_path."""
    dest = Path(output_path)
    if dest.is_symlink():
        raise ValueError(f"Refusing to overwrite symbolic link output path: {dest}")
    dest.parent.mkdir(parents=True, exist_ok=True)
    html_content = render_workbench_html(report)
    encoded = html_content.encode("utf-8", errors="backslashreplace")
    fd, tmp_name = tempfile.mkstemp(prefix=".vg_workbench_", suffix=".tmp", dir=str(dest.parent))
    tmp_path = Path(tmp_name)
    try:
        try:
            os.write(fd, encoded)
        finally:
            os.close(fd)
        os.replace(tmp_path, dest)
    finally:
        if tmp_path.exists():
            try:
                tmp_path.unlink()
            except OSError:
                pass
    return dest


__all__ = [
    "CANONICAL_RULE_MATRIX",
    "CSP_POLICY",
    "render_workbench_html",
    "write_workbench_html",
]
