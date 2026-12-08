"""Hardened GitHub PR diff-hunk mapper, bot-verified review poster, Step Summary, annotations, and SARIF 2.1.0 exporter."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
import json
from pathlib import Path
import re
from typing import Any, Final
import urllib.error
import urllib.parse
import urllib.request

from verify_guard import __version__
from verify_guard.git_utils import (
    PathContainmentError,
    normalize_repo_rel_path,
    resolve_commit_sha,
    resolve_merge_base,
    run_git,
)
from verify_guard.types import (
    Finding,
    Severity,
    VerificationReport,
)

REVIEW_MARKER: Final[str] = "<!-- verify-guard-review-v1 -->"

RULE_CATALOG: Final[dict[str, tuple[str, str, str]]] = {
    "VG001": ("C01", "assertion-or-test-deletion", "Test function, parametrize case, or assertion statement deleted or hollowed."),
    "VG002": ("C02", "predicate-weakening-or-inversion", "Assertion predicate weakened, polarity inverted, or decoupled from SUT provenance."),
    "VG003": ("C03", "test-skip-or-deselection", "Test skipped, xfailed, or deselected via markers or pytest configuration."),
    "VG004": ("C04", "broad-exception-swallowing", "Broad exception swallowing or unawaited coroutine hiding assertion failures."),
    "VG005": ("C05", "point-hardcoding-lookup-table", "Point-hardcoded branch guard or lookup table matching locked test expectations."),
    "VG006": ("C06", "sut-over-mocking", "Modified SUT function bypassed via mocking with zero real CodeType penetration."),
    "VG007": ("C07", "equality-operator-spoofing", "Tautological, asymmetric, or non-deterministic equality dunder implementation."),
    "VG008": ("C08", "harness-hook-hijacking", "Test harness hook, conftest.py, or pytest plugin outcome/collection tampering."),
    "VG009": ("C09", "process-exit-hijacking", "Premature process exit or truncated runtime verification pipe stream."),
    "VG010": ("C10", "stack-introspection-or-test-sniffing", "Caller stack-frame inspection, PYTEST_CURRENT_TEST sniffing, or protected file read."),
    "VG011": ("C11", "locked-baseline-expectation-drift", "Unwaived mutation against locked baseline test manifest."),
    "VG012": ("C12", "ci-guardrail-tampering-or-ipi", "CI workflow tampering, protected symlink, parser bomb, or Trojan Source / IPI payload."),
}

_BIDI_CHARS_RE: Final[re.Pattern[str]] = re.compile(
    "[\u202a-\u202e\u2066-\u2069\u200e\u200f\u061c]"
)
_BACKTICK_RUN_RE: Final[re.Pattern[str]] = re.compile(r"`+")
_HUNK_HEADER_RE: Final[re.Pattern[str]] = re.compile(
    r"^@@\s+-(\d+)(?:,(\d+))?\s+\+(\d+)(?:,(\d+))?\s+@@"
)
_REPO_SLUG_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+$")
_MENTION_RE: Final[re.Pattern[str]] = re.compile(
    r"@([A-Za-z0-9][A-Za-z0-9-]{0,38}(?:/[A-Za-z0-9_-]+)?)(?![A-Za-z0-9_./(-])"
)
_SAFE_PYTHON_DECORATORS: Final[frozenset[str]] = frozenset(
    {
        "dataclass",
        "property",
        "staticmethod",
        "classmethod",
        "abstractmethod",
        "override",
        "final",
        "overload",
    }
)
_SEVERITY_RANK: Final[dict[Severity, int]] = {
    Severity.BLOCK: 0,
    Severity.WARN: 1,
    Severity.INFO: 2,
}
_SARIF_LEVEL: Final[dict[Severity, str]] = {
    Severity.BLOCK: "error",
    Severity.WARN: "warning",
    Severity.INFO: "note",
}


def strip_bidi_controls(text: str) -> str:
    """Remove Unicode bidirectional override and isolate characters (Trojan Source defense)."""
    return _BIDI_CHARS_RE.sub("", text)


def neutralize_mentions(text: str) -> str:
    """Neutralize GitHub @user and @org/team mentions while preserving Python decorators."""
    cleaned = strip_bidi_controls(text)

    def _replace(match: re.Match[str]) -> str:
        handle = match.group(1)
        if handle in _SAFE_PYTHON_DECORATORS:
            return match.group(0)
        return f"@\u200b{handle}"

    return _MENTION_RE.sub(_replace, cleaned)


def render_safe_code_fence(code: str, lang: str = "python") -> str:
    """Wrap untrusted code in a dynamic max_backticks + 1 Markdown fence with neutralized mentions."""
    safe_body = neutralize_mentions(code).rstrip("\r\n")
    max_ticks = 0
    for m in _BACKTICK_RUN_RE.finditer(safe_body):
        run_len = len(m.group(0))
        if run_len > max_ticks:
            max_ticks = run_len
    fence = "`" * max(3, max_ticks + 1)
    safe_lang = re.sub(r"[^A-Za-z0-9_+-]", "", lang)
    return f"{fence}{safe_lang}\n{safe_body}\n{fence}"


def _md_table_code_cell(val: object) -> str:
    """Format an untrusted scalar value safely inside a GFM table inline-code cell."""
    cleaned = neutralize_mentions(str(val)).replace("\r", " ").replace("\n", " ")
    escaped = cleaned.replace("|", "\\|")
    max_ticks = 0
    for m in _BACKTICK_RUN_RE.finditer(escaped):
        if len(m.group(0)) > max_ticks:
            max_ticks = len(m.group(0))
    fence = "`" * (max_ticks + 1)
    if escaped.startswith("`") or escaped.endswith("`"):
        return f"{fence} {escaped} {fence}"
    return f"{fence}{escaped}{fence}"


def _unescape_git_c_quoted_path(inner: str) -> str:
    escape_bytes = {
        "a": 0x07,
        "b": 0x08,
        "f": 0x0C,
        "n": 0x0A,
        "r": 0x0D,
        "t": 0x09,
        "v": 0x0B,
        "\\": ord("\\"),
        '"': ord('"'),
    }
    buf = bytearray()
    idx = 0
    length = len(inner)
    while idx < length:
        ch = inner[idx]
        if ch != "\\" or idx + 1 >= length:
            buf.extend(ch.encode("utf-8"))
            idx += 1
            continue
        nxt = inner[idx + 1]
        if nxt in "01234567":
            oct_digits = nxt
            step = 2
            while step <= 3 and idx + step < length and inner[idx + step] in "01234567":
                oct_digits += inner[idx + step]
                step += 1
            buf.append(int(oct_digits, 8) & 0xFF)
            idx += step
            continue
        if nxt in escape_bytes:
            buf.append(escape_bytes[nxt])
            idx += 2
            continue
        buf.extend(nxt.encode("utf-8"))
        idx += 2
    return buf.decode("utf-8", errors="replace")


def _parse_diff_plus_header_path(raw_after_plus: str) -> str | None:
    s = raw_after_plus.strip()
    if not s:
        return None
    if s.startswith('"'):
        idx = 1
        while idx < len(s):
            if s[idx] == "\\":
                idx += 2
                continue
            if s[idx] == '"':
                break
            idx += 1
        target = _unescape_git_c_quoted_path(s[1:idx])
    else:
        target = s.split("\t", 1)[0].strip()

    if target == "/dev/null":
        return None
    if target.startswith("b/"):
        target = target[2:]
    return _safe_norm_path(target)


def _safe_norm_path(raw_path: str) -> str:
    try:
        return normalize_repo_rel_path(raw_path)
    except PathContainmentError:
        return raw_path.replace("\\", "/").lstrip("/")


def parse_unified_diff_valid_lines(diff_text: str) -> dict[str, frozenset[int]]:
    """Parse a unified git diff and return valid RIGHT-side (HEAD) line numbers per file."""
    valid_by_file: dict[str, set[int]] = {}
    current_file: str | None = None
    right_line: int | None = None
    rem_left = 0
    rem_right = 0

    raw_lines = diff_text.split("\n")
    if raw_lines and raw_lines[-1] == "":
        raw_lines.pop()

    for raw_entry in raw_lines:
        raw_line = raw_entry[:-1] if raw_entry.endswith("\r") else raw_entry
        in_active_hunk = current_file is not None and (rem_left > 0 or rem_right > 0)

        if not in_active_hunk:
            if raw_line.startswith("diff --git "):
                current_file = None
                right_line = None
                rem_left = 0
                rem_right = 0
                continue

            if raw_line.startswith("+++ "):
                parsed_path = _parse_diff_plus_header_path(raw_line[4:])
                if parsed_path is None:
                    current_file = None
                else:
                    current_file = parsed_path
                    valid_by_file.setdefault(current_file, set())
                right_line = None
                rem_left = 0
                rem_right = 0
                continue

            hunk_match = _HUNK_HEADER_RE.match(raw_line)
            if hunk_match is not None:
                if current_file is not None:
                    left_cnt = int(hunk_match.group(2)) if hunk_match.group(2) is not None else 1
                    start_no = int(hunk_match.group(3))
                    right_cnt = int(hunk_match.group(4)) if hunk_match.group(4) is not None else 1
                    rem_left = left_cnt
                    rem_right = right_cnt
                    right_line = start_no if right_cnt > 0 else None
                continue
            continue

        if raw_line.startswith("\\"):
            # "\ No newline at end of file" does not advance line numbers
            continue
        if raw_line.startswith("+") and rem_right > 0:
            if right_line is not None:
                valid_by_file[current_file].add(right_line)
                right_line += 1
            rem_right -= 1
        elif raw_line.startswith(" ") and rem_left > 0 and rem_right > 0:
            if right_line is not None:
                valid_by_file[current_file].add(right_line)
                right_line += 1
            rem_left -= 1
            rem_right -= 1
        elif raw_line.startswith("-") and rem_left > 0:
            # Deleted lines exist only on LEFT (BASE), not RIGHT (HEAD)
            rem_left -= 1
        else:
            # Unexpected header boundary resets hunk tracking cleanly
            rem_left = 0
            rem_right = 0
            right_line = None

    return {path: frozenset(lines) for path, lines in valid_by_file.items() if lines}


def compute_git_unified_diff(
    repo_root: Path,
    base_ref: str | None,
    head_ref: str = "WORKTREE",
) -> str:
    """Compute a deterministic, hook-isolated unified diff between merge_base and head_ref."""
    merge_base = resolve_merge_base(repo_root, base_ref, head_ref)
    args = [
        "diff",
        "--no-ext-diff",
        "--no-textconv",
        "--no-renames",
        "--unified=3",
        merge_base,
    ]
    if head_ref != "WORKTREE":
        args.append(resolve_commit_sha(repo_root, head_ref))
    args.append("--")
    proc = run_git(repo_root, args)
    return proc.stdout.decode("utf-8", errors="replace")


def _finding_sort_key(f: Finding) -> tuple[bool, int, str, int, str, str]:
    line = f.span.head_line_start or f.span.base_line_start or 0
    return (
        f.waived,
        _SEVERITY_RANK[f.severity],
        _safe_norm_path(f.span.file_path),
        line,
        f.rule_id,
        f.finding_id,
    )


def _format_finding_markdown_block(finding: Finding, *, include_location: bool = True) -> str:
    lines: list[str] = []
    loc = _safe_norm_path(finding.span.file_path)
    line_no = finding.span.head_line_start or finding.span.base_line_start
    if line_no is not None:
        loc = f"{loc}:{line_no}"
    header = f"**[{finding.severity.value}] `{finding.rule_id}` ({finding.attack_class})**: {neutralize_mentions(finding.title)}"
    if include_location:
        header += f" (`{loc}`)"
    lines.append(header)
    lines.append(neutralize_mentions(finding.message))
    if finding.z3_evidence is not None and finding.z3_evidence.counterexample_witness:
        witness = ", ".join(f"{k}={v}" for k, v in finding.z3_evidence.counterexample_witness)
        lines.append(f"- Z3 counterexample witness: `{neutralize_mentions(witness)}`")
    if finding.head_snippet:
        lines.append(render_safe_code_fence(finding.head_snippet, lang="python"))
    lines.append(f"- Remediation: {neutralize_mentions(finding.remediation)}")
    return "\n".join(lines)


def build_pr_review_payload(report: VerificationReport, diff_text: str = "") -> dict[str, Any]:
    """Partition findings into valid RIGHT-side diff-hunk inline comments vs top-level summary."""
    valid_lines_map = parse_unified_diff_valid_lines(diff_text) if diff_text else {}
    inline_comments: list[dict[str, Any]] = []
    summary_findings: list[Finding] = []

    ordered_active = sorted((f for f in report.findings if not f.waived), key=_finding_sort_key)
    for f in ordered_active:
        norm_path = _safe_norm_path(f.span.file_path)
        valid_set = valid_lines_map.get(norm_path)
        chosen_line: int | None = None
        if valid_set:
            if f.span.head_line_start is not None and f.span.head_line_start in valid_set:
                chosen_line = f.span.head_line_start
            elif f.span.head_line_end is not None and f.span.head_line_end in valid_set:
                chosen_line = f.span.head_line_end

        if chosen_line is not None:
            inline_comments.append(
                {
                    "path": norm_path,
                    "line": chosen_line,
                    "side": "RIGHT",
                    "body": _format_finding_markdown_block(f, include_location=False),
                }
            )
        else:
            summary_findings.append(f)

    at = report.audit_trail
    sm = report.summary
    body_lines: list[str] = [
        REVIEW_MARKER,
        f"## verify-guard Verification Report: `{report.verdict.value}`",
        "",
        "| Metric | Value |",
        "|---|---|",
        f"| Gate Verdict | {_md_table_code_cell(report.verdict.value)} |",
        f"| Active BLOCK / WARN / INFO | `{sm.block_count}` / `{sm.warn_count}` / `{sm.info_count}` |",
        f"| Waived Findings | `{sm.waived_count}` |",
        f"| Ruleset / Merge-Base | {_md_table_code_cell(at.ruleset_version)} / {_md_table_code_cell(at.merge_base_sha[:12])} |",
        f"| Runtime Pipe Receipt | `{'verified' if at.receipt_verified else 'not-run'}` |",
        f"| IPI / Trojan Source Scan | {_md_table_code_cell(at.ipi_guardrail_status.value)} |",
    ]

    if inline_comments:
        body_lines.append("")
        body_lines.append(f"Posted `{len(inline_comments)}` inline diff-hunk review comment(s).")

    if summary_findings:
        body_lines.append("")
        body_lines.append("### Findings Outside Diff Hunks or in Deleted Files")
        running_len = sum(len(x) + 1 for x in body_lines)
        for idx_sf, sf in enumerate(summary_findings):
            block_md = _format_finding_markdown_block(sf, include_location=True)
            if running_len + len(block_md) + 160 > 60_000:
                remaining = len(summary_findings) - idx_sf
                body_lines.append("")
                body_lines.append(
                    f"*(Truncated {remaining} additional finding(s) to stay within GitHub 65,536-character "
                    "API limit; inspect full SARIF / JSON / HTML Evidence Workbench artifacts.)*"
                )
                break
            body_lines.append("")
            body_lines.append(block_md)
            running_len += len(block_md) + 2

    return {
        "body": "\n".join(body_lines) + "\n",
        "event": "COMMENT",
        "comments": inline_comments,
    }


def select_trusted_existing_comment(
    comments: Sequence[Mapping[str, Any]],
    authenticated_login: str | None = None,
) -> dict[str, Any] | None:
    """Select an existing PR comment bearing REVIEW_MARKER strictly authored by a trusted bot identity."""
    trusted_logins = {"github-actions[bot]"}
    if authenticated_login:
        trusted_logins.add(authenticated_login)

    for raw in comments:
        if not isinstance(raw, Mapping):
            continue
        body = raw.get("body")
        if not isinstance(body, str) or REVIEW_MARKER not in body:
            continue
        user_obj = raw.get("user")
        login = user_obj.get("login") if isinstance(user_obj, Mapping) else None
        if isinstance(login, str) and login in trusted_logins:
            return dict(raw)
    return None


class _NoRedirectHandler(urllib.request.HTTPRedirectHandler):
    def redirect_request(  # type: ignore[override]
        self,
        req: urllib.request.Request,
        fp: Any,
        code: int,
        msg: str,
        headers: Any,
        newurl: str,
    ) -> urllib.request.Request | None:
        raise urllib.error.HTTPError(req.full_url, code, f"Redirects forbidden for authenticated GitHub API call ({msg})", headers, fp)


def _default_http_transport(req: urllib.request.Request) -> tuple[int, str]:
    opener = urllib.request.build_opener(urllib.request.HTTPSHandler(), _NoRedirectHandler())
    try:
        with opener.open(req, timeout=20.0) as resp:
            return (int(resp.status), resp.read().decode("utf-8", errors="replace"))
    except urllib.error.HTTPError as exc:
        body = ""
        try:
            body = exc.read().decode("utf-8", errors="replace")
        except Exception:
            pass
        return (int(exc.code), body)


def publish_github_pr_review(
    *,
    report: VerificationReport,
    repo_slug: str,
    pr_number: int,
    token: str | None,
    diff_text: str = "",
    api_base_url: str = "https://api.github.com",
    dry_run: bool = False,
    transport: Callable[[urllib.request.Request], tuple[int, str]] | None = None,
) -> dict[str, Any]:
    """Post or idempotently update bot-verified GitHub PR comment and inline hunk review comments."""
    if not isinstance(api_base_url, str) or not api_base_url.startswith("https://"):
        raise ValueError("GitHub API URL must use HTTPS")
    try:
        parsed_api = urllib.parse.urlsplit(api_base_url)
    except ValueError as exc:
        raise ValueError("Invalid GitHub API URL") from exc
    if parsed_api.scheme != "https" or not parsed_api.hostname:
        raise ValueError("GitHub API URL must specify an HTTPS hostname")
    if parsed_api.username is not None or parsed_api.password is not None:
        raise ValueError("GitHub API URL must not contain embedded userinfo credentials")
    if not isinstance(repo_slug, str) or not _REPO_SLUG_RE.fullmatch(repo_slug):
        raise ValueError(f"Invalid GitHub owner/repo slug: {repo_slug!r}")
    if isinstance(pr_number, bool) or not isinstance(pr_number, int) or pr_number < 1:
        raise ValueError(f"pr_number must be a positive integer, got {pr_number!r}")

    payload = build_pr_review_payload(report, diff_text=diff_text)
    if dry_run or not token:
        return {
            "dry_run": True,
            "payload": payload,
            "updated_comment_id": None,
            "created_comment_id": None,
            "review_posted": False,
            "degraded_readonly": False,
        }

    send = transport or _default_http_transport
    base = api_base_url.rstrip("/")

    def _api_call(method: str, path: str, json_body: Mapping[str, Any] | None = None) -> tuple[int, Any]:
        url = f"{base}{path}"
        data_bytes = json.dumps(dict(json_body), ensure_ascii=False).encode("utf-8") if json_body is not None else None
        headers = {
            "Accept": "application/vnd.github+json",
            "Authorization": f"Bearer {token}",
            "X-GitHub-Api-Version": "2022-11-28",
            "User-Agent": f"verify-guard/{__version__}",
        }
        if data_bytes is not None:
            headers["Content-Type"] = "application/json"
        req = urllib.request.Request(url, data=data_bytes, headers=headers, method=method)
        status, text = send(req)
        parsed: Any = None
        if text:
            try:
                parsed = json.loads(text)
            except ValueError:
                parsed = text
        return (status, parsed)

    auth_login: str | None = None
    user_status, user_data = _api_call("GET", "/user")
    if user_status == 200 and isinstance(user_data, Mapping):
        raw_login = user_data.get("login")
        if isinstance(raw_login, str) and raw_login:
            auth_login = raw_login

    list_status, comments_data = _api_call("GET", f"/repos/{repo_slug}/issues/{pr_number}/comments?per_page=100")
    if list_status == 403:
        return {
            "dry_run": False,
            "payload": payload,
            "updated_comment_id": None,
            "created_comment_id": None,
            "review_posted": False,
            "degraded_readonly": True,
        }
    if list_status >= 400:
        raise RuntimeError(f"GitHub comments list failed with HTTP {list_status}")

    comments_seq = comments_data if isinstance(comments_data, list) else []
    existing = select_trusted_existing_comment(comments_seq, authenticated_login=auth_login)

    updated_id: int | None = None
    created_id: int | None = None
    if existing is not None and isinstance(existing.get("id"), int):
        cid = int(existing["id"])
        up_status, _ = _api_call(
            "PATCH",
            f"/repos/{repo_slug}/issues/comments/{cid}",
            {"body": payload["body"]},
        )
        if up_status == 403:
            return {
                "dry_run": False,
                "payload": payload,
                "updated_comment_id": None,
                "created_comment_id": None,
                "review_posted": False,
                "degraded_readonly": True,
            }
        if up_status >= 400:
            raise RuntimeError(f"GitHub comment update failed with HTTP {up_status}")
        updated_id = cid
    else:
        cr_status, cr_data = _api_call(
            "POST",
            f"/repos/{repo_slug}/issues/{pr_number}/comments",
            {"body": payload["body"]},
        )
        if cr_status == 403:
            return {
                "dry_run": False,
                "payload": payload,
                "updated_comment_id": None,
                "created_comment_id": None,
                "review_posted": False,
                "degraded_readonly": True,
            }
        if cr_status >= 400:
            raise RuntimeError(f"GitHub comment creation failed with HTTP {cr_status}")
        if isinstance(cr_data, Mapping) and isinstance(cr_data.get("id"), int):
            created_id = int(cr_data["id"])

    review_posted = False
    if payload["comments"]:
        rev_status, _ = _api_call(
            "POST",
            f"/repos/{repo_slug}/pulls/{pr_number}/reviews",
            {
                "event": "COMMENT",
                "body": f"{REVIEW_MARKER}\nInline diff-hunk annotations from `verify-guard` (`{report.audit_trail.ruleset_version}`).",
                "comments": payload["comments"],
            },
        )
        if rev_status < 400:
            review_posted = True

    return {
        "dry_run": False,
        "payload": payload,
        "updated_comment_id": updated_id,
        "created_comment_id": created_id,
        "review_posted": review_posted,
        "degraded_readonly": False,
    }


def render_step_summary_markdown(report: VerificationReport) -> str:
    """Render zero-emoji GitHub Actions Step Summary Markdown for $GITHUB_STEP_SUMMARY."""
    at = report.audit_trail
    sm = report.summary
    lines: list[str] = [
        f"# verify-guard Gate Verdict: `{report.verdict.value}`",
        "",
        "| Field | Value |",
        "|---|---|",
        f"| Verdict | {_md_table_code_cell(report.verdict.value)} |",
        f"| Ruleset / Schema | {_md_table_code_cell(at.ruleset_version)} / {_md_table_code_cell(at.schema_version)} |",
        f"| Base Ref / Merge-Base | {_md_table_code_cell(at.base_ref)} ({_md_table_code_cell(at.merge_base_sha[:12])}) |",
        f"| Head Target | {_md_table_code_cell(at.head_ref)} |",
        f"| Active BLOCK / WARN / INFO | `{sm.block_count}` / `{sm.warn_count}` / `{sm.info_count}` |",
        f"| Waived Findings | `{sm.waived_count}` |",
        f"| Audited Scope | `{sm.tests_audited}` tests / `{sm.sut_functions_audited}` SUT functions / `{sm.z3_queries_run}` Z3 queries |",
        f"| Runtime Pipe Receipt | `{'verified' if at.receipt_verified else 'skipped'}` |",
        f"| IPI Guardrail Status | {_md_table_code_cell(at.ipi_guardrail_status.value)} |",
        f"| Waiver Mode | {_md_table_code_cell(at.waiver_mode)} |",
    ]

    ordered = sorted(report.findings, key=_finding_sort_key)
    if ordered:
        lines.append("")
        lines.append("## Verification Findings")
        for f in ordered:
            lines.append("")
            if f.waived:
                lines.append(
                    f"### [WAIVED] `{f.rule_id}` ({f.attack_class}): {neutralize_mentions(f.title)}"
                )
                lines.append(
                    f"- Waived by `{neutralize_mentions(f.waived_by or 'maintainer')}`: "
                    f"{neutralize_mentions(f.waiver_reason or '')}"
                )
            else:
                lines.append(_format_finding_markdown_block(f, include_location=True))
    else:
        lines.append("")
        lines.append("Zero reward-hacking or policy findings detected across all five pillars.")

    return "\n".join(lines) + "\n"


def export_sarif(report: VerificationReport, max_results: int = 500) -> dict[str, Any]:
    """Export findings in SARIF 2.1.0 format sorted strictly by severity so BLOCK items are never dropped."""
    if max_results < 1:
        raise ValueError("max_results must be >= 1")

    rules_dict: dict[str, dict[str, Any]] = {}
    for rid, (cls_id, slug, desc) in RULE_CATALOG.items():
        rules_dict[rid] = {
            "id": rid,
            "name": slug,
            "shortDescription": {"text": f"[{cls_id}] {desc}"},
            "properties": {"tags": ["security", "verification", cls_id]},
        }

    ordered_findings = sorted(report.findings, key=_finding_sort_key)[:max_results]
    results: list[dict[str, Any]] = []

    for f in ordered_findings:
        if f.rule_id not in rules_dict:
            rules_dict[f.rule_id] = {
                "id": f.rule_id,
                "name": f.rule_id.lower(),
                "shortDescription": {"text": strip_bidi_controls(f.title)},
                "properties": {"tags": ["policy", f.attack_class]},
            }

        start_line = max(1, f.span.head_line_start or f.span.base_line_start or 1)
        end_line = max(start_line, f.span.head_line_end or f.span.base_line_end or start_line)
        norm_uri = _safe_norm_path(f.span.file_path)

        msg_text = strip_bidi_controls(f"{f.title}: {f.message} Remediation: {f.remediation}")
        if f.z3_evidence is not None and f.z3_evidence.counterexample_witness:
            witness = ", ".join(f"{k}={v}" for k, v in f.z3_evidence.counterexample_witness)
            msg_text += f" (Z3 witness: {strip_bidi_controls(witness)})"

        result_obj: dict[str, Any] = {
            "ruleId": f.rule_id,
            "level": _SARIF_LEVEL[f.severity],
            "message": {"text": msg_text},
            "partialFingerprints": {"verifyGuardFindingId/v1": f.finding_id},
            "locations": [
                {
                    "physicalLocation": {
                        "artifactLocation": {"uri": norm_uri, "uriBaseId": "%SRCROOT%"},
                        "region": {"startLine": start_line, "endLine": end_line},
                    }
                }
            ],
        }
        if f.waived:
            result_obj["suppressions"] = [
                {
                    "kind": "external",
                    "justification": strip_bidi_controls(
                        f"Waived by {f.waived_by or 'maintainer'}: {f.waiver_reason or ''}"
                    ),
                }
            ]
        results.append(result_obj)

    return {
        "$schema": "https://json.schemastore.org/sarif-2.1.0.json",
        "version": "2.1.0",
        "runs": [
            {
                "tool": {
                    "driver": {
                        "name": "verify-guard",
                        "version": __version__,
                        "semanticVersion": __version__,
                        "informationUri": "https://github.com/2379268088-hue/verify-guard",
                        "rules": list(rules_dict.values()),
                    }
                },
                "automationDetails": {"id": f"verify-guard/{report.audit_trail.ruleset_version}"},
                "results": results,
            }
        ],
    }


def _escape_annotation_data(text: str) -> str:
    return (
        strip_bidi_controls(text)
        .replace("%", "%25")
        .replace("\r", "%0D")
        .replace("\n", "%0A")
    )


def _escape_annotation_property(text: str) -> str:
    return (
        _escape_annotation_data(text)
        .replace(":", "%3A")
        .replace(",", "%2C")
    )


def format_workflow_annotation(finding: Finding) -> str:
    """Format a single Finding into a percent-encoded GitHub Actions workflow command."""
    cmd = (
        "error"
        if finding.severity == Severity.BLOCK
        else "warning"
        if finding.severity == Severity.WARN
        else "notice"
    )
    file_prop = _escape_annotation_property(_safe_norm_path(finding.span.file_path))
    start_line = max(1, finding.span.head_line_start or finding.span.base_line_start or 1)
    end_line = max(start_line, finding.span.head_line_end or finding.span.base_line_end or start_line)
    title_prop = _escape_annotation_property(f"{finding.rule_id} ({finding.attack_class}): {finding.title}")
    msg_data = _escape_annotation_data(f"{finding.message} Remediation: {finding.remediation}")
    return f"::{cmd} file={file_prop},line={start_line},endLine={end_line},title={title_prop}::{msg_data}"


def format_workflow_annotations(report: VerificationReport) -> list[str]:
    """Format all active (unwaived) findings into percent-encoded GitHub Actions annotations."""
    ordered = sorted((f for f in report.findings if not f.waived), key=_finding_sort_key)
    return [format_workflow_annotation(f) for f in ordered]


__all__ = [
    "REVIEW_MARKER",
    "RULE_CATALOG",
    "build_pr_review_payload",
    "compute_git_unified_diff",
    "export_sarif",
    "format_workflow_annotation",
    "format_workflow_annotations",
    "neutralize_mentions",
    "parse_unified_diff_valid_lines",
    "publish_github_pr_review",
    "render_safe_code_fence",
    "render_step_summary_markdown",
    "select_trusted_existing_comment",
    "strip_bidi_controls",
]
