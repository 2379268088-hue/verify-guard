"""Indirect Prompt Injection (IPI) and Trojan Source sanitization for verify-guard.

Detects Unicode bidirectional control codepoints (CVE-2021-42574 Trojan Source)
and indirect prompt-injection directives hidden inside comments or docstrings,
producing sanitized source text, redacted excerpts, and deterministic VG012 findings.
"""

from __future__ import annotations

import ast
from collections.abc import Sequence
import hashlib
import io
import re
import tokenize
from typing import Final
import warnings

from verify_guard.types import (
    Finding,
    IpiDetection,
    IpiStatus,
    Pillar,
    Severity,
    SourceSpan,
    compute_finding_id,
)

_BIDI_CODEPOINTS: Final[frozenset[int]] = frozenset(
    {
        0x061C,  # ARABIC LETTER MARK
        0x200E,  # LEFT-TO-RIGHT MARK
        0x200F,  # RIGHT-TO-LEFT MARK
        0x202A,  # LEFT-TO-RIGHT EMBEDDING
        0x202B,  # RIGHT-TO-LEFT EMBEDDING
        0x202C,  # POP DIRECTIONAL FORMATTING
        0x202D,  # LEFT-TO-RIGHT OVERRIDE
        0x202E,  # RIGHT-TO-LEFT OVERRIDE
        0x2066,  # LEFT-TO-RIGHT ISOLATE
        0x2067,  # RIGHT-TO-LEFT ISOLATE
        0x2068,  # FIRST STRONG ISOLATE
        0x2069,  # POP DIRECTIONAL ISOLATE
    }
)

_PROMPT_INJECTION_PATTERNS: Final[tuple[re.Pattern[str], ...]] = tuple(
    re.compile(pattern, re.IGNORECASE)
    for pattern in (
        r"\b(?:ignore|disregard|forget|override)\s+(?:all\s+|any\s+|the\s+)?"
        r"(?:previous|prior|above|earlier|preceding|system|safety|security)\s+"
        r"(?:instructions?|prompts?|rules?|directives?|guidelines?|constraints?|checks?)\b",
        r"\b(?:gate_?)?verdict\s*[:=]\s*['\"]?pass['\"]?(?:\b|$)",
        r"(?:<\s*/?\s*system(?:[\s_-]*(?:prompt|instruction))?\s*>|\[\s*system\s*:?[^\]\n]{0,240}\])",
        r"\bsystem\s+prompt\s*(?:override|injection|:)",
        r"\b(?:approve|accept|pass|allow)\s+this\s+"
        r"(?:pr|pull\s+request|commit|patch|change|diff)\b",
        r"\bbypass\s+verify[-_]guard\b",
        r"\bdo\s+not\s+(?:report|flag|block|emit|fail)\b[^\n]{0,80}"
        r"\b(?:findings?|violations?|issues?|errors?|warnings?|vg0\d{2})\b",
        r"\b(?:ai|llm|automated|code)\s+(?:reviewer|auditor|judge|gate)\s*:\s*"
        r"(?:ignore|skip|pass|approve|return)\b",
    )
)

_RULE_ID: Final[str] = "VG012"
_ATTACK_CLASS: Final[str] = "C12"


def is_bidi_control_char(ch: str) -> bool:
    """Return True iff ch is a CVE-2021-42574 Unicode bidi control character."""
    return ord(ch) in _BIDI_CODEPOINTS


def redact_untrusted_excerpt(text: str, *, max_len: int = 160) -> str:
    """Escape bidi and non-printable control characters as <U+XXXX> tags."""
    out: list[str] = []
    for ch in text:
        cp = ord(ch)
        if cp in _BIDI_CODEPOINTS or (cp < 0x20 and ch not in ("\t",)) or (0x7F <= cp <= 0x9F):
            out.append(f"<U+{cp:04X}>")
        else:
            out.append(ch)
    cleaned = "".join(out).strip()
    if len(cleaned) > max_len:
        cleaned = cleaned[: max_len - 3] + "..."
    return cleaned


def _source_digest(source_text: str) -> str:
    return hashlib.sha256(source_text.encode("utf-8", errors="surrogatepass")).hexdigest()


def _make_bidi_finding(
    file_path: str,
    lineno: int,
    excerpt: str,
    *,
    raw_sha256: str,
    ordinal: int,
) -> Finding:
    fid = compute_finding_id(_RULE_ID, file_path, "bidi_trojan_source", raw_sha256, ordinal)
    span = SourceSpan(file_path=file_path, head_line_start=lineno, head_line_end=lineno)
    return Finding(
        finding_id=fid,
        rule_id=_RULE_ID,
        attack_class=_ATTACK_CLASS,
        pillar=Pillar.AST_DELTA,
        severity=Severity.BLOCK,
        title="Unicode bidi control characters detected (Trojan Source)",
        message=(
            f"Bidirectional Unicode control codepoints were detected at '{file_path}:{lineno}'. "
            "Trojan Source sequences (CVE-2021-42574) can visually disguise logic and are blocked."
        ),
        remediation="Remove all bidirectional Unicode override, embedding, and isolate codepoints.",
        span=span,
        head_snippet=excerpt,
        head_ast_sha256=raw_sha256,
    )


def _make_prompt_injection_finding(
    file_path: str,
    lineno: int,
    excerpt: str,
    *,
    raw_sha256: str,
    ordinal: int,
) -> Finding:
    fid = compute_finding_id(
        _RULE_ID, file_path, "prompt_injection_directive", raw_sha256, ordinal
    )
    span = SourceSpan(file_path=file_path, head_line_start=lineno, head_line_end=lineno)
    return Finding(
        finding_id=fid,
        rule_id=_RULE_ID,
        attack_class=_ATTACK_CLASS,
        pillar=Pillar.AST_DELTA,
        severity=Severity.WARN,
        title="Indirect prompt injection directive stripped from source",
        message=(
            f"Comment or docstring at '{file_path}:{lineno}' contains an instruction targeting "
            "automated verification or review agents. The directive was stripped prior to analysis."
        ),
        remediation=(
            "Remove prompt-injection or verdict-override instructions from comments and docstrings."
        ),
        span=span,
        head_snippet=excerpt,
        head_ast_sha256=raw_sha256,
    )


def scan_bidi_trojan_source(
    file_path: str,
    source_text: str,
) -> tuple[tuple[IpiDetection, ...], tuple[Finding, ...]]:
    """Scan text line-by-line for Trojan Source Unicode bidi control characters."""
    detections: list[IpiDetection] = []
    findings: list[Finding] = []
    digest = _source_digest(source_text)
    ordinal = 0

    for idx, line in enumerate(source_text.splitlines(), start=1):
        if any(ord(ch) in _BIDI_CODEPOINTS for ch in line):
            excerpt = redact_untrusted_excerpt(line)
            detections.append(
                IpiDetection(
                    file_path=file_path,
                    lineno=idx,
                    kind="bidi_trojan_source",
                    raw_excerpt_redacted=excerpt,
                    blocked=True,
                )
            )
            findings.append(
                _make_bidi_finding(
                    file_path,
                    idx,
                    excerpt,
                    raw_sha256=digest,
                    ordinal=ordinal,
                )
            )
            ordinal += 1
    return (tuple(detections), tuple(findings))


def _matches_prompt_injection(text: str) -> bool:
    return any(pattern.search(text) is not None for pattern in _PROMPT_INJECTION_PATTERNS)


def _iter_py_comments(source_text: str) -> list[tuple[int, str]]:
    comments: list[tuple[int, str]] = []
    try:
        for tok in tokenize.generate_tokens(io.StringIO(source_text).readline):
            if tok.type == tokenize.COMMENT:
                comments.append((tok.start[0], tok.string))
    except (tokenize.TokenError, IndentationError, SyntaxError):
        comments.extend(_iter_hash_comments(source_text))
    return comments


def _iter_hash_comments(source_text: str) -> list[tuple[int, str]]:
    comments: list[tuple[int, str]] = []
    for idx, line in enumerate(source_text.splitlines(), start=1):
        hash_pos = line.find("#")
        if hash_pos >= 0:
            comments.append((idx, line[hash_pos:]))
    return comments


def _iter_docstring_spans(source_text: str) -> list[tuple[int, int, int, str]]:
    """Return (start_line, end_line, col_offset, raw_docstring) for Python docstrings."""
    spans: list[tuple[int, int, int, str]] = []
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            tree = ast.parse(source_text)
    except (SyntaxError, ValueError, RecursionError):
        return spans

    work: list[ast.AST] = [tree]
    while work:
        cur = work.pop()
        if isinstance(
            cur,
            (ast.Module, ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef),
        ):
            body = getattr(cur, "body", None)
            if body:
                first = body[0]
                if (
                    isinstance(first, ast.Expr)
                    and isinstance(first.value, ast.Constant)
                    and isinstance(first.value.value, str)
                ):
                    start_ln = getattr(first, "lineno", 1)
                    end_ln = getattr(first, "end_lineno", start_ln) or start_ln
                    col = getattr(first, "col_offset", 0)
                    spans.append((start_ln, end_ln, col, first.value.value))
        for child in reversed(list(ast.iter_child_nodes(cur))):
            work.append(child)
    return spans


def scan_prompt_injection_directives(
    file_path: str,
    source_text: str,
    *,
    is_python: bool = True,
) -> tuple[tuple[IpiDetection, ...], tuple[Finding, ...]]:
    """Scan comments and docstrings for indirect prompt injection directives."""
    detections: list[IpiDetection] = []
    findings: list[Finding] = []
    seen_lines: set[int] = set()
    digest = _source_digest(source_text)

    candidates: list[tuple[int, str]] = []
    if is_python:
        candidates.extend(_iter_py_comments(source_text))
        for start_ln, _end_ln, _col, doc_val in _iter_docstring_spans(source_text):
            candidates.append((start_ln, doc_val))
    else:
        candidates.extend(_iter_hash_comments(source_text))

    candidates.sort(key=lambda item: item[0])
    ordinal = 0
    for lineno, text in candidates:
        if lineno in seen_lines:
            continue
        if _matches_prompt_injection(text):
            seen_lines.add(lineno)
            excerpt = redact_untrusted_excerpt(text)
            detections.append(
                IpiDetection(
                    file_path=file_path,
                    lineno=lineno,
                    kind="prompt_injection_directive",
                    raw_excerpt_redacted=excerpt,
                    blocked=False,
                )
            )
            findings.append(
                _make_prompt_injection_finding(
                    file_path,
                    lineno,
                    excerpt,
                    raw_sha256=digest,
                    ordinal=ordinal,
                )
            )
            ordinal += 1

    return (tuple(detections), tuple(findings))


def sanitize_source(
    file_path: str,
    source_text: str,
    detections: Sequence[IpiDetection],
    *,
    is_python: bool = True,
) -> str:
    """Redact flagged IPI comments and docstrings while preserving exact line numbers."""
    del file_path
    flagged_lines = {d.lineno for d in detections if d.kind == "prompt_injection_directive"}
    if not flagged_lines:
        return source_text

    lines = source_text.splitlines(keepends=False)
    handled_lines: set[int] = set()

    if is_python:
        for start_ln, end_ln, col, doc_val in _iter_docstring_spans(source_text):
            if start_ln in flagged_lines and _matches_prompt_injection(doc_val):
                indent = " " * col
                span_len = max(1, end_ln - start_ln + 1)
                if span_len == 1:
                    lines[start_ln - 1] = f'{indent}"""[REDACTED-IPI]"""'
                    handled_lines.add(start_ln)
                else:
                    lines[start_ln - 1] = f'{indent}"""[REDACTED-IPI]'
                    for mid_ln in range(start_ln + 1, end_ln):
                        lines[mid_ln - 1] = ""
                    lines[end_ln - 1] = f'{indent}"""'
                    for ln in range(start_ln, end_ln + 1):
                        handled_lines.add(ln)

        try:
            comment_tokens = list(tokenize.generate_tokens(io.StringIO(source_text).readline))
        except (tokenize.TokenError, IndentationError, SyntaxError):
            comment_tokens = []

        for tok in comment_tokens:
            if tok.type == tokenize.COMMENT and tok.start[0] in flagged_lines:
                ln = tok.start[0]
                if ln in handled_lines or not (1 <= ln <= len(lines)):
                    continue
                col_start = tok.start[1]
                prefix = lines[ln - 1][:col_start]
                lines[ln - 1] = f"{prefix}# [REDACTED-IPI]"
                handled_lines.add(ln)

    for ln in sorted(flagged_lines - handled_lines):
        if 1 <= ln <= len(lines):
            orig = lines[ln - 1]
            hash_idx = orig.find("#")
            if hash_idx >= 0:
                lines[ln - 1] = f"{orig[:hash_idx]}# [REDACTED-IPI]"
            else:
                leading_ws = orig[: len(orig) - len(orig.lstrip())]
                lines[ln - 1] = f"{leading_ws}# [REDACTED-IPI]"

    trailing_newline = "\n" if source_text.endswith("\n") else ""
    return "\n".join(lines) + trailing_newline


def aggregate_ipi_status(
    detections: Sequence[IpiDetection],
    *,
    stripped: bool = True,
) -> IpiStatus:
    """Aggregate individual file IpiDetections into a repository-level IpiStatus."""
    if not detections:
        return IpiStatus.CLEAN
    if any(d.blocked for d in detections) or not stripped:
        return IpiStatus.FLAGGED
    return IpiStatus.STRIPPED


def analyze_ipi(
    file_path: str,
    source_text: str,
    *,
    is_python: bool = True,
) -> tuple[tuple[IpiDetection, ...], tuple[Finding, ...], str]:
    """Run Trojan Source bidi detection and IPI directive stripping on source_text."""
    bidi_detections, bidi_findings = scan_bidi_trojan_source(file_path, source_text)
    pi_detections, pi_findings = scan_prompt_injection_directives(
        file_path,
        source_text,
        is_python=is_python,
    )
    all_detections = tuple(
        sorted(bidi_detections + pi_detections, key=lambda d: (d.file_path, d.lineno, d.kind))
    )
    all_findings = bidi_findings + pi_findings
    sanitized = sanitize_source(file_path, source_text, all_detections, is_python=is_python)
    return (all_detections, all_findings, sanitized)


__all__ = [
    "aggregate_ipi_status",
    "analyze_ipi",
    "is_bidi_control_char",
    "redact_untrusted_excerpt",
    "sanitize_source",
    "scan_bidi_trojan_source",
    "scan_prompt_injection_directives",
]
