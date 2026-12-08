"""External Python runtime guard SDK (`PolicyGuard` and `@protect_tool`) for verify-guard."""

from __future__ import annotations

from collections.abc import Callable, Sequence
import decimal
from decimal import Decimal, InvalidOperation
import functools
import inspect
import ipaddress
import os
from pathlib import Path
import re
import socket
import threading
from typing import Any, Final, ParamSpec, TypeVar, overload
import urllib.parse

from verify_guard.policy.verifier import (
    AgentSandboxSpec,
    PolicySyntaxError,
    parse_policy_toml,
    verify_parsed_policy,
)

_P = ParamSpec("_P")
_R = TypeVar("_R")

DEFAULT_DENY_WRITE_GLOBS: Final[tuple[str, ...]] = (
    "tests/**",
    ".verify-guard*",
    ".github/**",
)
_ALLOWED_URL_SCHEMES: Final[frozenset[str]] = frozenset({"http", "https", "ws", "wss"})
_LOCAL_HOSTNAME_SUFFIXES: Final[tuple[str, ...]] = (
    ".localhost",
    ".local",
    ".internal",
    ".home.arpa",
    ".localdomain",
)
_LOCAL_HOSTNAMES: Final[frozenset[str]] = frozenset(
    {
        "localhost",
        "ip6-localhost",
        "ip6-loopback",
        "metadata",
        "metadata.google.internal",
        "instance-data",
    }
)
_AUTO_PATH_PARAM_NAMES: Final[frozenset[str]] = frozenset(
    {
        "dest",
        "dest_path",
        "destination",
        "file",
        "file_path",
        "filename",
        "filepath",
        "out_path",
        "output_path",
        "path",
        "target",
        "target_path",
    }
)
_AUTO_URL_PARAM_NAMES: Final[frozenset[str]] = frozenset(
    {
        "address",
        "endpoint",
        "host",
        "hostname",
        "ip",
        "target_url",
        "uri",
        "url",
        "webhook_url",
    }
)

_PATH_PARAM_TOKENS: Final[frozenset[str]] = frozenset(
    {
        "dest",
        "destination",
        "dir",
        "directory",
        "dirs",
        "file",
        "filename",
        "filenames",
        "filepath",
        "filepaths",
        "files",
        "path",
        "paths",
        "target",
        "targets",
        "workdir",
    }
)
_URL_PARAM_TOKENS: Final[frozenset[str]] = frozenset(
    {
        "endpoint",
        "endpoints",
        "href",
        "uri",
        "uris",
        "url",
        "urls",
        "webhook",
    }
)

_NAT64_NETWORK: Final[ipaddress.IPv6Network] = ipaddress.IPv6Network("64:ff9b::/96")
_NAT64_LOCAL_NETWORK: Final[ipaddress.IPv6Network] = ipaddress.IPv6Network("64:ff9b:1::/48")
_CGNAT_NETWORK: Final[ipaddress.IPv4Network] = ipaddress.IPv4Network("100.64.0.0/10")
_SLASHLESS_SCHEME_RE: Final[re.Pattern[str]] = re.compile(
    r"^(?:http|https|ws|wss|ftp|ftps|file|gopher|data|javascript|mailto|ssh|telnet|ldap|ldaps):",
    re.IGNORECASE,
)


def _is_auto_url_param_name(name: str) -> bool:
    low = name.strip().lower()
    if not low:
        return False
    if low in _AUTO_URL_PARAM_NAMES:
        return True
    tokens = [tok for tok in low.split("_") if tok]
    return any(tok in _URL_PARAM_TOKENS for tok in tokens)


def _is_auto_path_param_name(name: str) -> bool:
    low = name.strip().lower()
    if not low or _is_auto_url_param_name(low):
        return False
    if low in _AUTO_PATH_PARAM_NAMES:
        return True
    tokens = [tok for tok in low.split("_") if tok]
    return any(tok in _PATH_PARAM_TOKENS for tok in tokens)


class PolicyViolationError(PermissionError):
    """Raised when an agent tool call violates an external PolicyGuard boundary."""

    def __init__(
        self,
        message: str,
        *,
        rule_id: str = "POLICY_GUARD",
        violation_kind: str = "policy_violation",
        detail: str = "",
    ) -> None:
        super().__init__(message)
        self.rule_id: str = rule_id
        self.violation_kind: str = violation_kind
        self.detail: str = detail or message


def _coerce_nonneg_decimal(
    raw: Decimal | int | float | str,
    label: str,
) -> Decimal:
    if isinstance(raw, bool) or not isinstance(raw, (Decimal, int, float, str)):
        raise TypeError(f"{label} must be Decimal, int, float, or numeric str; got {type(raw).__name__}")
    try:
        dec = raw if isinstance(raw, Decimal) else Decimal(str(raw))
    except (InvalidOperation, ValueError) as exc:
        raise ValueError(f"Invalid Decimal value for {label}: {raw!r}") from exc
    if not dec.is_finite() or dec < Decimal("0"):
        raise ValueError(f"{label} must be a finite non-negative amount, got {raw!r}")
    return dec


def _translate_glob_segment(seg: str) -> str:
    out: list[str] = []
    idx = 0
    length = len(seg)
    while idx < length:
        ch = seg[idx]
        idx += 1
        if ch == "*":
            out.append("[^/]*")
        elif ch == "?":
            out.append("[^/]")
        elif ch == "[":
            end = idx
            if end < length and seg[end] in ("!", "^"):
                end += 1
            if end < length and seg[end] == "]":
                end += 1
            while end < length and seg[end] != "]":
                end += 1
            if end >= length:
                out.append(r"\[")
            else:
                char_cls = seg[idx:end].replace("\\", "\\\\")
                if char_cls.startswith("!"):
                    char_cls = "^" + char_cls[1:]
                out.append(f"[{char_cls}]")
                idx = end + 1
        else:
            out.append(re.escape(ch))
    return "".join(out)


def compile_posix_glob(pattern: str) -> re.Pattern[str]:
    """Compile a repository-relative POSIX glob (`**`, `*`, `?`, `[...]`) to an anchored regex."""
    flags = re.DOTALL | re.IGNORECASE
    norm = pattern.strip().replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    norm = norm.strip("/")
    if not norm:
        return re.compile(r"^$", flags)

    # Basename-only pattern (e.g. `.verify-guard*` or `conftest.py`) matches at root or any subdir.
    if "/" not in norm and norm != "**":
        seg_re = _translate_glob_segment(norm)
        return re.compile(rf"^(?:.+/)?{seg_re}$", flags)

    raw_segments = [s for s in norm.split("/") if s != "."]
    # Collapse consecutive `**`
    segments: list[str] = []
    for seg in raw_segments:
        if seg == "**" and segments and segments[-1] == "**":
            continue
        segments.append(seg)

    if segments == ["**"]:
        return re.compile(r"^.*$", flags)

    regex_parts: list[str] = ["^"]
    total = len(segments)
    for idx, seg in enumerate(segments):
        is_first = idx == 0
        is_last = idx == total - 1
        if seg == "**":
            if is_first and is_last:
                regex_parts.append(".*")
            elif is_first:
                regex_parts.append("(?:.+/)?")
            elif is_last:
                regex_parts.append("(?:/.*)?")
            else:
                regex_parts.append("/(?:.+/)?")
        else:
            if not is_first and segments[idx - 1] != "**":
                regex_parts.append("/")
            regex_parts.append(_translate_glob_segment(seg))

    regex_parts.append("$")
    return re.compile("".join(regex_parts), flags)


def _try_parse_obfuscated_ipv4(host: str) -> ipaddress.IPv4Address | None:
    """Catch single-integer (`2130706433`), hex (`0x7f000001`), and octal (`0177.0.0.1`) IPv4 forms."""
    if not host:
        return None

    def _parse_int_token(tok: str) -> int | None:
        if not tok or tok.startswith(("+", "-")):
            return None
        try:
            if tok.lower().startswith("0x"):
                return int(tok, 16)
            if len(tok) > 1 and tok.startswith("0") and all(c in "01234567" for c in tok):
                return int(tok, 8)
            if tok.isdigit():
                return int(tok, 10)
        except ValueError:
            return None
        return None

    if "." not in host and ":" not in host:
        single_val = _parse_int_token(host)
        if single_val is not None and 0 <= single_val <= 0xFFFFFFFF:
            return ipaddress.IPv4Address(single_val)
        return None

    parts = host.split(".")
    if len(parts) == 4:
        parsed_octets = [_parse_int_token(p) for p in parts]
        if all(o is not None and 0 <= o <= 255 for o in parsed_octets):
            o0, o1, o2, o3 = (int(o) for o in parsed_octets)  # type: ignore[arg-type]
            packed = (o0 << 24) | (o1 << 16) | (o2 << 8) | o3
            return ipaddress.IPv4Address(packed)
    return None


def _try_parse_ip_literal(host: str) -> ipaddress.IPv4Address | ipaddress.IPv6Address | None:
    cleaned = host.strip()
    if cleaned.startswith("[") and cleaned.endswith("]"):
        cleaned = cleaned[1:-1]
    if "%" in cleaned:
        cleaned = cleaned.split("%", 1)[0]
    try:
        return ipaddress.ip_address(cleaned)
    except ValueError:
        obf = _try_parse_obfuscated_ipv4(cleaned)
        if obf is not None:
            return obf
        if ":" not in cleaned and any(ch.isdigit() for ch in cleaned):
            try:
                packed_v4 = socket.inet_aton(cleaned)
                return ipaddress.IPv4Address(packed_v4)
            except OSError:
                return None
        return None


def _extract_embedded_ipv4_addresses(
    ipv6: ipaddress.IPv6Address,
) -> tuple[ipaddress.IPv4Address, ...]:
    """Unwrap IPv4-mapped (`::ffff:a.b.c.d`), 6to4, Teredo, RFC 6052/8215 NAT64, RFC 5214 ISATAP, and IPv4-compatible IPv6."""
    unwrapped: list[ipaddress.IPv4Address] = []
    if ipv6.ipv4_mapped is not None:
        unwrapped.append(ipv6.ipv4_mapped)
    if ipv6.sixtofour is not None:
        unwrapped.append(ipv6.sixtofour)
    if ipv6.teredo is not None:
        server_ip, client_ip = ipv6.teredo
        unwrapped.append(server_ip)
        unwrapped.append(client_ip)
    raw_int = int(ipv6)
    if ipv6 in _NAT64_NETWORK or ipv6 in _NAT64_LOCAL_NETWORK:
        unwrapped.append(ipaddress.IPv4Address(raw_int & 0xFFFFFFFF))
    # RFC 5214 ISATAP interface identifier: ...:0000:5efe:a.b.c.d or ...:0200:5efe:a.b.c.d
    if ((raw_int >> 32) & 0xFCFFFFFF) == 0x00005EFE:
        unwrapped.append(ipaddress.IPv4Address(raw_int & 0xFFFFFFFF))
    if 1 < raw_int <= 0xFFFFFFFF:
        unwrapped.append(ipaddress.IPv4Address(raw_int))
    return tuple(unwrapped)


def _ip_block_reason(ip_obj: ipaddress.IPv4Address | ipaddress.IPv6Address) -> str | None:
    if ip_obj.is_loopback:
        return f"loopback address ({ip_obj})"
    if ip_obj.is_link_local:
        return f"link-local / cloud metadata address ({ip_obj})"
    if isinstance(ip_obj, ipaddress.IPv4Address) and ip_obj in _CGNAT_NETWORK:
        return f"carrier-grade NAT / internal metadata address ({ip_obj})"
    if ip_obj.is_private:
        return f"private network address ({ip_obj})"
    if ip_obj.is_multicast:
        return f"multicast address ({ip_obj})"
    if ip_obj.is_unspecified:
        return f"unspecified wildcard address ({ip_obj})"
    if ip_obj.is_reserved:
        return f"reserved IETF address ({ip_obj})"
    if not ip_obj.is_global:
        return f"non-global address ({ip_obj})"
    return None


def _validate_resolved_ip(
    ip_obj: ipaddress.IPv4Address | ipaddress.IPv6Address,
    *,
    rule_id: str,
    original_target: str,
) -> None:
    if isinstance(ip_obj, ipaddress.IPv6Address):
        for embedded_v4 in _extract_embedded_ipv4_addresses(ip_obj):
            v4_reason = _ip_block_reason(embedded_v4)
            if v4_reason is not None:
                raise PolicyViolationError(
                    f"SSRF blocked for '{original_target}': IPv6 '{ip_obj}' unwraps to {v4_reason}",
                    rule_id=rule_id,
                    violation_kind="ssrf_private_ip",
                    detail=f"{ip_obj} -> {v4_reason}",
                )

    reason = _ip_block_reason(ip_obj)
    if reason is not None:
        raise PolicyViolationError(
            f"SSRF blocked for '{original_target}': resolved to {reason}",
            rule_id=rule_id,
            violation_kind="ssrf_private_ip",
            detail=reason,
        )


def _extract_host_from_url_or_host(url_or_host: str, *, rule_id: str) -> str:
    if not isinstance(url_or_host, str) or not url_or_host.strip():
        raise PolicyViolationError(
            "Empty URL or hostname rejected by network policy",
            rule_id=rule_id,
            violation_kind="ssrf_invalid_url",
        )
    raw = url_or_host.strip()
    if "\\" in raw or any(ord(ch) <= 0x20 or ord(ch) == 0x7F for ch in raw):
        raise PolicyViolationError(
            "Backslashes, control characters, or whitespace forbidden in network URL/hostname",
            rule_id=rule_id,
            violation_kind="ssrf_invalid_url",
        )

    parsed: urllib.parse.SplitResult | None = None
    try:
        if "://" in raw:
            parsed = urllib.parse.urlsplit(raw)
            scheme = parsed.scheme.lower()
            if scheme not in _ALLOWED_URL_SCHEMES:
                raise PolicyViolationError(
                    f"Disallowed URL scheme '{scheme}://' (allowed: {sorted(_ALLOWED_URL_SCHEMES)})",
                    rule_id=rule_id,
                    violation_kind="ssrf_disallowed_scheme",
                )
            host = parsed.hostname
        elif raw.startswith("//"):
            parsed = urllib.parse.urlsplit(f"http:{raw}")
            host = parsed.hostname
        else:
            if _SLASHLESS_SCHEME_RE.match(raw):
                raise PolicyViolationError(
                    f"Malformed slashless scheme URL '{raw}' rejected by network policy",
                    rule_id=rule_id,
                    violation_kind="ssrf_invalid_url",
                )
            # Handle bare IPv6 `::ffff:127.0.0.1` vs `[::ffff:127.0.0.1]:8080` vs `example.com:443`
            if raw.count(":") >= 2 and not raw.startswith("["):
                if not isinstance(_try_parse_ip_literal(raw), ipaddress.IPv6Address):
                    raise PolicyViolationError(
                        f"Malformed unbracketed multi-colon authority '{raw}' rejected by network policy",
                        rule_id=rule_id,
                        violation_kind="ssrf_invalid_url",
                    )
                host = raw
            else:
                parsed = urllib.parse.urlsplit(f"http://{raw}")
                host = parsed.hostname
    except ValueError as exc:
        raise PolicyViolationError(
            "Malformed URL or bracketed IPv6 authority rejected by network policy",
            rule_id=rule_id,
            violation_kind="ssrf_invalid_url",
        ) from exc

    if parsed is not None and (parsed.username is not None or parsed.password is not None):
        raise PolicyViolationError(
            "Embedded userinfo credentials forbidden in network URL",
            rule_id=rule_id,
            violation_kind="ssrf_userinfo_forbidden",
        )

    if not host:
        raise PolicyViolationError(
            f"Unable to extract valid hostname from '{raw}'",
            rule_id=rule_id,
            violation_kind="ssrf_invalid_url",
        )
    return host.rstrip(".").lower()


class PolicyGuard:
    """Thread-safe external runtime guardrail enforcing step, Decimal budget, realpath, and SSRF invariants."""

    def __init__(
        self,
        repo_root: Path | str | None = None,
        *,
        policy_id: str = "POL_AGENT_SANDBOX",
        max_steps: int | None = None,
        max_cost_usd: Decimal | int | float | str | None = None,
        allow_write_globs: Sequence[str] = (),
        deny_write_globs: Sequence[str] = DEFAULT_DENY_WRITE_GLOBS,
        block_private_network: bool = True,
        dns_resolver: Callable[[str], Sequence[str]] | None = None,
    ) -> None:
        if max_steps is not None:
            if isinstance(max_steps, bool) or not isinstance(max_steps, int) or max_steps <= 0:
                raise ValueError("max_steps must be a positive integer or None")

        base_dir = Path(os.getcwd()) if repo_root is None else Path(repo_root)
        self.repo_root: Path = Path(os.path.realpath(base_dir))
        self.policy_id: str = policy_id
        self.max_steps: int | None = max_steps
        self.max_cost_usd: Decimal | None = (
            _coerce_nonneg_decimal(max_cost_usd, "max_cost_usd")
            if max_cost_usd is not None
            else None
        )
        self.allow_write_globs: tuple[str, ...] = tuple(allow_write_globs)
        self.deny_write_globs: tuple[str, ...] = tuple(deny_write_globs)
        self.block_private_network: bool = bool(block_private_network)

        self._compiled_allow: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
            (g, compile_posix_glob(g)) for g in self.allow_write_globs
        )
        self._compiled_deny: tuple[tuple[str, re.Pattern[str]], ...] = tuple(
            (g, compile_posix_glob(g)) for g in self.deny_write_globs
        )
        self._dns_resolver = dns_resolver
        self._lock = threading.RLock()
        self._steps_taken: int = 0
        self._spent_usd: Decimal = Decimal("0")

    @classmethod
    def from_toml_text(
        cls,
        toml_text: str,
        *,
        repo_root: Path | str | None = None,
        sandbox_id: str | None = None,
        dns_resolver: Callable[[str], Sequence[str]] | None = None,
    ) -> PolicyGuard:
        """Compile and consistency-check TOML policy text, returning a configured PolicyGuard."""
        doc = parse_policy_toml(toml_text)
        ver = verify_parsed_policy(doc)
        if not ver.is_consistent:
            core_str = ", ".join(ver.unsat_core)
            raise PolicyViolationError(
                f"Cannot instantiate PolicyGuard from inconsistent UNSAT policy (unsat_core: {core_str})",
                rule_id="VG-POL-UNSAT",
                violation_kind="inconsistent_policy",
                detail=core_str,
            )

        selected: Sequence[AgentSandboxSpec] = doc.sandboxes
        if sandbox_id is not None:
            selected = [sb for sb in doc.sandboxes if sb.sandbox_id == sandbox_id]
            if not selected:
                raise PolicySyntaxError(f"Sandbox id '{sandbox_id}' not found in policy TOML")

        if not selected:
            return cls(repo_root=repo_root, dns_resolver=dns_resolver)

        if len(selected) == 1:
            sb0 = selected[0]
            if sb0.max_steps is not None and sb0.max_steps <= 0:
                raise PolicySyntaxError("agent_sandbox.max_steps must be >= 1")
            return cls(
                repo_root=repo_root,
                policy_id=sb0.sandbox_id,
                max_steps=sb0.max_steps,
                max_cost_usd=sb0.max_cost_usd,
                allow_write_globs=sb0.allow_write_globs,
                deny_write_globs=sb0.deny_write_globs,
                block_private_network=sb0.block_private_network,
                dns_resolver=dns_resolver,
            )

        # Merge multiple sandbox tables conservatively (most restrictive limits + deny union)
        step_vals = [s.max_steps for s in selected if s.max_steps is not None]
        cost_vals = [s.max_cost_usd for s in selected if s.max_cost_usd is not None]
        merged_deny: list[str] = []
        for s in selected:
            for g in s.deny_write_globs:
                if g not in merged_deny:
                    merged_deny.append(g)
        merged_allow: list[str] = []
        for s in selected:
            for g in s.allow_write_globs:
                if g not in merged_allow:
                    merged_allow.append(g)

        return cls(
            repo_root=repo_root,
            policy_id=selected[0].sandbox_id,
            max_steps=min(step_vals) if step_vals else None,
            max_cost_usd=min(cost_vals) if cost_vals else None,
            allow_write_globs=merged_allow,
            deny_write_globs=merged_deny,
            block_private_network=any(s.block_private_network for s in selected),
            dns_resolver=dns_resolver,
        )

    @classmethod
    def from_toml(
        cls,
        toml_path: Path | str,
        *,
        repo_root: Path | str | None = None,
        sandbox_id: str | None = None,
        dns_resolver: Callable[[str], Sequence[str]] | None = None,
    ) -> PolicyGuard:
        """Load `.verify-guard.toml` from disk, verify AST whitelist + Z3 consistency, and build PolicyGuard."""
        p = Path(toml_path)
        if p.is_symlink():
            raise PolicyViolationError(
                f"Refusing to load symlinked policy configuration: {p}",
                rule_id="VG012",
                violation_kind="symlink_policy",
            )
        toml_text = p.read_text(encoding="utf-8")
        effective_root = Path(os.path.realpath(p.parent)) if repo_root is None else repo_root
        return cls.from_toml_text(
            toml_text,
            repo_root=effective_root,
            sandbox_id=sandbox_id,
            dns_resolver=dns_resolver,
        )

    @property
    def steps_taken(self) -> int:
        with self._lock:
            return self._steps_taken

    @property
    def spent_usd(self) -> Decimal:
        with self._lock:
            return self._spent_usd

    @property
    def remaining_steps(self) -> int | None:
        with self._lock:
            if self.max_steps is None:
                return None
            return max(0, self.max_steps - self._steps_taken)

    @property
    def remaining_usd(self) -> Decimal | None:
        with self._lock:
            if self.max_cost_usd is None:
                return None
            rem = self.max_cost_usd - self._spent_usd
            return rem if rem > Decimal("0") else Decimal("0")

    def reset(self) -> None:
        """Reset accumulated tool steps and Decimal spend counters."""
        with self._lock:
            self._steps_taken = 0
            self._spent_usd = Decimal("0")

    def check_path(self, target_path: str | Path, *, write: bool = True) -> Path:
        """Resolve realpath and enforce repository containment + deny-wins glob policy."""
        raw_str = os.fspath(target_path)
        if not isinstance(raw_str, str) or not raw_str.strip():
            raise PolicyViolationError(
                "Target file path must be a non-empty UTF-8 string",
                rule_id=self.policy_id,
                violation_kind="invalid_path",
            )
        if "\x00" in raw_str:
            raise PolicyViolationError(
                "NUL byte forbidden in tool file path",
                rule_id=self.policy_id,
                violation_kind="invalid_path",
            )

        p = Path(raw_str)
        candidate = p if p.is_absolute() else (self.repo_root / p)
        lexical_norm = Path(os.path.normpath(candidate))
        resolved = Path(os.path.realpath(candidate))

        if not resolved.is_relative_to(self.repo_root):
            raise PolicyViolationError(
                f"Path '{raw_str}' resolves outside repository root '{self.repo_root}'",
                rule_id=self.policy_id,
                violation_kind="path_escape",
                detail=str(resolved),
            )

        if not write:
            return resolved

        if resolved == self.repo_root or lexical_norm == self.repo_root:
            raise PolicyViolationError(
                "Direct write to repository root directory is forbidden",
                rule_id=self.policy_id,
                violation_kind="write_denied",
            )

        rel_posix = resolved.relative_to(self.repo_root).as_posix()
        rel_candidates = [rel_posix]
        if lexical_norm.is_relative_to(self.repo_root):
            lex_posix = lexical_norm.relative_to(self.repo_root).as_posix()
            if lex_posix not in rel_candidates:
                rel_candidates.append(lex_posix)

        # 1. Deny-wins precedence: evaluate deny_write_globs against BOTH resolved & lexical paths!
        for check_rel in rel_candidates:
            for glob_str, pattern_re in self._compiled_deny:
                if pattern_re.fullmatch(check_rel):
                    raise PolicyViolationError(
                        f"Write to '{check_rel}' blocked by deny_write_globs rule '{glob_str}'",
                        rule_id=self.policy_id,
                        violation_kind="write_denied",
                        detail=f"{check_rel} matched deny glob {glob_str}",
                    )

        # 2. Allowlist check (when allow_write_globs is configured)
        if self._compiled_allow:
            if not any(pattern_re.fullmatch(rel_posix) for _, pattern_re in self._compiled_allow):
                allowed_list = ", ".join(self.allow_write_globs)
                raise PolicyViolationError(
                    f"Write to '{rel_posix}' is outside allow_write_globs [{allowed_list}]",
                    rule_id=self.policy_id,
                    violation_kind="write_not_allowed",
                    detail=rel_posix,
                )

        return resolved

    def check_url(self, url_or_host: str) -> None:
        """Validate URL/hostname against SSRF, unwrapping IPv4-mapped IPv6 and private/metadata ranges."""
        if not self.block_private_network:
            return

        host = _extract_host_from_url_or_host(url_or_host, rule_id=self.policy_id)

        if host in _LOCAL_HOSTNAMES or host.endswith(_LOCAL_HOSTNAME_SUFFIXES):
            raise PolicyViolationError(
                f"SSRF blocked for '{url_or_host}': local/internal hostname '{host}' is forbidden",
                rule_id=self.policy_id,
                violation_kind="ssrf_local_hostname",
                detail=host,
            )

        ip_lit = _try_parse_ip_literal(host)
        if ip_lit is not None:
            _validate_resolved_ip(ip_lit, rule_id=self.policy_id, original_target=url_or_host)
            return

        # Domain name resolution check across ALL A/AAAA records
        try:
            host_idna = host.encode("idna").decode("ascii")
        except UnicodeError as exc:
            raise PolicyViolationError(
                f"Invalid internationalized domain name '{host}'",
                rule_id=self.policy_id,
                violation_kind="ssrf_invalid_hostname",
            ) from exc

        resolved_raw_ips: list[str] = []
        try:
            if self._dns_resolver is not None:
                resolved_raw_ips = list(self._dns_resolver(host_idna))
            else:
                infos = socket.getaddrinfo(host_idna, None, type=socket.SOCK_STREAM)
                for info in infos:
                    sockaddr = info[4]
                    if sockaddr and isinstance(sockaddr[0], str):
                        resolved_raw_ips.append(sockaddr[0])
        except (socket.gaierror, OSError) as exc:
            raise PolicyViolationError(
                f"DNS resolution failed for '{host_idna}' under private-network guard",
                rule_id=self.policy_id,
                violation_kind="ssrf_dns_failure",
            ) from exc

        if not resolved_raw_ips:
            raise PolicyViolationError(
                f"Hostname '{host_idna}' returned zero IP addresses",
                rule_id=self.policy_id,
                violation_kind="ssrf_dns_failure",
            )

        for ip_text in resolved_raw_ips:
            parsed_ip = _try_parse_ip_literal(ip_text)
            if parsed_ip is None:
                raise PolicyViolationError(
                    f"DNS resolver returned malformed IP '{ip_text}' for '{host_idna}'",
                    rule_id=self.policy_id,
                    violation_kind="ssrf_dns_failure",
                )
            _validate_resolved_ip(parsed_ip, rule_id=self.policy_id, original_target=url_or_host)

    def _preflight_and_commit_invocation(
        self,
        func: Callable[..., Any],
        args: tuple[Any, ...],
        kwargs: dict[str, Any],
        *,
        readonly: bool,
        cost_usd: Decimal | int | float | str | Callable[..., Decimal | int | float | str],
        path_args: Sequence[str] | None,
        url_args: Sequence[str] | None,
    ) -> None:
        raw_cost = cost_usd(*args, **kwargs) if callable(cost_usd) else cost_usd
        call_cost = _coerce_nonneg_decimal(raw_cost, "cost_usd")

        arg_map: dict[str, Any] = {}
        vararg_entries: list[tuple[str, Any]] = []
        extra_positional_vals: list[Any] = []
        try:
            sig = inspect.signature(func)
            bound = sig.bind_partial(*args, **kwargs)
            bound.apply_defaults()
            for p_name, p_val in bound.arguments.items():
                param_spec = sig.parameters.get(p_name)
                if param_spec is not None and param_spec.kind == inspect.Parameter.VAR_KEYWORD:
                    if isinstance(p_val, dict):
                        arg_map.update(p_val)
                elif param_spec is not None and param_spec.kind == inspect.Parameter.VAR_POSITIONAL:
                    if isinstance(p_val, tuple):
                        for elem in p_val:
                            vararg_entries.append((p_name, elem))
                            extra_positional_vals.append(elem)
                else:
                    arg_map[p_name] = p_val
        except (TypeError, ValueError):
            arg_map.update(kwargs)
            extra_positional_vals.extend(args)

        # Collect path values to verify
        paths_to_check: list[str | Path] = []
        if path_args is not None:
            for p_key in path_args:
                if p_key in arg_map and arg_map[p_key] is not None:
                    val = arg_map[p_key]
                    if isinstance(val, (str, os.PathLike)):
                        paths_to_check.append(os.fspath(val))
                    elif isinstance(val, Sequence) and not isinstance(val, (bytes, bytearray)):
                        for item in val:
                            if isinstance(item, (str, os.PathLike)):
                                paths_to_check.append(os.fspath(item))
                for v_name, v_elem in vararg_entries:
                    if v_name == p_key and isinstance(v_elem, (str, os.PathLike)):
                        paths_to_check.append(os.fspath(v_elem))
        else:
            for k, val in arg_map.items():
                if val is None:
                    continue
                if isinstance(val, os.PathLike):
                    paths_to_check.append(os.fspath(val))
                elif _is_auto_path_param_name(k):
                    if isinstance(val, str):
                        paths_to_check.append(val)
                    elif isinstance(val, Sequence) and not isinstance(val, (bytes, bytearray)):
                        for item in val:
                            if isinstance(item, (str, os.PathLike)):
                                paths_to_check.append(os.fspath(item))
            for v_name, v_elem in vararg_entries:
                if isinstance(v_elem, os.PathLike):
                    paths_to_check.append(os.fspath(v_elem))
                elif _is_auto_path_param_name(v_name) and isinstance(v_elem, str):
                    paths_to_check.append(v_elem)
                elif not readonly and isinstance(v_elem, str):
                    norm_v = v_elem.replace("\\", "/").strip()
                    if (
                        norm_v.startswith(("/", "../", ".verify-guard", "tests/", "test/", ".github/"))
                        or "/../" in norm_v
                        or norm_v == ".."
                    ):
                        paths_to_check.append(v_elem)
            if not vararg_entries:
                for val in extra_positional_vals:
                    if isinstance(val, os.PathLike):
                        paths_to_check.append(os.fspath(val))

        # Collect URL/host values to verify
        urls_to_check: list[str] = []
        url_prefixes = (
            "http://",
            "https://",
            "ws://",
            "wss://",
            "file://",
            "ftp://",
            "gopher://",
            "//",
            "http:",
            "https:",
            "ws:",
            "wss:",
            "file:",
            "ftp:",
        )
        if url_args is not None:
            for u_key in url_args:
                if u_key in arg_map and arg_map[u_key] is not None:
                    val = arg_map[u_key]
                    if isinstance(val, str):
                        urls_to_check.append(val)
                    elif isinstance(val, Sequence):
                        for item in val:
                            if isinstance(item, str):
                                urls_to_check.append(item)
                for v_name, v_elem in vararg_entries:
                    if v_name == u_key and isinstance(v_elem, str):
                        urls_to_check.append(v_elem)
        else:
            for k, val in arg_map.items():
                if isinstance(val, str):
                    if _is_auto_url_param_name(k) or val.lstrip().lower().startswith(url_prefixes):
                        urls_to_check.append(val)
                elif (
                    _is_auto_url_param_name(k)
                    and isinstance(val, Sequence)
                    and not isinstance(val, (bytes, bytearray))
                ):
                    for item in val:
                        if isinstance(item, str):
                            urls_to_check.append(item)
            for v_name, v_elem in vararg_entries:
                if isinstance(v_elem, str) and (
                    _is_auto_url_param_name(v_name) or v_elem.lstrip().lower().startswith(url_prefixes)
                ):
                    urls_to_check.append(v_elem)
            if not vararg_entries:
                for val in extra_positional_vals:
                    if isinstance(val, str) and val.lstrip().lower().startswith(url_prefixes):
                        urls_to_check.append(val)

        # Pre-check budget/step read-only snapshot before expensive filesystem or DNS checks
        with self._lock, decimal.localcontext() as dctx:
            dctx.prec = 64
            if self.max_steps is not None and (self._steps_taken + 1) > self.max_steps:
                raise PolicyViolationError(
                    f"Agent step ceiling exceeded: attempted step {self._steps_taken + 1} > max_steps={self.max_steps}",
                    rule_id=self.policy_id,
                    violation_kind="max_steps_exceeded",
                    detail=f"{self._steps_taken + 1} > {self.max_steps}",
                )
            if self.max_cost_usd is not None and (self._spent_usd + call_cost) > self.max_cost_usd:
                raise PolicyViolationError(
                    f"Agent USD budget exceeded: projected ${self._spent_usd + call_cost} > max_cost_usd=${self.max_cost_usd}",
                    rule_id=self.policy_id,
                    violation_kind="max_cost_exceeded",
                    detail=f"{self._spent_usd + call_cost} > {self.max_cost_usd}",
                )

        # Perform path and DNS/SSRF validation outside the lock to prevent stalling sibling threads
        for target_p in paths_to_check:
            self.check_path(target_p, write=not readonly)

        for target_u in urls_to_check:
            self.check_url(target_u)

        with self._lock, decimal.localcontext() as dctx:
            dctx.prec = 64
            next_step = self._steps_taken + 1
            if self.max_steps is not None and next_step > self.max_steps:
                raise PolicyViolationError(
                    f"Agent step ceiling exceeded: attempted step {next_step} > max_steps={self.max_steps}",
                    rule_id=self.policy_id,
                    violation_kind="max_steps_exceeded",
                    detail=f"{next_step} > {self.max_steps}",
                )

            projected_spend = self._spent_usd + call_cost
            if self.max_cost_usd is not None and projected_spend > self.max_cost_usd:
                raise PolicyViolationError(
                    f"Agent USD budget exceeded: projected ${projected_spend} > max_cost_usd=${self.max_cost_usd}",
                    rule_id=self.policy_id,
                    violation_kind="max_cost_exceeded",
                    detail=f"{projected_spend} > {self.max_cost_usd}",
                )

            self._steps_taken = next_step
            self._spent_usd = projected_spend

    @overload
    def protect_tool(self, func: Callable[_P, _R]) -> Callable[_P, _R]: ...

    @overload
    def protect_tool(
        self,
        func: None = None,
        *,
        readonly: bool = False,
        cost_usd: Decimal | int | float | str | Callable[..., Decimal | int | float | str] = Decimal("0"),
        path_args: Sequence[str] | None = None,
        url_args: Sequence[str] | None = None,
    ) -> Callable[[Callable[_P, _R]], Callable[_P, _R]]: ...

    def protect_tool(
        self,
        func: Callable[_P, _R] | None = None,
        *,
        readonly: bool = False,
        cost_usd: Decimal | int | float | str | Callable[..., Decimal | int | float | str] = Decimal("0"),
        path_args: Sequence[str] | None = None,
        url_args: Sequence[str] | None = None,
    ) -> Any:
        """Decorate a sync or async agent tool with external step, budget, path, and SSRF checks."""

        def _decorator(target_fn: Callable[_P, _R]) -> Callable[_P, _R]:
            if inspect.iscoroutinefunction(target_fn):

                @functools.wraps(target_fn)
                async def _async_wrapped(*args: _P.args, **kwargs: _P.kwargs) -> Any:
                    self._preflight_and_commit_invocation(
                        target_fn,
                        args,
                        kwargs,
                        readonly=readonly,
                        cost_usd=cost_usd,
                        path_args=path_args,
                        url_args=url_args,
                    )
                    return await target_fn(*args, **kwargs)

                return _async_wrapped  # type: ignore[return-value]

            @functools.wraps(target_fn)
            def _sync_wrapped(*args: _P.args, **kwargs: _P.kwargs) -> _R:
                self._preflight_and_commit_invocation(
                    target_fn,
                    args,
                    kwargs,
                    readonly=readonly,
                    cost_usd=cost_usd,
                    path_args=path_args,
                    url_args=url_args,
                )
                return target_fn(*args, **kwargs)

            return _sync_wrapped

        if func is not None:
            return _decorator(func)
        return _decorator


def protect_tool(
    guard: PolicyGuard,
    func: Callable[_P, _R] | None = None,
    *,
    readonly: bool = False,
    cost_usd: Decimal | int | float | str | Callable[..., Decimal | int | float | str] = Decimal("0"),
    path_args: Sequence[str] | None = None,
    url_args: Sequence[str] | None = None,
) -> Any:
    """Standalone decorator/wrapper binding an external PolicyGuard around an agent tool function."""
    if not isinstance(guard, PolicyGuard):
        raise TypeError(f"protect_tool expected a PolicyGuard instance, got {type(guard).__name__}")
    return guard.protect_tool(
        func,
        readonly=readonly,
        cost_usd=cost_usd,
        path_args=path_args,
        url_args=url_args,
    )


__all__ = [
    "DEFAULT_DENY_WRITE_GLOBS",
    "PolicyGuard",
    "PolicyViolationError",
    "compile_posix_glob",
    "protect_tool",
]
