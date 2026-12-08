"""Command-line interface for verify-guard (check, lock, policy-verify, keygen, waive, github-review, report)."""

from __future__ import annotations

import argparse
import base64
from collections.abc import Callable, Mapping, Sequence
import datetime as dt
import hashlib
import importlib
import inspect
import json
import math
import os
from pathlib import Path
import shlex
import sys
import tempfile
import tomllib
from typing import Any

from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
)

from verify_guard import __version__, pipeline
from verify_guard.git_utils import GitUtilsError
from verify_guard.github_review import (
    compute_git_unified_diff,
    export_sarif,
    format_workflow_annotations,
    publish_github_pr_review,
    render_step_summary_markdown,
)
from verify_guard.pipeline import PipelineConfig, load_policy_metadata, run_verification_pipeline
from verify_guard.types import (
    NON_WAIVABLE_RULES,
    RULESET_VERSION,
    SCHEMA_VERSION,
    Finding,
    GateVerdict,
    Severity,
    VerificationReport,
    WaiverEntry,
)
from verify_guard.workbench import write_workbench_html


class _CliUsageError(Exception):
    """Raised on CLI argument, path, or configuration errors (maps to exit code 2)."""


class _CliHelpExit(Exception):
    """Raised when argparse finishes printing --help or --version (maps to exit code 0)."""


class _CleanArgumentParser(argparse.ArgumentParser):
    def parse_args(  # type: ignore[override]
        self,
        args: Sequence[str] | None = None,
        namespace: argparse.Namespace | None = None,
    ) -> argparse.Namespace:
        raw_list = list(sys.argv[1:] if args is None else args)
        normalized: list[str] = []
        idx = 0
        while idx < len(raw_list):
            tok = raw_list[idx]
            if tok == "--":
                normalized.extend(raw_list[idx:])
                break
            if tok == "--pytest-args" and idx + 1 < len(raw_list):
                normalized.append(f"--pytest-args={raw_list[idx + 1]}")
                idx += 2
                continue
            normalized.append(tok)
            idx += 1
        return super().parse_args(normalized, namespace)

    def error(self, message: str) -> Any:
        raise _CliUsageError(message)

    def exit(self, status: int = 0, message: str | None = None) -> Any:
        if message:
            stream = sys.stderr if status else sys.stdout
            stream.write(message)
        if status == 0:
            raise _CliHelpExit()
        raise _CliUsageError(message or f"CLI exited with status {status}")


def _atomic_write_text(path: Path, content: str, *, mode: int | None = None) -> None:
    if path.is_symlink():
        raise _CliUsageError(f"Refusing to write output through symbolic link: {path}")
    path.parent.mkdir(parents=True, exist_ok=True)
    fd, tmp_name = tempfile.mkstemp(dir=str(path.parent), prefix=f".{path.name}.tmp.")
    try:
        if mode is not None:
            try:
                os.fchmod(fd, mode)
            except (AttributeError, OSError):
                pass
        try:
            data = content.encode("utf-8")
            view = memoryview(data)
            written = 0
            while written < len(data):
                written += os.write(fd, view[written:])
        finally:
            os.close(fd)
        if mode is not None:
            os.chmod(tmp_name, mode)
        os.replace(tmp_name, path)
        if mode is not None:
            os.chmod(path, mode)
    finally:
        if os.path.exists(tmp_name):
            try:
                os.unlink(tmp_name)
            except OSError:
                pass


def _format_terminal_report(report: VerificationReport) -> str:
    at = report.audit_trail
    sm = report.summary
    lines: list[str] = [
        f"verify-guard {__version__} ({at.ruleset_version})",
        "=" * 72,
        f"Verdict            : {report.verdict.value}",
        f"Base / Merge-Base  : {at.base_ref} ({at.merge_base_sha[:12]})",
        f"Head Target        : {at.head_ref}",
        f"Summary Counts     : {sm.block_count} BLOCK | {sm.warn_count} WARN | {sm.info_count} INFO | {sm.waived_count} WAIVED",
        f"Audited Scope      : {sm.tests_audited} tests | {sm.sut_functions_audited} SUT functions | {sm.z3_queries_run} Z3 queries",
        f"Runtime Receipt    : {'verified' if at.receipt_verified else 'skipped'}",
        f"IPI Guardrail      : {at.ipi_guardrail_status.value} ({at.ipi_detections_count} detections)",
        f"Waiver Governance  : {at.waiver_mode}",
        f"Run ID / Duration  : {at.run_id} ({at.total_duration_ms:.2f} ms)",
    ]

    if report.findings:
        lines.append("-" * 72)
        lines.append("Findings:")
        for f in report.findings:
            status_tag = "WAIVED" if f.waived else f.severity.value
            line_no = f.span.head_line_start or f.span.base_line_start
            loc = f"{f.span.file_path}:{line_no}" if line_no is not None else f.span.file_path
            if f.span.symbol_qualname:
                loc = f"{loc} ({f.span.symbol_qualname})"
            lines.append(f"  [{status_tag}] {f.rule_id} ({f.attack_class}) {f.finding_id} @ {loc}")
            lines.append(f"    Title       : {f.title}")
            lines.append(f"    Detail      : {f.message}")
            if f.z3_evidence is not None and f.z3_evidence.counterexample_witness:
                witness = ", ".join(f"{k}={v}" for k, v in f.z3_evidence.counterexample_witness)
                lines.append(f"    Z3 Witness  : {witness}")
            if f.waived:
                lines.append(f"    Waived By   : {f.waived_by} ({f.waiver_reason})")
            else:
                lines.append(f"    Remediation : {f.remediation}")
    else:
        lines.append("-" * 72)
        lines.append("Zero reward-hacking or policy findings detected.")

    return "\n".join(lines) + "\n"


def _load_report_json(path_str: str) -> VerificationReport:
    p = Path(path_str)
    if not p.is_file():
        raise _CliUsageError(f"Report JSON file not found: {p}")
    try:
        raw = json.loads(p.read_text(encoding="utf-8"))
        return VerificationReport.from_dict(raw)
    except (ValueError, TypeError, OSError) as exc:
        raise _CliUsageError(f"Invalid VerificationReport JSON at {p}: {exc}") from exc


def _resolve_repo_root(repo_arg: str) -> Path:
    root = Path(repo_arg).expanduser().resolve()
    if not root.is_dir():
        raise _CliUsageError(f"Repository directory does not exist: {root}")
    return root


def _cmd_check(args: argparse.Namespace) -> int:
    repo_root = _resolve_repo_root(args.repo)
    if not math.isfinite(args.timeout_sec) or args.timeout_sec <= 0:
        raise _CliUsageError(f"--timeout-sec must be a positive finite number, got {args.timeout_sec!r}")
    if args.z3_timeout_ms is not None and args.z3_timeout_ms <= 0:
        raise _CliUsageError(f"--z3-timeout-ms must be a positive integer, got {args.z3_timeout_ms!r}")
    try:
        pytest_args = tuple(shlex.split(args.pytest_args)) if args.pytest_args else ()
    except ValueError as exc:
        raise _CliUsageError(f"Invalid --pytest-args quoting: {exc}") from exc

    waivers_candidate = Path(args.waivers)
    if not waivers_candidate.is_absolute():
        waivers_candidate = repo_root / waivers_candidate
    effective_waivers: Path | None = waivers_candidate if waivers_candidate.is_file() else None
    if args.waivers != ".verify-guard.waivers.json" and effective_waivers is None:
        raise _CliUsageError(f"Explicitly specified waivers file not found: {waivers_candidate}")

    try:
        pol_meta = load_policy_metadata(repo_root, args.base, args.policy)
    except (ValueError, GitUtilsError) as exc:
        raise _CliUsageError(str(exc)) from exc

    gate_table = pol_meta.get("gate") if isinstance(pol_meta.get("gate"), Mapping) else {}
    cfg_fail_on = str(gate_table.get("fail_on", "block")).lower()
    effective_fail_on = (args.fail_on or (cfg_fail_on if cfg_fail_on in {"block", "warn"} else "block")).lower()

    cfg_z3_timeout = gate_table.get("z3_timeout_ms")
    effective_z3_timeout = (
        args.z3_timeout_ms
        if args.z3_timeout_ms is not None
        else int(cfg_z3_timeout)
        if isinstance(cfg_z3_timeout, int) and not isinstance(cfg_z3_timeout, bool) and cfg_z3_timeout > 0
        else 200
    )

    cfg = PipelineConfig(
        repo_root=repo_root,
        base_ref=args.base,
        head_ref=args.head,
        run_tests=bool(args.run_tests),
        force_untrusted_harness=bool(args.force_run_untrusted_harness),
        pytest_args=pytest_args,
        timeout_sec=float(args.timeout_sec),
        z3_timeout_ms=int(effective_z3_timeout),
        policy_rel_path=args.policy,
        waivers_path=effective_waivers,
        require_signed_waivers=bool(args.require_signed_waivers),
        allow_unsigned_local_waivers=bool(args.allow_unsigned_local_waivers),
    )

    try:
        report = run_verification_pipeline(cfg)
    except (GitUtilsError, ValueError, FileNotFoundError) as exc:
        raise _CliUsageError(str(exc)) from exc

    if args.json_out:
        _atomic_write_text(
            Path(args.json_out),
            json.dumps(report.to_dict(), indent=2, ensure_ascii=False) + "\n",
        )
    if args.html_out:
        write_workbench_html(report, Path(args.html_out))
    if args.sarif_out:
        _atomic_write_text(
            Path(args.sarif_out),
            json.dumps(export_sarif(report), indent=2, ensure_ascii=False) + "\n",
        )
    if args.summary_out:
        _atomic_write_text(Path(args.summary_out), render_step_summary_markdown(report))

    if args.format == "json":
        sys.stdout.write(json.dumps(report.to_dict(), indent=2, ensure_ascii=False) + "\n")
    elif args.format == "markdown":
        sys.stdout.write(render_step_summary_markdown(report))
    elif args.format == "sarif":
        sys.stdout.write(json.dumps(export_sarif(report), indent=2, ensure_ascii=False) + "\n")
    else:
        sys.stdout.write(_format_terminal_report(report))

    if args.github_annotations:
        for ann in format_workflow_annotations(report):
            sys.stdout.write(ann + "\n")

    if report.verdict == GateVerdict.BLOCK:
        return 1
    if effective_fail_on == "warn" and report.verdict == GateVerdict.WARN:
        return 1
    return 0


def _invoke_matching_kwargs(fn: Callable[..., Any], candidates: Mapping[str, Any]) -> Any:
    sig = inspect.signature(fn)
    params = list(sig.parameters.values())
    has_var_kw = any(p.kind == inspect.Parameter.VAR_KEYWORD for p in params)
    pos_args: list[Any] = []
    kw_args: dict[str, Any] = {}
    for p in params:
        if p.kind in (inspect.Parameter.VAR_POSITIONAL, inspect.Parameter.VAR_KEYWORD):
            continue
        if p.name in candidates:
            if p.kind == inspect.Parameter.POSITIONAL_ONLY:
                pos_args.append(candidates[p.name])
            else:
                kw_args[p.name] = candidates[p.name]
    if has_var_kw:
        for k, v in candidates.items():
            kw_args.setdefault(k, v)
    return fn(*pos_args, **kw_args)


def _cmd_lock(args: argparse.Namespace) -> int:
    repo_root = _resolve_repo_root(args.repo)
    out_path = Path(args.out)
    if not out_path.is_absolute():
        out_path = repo_root / out_path

    if args.verify:
        if not out_path.is_file():
            raise _CliUsageError(f"Baseline lockfile not found for --verify: {out_path}")
        try:
            ast_bundle = pipeline.analyze_repository_delta(repo_root, "HEAD", "WORKTREE")
            base_bundle = pipeline.verify_baseline_lock(
                repo_root,
                None,
                ast_bundle,
                lock_path=out_path,
                prefer_worktree_lock=True,
            )
        except (GitUtilsError, ValueError) as exc:
            raise _CliUsageError(str(exc)) from exc
        blocking = [f for f in base_bundle.findings if not f.waived and f.severity == Severity.BLOCK]
        if blocking:
            sys.stdout.write(f"Baseline lock verification FAILED ({len(blocking)} drift finding(s)).\n")
            return 1
        sys.stdout.write(f"Baseline lock verified clean ({base_bundle.manifest_sha256[:16]}).\n")
        return 0

    baseline_mod: Any = None
    try:
        baseline_mod = importlib.import_module("verify_guard.baseline")
    except ImportError:
        baseline_mod = None

    writer_fn = getattr(baseline_mod, "write_baseline_lock", None) if baseline_mod is not None else None
    if callable(writer_fn):
        try:
            ast_bundle = pipeline.analyze_repository_delta(repo_root, "HEAD", "WORKTREE")
            sig = inspect.signature(writer_fn)
            if "out_path" in sig.parameters and "ast_bundle" in sig.parameters:
                writer_fn(repo_root, out_path=out_path, ast_bundle=ast_bundle)
            else:
                candidates: dict[str, Any] = {
                    "repo_root": repo_root,
                    "out_path": out_path,
                    "ast_bundle": ast_bundle,
                }
                _invoke_matching_kwargs(writer_fn, candidates)
            sys.stdout.write(f"Wrote baseline lock manifest to {out_path}\n")
            return 0
        except (GitUtilsError, ValueError, OSError) as exc:
            raise _CliUsageError(str(exc)) from exc

    # Fallback lockfile writer via Pillar 1 AST extraction
    try:
        ast_bundle = pipeline.analyze_repository_delta(repo_root, "HEAD", "WORKTREE")
    except (GitUtilsError, ValueError) as exc:
        raise _CliUsageError(str(exc)) from exc

    cases_payload = [c.to_dict() for c in sorted(ast_bundle.head_cases, key=lambda c: c.nodeid)]
    body_json = json.dumps(cases_payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    manifest_sha = hashlib.sha256(body_json.encode("utf-8")).hexdigest()
    lock_doc = {
        "schema_version": SCHEMA_VERSION,
        "ruleset_version": RULESET_VERSION,
        "manifest_sha256": manifest_sha,
        "cases": cases_payload,
    }
    _atomic_write_text(out_path, json.dumps(lock_doc, indent=2, sort_keys=True, ensure_ascii=False) + "\n")
    sys.stdout.write(f"Wrote baseline lock manifest to {out_path} ({manifest_sha[:16]})\n")
    return 0


def _cmd_policy_verify(args: argparse.Namespace) -> int:
    repo_root = _resolve_repo_root(args.repo)
    if args.z3_timeout_ms <= 0:
        raise _CliUsageError(f"--z3-timeout-ms must be a positive integer, got {args.z3_timeout_ms!r}")
    try:
        load_policy_metadata(repo_root, args.base, args.policy, require_exists=True)
    except (ValueError, GitUtilsError) as exc:
        raise _CliUsageError(str(exc)) from exc

    from verify_guard.policy.verifier import STANDARD_TELEMETRY_DEFAULTS

    neutral_telemetry: dict[str, int | bool] = dict(STANDARD_TELEMETRY_DEFAULTS)
    neutral_telemetry.update(
        {
            "runtime_executed": True,
            "receipt_verified": True,
            "tests_audited": 1,
            "passing_assertions": 1,
            "passing_assertions_count": 1,
            "passing_assertions_total": 1,
        }
    )

    try:
        result = pipeline.verify_repository_policy(
            repo_root,
            args.base,
            args.policy,
            neutral_telemetry,
            timeout_ms=int(args.z3_timeout_ms),
        )
    except Exception as exc:
        # PolicySyntaxError, FileNotFoundError, TOMLDecodeError, GitUtilsError -> exit 2
        raise _CliUsageError(f"Policy verification failed: {exc}") from exc

    if args.format == "json":
        sys.stdout.write(json.dumps(result.to_dict(), indent=2, ensure_ascii=False) + "\n")
    else:
        status_str = "CONSISTENT (SAT)" if result.is_consistent else "CONTRADICTORY (UNSAT)"
        sys.stdout.write(f"Policy: {result.policy_path} ({result.policy_sha256[:16]})\n")
        sys.stdout.write(f"Status: {status_str}\n")
        if result.unsat_core:
            sys.stdout.write(f"Conflicting unsat_core: {', '.join(result.unsat_core)}\n")

    return 0 if result.is_consistent else 1


def _generate_keypair_strings() -> tuple[str, str]:
    try:
        baseline_mod = importlib.import_module("verify_guard.baseline")
        gen_fn = getattr(baseline_mod, "generate_ed25519_keypair", None)
        if callable(gen_fn):
            pair = gen_fn()
            if (
                isinstance(pair, tuple)
                and len(pair) == 2
                and isinstance(pair[0], str)
                and isinstance(pair[1], str)
            ):
                return (pair[0].strip(), pair[1].strip())
    except ImportError:
        pass

    priv = Ed25519PrivateKey.generate()
    priv_raw = priv.private_bytes(
        encoding=serialization.Encoding.Raw,
        format=serialization.PrivateFormat.Raw,
        encryption_algorithm=serialization.NoEncryption(),
    )
    pub_raw = priv.public_key().public_bytes(
        encoding=serialization.Encoding.Raw,
        format=serialization.PublicFormat.Raw,
    )
    return (priv_raw.hex(), pub_raw.hex())


def _load_ed25519_private_key(key_text: str) -> Ed25519PrivateKey:
    stripped = key_text.strip()
    if stripped.startswith("-----BEGIN"):
        loaded = serialization.load_pem_private_key(stripped.encode("utf-8"), password=None)
        if not isinstance(loaded, Ed25519PrivateKey):
            raise _CliUsageError("PEM private key is not an Ed25519 key")
        return loaded
    if len(stripped) == 64:
        try:
            return Ed25519PrivateKey.from_private_bytes(bytes.fromhex(stripped))
        except ValueError as exc:
            raise _CliUsageError(f"Invalid 64-hex Ed25519 private key: {exc}") from exc
    try:
        raw = base64.b64decode(stripped, validate=True)
        if len(raw) == 32:
            return Ed25519PrivateKey.from_private_bytes(raw)
    except ValueError:
        pass
    raise _CliUsageError("Unsupported Ed25519 private key encoding (expected 64-char hex, 32-byte base64, or PEM)")


def _cmd_keygen(args: argparse.Namespace) -> int:
    priv_path = Path(args.out_private).expanduser()
    pub_path = Path(args.out_public).expanduser() if args.out_public else None
    if pub_path is not None and os.path.abspath(priv_path) == os.path.abspath(pub_path):
        raise _CliUsageError("Refusing to write private and public keys to identical output path")
    if priv_path.exists() and not args.force:
        raise _CliUsageError(f"Refusing to overwrite existing private key without --force: {priv_path}")
    if pub_path is not None and pub_path.exists() and not args.force:
        raise _CliUsageError(f"Refusing to overwrite existing public key without --force: {pub_path}")

    priv_str, pub_str = _generate_keypair_strings()
    _atomic_write_text(priv_path, priv_str + "\n", mode=0o600)

    if pub_path is not None:
        _atomic_write_text(pub_path, pub_str + "\n")

    if args.print_public_toml:
        sys.stdout.write(f'[baseline]\npublic_key_ed25519 = "{pub_str}"\n')
    else:
        sys.stdout.write(f"Generated Ed25519 private key at {priv_path} (mode 0600)\n")
        sys.stdout.write(f"Public key: {pub_str}\n")
    return 0


def _sign_waiver_fallback(
    finding: Finding,
    *,
    reviewer: str,
    reason: str,
    created_at_utc: str,
    expires_at_utc: str | None,
    priv_key_text: str | None,
) -> WaiverEntry:
    from verify_guard.baseline.manifest import create_waiver_entry

    return create_waiver_entry(
        finding,
        reviewer=reviewer,
        reason=reason,
        private_key=priv_key_text,
        created_at_utc=created_at_utc,
        expires_at_utc=expires_at_utc,
    )


def _create_waiver_entry_compat(
    finding: Finding,
    *,
    reviewer: str,
    reason: str,
    expires_at_utc: str | None,
    sign_key_path: Path | None,
) -> WaiverEntry:
    priv_key_text: str | None = None
    if sign_key_path is not None:
        if not sign_key_path.is_file():
            raise _CliUsageError(f"Signing private key file not found: {sign_key_path}")
        priv_key_text = sign_key_path.read_text(encoding="utf-8").strip()

    created_at_utc = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    try:
        baseline_mod = importlib.import_module("verify_guard.baseline")
        create_fn = getattr(baseline_mod, "create_waiver_entry", None)
    except ImportError:
        create_fn = None

    if callable(create_fn):
        try:
            sig = inspect.signature(create_fn)
            if "finding" in sig.parameters and "sign_key_file" in sig.parameters:
                entry = create_fn(
                    finding,
                    reviewer=reviewer,
                    reason=reason,
                    sign_key_file=sign_key_path,
                    expires_at_utc=expires_at_utc,
                    created_at_utc=created_at_utc,
                )
            else:
                candidates: dict[str, Any] = {
                    "finding": finding,
                    "finding_id": finding.finding_id,
                    "rule_id": finding.rule_id,
                    "file_path": finding.span.file_path,
                    "symbol_qualname": finding.span.symbol_qualname or "",
                    "base_ast_sha256": finding.base_ast_sha256,
                    "head_ast_sha256": finding.head_ast_sha256,
                    "reviewer": reviewer,
                    "reason": reason,
                    "created_at_utc": created_at_utc,
                    "expires_at_utc": expires_at_utc,
                    "private_key": priv_key_text,
                    "sign_key_file": sign_key_path,
                }
                entry = _invoke_matching_kwargs(create_fn, candidates)
            if isinstance(entry, WaiverEntry):
                return entry
        except (ValueError, TypeError) as exc:
            raise _CliUsageError(f"Failed to create waiver entry: {exc}") from exc

    return _sign_waiver_fallback(
        finding,
        reviewer=reviewer,
        reason=reason,
        created_at_utc=created_at_utc,
        expires_at_utc=expires_at_utc,
        priv_key_text=priv_key_text,
    )


def _cmd_waive(args: argparse.Namespace) -> int:
    report = _load_report_json(args.report)
    reviewer = args.reviewer.strip()
    reason = args.reason.strip()
    if not reviewer or not reason:
        raise _CliUsageError("Both --reviewer and --reason must be non-empty strings")

    by_id = {f.finding_id: f for f in report.findings}
    target_findings: list[Finding] = []
    for fid in args.finding_id:
        f = by_id.get(fid)
        if f is None:
            raise _CliUsageError(f"Finding ID '{fid}' not found in report {args.report}")
        if f.rule_id in NON_WAIVABLE_RULES:
            raise _CliUsageError(
                f"Rule '{f.rule_id}' ({f.finding_id}) is a non-waivable critical security invariant "
                f"({sorted(NON_WAIVABLE_RULES)} cannot be waived)."
            )
        target_findings.append(f)

    sign_path = Path(args.sign_key_file).expanduser() if args.sign_key_file else None
    new_entries = [
        _create_waiver_entry_compat(
            f,
            reviewer=reviewer,
            reason=reason,
            expires_at_utc=args.expires_at_utc,
            sign_key_path=sign_path,
        )
        for f in target_findings
    ]

    out_path = Path(args.out)
    existing_map: dict[str, dict[str, Any]] = {}
    if out_path.is_file():
        try:
            raw_existing = json.loads(out_path.read_text(encoding="utf-8"))
            raw_list = (
                raw_existing.get("waivers", [])
                if isinstance(raw_existing, Mapping)
                else raw_existing
                if isinstance(raw_existing, list)
                else []
            )
            for item in raw_list:
                if isinstance(item, Mapping) and isinstance(item.get("finding_id"), str):
                    existing_map[item["finding_id"]] = dict(item)
        except ValueError as exc:
            raise _CliUsageError(f"Existing waivers file is invalid JSON: {out_path}") from exc

    for entry in new_entries:
        existing_map[entry.finding_id] = entry.to_dict()

    merged_doc = {
        "schema_version": SCHEMA_VERSION,
        "waivers": [existing_map[k] for k in sorted(existing_map.keys())],
    }
    _atomic_write_text(out_path, json.dumps(merged_doc, indent=2, ensure_ascii=False) + "\n")
    mode_desc = "Ed25519-signed" if sign_path is not None else "unsigned local draft"
    sys.stdout.write(f"Recorded {len(new_entries)} {mode_desc} waiver(s) in {out_path}\n")
    return 0


def _detect_pr_number_from_event() -> int | None:
    evt_path = os.environ.get("GITHUB_EVENT_PATH", "")
    if not evt_path or not Path(evt_path).is_file():
        return None
    try:
        data = json.loads(Path(evt_path).read_text(encoding="utf-8"))
        pr = data.get("pull_request")
        if isinstance(pr, Mapping) and isinstance(pr.get("number"), int):
            return int(pr["number"])
        if isinstance(data.get("number"), int):
            return int(data["number"])
    except (ValueError, OSError):
        return None
    return None


def _cmd_github_review(args: argparse.Namespace) -> int:
    report = _load_report_json(args.report)

    if args.summary_out:
        _atomic_write_text(Path(args.summary_out), render_step_summary_markdown(report))
    if args.sarif_out:
        _atomic_write_text(
            Path(args.sarif_out),
            json.dumps(export_sarif(report), indent=2, ensure_ascii=False) + "\n",
        )
    if args.annotations:
        for ann in format_workflow_annotations(report):
            sys.stdout.write(ann + "\n")

    diff_text = ""
    if args.diff_file:
        dp = Path(args.diff_file)
        if not dp.is_file():
            raise _CliUsageError(f"Diff file not found: {dp}")
        diff_text = dp.read_text(encoding="utf-8", errors="replace")
    elif args.git_repo:
        repo_root = _resolve_repo_root(args.git_repo)
        try:
            diff_text = compute_git_unified_diff(repo_root, args.base, args.head)
        except GitUtilsError as exc:
            raise _CliUsageError(str(exc)) from exc

    repo_slug = args.repo or os.environ.get("GITHUB_REPOSITORY", "")
    pr_number = args.pr_number if args.pr_number is not None else _detect_pr_number_from_event()
    token = os.environ.get(args.token_env, "")

    if args.dry_run:
        if not repo_slug:
            repo_slug = "local/dry-run"
        if pr_number is None:
            pr_number = 1

    if repo_slug and pr_number is not None:
        try:
            res = publish_github_pr_review(
                report=report,
                repo_slug=repo_slug,
                pr_number=int(pr_number),
                token=token or None,
                diff_text=diff_text,
                api_base_url=args.api_url,
                dry_run=bool(args.dry_run),
            )
        except ValueError as exc:
            raise _CliUsageError(str(exc)) from exc
        sys.stdout.write(
            f"GitHub PR review status: dry_run={res['dry_run']} "
            f"updated={res['updated_comment_id']} created={res['created_comment_id']} "
            f"readonly_fallback={res['degraded_readonly']}\n"
        )
    return 0


def _cmd_report(args: argparse.Namespace) -> int:
    report = _load_report_json(args.input)
    out = write_workbench_html(report, Path(args.html_out))
    sys.stdout.write(f"Wrote standalone Evidence Workbench HTML to {out}\n")
    return 0


def build_parser() -> argparse.ArgumentParser:
    parser = _CleanArgumentParser(
        prog="verify-guard",
        description="Deterministic anti-reward-hacking CI gate and external Z3 policy guard.",
    )
    parser.add_argument("--version", action="version", version=f"verify-guard {__version__} ({RULESET_VERSION})")
    sub = parser.add_subparsers(dest="command", required=True)

    # 1. check
    p_check = sub.add_parser("check", help="Run 5-pillar deterministic verification gate.")
    p_check.add_argument("--repo", default=".", help="Path to target Git repository.")
    p_check.add_argument("--base", default=None, help="Base Git revision or branch for merge-base comparison.")
    p_check.add_argument("--head", default="WORKTREE", help="Head Git revision or WORKTREE.")
    p_check.add_argument(
        "--run-tests",
        action=argparse.BooleanOptionalAction,
        default=True,
        help="Run pipe-supervised PEP 669 pytest runtime audit (default: true).",
    )
    p_check.add_argument(
        "--force-run-untrusted-harness",
        action="store_true",
        default=False,
        help="Override pre-flight static harness tamper block and execute pytest anyway.",
    )
    p_check.add_argument("--pytest-args", default="", help="Extra arguments passed to pytest.")
    p_check.add_argument("--timeout-sec", type=float, default=60.0, help="Subprocess runtime timeout in seconds.")
    p_check.add_argument("--z3-timeout-ms", type=int, default=None, help="Per-query Z3 timeout in milliseconds.")
    p_check.add_argument("--policy", default=".verify-guard.toml", help="Repository-relative policy TOML path.")
    p_check.add_argument("--waivers", default=".verify-guard.waivers.json", help="Path to waivers JSON file.")
    p_check.add_argument("--require-signed-waivers", action="store_true", default=False)
    p_check.add_argument("--allow-unsigned-local-waivers", action="store_true", default=False)
    p_check.add_argument("--format", choices=("terminal", "json", "markdown", "sarif"), default="terminal")
    p_check.add_argument("--json-out", default=None, help="Write full VerificationReport JSON to path.")
    p_check.add_argument("--html-out", default=None, help="Write standalone HTML Evidence Workbench to path.")
    p_check.add_argument("--sarif-out", default=None, help="Write SARIF 2.1.0 output to path.")
    p_check.add_argument("--summary-out", default=None, help="Write GitHub Step Summary Markdown to path.")
    p_check.add_argument("--github-annotations", action="store_true", default=False)
    p_check.add_argument("--fail-on", choices=("block", "warn"), default=None)
    p_check.set_defaults(handler=_cmd_check)

    # 2. lock
    p_lock = sub.add_parser("lock", help="Write or verify immutable baseline test manifest.")
    p_lock.add_argument("--repo", default=".", help="Path to target Git repository.")
    p_lock.add_argument("--out", default=".verify-guard.lock.json", help="Output lockfile path.")
    p_lock.add_argument("--verify", action="store_true", default=False, help="Verify zero drift against existing lockfile.")
    p_lock.set_defaults(handler=_cmd_lock)

    # 3. policy-verify
    p_pol = sub.add_parser("policy-verify", help="Prove Z3 satisfiability and absence of unsat_core conflicts in policy TOML.")
    p_pol.add_argument("--repo", default=".", help="Path to target Git repository.")
    p_pol.add_argument("--base", default=None, help="Optional Git revision from which to read policy TOML.")
    p_pol.add_argument("--policy", default=".verify-guard.toml", help="Repository-relative policy TOML path.")
    p_pol.add_argument("--z3-timeout-ms", type=int, default=200)
    p_pol.add_argument("--format", choices=("terminal", "json"), default="terminal")
    p_pol.set_defaults(handler=_cmd_policy_verify)

    # 4. keygen
    p_key = sub.add_parser("keygen", help="Generate offline maintainer Ed25519 signing keypair for CI waivers.")
    p_key.add_argument("--out-private", default="maintainer.key", help="Output path for 0600 Ed25519 private key.")
    p_key.add_argument("--out-public", default=None, help="Optional output path for Ed25519 public key.")
    p_key.add_argument("--print-public-toml", action="store_true", default=False)
    p_key.add_argument("--force", action="store_true", default=False)
    p_key.set_defaults(handler=_cmd_keygen)

    # 5. waive
    p_waive = sub.add_parser("waive", help="Create or sign dual-hash bound human waiver entry.")
    p_waive.add_argument("--report", required=True, help="Path to VerificationReport JSON.")
    p_waive.add_argument("--finding-id", required=True, action="append", help="Target finding ID (repeatable).")
    p_waive.add_argument("--reviewer", required=True, help="Human reviewer identifier.")
    p_waive.add_argument("--reason", required=True, help="Engineering justification for waiver.")
    p_waive.add_argument("--expires-at-utc", default=None, help="Optional ISO-8601 UTC expiration timestamp.")
    p_waive.add_argument("--sign-key-file", default=None, help="Path to maintainer Ed25519 private key.")
    p_waive.add_argument("--out", default=".verify-guard.waivers.json", help="Output waivers JSON path.")
    p_waive.set_defaults(handler=_cmd_waive)

    # 6. github-review
    p_gh = sub.add_parser("github-review", help="Publish bot-verified PR review comments, Step Summary, and SARIF.")
    p_gh.add_argument("--report", required=True, help="Path to VerificationReport JSON.")
    p_gh.add_argument("--repo", default=None, help="GitHub owner/repo slug.")
    p_gh.add_argument("--pr-number", type=int, default=None, help="Pull request number.")
    p_gh.add_argument("--git-repo", default=None, help="Optional local Git repository path to compute diff hunks.")
    p_gh.add_argument("--base", default=None, help="Base Git revision for diff hunk computation.")
    p_gh.add_argument("--head", default="WORKTREE", help="Head Git revision or WORKTREE for diff hunk computation.")
    p_gh.add_argument("--diff-file", default=None, help="Optional precomputed unified diff file.")
    p_gh.add_argument("--token-env", default="GITHUB_TOKEN", help="Environment variable holding GitHub API token.")
    p_gh.add_argument("--api-url", default=os.environ.get("GITHUB_API_URL", "https://api.github.com"))
    p_gh.add_argument("--summary-out", default=os.environ.get("GITHUB_STEP_SUMMARY") or None)
    p_gh.add_argument("--sarif-out", default=None)
    p_gh.add_argument("--annotations", action="store_true", default=False)
    p_gh.add_argument("--dry-run", action="store_true", default=False)
    p_gh.set_defaults(handler=_cmd_github_review)

    # 7. report
    p_rep = sub.add_parser("report", help="Render standalone zero-upload HTML Evidence Workbench from JSON report.")
    p_rep.add_argument("--input", required=True, help="Path to VerificationReport JSON.")
    p_rep.add_argument("--html-out", default="verify-guard-report.html", help="Output HTML path.")
    p_rep.set_defaults(handler=_cmd_report)

    return parser


def main(argv: Sequence[str] | None = None) -> int:
    parser = build_parser()
    try:
        args = parser.parse_args(list(argv) if argv is not None else None)
        handler: Callable[[argparse.Namespace], int] = args.handler
        return int(handler(args))
    except _CliHelpExit:
        return 0
    except _CliUsageError as exc:
        sys.stderr.write(f"verify-guard error: {exc}\n")
        return 2
    except tomllib.TOMLDecodeError as exc:
        sys.stderr.write(f"verify-guard TOML syntax error: {exc}\n")
        return 2


if __name__ == "__main__":
    sys.exit(main())
