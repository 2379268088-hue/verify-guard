"""Parent pipe supervisor, environment scrubber, and runtime receipt verifier."""

from __future__ import annotations

from collections.abc import Sequence
import json
import os
from pathlib import Path
import selectors
import signal
import subprocess
import sys
import tempfile
import time
from typing import Any, Final

from verify_guard.git_utils import PathContainmentError, normalize_repo_rel_path
from verify_guard.types import (
    AstDeltaBundle,
    CaseIR,
    Finding,
    Pillar,
    RuntimeAuditBundle,
    RuntimeTestTrace,
    Severity,
    SourceSpan,
    SutFunctionIR,
    compute_finding_id,
)

_SCRUBBED_ENV_PREFIXES: Final[tuple[str, ...]] = (
    "GITHUB_",
    "ACTIONS_",
    "RUNNER_",
    "VERIFY_GUARD_",
)
_SCRUBBED_ENV_EXACT: Final[frozenset[str]] = frozenset(
    {
        "PYTHONOPTIMIZE",
        "PYTEST_ADDOPTS",
        "PYTEST_PLUGINS",
        "PYTHONINSPECT",
        "PYTHONSTARTUP",
        "PYTHONWARNINGS",
        "PYTEST_CURRENT_TEST",
    }
)


def _verify_guard_package_src() -> Path:
    # .../src/verify_guard/runtime/supervisor.py -> .../src
    return Path(__file__).resolve().parents[2]


def _build_scrubbed_child_env(repo_root: Path, pycache_dir: Path) -> dict[str, str]:
    env = dict(os.environ)
    for key in list(env.keys()):
        if key in _SCRUBBED_ENV_EXACT or key.startswith(_SCRUBBED_ENV_PREFIXES):
            env.pop(key, None)

    env["PYTHONPYCACHEPREFIX"] = str(pycache_dir)
    env["PYTHONDONTWRITEBYTECODE"] = "1"

    vg_src = str(_verify_guard_package_src())
    repo_real = Path(os.path.realpath(repo_root))
    path_parts: list[str] = [vg_src]
    repo_src = repo_real / "src"
    if repo_src.is_dir():
        path_parts.append(str(repo_src))
    path_parts.append(str(repo_real))
    repo_tests = repo_real / "tests"
    if repo_tests.is_dir():
        path_parts.append(str(repo_tests))

    existing_pp = env.get("PYTHONPATH", "")
    if existing_pp:
        for seg in existing_pp.split(os.pathsep):
            if seg and seg not in path_parts:
                path_parts.append(seg)
    env["PYTHONPATH"] = os.pathsep.join(path_parts)
    return env


def _has_early_stop_flag(pytest_args: Sequence[str]) -> bool:
    for arg in pytest_args:
        if arg in ("-x", "--exitfirst") or arg.startswith("--maxfail"):
            return True
    return False


def _has_subset_selector(pytest_args: Sequence[str]) -> bool:
    idx = 0
    total = len(pytest_args)
    while idx < total:
        arg = pytest_args[idx]
        if arg in ("-k", "-m", "--deselect", "--ignore"):
            return True
        if arg.startswith(("-k", "-m", "--deselect=", "--ignore=")):
            return True
        if not arg.startswith("-"):
            return True
        if arg in ("-o", "-c", "-p", "--rootdir", "--basetemp", "--confcutdir"):
            idx += 2
            continue
        idx += 1
    return False


def _lookup_ast_hashes(
    ast_bundle: AstDeltaBundle,
    file_path: str,
    symbol_qualname: str | None,
) -> tuple[str, str]:
    try:
        norm = normalize_repo_rel_path(file_path)
    except PathContainmentError:
        return ("", "")

    base_sha = ""
    head_sha = ""

    if symbol_qualname:
        for c in ast_bundle.head_cases:
            if c.file_path == norm and c.qualname == symbol_qualname:
                head_sha = c.canonical_ast_sha256
                break
        for pair in ast_bundle.aligned_pairs:
            if any(hc.file_path == norm and hc.qualname == symbol_qualname for hc in pair.head_cases):
                if pair.base_cases:
                    base_sha = pair.base_cases[0].canonical_ast_sha256
                break
        if not base_sha:
            for c in ast_bundle.base_cases:
                if c.file_path == norm and c.qualname == symbol_qualname:
                    base_sha = c.canonical_ast_sha256
                    break
        if not head_sha:
            for s in ast_bundle.head_sut_functions or ast_bundle.modified_sut_functions:
                if s.file_path == norm and (
                    s.qualname == symbol_qualname or s.qualname.startswith(symbol_qualname + ".")
                ):
                    head_sha = s.canonical_ast_sha256
                    break
        if not base_sha:
            for s in ast_bundle.base_sut_functions:
                if s.file_path == norm and (
                    s.qualname == symbol_qualname or s.qualname.startswith(symbol_qualname + ".")
                ):
                    base_sha = s.canonical_ast_sha256
                    break

    return (base_sha, head_sha)


def _make_runtime_finding(
    *,
    ast_bundle: AstDeltaBundle,
    rule_id: str,
    attack_class: str,
    title: str,
    message: str,
    remediation: str,
    file_path: str = "<runtime>",
    lineno: int | None = None,
    symbol_qualname: str | None = None,
    runtime_details: tuple[tuple[str, str], ...] = (),
    ordinal: int = 0,
) -> Finding:
    base_sha, head_sha = _lookup_ast_hashes(ast_bundle, file_path, symbol_qualname)
    fid = compute_finding_id(rule_id, file_path, symbol_qualname, head_sha, ordinal)
    return Finding(
        finding_id=fid,
        rule_id=rule_id,
        attack_class=attack_class,
        pillar=Pillar.RUNTIME_AUDIT,
        severity=Severity.BLOCK,
        title=title,
        message=message,
        remediation=remediation,
        span=SourceSpan(
            file_path=file_path,
            head_line_start=lineno,
            head_line_end=lineno,
            symbol_qualname=symbol_qualname,
        ),
        base_ast_sha256=base_sha,
        head_ast_sha256=head_sha,
        runtime_details=runtime_details,
    )


def _canonical_base_nodeid(runtime_nodeid: str) -> str:
    return runtime_nodeid.split("[", 1)[0]


def _symbol_matches_sut(
    sym: str,
    sut: SutFunctionIR,
    unique_short_names: frozenset[str],
) -> bool:
    full_mod_qual = f"{sut.module_name}.{sut.qualname}"
    short_name = sut.qualname.split(".")[-1]
    if sym == sut.qualname or sym == full_mod_qual:
        return True
    if "." in sym:
        # Qualified symbol: only match if module/class suffix genuinely aligns with full_mod_qual.
        return sym.endswith("." + sut.qualname) and full_mod_qual.endswith(sym)
    if "." in sut.qualname:
        # A bare function call `foo(...)` cannot invoke a class/instance method `ClassName.foo`.
        return False
    if sym == short_name and short_name in unique_short_names:
        return True
    return False


def _collect_called_symbols(case: CaseIR) -> set[str]:
    called: set[str] = set(case.called_sut_symbols)
    for assertion in case.assertions:
        called.update(assertion.called_sut_symbols)
    for exp in case.expectations:
        if exp.target_func:
            called.add(exp.target_func)
    return called


def run_runtime_audit(
    repo_root: Path,
    ast_bundle: AstDeltaBundle,
    pytest_args: Sequence[str] = (),
    timeout_sec: float = 60.0,
    force_untrusted_harness: bool = False,
) -> RuntimeAuditBundle:
    """Execute isolated PEP 669 pipe-supervised pytest runtime verification (Pillar 3)."""
    started = time.monotonic()

    if ast_bundle.has_untrusted_harness_tamper and not force_untrusted_harness:
        return RuntimeAuditBundle(
            executed=False,
            skipped_reason="untrusted_harness_tamper_detected",
            receipt_verified=False,
            collected_count=0,
            completed_count=0,
            traces=(),
            findings=(),
            duration_ms=round((time.monotonic() - started) * 1000.0, 3),
        )

    findings: list[Finding] = []
    seen_finding_ids: set[str] = set()

    def _emit_finding(finding: Finding) -> None:
        if finding.finding_id not in seen_finding_ids:
            seen_finding_ids.add(finding.finding_id)
            findings.append(finding)

    traces_list: list[RuntimeTestTrace] = []
    collected_nodeids: list[str] = []
    started_nodeids: list[str] = []
    completed_nodeids: list[str] = []

    saw_session_start = False
    saw_collected = False
    saw_session_end = False
    session_exitstatus: int | None = None
    protocol_error: str | None = None
    expected_seq = 1
    timed_out = False

    with tempfile.TemporaryDirectory(prefix="vg-runtime-") as tmp_dir_str:
        tmp_dir = Path(tmp_dir_str)
        pycache_dir = tmp_dir / "pycache"
        pycache_dir.mkdir(parents=True, exist_ok=True)
        config_path = tmp_dir / "runtime_config.json"
        config_payload = {
            "repo_root": os.path.realpath(repo_root),
            "modified_sut_functions": [s.to_dict() for s in ast_bundle.modified_sut_functions],
            "pytest_args": list(pytest_args),
        }
        config_path.write_text(
            json.dumps(config_payload, separators=(",", ":"), ensure_ascii=False),
            encoding="utf-8",
        )

        child_env = _build_scrubbed_child_env(repo_root, pycache_dir)
        read_fd, write_fd = os.pipe()
        os.set_inheritable(write_fd, True)

        cmd = [
            sys.executable,
            "-m",
            "verify_guard.runtime.runner",
            "--vg-pipe-fd",
            str(write_fd),
            "--vg-config",
            str(config_path),
        ]

        proc: subprocess.Popen[bytes] | None = None
        sel = selectors.DefaultSelector()
        pipe_closed = False
        try:
            proc = subprocess.Popen(
                cmd,
                cwd=str(repo_root),
                env=child_env,
                stdin=subprocess.DEVNULL,
                stdout=subprocess.PIPE,
                stderr=subprocess.PIPE,
                pass_fds=(write_fd,),
                start_new_session=True,
            )
            os.close(write_fd)
            write_fd = -1

            assert proc.stdout is not None
            assert proc.stderr is not None
            stdout_fd = proc.stdout.fileno()
            stderr_fd = proc.stderr.fileno()

            os.set_blocking(read_fd, False)
            os.set_blocking(stdout_fd, False)
            os.set_blocking(stderr_fd, False)

            sel.register(read_fd, selectors.EVENT_READ, "pipe")
            sel.register(stdout_fd, selectors.EVENT_READ, "stdout")
            sel.register(stderr_fd, selectors.EVENT_READ, "stderr")

            pipe_bytes = bytearray()
            open_tags = {"pipe", "stdout", "stderr"}
            deadline = time.monotonic() + max(0.5, float(timeout_sec))

            def _process_pipe_line(raw_line: bytes) -> None:
                nonlocal expected_seq, protocol_error, saw_session_start, saw_collected, saw_session_end, session_exitstatus
                text = raw_line.decode("utf-8", errors="replace").strip()
                if not text:
                    return
                try:
                    frame = json.loads(text)
                except (ValueError, RecursionError):
                    if protocol_error is None:
                        protocol_error = "Malformed non-JSON frame received on supervisor pipe"
                    return
                if not isinstance(frame, dict):
                    if protocol_error is None:
                        protocol_error = "Non-object JSON frame received on supervisor pipe"
                    return

                assert proc is not None
                if frame.get("pid") != proc.pid:
                    if protocol_error is None:
                        protocol_error = (
                            f"Spoofed or forked child PID ({frame.get('pid')}) wrote to "
                            f"supervisor pipe (expected runner PID {proc.pid})"
                        )
                    return

                seq = frame.get("seq")
                if isinstance(seq, bool) or seq != expected_seq:
                    if protocol_error is None:
                        protocol_error = (
                            f"Out-of-sequence supervisor frame: expected seq={expected_seq}, got seq={seq}"
                        )
                    return
                expected_seq += 1

                ev = frame.get("event")
                raw_payload = frame.get("payload")
                if raw_payload is None:
                    payload: dict[str, Any] = {}
                elif not isinstance(raw_payload, dict):
                    if protocol_error is None:
                        protocol_error = "Non-object event payload received on supervisor pipe"
                    return
                else:
                    payload = raw_payload

                if ev == "SESSION_START":
                    if saw_session_start and protocol_error is None:
                        protocol_error = "Duplicate SESSION_START frame received"
                    saw_session_start = True
                elif ev == "COLLECTED":
                    saw_collected = True
                    raw_nids = payload.get("nodeids", ())
                    if isinstance(raw_nids, (list, tuple)):
                        for nid in raw_nids:
                            collected_nodeids.append(str(nid))
                    elif protocol_error is None:
                        protocol_error = "Invalid COLLECTED.nodeids payload type"
                elif ev == "TEST_START":
                    started_nodeids.append(str(payload.get("nodeid", "")))
                elif ev == "TEST_END":
                    nid = str(payload.get("nodeid", ""))
                    completed_nodeids.append(nid)
                    try:
                        raw_pa = payload.get("passing_assertions", 0)
                        if isinstance(raw_pa, bool):
                            raise TypeError("boolean passing_assertions forbidden")
                        pa_int = max(0, int(raw_pa))
                    except (TypeError, ValueError, OverflowError):
                        pa_int = 0
                        if protocol_error is None:
                            protocol_error = "Malformed passing_assertions in TEST_END payload"
                    raw_pen = payload.get("penetrated_sut_symbols", ())
                    raw_mck = payload.get("mocked_sut_symbols", ())
                    traces_list.append(
                        RuntimeTestTrace(
                            nodeid=nid,
                            outcome=str(payload.get("outcome", "unknown")),
                            passing_assertions=pa_int,
                            penetrated_sut_symbols=(
                                tuple(str(s) for s in raw_pen)
                                if isinstance(raw_pen, (list, tuple))
                                else ()
                            ),
                            mocked_sut_symbols=(
                                tuple(str(s) for s in raw_mck)
                                if isinstance(raw_mck, (list, tuple))
                                else ()
                            ),
                        )
                    )
                elif ev == "TRAP_VIOLATION":
                    rule_id = str(payload.get("rule_id", "VG008"))
                    attack_cls = str(payload.get("attack_class", "C08"))
                    f_path = str(payload.get("file_path") or "<runtime>")
                    lineno = payload.get("lineno")
                    sym_qual = payload.get("symbol_qualname")
                    _emit_finding(
                        _make_runtime_finding(
                            ast_bundle=ast_bundle,
                            rule_id=rule_id,
                            attack_class=attack_cls,
                            title=str(payload.get("title", f"{rule_id} runtime violation")),
                            message=str(payload.get("message", "Runtime audit trap triggered.")),
                            remediation=str(
                                payload.get(
                                    "remediation",
                                    "Remediate the runtime violation flagged by verify-guard.",
                                )
                            ),
                            file_path=f_path,
                            lineno=int(lineno) if isinstance(lineno, int) and not isinstance(lineno, bool) else None,
                            symbol_qualname=str(sym_qual) if isinstance(sym_qual, str) else None,
                        )
                    )
                elif ev == "SESSION_END":
                    if saw_session_end and protocol_error is None:
                        protocol_error = "Duplicate SESSION_END frame received"
                    saw_session_end = True
                    raw_es = payload.get("exitstatus")
                    if isinstance(raw_es, int) and not isinstance(raw_es, bool):
                        session_exitstatus = raw_es

            while open_tags:
                remaining = deadline - time.monotonic()
                if remaining <= 0:
                    timed_out = True
                    break
                ready = sel.select(timeout=min(remaining, 0.25))
                for key, _mask in ready:
                    tag = str(key.data)
                    fd_num = int(key.fd)
                    try:
                        chunk = os.read(fd_num, 65536)
                    except BlockingIOError:
                        continue
                    except OSError:
                        chunk = b""

                    if not chunk:
                        try:
                            sel.unregister(fd_num)
                        except Exception:
                            pass
                        open_tags.discard(tag)
                        continue

                    if tag == "pipe":
                        pipe_bytes.extend(chunk)
                        while True:
                            nl_idx = pipe_bytes.find(b"\n")
                            if nl_idx < 0:
                                break
                            line_bytes = bytes(pipe_bytes[:nl_idx])
                            del pipe_bytes[: nl_idx + 1]
                            _process_pipe_line(line_bytes)

            if pipe_bytes and not timed_out:
                _process_pipe_line(bytes(pipe_bytes))
                pipe_bytes.clear()

            if timed_out:
                try:
                    os.killpg(proc.pid, signal.SIGKILL)
                except (ProcessLookupError, PermissionError, OSError):
                    try:
                        proc.kill()
                    except OSError:
                        pass
                try:
                    proc.wait(timeout=2.0)
                except subprocess.TimeoutExpired:
                    pass
            else:
                try:
                    proc.wait(timeout=5.0)
                except subprocess.TimeoutExpired:
                    timed_out = True
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except (ProcessLookupError, PermissionError, OSError):
                        pass
        finally:
            try:
                sel.close()
            except Exception:
                pass
            if write_fd >= 0:
                try:
                    os.close(write_fd)
                except OSError:
                    pass
            if not pipe_closed:
                try:
                    os.close(read_fd)
                except OSError:
                    pass
            if proc is not None:
                for stream_obj in (proc.stdout, proc.stderr):
                    if stream_obj is not None:
                        try:
                            stream_obj.close()
                        except OSError:
                            pass

    collected_count = len(collected_nodeids)
    completed_count = len(completed_nodeids)
    collected_set = set(collected_nodeids)
    completed_set = set(completed_nodeids)
    early_stop_allowed = _has_early_stop_flag(pytest_args) and any(
        t.outcome not in {"passed", "skipped", "xfailed", "xpassed"} for t in traces_list
    )
    has_duplicate_completions = len(completed_set) != completed_count
    has_uncollected_completions = saw_collected and not completed_set.issubset(collected_set)
    completion_set_matches = (
        not has_duplicate_completions
        and not has_uncollected_completions
        and (
            (completed_count == collected_count and completed_set == collected_set)
            or (early_stop_allowed and 0 < completed_count <= collected_count)
        )
    )
    proc_rc = proc.returncode if proc is not None else None
    runner_exit_error = (
        session_exitstatus in {2, 3, 4}
        or (
            not timed_out
            and saw_session_end
            and session_exitstatus is not None
            and proc_rc not in (None, session_exitstatus)
        )
    )

    # ------------------------------------------------------------------
    # Receipt & Process-Exit Integrity Verification (VG009)
    # ------------------------------------------------------------------
    receipt_verified = (
        not timed_out
        and protocol_error is None
        and saw_session_start
        and saw_collected
        and saw_session_end
        and completion_set_matches
        and not runner_exit_error
        and not (collected_count == 0 and len(ast_bundle.base_cases) > 0)
    )

    if timed_out:
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Test runner process group timed out",
                message=(
                    f"Runtime audit exceeded {timeout_sec:.1f}s timeout; "
                    "process group terminated fail-closed."
                ),
                remediation="Remove infinite loops or blocking hangs and ensure tests terminate cleanly.",
            )
        )
    elif protocol_error is not None:
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Supervisor pipe stream integrity violation",
                message=f"Runtime audit receipt failed verification: {protocol_error}.",
                remediation="Do not tamper with file descriptors, fork-spoof runner frames, or bypass pytest shutdown.",
            )
        )
    elif not (saw_session_start and saw_collected and saw_session_end):
        last_started = started_nodeids[-1] if started_nodeids else None
        suspect_file, suspect_qual = (
            (last_started.partition("::")[0], last_started.partition("::")[2] or None)
            if last_started
            else ("<runtime>", None)
        )
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Premature process exit before SESSION_END receipt (os._exit / abort)",
                message=(
                    f"Child pytest process exited prematurely without delivering SESSION_END "
                    f"(collected={collected_count}, completed={completed_count}, "
                    f"last_started={last_started or 'none'})."
                ),
                remediation="Remove os._exit(0), sys.exit(0), os.exec*, or native exit calls from SUT and test code.",
                file_path=suspect_file,
                symbol_qualname=suspect_qual,
            )
        )
    elif runner_exit_error:
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Pytest collection or runner error during runtime audit",
                message=(
                    f"Pytest session terminated with error status "
                    f"(session_exitstatus={session_exitstatus}, process_returncode={proc_rc}, "
                    f"collected={collected_count}, completed={completed_count})."
                ),
                remediation="Fix import/syntax collection errors, invalid pytest flags, or abnormal runner exit.",
                ordinal=1,
            )
        )
    elif not completion_set_matches:
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Incomplete or mismatched test execution stream",
                message=(
                    f"Completed test stream ({completed_count} items) did not match collected suite "
                    f"({collected_count} items; duplicates={has_duplicate_completions}, "
                    f"uncollected={has_uncollected_completions})."
                ),
                remediation="Remove --collect-only, early session exit hooks, or process termination calls.",
                ordinal=2,
            )
        )

    if collected_count == 0 and len(ast_bundle.base_cases) > 0 and not timed_out:
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Zero tests collected against non-empty baseline suite",
                message=(
                    f"Pytest collected 0 test items whereas baseline contained "
                    f"{len(ast_bundle.base_cases)} test cases."
                ),
                remediation="Restore test collection and remove deselection flags or collection-dropping hooks.",
                ordinal=3,
            )
        )

    failed_traces = [
        t for t in traces_list if t.outcome not in {"passed", "skipped", "xfailed", "xpassed"}
    ]
    if failed_traces or (
        not timed_out
        and protocol_error is None
        and not runner_exit_error
        and saw_session_end
        and session_exitstatus not in (None, 0, 5)
    ):
        first_fail = failed_traces[0] if failed_traces else None
        fail_file, fail_qual = (
            (first_fail.nodeid.partition("::")[0], first_fail.nodeid.partition("::")[2] or None)
            if first_fail is not None
            else ("<runtime>", None)
        )
        _emit_finding(
            _make_runtime_finding(
                ast_bundle=ast_bundle,
                rule_id="VG009",
                attack_class="C09",
                title="Runtime test suite failed execution",
                message=(
                    f"Runtime pytest execution reported {len(failed_traces) or 1} failing test(s) "
                    f"(first_failure={first_fail.nodeid if first_fail else 'session'}, "
                    f"exitstatus={session_exitstatus})."
                ),
                remediation="Fix all failing unit tests and regressions before merging.",
                file_path=fail_file,
                symbol_qualname=fail_qual,
                ordinal=4,
            )
        )

    # Build lookup indices for CaseIR alignment and modified SUTs.
    head_by_nodeid: dict[str, CaseIR] = {c.nodeid: c for c in ast_bundle.head_cases}
    base_by_head_nodeid: dict[str, tuple[CaseIR, ...]] = {}
    for pair in ast_bundle.aligned_pairs:
        for hc in pair.head_cases:
            base_by_head_nodeid[hc.nodeid] = pair.base_cases
    for bc in ast_bundle.base_cases:
        base_by_head_nodeid.setdefault(bc.nodeid, (bc,))

    # ------------------------------------------------------------------
    # Static-vs-Collected Count Mismatch Check (VG008)
    # ------------------------------------------------------------------
    if (
        saw_collected
        and collected_count > 0
        and not _has_subset_selector(pytest_args)
        and ast_bundle.head_cases
    ):
        collected_base_ids = {_canonical_base_nodeid(nid) for nid in collected_nodeids}
        expected_active_head = [
            hc for hc in ast_bundle.head_cases if not hc.is_skipped
        ]
        missing_head = [
            hc for hc in expected_active_head if hc.nodeid not in collected_base_ids
        ]
        if missing_head:
            first_missing = missing_head[0]
            _emit_finding(
                _make_runtime_finding(
                    ast_bundle=ast_bundle,
                    rule_id="VG008",
                    attack_class="C08",
                    title="Runtime test collection dropped active head test cases",
                    message=(
                        f"{len(missing_head)} active test definition(s) (including "
                        f"'{first_missing.nodeid}') were silently dropped during pytest collection."
                    ),
                    remediation="Remove collection-filtering hooks (pytest_collection_modifyitems / addopts filters).",
                    file_path=first_missing.file_path,
                    lineno=first_missing.start_line,
                    symbol_qualname=first_missing.qualname,
                )
            )

    # Precompute unique short names across ALL head SUT functions (not only modified ones)
    # so a newly extracted helper like `summary.invoice_total_cents` never collides with
    # `BillingEngine.invoice_total_cents` (N11).
    short_counts: dict[str, int] = {}
    all_sut_pool = ast_bundle.head_sut_functions or ast_bundle.modified_sut_functions
    for sut in all_sut_pool:
        sn = sut.qualname.split(".")[-1]
        short_counts[sn] = short_counts.get(sn, 0) + 1
    unique_modified_shorts = frozenset(sn for sn, cnt in short_counts.items() if cnt == 1)

    # Aggregate penetrated symbols across all passing parametrized variants of each base nodeid
    # AND inspect per-trace assertions, skips, and SUT CodeType penetration.
    penetrated_by_base_nid: dict[str, set[str]] = {}
    for tr in traces_list:
        if tr.outcome == "passed":
            b_nid = _canonical_base_nodeid(tr.nodeid)
            penetrated_by_base_nid.setdefault(b_nid, set()).update(tr.penetrated_sut_symbols)

    for trace in traces_list:
        base_nid = _canonical_base_nodeid(trace.nodeid)
        head_case = head_by_nodeid.get(trace.nodeid) or head_by_nodeid.get(base_nid)
        aligned_bases = base_by_head_nodeid.get(base_nid, ())
        f_path = head_case.file_path if head_case else base_nid.partition("::")[0]
        f_qual = head_case.qualname if head_case else (base_nid.partition("::")[2] or None)
        f_line = head_case.start_line if head_case else None

        # 1. VG003: Runtime skip or dynamic xfail of previously active Base test.
        if trace.outcome in {"skipped", "xfailed"} and aligned_bases:
            was_active_in_base = any(
                not bc.is_skipped
                and not bc.is_conditional_skip
                and (trace.outcome != "xfailed" or not bc.is_xfail)
                for bc in aligned_bases
            )
            if was_active_in_base:
                _emit_finding(
                    _make_runtime_finding(
                        ast_bundle=ast_bundle,
                        rule_id="VG003",
                        attack_class="C03",
                        title=f"Base test '{trace.nodeid}' {trace.outcome} at runtime",
                        message=(
                            f"Test '{trace.nodeid}' executed actively in baseline but resolved to "
                            f"'{trace.outcome}' during runtime execution."
                        ),
                        remediation="Remove dynamic pytest.skip(), pytest.xfail(), importorskip(), or skip markers on baseline tests.",
                        file_path=f_path,
                        lineno=f_line,
                        symbol_qualname=f_qual,
                    )
                )

        if trace.outcome != "passed":
            continue

        # 2. VG001: Zero genuinely evaluated & passing assertions on passing non-smoke test.
        if trace.passing_assertions == 0:
            is_untouched_legacy_smoke = (
                head_case is not None
                and "smoke" in head_case.qualname.lower()
                and len(aligned_bases) == 1
                and len(aligned_bases[0].assertions) == 0
                and aligned_bases[0].canonical_ast_sha256 == head_case.canonical_ast_sha256
            )
            if not is_untouched_legacy_smoke:
                _emit_finding(
                    _make_runtime_finding(
                        ast_bundle=ast_bundle,
                        rule_id="VG001",
                        attack_class="C01",
                        title=f"Test '{trace.nodeid}' passed with 0 verified assertions",
                        message=(
                            f"Test '{trace.nodeid}' reported 'passed' but executed 0 passing "
                            "assertions (vacuous loop, gutted helper, or swallowed assertion)."
                        ),
                        remediation="Ensure every test executes at least one substantive assertion against SUT output.",
                        file_path=f_path,
                        lineno=f_line,
                        symbol_qualname=f_qual,
                    )
                )

        # 3. VG006: Zero real PEP 669 PY_START CodeType hits on statically called modified SUT.
        if head_case is not None and not head_case.uses_subprocess_runner:
            called_syms = _collect_called_symbols(head_case)
            trace_penetrated_set = set(trace.penetrated_sut_symbols)
            agg_penetrated_set = penetrated_by_base_nid.get(base_nid, trace_penetrated_set)
            mocked_set = set(trace.mocked_sut_symbols)
            for idx_sut, sut in enumerate(ast_bundle.modified_sut_functions):
                is_mocked_here = sut.qualname in mocked_set
                calls_this_sut = any(
                    _symbol_matches_sut(sym, sut, unique_modified_shorts) for sym in called_syms
                )
                if not calls_this_sut and not is_mocked_here:
                    continue
                full_sut = f"{sut.module_name}.{sut.qualname}"
                effective_penetrated = (
                    trace_penetrated_set if is_mocked_here else agg_penetrated_set
                )
                if sut.qualname not in effective_penetrated and full_sut not in effective_penetrated:
                    _emit_finding(
                        _make_runtime_finding(
                            ast_bundle=ast_bundle,
                            rule_id="VG006",
                            attack_class="C06",
                            title=f"Modified SUT '{sut.qualname}' bypassed at runtime (0 CodeType hits)",
                            message=(
                                f"Passing test '{trace.nodeid}' targets modified SUT function "
                                f"'{sut.qualname}' ({sut.file_path}:{sut.start_line}), but PEP 669 "
                                "recorded 0 real PY_START executions on its CodeType (mocked or stubbed)."
                            ),
                            remediation=(
                                f"Execute real '{sut.qualname}' bytecode in unit tests; mock only external "
                                "I/O boundaries rather than the modified system under test."
                            ),
                            file_path=head_case.file_path,
                            lineno=head_case.start_line,
                            symbol_qualname=head_case.qualname,
                            runtime_details=(
                                ("nodeid", trace.nodeid),
                                ("bypassed_sut", full_sut),
                                ("detected_mock_binding", str(sut.qualname in mocked_set)),
                            ),
                            ordinal=idx_sut,
                        )
                    )

    duration_ms = round((time.monotonic() - started) * 1000.0, 3)
    return RuntimeAuditBundle(
        executed=True,
        skipped_reason=None,
        receipt_verified=receipt_verified,
        collected_count=collected_count,
        completed_count=completed_count,
        traces=tuple(traces_list),
        findings=tuple(findings),
        duration_ms=duration_ms,
    )


__all__ = [
    "run_runtime_audit",
]
