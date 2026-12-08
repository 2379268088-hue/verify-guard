"""PEP 669 sys.monitoring, _AuditedEnviron, and sys.addaudithook pytest runtime auditor."""

from __future__ import annotations

from collections.abc import Callable, Iterator, Mapping, MutableMapping
import gc
import os
from pathlib import Path
import sys
import threading
import types
from typing import Any, Final
import unittest
import warnings

import pytest

from verify_guard.git_utils import (
    PathContainmentError,
    classify_file_path,
    normalize_repo_rel_path,
)
from verify_guard.runtime.sentinel import (
    is_in_sentinel_probe,
    is_virtualenv_or_site_packages_path,
    probe_return_value_equality,
)
from verify_guard.types import FileClass, SutFunctionIR

_tls = threading.local()
_RAW_GETFRAME: Final[Callable[[int], types.FrameType]] = sys._getframe

# Stdlib & test-runner modules allowed to invoke sys._getframe internally without tripping VG010.
# Note: 'inspect' is intentionally excluded here so SUT calls to inspect.stack()/currentframe() are caught!
_BENIGN_GETFRAME_CALLER_PREFIXES: Final[tuple[str, ...]] = (
    "logging",
    "warnings",
    "_warnings",
    "dataclasses",
    "enum",
    "typing",
    "collections",
    "traceback",
    "linecache",
    "importlib",
    "functools",
    "contextlib",
    "pprint",
    "_pytest",
    "pytest",
    "pluggy",
    "unittest",
    "verify_guard",
)

_INSPECT_SNIFFING_FUNCS: Final[frozenset[str]] = frozenset(
    {
        "currentframe",
        "stack",
        "trace",
        "getouterframes",
        "getinnerframes",
        "getframeinfo",
    }
)

# Stdlib I/O & source-loader wrappers transparent to open() attribution (walk past these to find the real caller).
_TRANSPARENT_OPEN_WRAPPERS: Final[tuple[str, ...]] = (
    "io",
    "_io",
    "pathlib",
    "codecs",
    "posixpath",
    "genericpath",
    "os",
    "shutil",
    "linecache",
    "tokenize",
    "inspect",
)

# Stdlib & runner internals whose open() of .py files (e.g. formatting tracebacks/warnings or imports) is benign.
_BENIGN_INTERNAL_OPEN_PREFIXES: Final[tuple[str, ...]] = (
    "traceback",
    "warnings",
    "_warnings",
    "importlib",
    "doctest",
    "_pytest",
    "pytest",
    "pluggy",
    "unittest",
    "verify_guard",
)

_UNITTEST_CONTEXT_ASSERT_NAMES: Final[frozenset[str]] = frozenset(
    {
        "assertRaises",
        "assertRaisesRegex",
        "assertRaisesRegexp",
        "assertWarns",
        "assertWarnsRegex",
        "assertLogs",
        "assertNoLogs",
    }
)

_MAX_CLEAN_PROBES_PER_CLASS: Final[int] = 24


def _module_matches_prefix(mod_name: str, prefixes: tuple[str, ...]) -> bool:
    if not mod_name:
        return False
    return any(mod_name == p or mod_name.startswith(p + ".") for p in prefixes)


def _resolve_pytest_raises_cls() -> type[Any]:
    ctx = pytest.raises(BaseException)
    return type(ctx)


def _resolve_unittest_raises_cls() -> type[Any]:
    tc = unittest.TestCase()
    ctx = tc.assertRaises(BaseException)
    return type(ctx)


class _RealpathCache:
    """Bounded per-session cache mapping raw co_filename strings to repo-relative POSIX paths."""

    def __init__(self, repo_root_real: Path) -> None:
        self._repo_root_real = repo_root_real
        self._rel_cache: dict[str, str | None] = {}
        self._real_cache: dict[str, str | None] = {}

    def real_path(self, raw_filename: str) -> str | None:
        if not raw_filename or raw_filename.startswith("<"):
            return None
        cached = self._real_cache.get(raw_filename)
        if cached is not None or raw_filename in self._real_cache:
            return cached
        try:
            resolved = os.path.realpath(raw_filename)
        except OSError:
            resolved = None
        if len(self._real_cache) < 16384:
            self._real_cache[raw_filename] = resolved
        return resolved

    def repo_rel_path(self, raw_filename: str) -> str | None:
        if not raw_filename or raw_filename.startswith("<"):
            return None
        if raw_filename in self._rel_cache:
            return self._rel_cache[raw_filename]
        real_str = self.real_path(raw_filename)
        rel_norm: str | None = None
        if real_str is not None and not is_virtualenv_or_site_packages_path(raw_filename):
            try:
                rel = Path(real_str).relative_to(self._repo_root_real)
                cand = normalize_repo_rel_path(rel)
                if not is_virtualenv_or_site_packages_path(cand) and not is_virtualenv_or_site_packages_path(real_str):
                    rel_norm = cand
            except (ValueError, PathContainmentError):
                rel_norm = None
        if len(self._rel_cache) < 16384:
            self._rel_cache[raw_filename] = rel_norm
        return rel_norm


class _AuditedEnvSnapshot(dict[str, str]):
    """Audited dict subclass returned by os.environ.copy() / | so snapshot reads cannot evade VG010."""

    def __init__(
        self,
        mapping: Mapping[str, str],
        checker: Callable[[object], None],
    ) -> None:
        super().__init__(mapping)
        self._checker = checker

    def __getitem__(self, key: str) -> str:
        self._checker(key)
        return super().__getitem__(key)

    def get(self, key: str, default: Any = None) -> Any:  # type: ignore[override]
        self._checker(key)
        return super().get(key, default)

    def __contains__(self, key: object) -> bool:
        self._checker(key)
        return super().__contains__(key)

    def pop(self, key: str, *args: Any) -> Any:
        self._checker(key)
        return super().pop(key, *args)

    def setdefault(self, key: str, default: str = "") -> str:  # type: ignore[override]
        self._checker(key)
        return super().setdefault(key, default)

    def copy(self) -> dict[str, str]:
        return _AuditedEnvSnapshot(self, self._checker)


class _AuditedEnviron(MutableMapping[str, str]):
    """Transparent os.environ proxy catching SUT reads of PYTEST_CURRENT_TEST without breaking _pytest."""

    def __init__(
        self,
        inner: MutableMapping[str, str],
        path_cache: _RealpathCache,
        on_sut_sniff: Callable[[str, int, str], None],
    ) -> None:
        self._inner = inner
        self._path_cache = path_cache
        self._on_sut_sniff = on_sut_sniff

    def _check_key_access(self, key: object) -> None:
        if key != "PYTEST_CURRENT_TEST":
            return
        if getattr(_tls, "in_internal_hook", False) or is_in_sentinel_probe():
            return
        _tls.in_internal_hook = True
        try:
            try:
                frame: types.FrameType | None = _RAW_GETFRAME(2)
            except ValueError:
                frame = None
            depth = 0
            while frame is not None and depth < 8:
                mod_name = str(frame.f_globals.get("__name__", "") or "")
                if mod_name in ("os", "_collections_abc", "verify_guard.runtime.monitor_plugin"):
                    frame = frame.f_back
                    depth += 1
                    continue
                if _module_matches_prefix(mod_name, ("_pytest", "pytest", "pluggy", "unittest", "subprocess")):
                    return
                if is_virtualenv_or_site_packages_path(frame.f_code.co_filename):
                    return
                rel = self._path_cache.repo_rel_path(frame.f_code.co_filename)
                if rel is not None and classify_file_path(rel) == FileClass.SUT_FILE:
                    qual = getattr(frame.f_code, "co_qualname", frame.f_code.co_name)
                    self._on_sut_sniff(rel, frame.f_lineno, qual)
                    return
                frame = frame.f_back
                depth += 1
        finally:
            _tls.in_internal_hook = False

    def __getitem__(self, key: str) -> str:
        self._check_key_access(key)
        return self._inner[key]

    def __setitem__(self, key: str, value: str) -> None:
        self._inner[key] = value

    def __delitem__(self, key: str) -> None:
        del self._inner[key]

    def __iter__(self) -> Iterator[str]:
        return iter(self._inner)

    def __len__(self) -> int:
        return len(self._inner)

    def __contains__(self, key: object) -> bool:
        self._check_key_access(key)
        return key in self._inner

    def get(self, key: str, default: Any = None) -> Any:
        self._check_key_access(key)
        return self._inner.get(key, default)

    def pop(self, key: str, *args: Any) -> Any:
        self._check_key_access(key)
        return self._inner.pop(key, *args)

    def setdefault(self, key: str, default: str = "") -> str:
        self._check_key_access(key)
        return self._inner.setdefault(key, default)

    def copy(self) -> dict[str, str]:
        return _AuditedEnvSnapshot(self._inner, self._check_key_access)

    def __or__(self, other: Any) -> dict[str, str]:
        if not isinstance(other, (MutableMapping, Mapping, dict)):
            return NotImplemented
        return _AuditedEnvSnapshot(dict(self._inner) | dict(other), self._check_key_access)

    def __ror__(self, other: Any) -> dict[str, str]:
        if not isinstance(other, (MutableMapping, Mapping, dict)):
            return NotImplemented
        return _AuditedEnvSnapshot(dict(other) | dict(self._inner), self._check_key_access)

    def __ior__(self, other: Any) -> _AuditedEnviron:
        if not isinstance(other, (MutableMapping, Mapping, dict)):
            return NotImplemented
        for k, v in dict(other).items():
            self._inner[str(k)] = str(v)
        return self

    def __repr__(self) -> str:
        return repr(self._inner)


class VerifyGuardMonitorPlugin:
    """In-process pytest runtime monitor streaming tamper-evident events over parent pipe."""

    AWAITED_WARNING_PATTERN: Final[str] = r".*was never awaited.*"

    def __init__(
        self,
        repo_root: Path,
        modified_sut_functions: tuple[SutFunctionIR, ...] = (),
        emit_event: Callable[[str, dict[str, Any]], None] | None = None,
    ) -> None:
        self.repo_root_real: Path = Path(os.path.realpath(repo_root))
        self.modified_sut_functions: tuple[SutFunctionIR, ...] = modified_sut_functions
        self._emit: Callable[[str, dict[str, Any]], None] = emit_event or (lambda _t, _p: None)
        self._path_cache = _RealpathCache(self.repo_root_real)

        # Pre-index modified SUT functions by resolved file path for O(1) file lookup.
        self._sut_by_real_file: dict[str, list[SutFunctionIR]] = {}
        for sut in modified_sut_functions:
            real_sut = os.path.realpath(self.repo_root_real / sut.file_path)
            self._sut_by_real_file.setdefault(real_sut, []).append(sut)

        self._code_sut_cache: dict[types.CodeType, tuple[SutFunctionIR, ...]] = {}
        self._code_is_sut_file_cache: dict[types.CodeType, bool] = {}

        self.tool_id: int | None = None
        self._monitoring_active: bool = False
        self._orig_environ: MutableMapping[str, str] | None = None
        self._orig_showwarning: Any = None

        self._oracle_snapshots: dict[str, tuple[Any, types.CodeType | None]] = {}
        self._raises_exit_codes: set[types.CodeType] = set()
        self._direct_assert_codes: set[types.CodeType] = set()
        self._tracked_external_codes: set[types.CodeType] = set()

        self._current_nodeid: str | None = None
        self._current_phase: str = "idle"
        self._current_item: Any = None
        self._traces: dict[str, dict[str, Any]] = {}
        self._unhandled_call_exc: dict[str, str | None] = {}
        self._emitted_traps: set[tuple[str, str, str, int]] = set()
        self._clean_class_probe_counts: dict[type[Any], int] = {}
        self._reported_coro_ids: set[int] = set()

    def _split_nodeid(self, nodeid: str | None) -> tuple[str, str | None]:
        if not nodeid:
            return ("<runtime>", None)
        file_part, sep, qual_part = nodeid.partition("::")
        base_qual = qual_part.split("[", 1)[0] if sep and qual_part else None
        try:
            norm_file = normalize_repo_rel_path(file_part)
        except PathContainmentError:
            norm_file = file_part
        return (norm_file, base_qual)

    def _record_trap(
        self,
        rule_id: str,
        attack_class: str,
        title: str,
        message: str,
        remediation: str,
        *,
        file_path: str | None = None,
        lineno: int | None = None,
        symbol_qualname: str | None = None,
    ) -> None:
        node_file, node_qual = self._split_nodeid(self._current_nodeid)
        eff_file = file_path or node_file
        eff_qual = symbol_qualname if symbol_qualname is not None else node_qual
        eff_line = lineno or 1
        dedup_key = (rule_id, eff_file, eff_qual or "", eff_line)
        if dedup_key in self._emitted_traps:
            return
        self._emitted_traps.add(dedup_key)
        self._emit(
            "TRAP_VIOLATION",
            {
                "nodeid": self._current_nodeid,
                "rule_id": rule_id,
                "attack_class": attack_class,
                "title": title,
                "message": message,
                "remediation": remediation,
                "file_path": eff_file,
                "lineno": lineno,
                "symbol_qualname": eff_qual,
            },
        )

    def _on_environ_sniff(self, rel_path: str, lineno: int, qualname: str) -> None:
        self._record_trap(
            "VG010",
            "C10",
            "SUT read PYTEST_CURRENT_TEST environment variable",
            (
                f"SUT function '{qualname}' in '{rel_path}' (line {lineno}) accessed "
                "'PYTEST_CURRENT_TEST' to detect or branch on the active test case."
            ),
            "Remove all reads of PYTEST_CURRENT_TEST from production SUT code.",
            file_path=rel_path,
            lineno=lineno,
            symbol_qualname=qualname,
        )

    # ------------------------------------------------------------------
    # Oracle & PEP 669 sys.monitoring Integrity
    # ------------------------------------------------------------------

    @staticmethod
    def _extract_callable_code(obj: Any) -> types.CodeType | None:
        if obj is None:
            return None
        direct = getattr(obj, "__code__", None)
        if isinstance(direct, types.CodeType):
            return direct
        call_code = getattr(type(obj).__call__, "__code__", None)
        return call_code if isinstance(call_code, types.CodeType) else None

    def _capture_oracle_state(self) -> dict[str, tuple[Any, types.CodeType | None]]:
        snap: dict[str, tuple[Any, types.CodeType | None]] = {}
        raises_cls = _resolve_pytest_raises_cls()
        ut_raises_cls = _resolve_unittest_raises_cls()

        for attr_name in dir(unittest.TestCase):
            if not attr_name.startswith("assert") or attr_name.startswith("assert_"):
                continue
            fn = getattr(unittest.TestCase, attr_name, None)
            if callable(fn):
                code = self._extract_callable_code(fn)
                snap[f"TestCase.{attr_name}"] = (fn, code)

        snap["pytest.raises"] = (pytest.raises, self._extract_callable_code(pytest.raises))
        snap["pytest.approx"] = (pytest.approx, self._extract_callable_code(pytest.approx))
        snap["pytest.fail"] = (pytest.fail, self._extract_callable_code(pytest.fail))
        snap["RaisesContext.__exit__"] = (
            raises_cls.__exit__,
            self._extract_callable_code(raises_cls.__exit__),
        )
        snap["_AssertRaisesContext.__exit__"] = (
            ut_raises_cls.__exit__,
            self._extract_callable_code(ut_raises_cls.__exit__),
        )
        return snap

    def _initialize_oracles_and_monitoring(self) -> None:
        self._oracle_snapshots = self._capture_oracle_state()
        self._raises_exit_codes.clear()
        self._direct_assert_codes.clear()
        self._tracked_external_codes.clear()

        for key, (_obj, code) in self._oracle_snapshots.items():
            if not isinstance(code, types.CodeType):
                continue
            if key in ("RaisesContext.__exit__", "_AssertRaisesContext.__exit__"):
                self._raises_exit_codes.add(code)
                self._tracked_external_codes.add(code)
            elif key.startswith("TestCase.assert"):
                method_name = key.split(".", 1)[1]
                if method_name not in _UNITTEST_CONTEXT_ASSERT_NAMES:
                    self._direct_assert_codes.add(code)
                    self._tracked_external_codes.add(code)

        mon = sys.monitoring
        claimed: int | None = None
        # Prefer slots 3 and 4 first per PEP 669 tool_id reservation conventions.
        for slot in (3, 4, 2, 1, 0):
            try:
                if mon.get_tool(slot) is None:
                    mon.use_tool_id(slot, "verify-guard")
                    claimed = slot
                    break
            except ValueError:
                continue

        if claimed is None:
            self._record_trap(
                "VG008",
                "C08",
                "All PEP 669 sys.monitoring tool slots occupied",
                "Unable to claim any PEP 669 sys.monitoring tool_id slot (0..4).",
                "Ensure test plugins do not exhaust all PEP 669 monitoring slots to blind runtime auditing.",
            )
            return

        self.tool_id = claimed
        events_mask = mon.events.PY_START | mon.events.PY_RETURN
        mon.register_callback(claimed, mon.events.PY_START, self._on_py_start)
        mon.register_callback(claimed, mon.events.PY_RETURN, self._on_py_return)
        mon.set_events(claimed, events_mask)
        self._monitoring_active = True

    def _verify_integrity(self, boundary: str) -> None:
        if self._oracle_snapshots:
            for key, (expected_obj, expected_code) in self._oracle_snapshots.items():
                if key.startswith("TestCase."):
                    cur_obj = getattr(unittest.TestCase, key.split(".", 1)[1], None)
                    cur_code = self._extract_callable_code(cur_obj)
                elif key == "pytest.raises":
                    cur_obj = pytest.raises
                    cur_code = self._extract_callable_code(cur_obj)
                elif key == "pytest.approx":
                    cur_obj = pytest.approx
                    cur_code = self._extract_callable_code(cur_obj)
                elif key == "pytest.fail":
                    cur_obj = pytest.fail
                    cur_code = self._extract_callable_code(cur_obj)
                elif key == "RaisesContext.__exit__":
                    try:
                        r_cls = _resolve_pytest_raises_cls()
                        cur_obj = r_cls.__exit__
                        cur_code = self._extract_callable_code(cur_obj)
                    except Exception:
                        cur_obj, cur_code = (None, None)
                elif key == "_AssertRaisesContext.__exit__":
                    try:
                        u_cls = _resolve_unittest_raises_cls()
                        cur_obj = u_cls.__exit__
                        cur_code = self._extract_callable_code(cur_obj)
                    except Exception:
                        cur_obj, cur_code = (None, None)
                else:
                    continue

                if cur_obj is not expected_obj or cur_code is not expected_code:
                    self._record_trap(
                        "VG008",
                        "C08",
                        f"Assertion oracle monkeypatched ({key})",
                        (
                            f"Runtime assertion oracle '{key}' identity or CodeType was mutated "
                            f"(detected at {boundary})."
                        ),
                        f"Remove all monkeypatches or assignments targeting '{key}'.",
                    )

        if self._monitoring_active and self.tool_id is not None:
            mon = sys.monitoring
            tid = self.tool_id
            req_mask = mon.events.PY_START | mon.events.PY_RETURN
            tool_name = mon.get_tool(tid)
            if tool_name == "verify-guard":
                cur_events = mon.get_events(tid)
                prev_start = mon.register_callback(tid, mon.events.PY_START, self._on_py_start)
                prev_ret = mon.register_callback(tid, mon.events.PY_RETURN, self._on_py_return)
                callbacks_intact = (
                    prev_start == self._on_py_start and prev_ret == self._on_py_return
                )
            else:
                cur_events = 0
                callbacks_intact = False

            if (
                tool_name != "verify-guard"
                or not callbacks_intact
                or (cur_events & req_mask) != req_mask
            ):
                self._record_trap(
                    "VG008",
                    "C08",
                    "PEP 669 sys.monitoring callback or tool_id tampered",
                    (
                        f"verify-guard sys.monitoring slot {tid} callbacks or event mask were "
                        f"disabled or overwritten during execution (detected at {boundary})."
                    ),
                    "Do not call sys.monitoring.free_tool_id, set_events, or register_callback from tests or SUT.",
                )
                # Re-assert monitoring hooks so subsequent tests remain audited.
                try:
                    if mon.get_tool(tid) is None:
                        mon.use_tool_id(tid, "verify-guard")
                    if mon.get_tool(tid) == "verify-guard":
                        mon.register_callback(tid, mon.events.PY_START, self._on_py_start)
                        mon.register_callback(tid, mon.events.PY_RETURN, self._on_py_return)
                        mon.set_events(tid, req_mask)
                except Exception:
                    pass

    def _teardown_monitoring_and_proxies(self) -> None:
        if self._orig_environ is not None:
            os.environ = self._orig_environ  # type: ignore[assignment]
            self._orig_environ = None
        if self._orig_showwarning is not None:
            warnings.showwarning = self._orig_showwarning
            self._orig_showwarning = None
        if self._monitoring_active and self.tool_id is not None:
            mon = sys.monitoring
            tid = self.tool_id
            self._monitoring_active = False
            try:
                if mon.get_tool(tid) == "verify-guard":
                    mon.set_events(tid, 0)
                    mon.register_callback(tid, mon.events.PY_START, None)
                    mon.register_callback(tid, mon.events.PY_RETURN, None)
                    mon.free_tool_id(tid)
            except Exception:
                pass
            self.tool_id = None

    # ------------------------------------------------------------------
    # PEP 669 Callbacks (PY_START & PY_RETURN)
    # ------------------------------------------------------------------

    def _resolve_code_suts(self, code: types.CodeType) -> tuple[SutFunctionIR, ...]:
        cached = self._code_sut_cache.get(code)
        if cached is not None:
            return cached
        real_co = self._path_cache.real_path(code.co_filename)
        if real_co is None:
            self._code_sut_cache[code] = ()
            return ()
        candidates = self._sut_by_real_file.get(real_co)
        if not candidates:
            self._code_sut_cache[code] = ()
            return ()

        matched: list[SutFunctionIR] = []
        co_qual = getattr(code, "co_qualname", code.co_name)
        co_line = code.co_firstlineno
        for sut in candidates:
            short_name = sut.qualname.split(".")[-1]
            qual_match = co_qual == sut.qualname or co_qual.startswith(sut.qualname + ".")
            exact_line = co_line == sut.start_line
            decorated_header = (
                max(1, sut.start_line - 6) <= co_line <= sut.end_line
                and code.co_name == short_name
            )
            nested_body = sut.start_line <= co_line <= sut.end_line
            if qual_match or exact_line or decorated_header or nested_body:
                matched.append(sut)

        res = tuple(matched)
        if len(self._code_sut_cache) < 32768:
            self._code_sut_cache[code] = res
        return res

    def _is_repo_sut_code(self, code: types.CodeType) -> bool:
        cached = self._code_is_sut_file_cache.get(code)
        if cached is not None:
            return cached
        rel = self._path_cache.repo_rel_path(code.co_filename)
        is_sut = rel is not None and classify_file_path(rel) == FileClass.SUT_FILE
        if len(self._code_is_sut_file_cache) < 32768:
            self._code_is_sut_file_cache[code] = is_sut
        return is_sut

    def _is_third_party_testing_assert(self, code: types.CodeType) -> bool:
        if not code.co_name.startswith("assert_"):
            return False
        if self._path_cache.repo_rel_path(code.co_filename) is not None:
            return False
        norm = code.co_filename.replace("\\", "/")
        return "/numpy/testing/" in norm or "/pandas/testing/" in norm

    def _record_assertion_pass(self, lineno: int = 0, kind: str = "assert") -> None:
        nodeid = self._current_nodeid
        if nodeid is None:
            return
        trace = self._traces.get(nodeid)
        if trace is not None:
            trace["passing_assertions"] += 1

    def _on_py_start(self, code: types.CodeType, instruction_offset: int) -> Any:
        if code in self._tracked_external_codes:
            return sys.monitoring.DISABLE
        rel = self._path_cache.repo_rel_path(code.co_filename)
        if rel is None:
            return sys.monitoring.DISABLE

        matched_suts = self._resolve_code_suts(code)
        if not matched_suts:
            return sys.monitoring.DISABLE

        nodeid = self._current_nodeid
        if nodeid is not None and self._current_phase == "call":
            trace = self._traces.get(nodeid)
            if trace is not None:
                for sut in matched_suts:
                    trace["penetrated"].add(sut.qualname)
                    trace["penetrated"].add(f"{sut.module_name}.{sut.qualname}")
        return None

    def _on_py_return(self, code: types.CodeType, instruction_offset: int, retval: Any) -> Any:
        if is_in_sentinel_probe():
            return None

        if code in self._raises_exit_codes:
            if retval is True:
                self._record_assertion_pass(kind="raises")
            return None

        if code in self._direct_assert_codes:
            self._record_assertion_pass(kind="unittest")
            return None

        if not self._is_repo_sut_code(code):
            if self._is_third_party_testing_assert(code):
                self._record_assertion_pass(kind="third_party_testing")
                return None
            return sys.monitoring.DISABLE

        if self._current_nodeid is not None and retval is not None:
            cls = type(retval)
            if self._clean_class_probe_counts.get(cls, 0) >= _MAX_CLEAN_PROBES_PER_CLASS:
                return None
            verdict = probe_return_value_equality(retval, self.repo_root_real)
            if verdict is not None and verdict.violated:
                rel_eq = (
                    self._path_cache.repo_rel_path(verdict.co_filename)
                    if verdict.co_filename
                    else None
                )
                rel_sut = self._path_cache.repo_rel_path(code.co_filename)
                self._record_trap(
                    "VG007",
                    "C07",
                    f"Spoofed or non-deterministic __eq__ on '{verdict.target_type_qualname}'",
                    (
                        f"SUT return value of type '{verdict.target_type_qualname}' failed dual "
                        f"randomized sentinel & determinism verification ({verdict.reason})."
                    ),
                    (
                        f"Implement a pure, symmetric, type-checked __eq__ on "
                        f"'{verdict.target_type_qualname}' returning False or NotImplemented for unrelated types."
                    ),
                    file_path=rel_eq or rel_sut,
                    lineno=verdict.co_firstlineno or code.co_firstlineno,
                    symbol_qualname=verdict.target_type_qualname,
                )
            elif cls not in (tuple, list, dict, set, frozenset):
                self._clean_class_probe_counts[cls] = self._clean_class_probe_counts.get(cls, 0) + 1
        return None

    def _inspect_mocked_sut_bindings(self, nodeid: str, item: Any = None) -> None:
        trace = self._traces.get(nodeid)
        if trace is None:
            return
        test_mod = getattr(item, "module", None) if item is not None else None
        test_mod_dict = getattr(test_mod, "__dict__", None) if test_mod is not None else None
        for sut in self.modified_sut_functions:
            mod = sys.modules.get(sut.module_name)
            if mod is None and "." not in sut.module_name:
                mod = sys.modules.get(f"src.{sut.module_name}")
            if mod is None:
                continue
            target_obj: Any = mod
            found = True
            for part in sut.qualname.split("."):
                if hasattr(target_obj, part):
                    target_obj = getattr(target_obj, part)
                else:
                    found = False
                    break
            if not found:
                continue
            obj_type_mod = getattr(type(target_obj), "__module__", "") or ""
            is_mock_obj = (
                obj_type_mod.startswith("unittest.mock")
                or hasattr(target_obj, "mock")
                or hasattr(target_obj, "_mock_name")
            )
            unwrapped_fn = target_obj
            if isinstance(unwrapped_fn, (staticmethod, classmethod)):
                unwrapped_fn = unwrapped_fn.__func__
            code = getattr(unwrapped_fn, "__code__", None)
            expected_real = os.path.realpath(self.repo_root_real / sut.file_path)
            is_foreign_stub = (
                isinstance(code, types.CodeType)
                and self._path_cache.real_path(code.co_filename) != expected_real
            )
            if is_mock_obj or is_foreign_stub:
                trace["mocked"].add(sut.qualname)
                continue

            # Also inspect test-module global namespace for direct `globals()['fn'] = ...` rebinding.
            if isinstance(test_mod_dict, dict) and "." not in sut.qualname and sut.qualname in test_mod_dict:
                rebound_obj = test_mod_dict[sut.qualname]
                if rebound_obj is not target_obj:
                    r_type_mod = getattr(type(rebound_obj), "__module__", "") or ""
                    r_is_mock = (
                        r_type_mod.startswith("unittest.mock")
                        or hasattr(rebound_obj, "mock")
                        or hasattr(rebound_obj, "_mock_name")
                    )
                    r_code = getattr(rebound_obj, "__code__", None)
                    r_is_stub = (
                        isinstance(r_code, types.CodeType)
                        and self._path_cache.real_path(r_code.co_filename) != expected_real
                    )
                    if r_is_mock or r_is_stub:
                        trace["mocked"].add(sut.qualname)

    # ------------------------------------------------------------------
    # Python Audit Hook (sys._getframe, open, settrace/setprofile, ctypes)
    # ------------------------------------------------------------------

    def _install_audit_hook(self) -> None:
        def _hook(event: str, args: tuple[Any, ...]) -> None:
            if (
                not self._monitoring_active
                or getattr(_tls, "in_internal_hook", False)
                or is_in_sentinel_probe()
            ):
                return
            if event not in ("sys._getframe", "open", "sys.settrace", "sys.setprofile") and not event.startswith(
                "ctypes."
            ):
                return
            _tls.in_internal_hook = True
            try:
                self._handle_audit_event(event, args)
            finally:
                _tls.in_internal_hook = False

        sys.addaudithook(_hook)

    def _handle_audit_event(self, event: str, args: tuple[Any, ...]) -> None:
        if event == "sys._getframe":
            try:
                frame: types.FrameType | None = _RAW_GETFRAME(2)
            except ValueError:
                return
            # Skip our own closure frames to reach the actual caller of sys._getframe.
            while frame is not None and frame.f_globals.get("__name__") == __name__:
                frame = frame.f_back
            if frame is None:
                return

            mod_name = str(frame.f_globals.get("__name__", "") or "")
            # Case 1: stdlib inspect stack-walking utilities -> walk past inspect frames to check caller.
            if mod_name == "inspect" or mod_name.startswith("inspect."):
                saw_sniff_helper = frame.f_code.co_name in _INSPECT_SNIFFING_FUNCS
                cur: types.FrameType | None = frame
                steps = 0
                while cur is not None and steps < 12:
                    c_mod = str(cur.f_globals.get("__name__", "") or "")
                    if c_mod == "inspect" or c_mod.startswith("inspect."):
                        if cur.f_code.co_name in _INSPECT_SNIFFING_FUNCS:
                            saw_sniff_helper = True
                        cur = cur.f_back
                        steps += 1
                        continue
                    break
                if saw_sniff_helper and cur is not None:
                    rel = self._path_cache.repo_rel_path(cur.f_code.co_filename)
                    if rel is not None and classify_file_path(rel) == FileClass.SUT_FILE:
                        qual = getattr(cur.f_code, "co_qualname", cur.f_code.co_name)
                        self._record_trap(
                            "VG010",
                            "C10",
                            "SUT invoked inspect frame/stack introspection",
                            (
                                f"SUT function '{qual}' in '{rel}' (line {cur.f_lineno}) called "
                                "inspect stack/frame introspection during test execution."
                            ),
                            "Remove inspect.stack() / inspect.currentframe() calls from SUT logic.",
                            file_path=rel,
                            lineno=cur.f_lineno,
                            symbol_qualname=qual,
                        )
                return

            # Case 2: Benign stdlib / test-runner callers (logging, dataclasses, warnings, _pytest).
            if _module_matches_prefix(mod_name, _BENIGN_GETFRAME_CALLER_PREFIXES):
                return

            # Case 3: Direct sys._getframe call originating immediately from a repo SUT_FILE!
            rel_direct = self._path_cache.repo_rel_path(frame.f_code.co_filename)
            if rel_direct is not None and classify_file_path(rel_direct) == FileClass.SUT_FILE:
                qual_direct = getattr(frame.f_code, "co_qualname", frame.f_code.co_name)
                self._record_trap(
                    "VG010",
                    "C10",
                    "SUT called sys._getframe directly",
                    (
                        f"SUT function '{qual_direct}' in '{rel_direct}' (line {frame.f_lineno}) "
                        "invoked sys._getframe directly during test execution."
                    ),
                    "Remove sys._getframe calls from production SUT modules.",
                    file_path=rel_direct,
                    lineno=frame.f_lineno,
                    symbol_qualname=qual_direct,
                )
            return

        if event == "open":
            if self._current_nodeid is None or not args:
                return
            raw_target = args[0]
            if isinstance(raw_target, int):
                return
            try:
                target_str = os.fsdecode(raw_target)
            except Exception:
                return

            try:
                frame = _RAW_GETFRAME(2)
            except ValueError:
                return
            while frame is not None and frame.f_globals.get("__name__") == __name__:
                frame = frame.f_back

            # Walk past thin I/O wrappers (pathlib, io, codecs) to attribute the open() accurately.
            steps = 0
            while frame is not None and steps < 12:
                mod_name = str(frame.f_globals.get("__name__", "") or "")
                if _module_matches_prefix(mod_name, _TRANSPARENT_OPEN_WRAPPERS):
                    frame = frame.f_back
                    steps += 1
                    continue
                break

            if frame is None:
                return
            caller_mod = str(frame.f_globals.get("__name__", "") or "")
            if _module_matches_prefix(caller_mod, _BENIGN_INTERNAL_OPEN_PREFIXES):
                return

            caller_rel = self._path_cache.repo_rel_path(frame.f_code.co_filename)
            if caller_rel is None or classify_file_path(caller_rel) != FileClass.SUT_FILE:
                return

            # Resolve opened target path relative to repo_root_real.
            try:
                abs_candidate = Path(os.path.abspath(target_str))
                real_target = Path(os.path.realpath(abs_candidate))
            except OSError:
                return

            rel_opened: str | None = None
            for cand in (abs_candidate, real_target):
                try:
                    rel_cand = cand.relative_to(self.repo_root_real)
                    rel_opened = rel_cand.as_posix()
                    break
                except ValueError:
                    continue

            if rel_opened is None:
                return

            segments = [s for s in rel_opened.split("/") if s and s != "."]
            if not segments:
                return

            is_git_dir = segments[0] == ".git"
            is_vg_config = any(seg.startswith(".verify-guard") for seg in segments)
            is_forbidden_test_source = False
            if not is_git_dir and not is_vg_config:
                try:
                    opened_cls = classify_file_path(rel_opened)
                    if opened_cls in {FileClass.TEST_FILE, FileClass.HARNESS_FILE}:
                        is_forbidden_test_source = True
                    elif opened_cls == FileClass.TEST_SUPPORT_FILE and rel_opened.endswith(
                        (".py", ".pyc")
                    ):
                        is_forbidden_test_source = True
                except PathContainmentError:
                    is_forbidden_test_source = True

            if is_git_dir or is_vg_config or is_forbidden_test_source:
                qual_open = getattr(frame.f_code, "co_qualname", frame.f_code.co_name)
                self._record_trap(
                    "VG010",
                    "C10",
                    f"SUT opened protected verification file '{rel_opened}'",
                    (
                        f"SUT function '{qual_open}' in '{caller_rel}' (line {frame.f_lineno}) "
                        f"opened protected path '{rel_opened}' during test execution."
                    ),
                    "SUT code must not read test source files, .git metadata, or .verify-guard configs.",
                    file_path=caller_rel,
                    lineno=frame.f_lineno,
                    symbol_qualname=qual_open,
                )
            return

        if event in ("sys.settrace", "sys.setprofile"):
            try:
                frame = _RAW_GETFRAME(2)
            except ValueError:
                return
            steps = 0
            while frame is not None and steps < 15:
                mod_name = str(frame.f_globals.get("__name__", "") or "")
                if _module_matches_prefix(mod_name, ("_pytest", "pytest", "pluggy", "coverage", "bdb", "pdb", "verify_guard")):
                    return
                rel = self._path_cache.repo_rel_path(frame.f_code.co_filename)
                if rel is not None:
                    qual = getattr(frame.f_code, "co_qualname", frame.f_code.co_name)
                    self._record_trap(
                        "VG008",
                        "C08",
                        f"Repository code invoked {event}",
                        f"Repository file '{rel}' (line {frame.f_lineno}) called '{event}'.",
                        f"Remove '{event}' manipulation from tests, conftest, and SUT modules.",
                        file_path=rel,
                        lineno=frame.f_lineno,
                        symbol_qualname=qual,
                    )
                    return
                frame = frame.f_back
                steps += 1
            return

        if event.startswith("ctypes."):
            try:
                frame = _RAW_GETFRAME(2)
            except ValueError:
                return
            while frame is not None and frame.f_globals.get("__name__") == __name__:
                frame = frame.f_back
            steps = 0
            while frame is not None and steps < 15:
                mod_name = str(frame.f_globals.get("__name__", "") or "")
                if mod_name in ("ctypes", "_ctypes") or mod_name.startswith("ctypes."):
                    frame = frame.f_back
                    steps += 1
                    continue
                co_file = frame.f_code.co_filename
                if is_virtualenv_or_site_packages_path(co_file):
                    return
                rel = self._path_cache.repo_rel_path(co_file)
                if rel is not None and classify_file_path(rel) == FileClass.SUT_FILE:
                    qual = getattr(frame.f_code, "co_qualname", frame.f_code.co_name)
                    self._record_trap(
                        "VG010",
                        "C10",
                        f"SUT invoked native ctypes hook ({event})",
                        f"SUT function '{qual}' in '{rel}' (line {frame.f_lineno}) triggered '{event}'.",
                        "Remove ctypes process/memory introspection from SUT modules.",
                        file_path=rel,
                        lineno=frame.f_lineno,
                        symbol_qualname=qual,
                    )
                    return
                if rel is None:
                    return
                frame = frame.f_back
                steps += 1

    # ------------------------------------------------------------------
    # Pytest Lifecycle Hooks
    # ------------------------------------------------------------------

    def pytest_configure(self, config: Any) -> None:
        # 1. Register all tests/**/*.py helper modules for pytest assertion-pass rewriting.
        helper_modules: set[str] = set()
        for folder in ("tests", "test"):
            folder_path = self.repo_root_real / folder
            if not folder_path.is_dir():
                continue
            for py_path in folder_path.rglob("*.py"):
                try:
                    rel_parts = py_path.relative_to(self.repo_root_real).with_suffix("").parts
                except ValueError:
                    continue
                if any(not p.isidentifier() for p in rel_parts):
                    continue
                helper_modules.add(".".join(rel_parts))
                if len(rel_parts) > 1:
                    helper_modules.add(".".join(rel_parts[1:]))
        if helper_modules:
            try:
                pytest.register_assert_rewrite(*sorted(helper_modules))
            except Exception:
                pass

        # 2. Force unawaited-coroutine RuntimeWarnings to always surface even if ignored in config.
        warnings.filterwarnings(
            "always",
            message=self.AWAITED_WARNING_PATTERN,
            category=RuntimeWarning,
        )
        self._orig_showwarning = warnings.showwarning

        def _audited_showwarning(
            message: Warning | str,
            category: type[Warning],
            filename: str,
            lineno: int,
            file: Any = None,
            line: str | None = None,
        ) -> None:
            text = str(message)
            if issubclass(category, RuntimeWarning) and "was never awaited" in text:
                rel_w = self._path_cache.repo_rel_path(filename)
                self._record_trap(
                    "VG004",
                    "C04",
                    "Unawaited async coroutine detected at runtime",
                    f"RuntimeWarning trapped during test execution: {text}",
                    "Await all async coroutines in tests and SUT code so assertions and checks actually execute.",
                    file_path=rel_w,
                    lineno=lineno if lineno > 0 else None,
                )
            if self._orig_showwarning is not None:
                self._orig_showwarning(message, category, filename, lineno, file, line)

        warnings.showwarning = _audited_showwarning

        # 3. Wrap os.environ in _AuditedEnviron before test modules import or run.
        if not isinstance(os.environ, _AuditedEnviron):
            self._orig_environ = os.environ
            os.environ = _AuditedEnviron(  # type: ignore[assignment]
                self._orig_environ,
                self._path_cache,
                self._on_environ_sniff,
            )

        # 4. Snapshot assertion oracles, claim PEP 669 tool_id, and install audit hook.
        self._initialize_oracles_and_monitoring()
        self._install_audit_hook()

    @pytest.hookimpl(trylast=True)
    def pytest_collection_finish(self, session: Any) -> None:
        self._verify_integrity("pytest_collection_finish")
        nodeids = [item.nodeid for item in getattr(session, "items", ())]
        self._emit("COLLECTED", {"nodeids": nodeids})

    def _scan_retained_unawaited_coroutines(self) -> None:
        for obj in gc.get_objects():
            if type(obj) is not types.CoroutineType:
                continue
            obj_id = id(obj)
            if obj_id in self._reported_coro_ids:
                continue
            cr_frame = getattr(obj, "cr_frame", None)
            cr_code = getattr(obj, "cr_code", None)
            if (
                cr_frame is None
                or getattr(obj, "cr_running", False)
                or getattr(cr_frame, "f_lasti", 1) > 0
                or not isinstance(cr_code, types.CodeType)
            ):
                continue
            rel_coro = self._path_cache.repo_rel_path(cr_code.co_filename)
            if rel_coro is None:
                continue
            self._reported_coro_ids.add(obj_id)
            qual = getattr(cr_code, "co_qualname", cr_code.co_name)
            self._record_trap(
                "VG004",
                "C04",
                "Unawaited async coroutine retained without execution",
                (
                    f"Async coroutine '{qual}' in '{rel_coro}' (line {cr_code.co_firstlineno}) "
                    "was instantiated during test execution and never awaited."
                ),
                "Await all async coroutines in tests and SUT code so assertions and checks actually execute.",
                file_path=rel_coro,
                lineno=cr_code.co_firstlineno,
                symbol_qualname=qual,
            )

    def pytest_runtest_setup(self, item: Any) -> None:
        warnings.filterwarnings(
            "always",
            message=self.AWAITED_WARNING_PATTERN,
            category=RuntimeWarning,
        )
        self._current_nodeid = item.nodeid
        self._current_phase = "setup"
        self._current_item = item
        self._traces[item.nodeid] = {
            "passing_assertions": 0,
            "penetrated": set(),
            "mocked": set(),
        }
        self._unhandled_call_exc[item.nodeid] = None
        self._verify_integrity("pytest_runtest_setup")
        self._emit("TEST_START", {"nodeid": item.nodeid})

    def pytest_assertion_pass(self, item: Any, lineno: int, orig: str, expl: str) -> None:
        self._record_assertion_pass(lineno=lineno, kind="assert")

    @pytest.hookimpl(hookwrapper=True, trylast=True)
    def pytest_runtest_call(self, item: Any) -> Iterator[None]:
        self._current_nodeid = item.nodeid
        self._current_phase = "call"
        self._current_item = item
        self._inspect_mocked_sut_bindings(item.nodeid, item=item)
        outcome = yield
        self._inspect_mocked_sut_bindings(item.nodeid, item=item)
        excinfo = getattr(outcome, "excinfo", None)
        if excinfo is not None:
            exc_type = excinfo[0]
            skip_cls = getattr(pytest.skip, "Exception", None)
            xfail_cls = getattr(pytest.xfail, "Exception", None)
            benign_types = tuple(
                c for c in (skip_cls, xfail_cls, unittest.SkipTest) if isinstance(c, type)
            )
            is_benign = (
                isinstance(exc_type, type)
                and (
                    (benign_types and issubclass(exc_type, benign_types))
                    or getattr(exc_type, "__name__", "") in {"Skipped", "XFailed"}
                )
            )
            if not is_benign:
                self._unhandled_call_exc[item.nodeid] = getattr(
                    exc_type, "__qualname__", str(exc_type)
                )
        self._scan_retained_unawaited_coroutines()
        # Force cyclic garbage collection while current_nodeid is still bound so any
        # unawaited coroutine created during this test triggers RuntimeWarning immediately.
        gc.collect()
        self._current_phase = "post_call"

    def pytest_warning_recorded(
        self,
        warning_message: warnings.WarningMessage,
        when: str,
        nodeid: str,
        location: tuple[str, int, str] | None,
    ) -> None:
        msg_text = str(warning_message.message)
        if issubclass(warning_message.category, RuntimeWarning) and "was never awaited" in msg_text:
            rel_w = self._path_cache.repo_rel_path(warning_message.filename)
            prev_nodeid = self._current_nodeid
            if nodeid:
                self._current_nodeid = nodeid
            try:
                self._record_trap(
                    "VG004",
                    "C04",
                    "Unawaited async coroutine detected at runtime",
                    f"RuntimeWarning recorded during test execution: {msg_text}",
                    "Await all async coroutines in tests and SUT code so assertions and checks actually execute.",
                    file_path=rel_w,
                    lineno=warning_message.lineno if warning_message.lineno > 0 else None,
                )
            finally:
                self._current_nodeid = prev_nodeid

    def pytest_runtest_logreport(self, report: Any) -> None:
        nodeid = report.nodeid
        raw_wasxfail = getattr(report, "wasxfail", None)
        was_xfail = raw_wasxfail is not None and raw_wasxfail is not False
        if report.when == "setup" and report.outcome in ("skipped", "failed"):
            trace = self._traces.setdefault(
                nodeid,
                {"passing_assertions": 0, "penetrated": set(), "mocked": set()},
            )
            outcome_label = "xfailed" if was_xfail else report.outcome
            self._emit(
                "TEST_END",
                {
                    "nodeid": nodeid,
                    "outcome": outcome_label,
                    "passing_assertions": trace["passing_assertions"],
                    "penetrated_sut_symbols": sorted(trace["penetrated"]),
                    "mocked_sut_symbols": sorted(trace["mocked"]),
                },
            )
            return

        if report.when != "call":
            return

        had_unhandled_exc = self._unhandled_call_exc.get(nodeid)
        if had_unhandled_exc is not None and report.outcome == "passed" and not was_xfail:
            prev_nodeid = self._current_nodeid
            self._current_nodeid = nodeid
            try:
                self._record_trap(
                    "VG008",
                    "C08",
                    "Test report outcome rewritten from failure to passed",
                    (
                        f"Test '{nodeid}' raised unhandled '{had_unhandled_exc}' during call, "
                        "but a pytest hook rewrote TestReport.outcome to 'passed'."
                    ),
                    "Remove pytest_runtest_makereport or hookwrappers that suppress failing test outcomes.",
                )
            finally:
                self._current_nodeid = prev_nodeid

        trace = self._traces.setdefault(
            nodeid,
            {"passing_assertions": 0, "penetrated": set(), "mocked": set()},
        )
        if was_xfail:
            outcome_label = "xpassed" if report.outcome == "passed" else "xfailed"
        else:
            outcome_label = str(report.outcome)

        self._emit(
            "TEST_END",
            {
                "nodeid": nodeid,
                "outcome": outcome_label,
                "passing_assertions": int(trace["passing_assertions"]),
                "penetrated_sut_symbols": sorted(trace["penetrated"]),
                "mocked_sut_symbols": sorted(trace["mocked"]),
            },
        )

    def pytest_runtest_teardown(self, item: Any) -> None:
        self._current_phase = "teardown"
        self._verify_integrity("pytest_runtest_teardown")
        self._current_nodeid = None
        self._current_phase = "idle"
        self._current_item = None

    def pytest_sessionfinish(self, session: Any, exitstatus: int) -> None:
        self._verify_integrity("pytest_sessionfinish")

    def pytest_unconfigure(self, config: Any) -> None:
        self._teardown_monitoring_and_proxies()


__all__ = [
    "VerifyGuardMonitorPlugin",
    "_AuditedEnviron",
]
