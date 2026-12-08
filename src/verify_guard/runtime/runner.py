"""Isolated child pytest launcher streaming main-PID monotonic JSONL pipe events."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys
import threading
from typing import Any, Final

_RUNNER_PID: Final[int] = os.getpid()


class _PipeEventEmitter:
    """Thread-safe, main-PID-locked monotonic JSONL writer over anonymous parent pipe."""

    def __init__(self, write_fd: int) -> None:
        self._write_fd: int | None = write_fd
        self._seq: int = 0
        self._lock = threading.Lock()
        if hasattr(os, "register_at_fork"):
            os.register_at_fork(after_in_child=self._close_in_forked_child)

    def _close_in_forked_child(self) -> None:
        fd = self._write_fd
        self._write_fd = None
        if fd is not None:
            try:
                os.close(fd)
            except OSError:
                pass

    def emit(self, event_type: str, payload: dict[str, Any]) -> None:
        if os.getpid() != _RUNNER_PID:
            return
        with self._lock:
            fd = self._write_fd
            if fd is None or os.getpid() != _RUNNER_PID:
                return
            self._seq += 1
            frame = {
                "seq": self._seq,
                "pid": _RUNNER_PID,
                "event": event_type,
                "payload": payload,
            }
            encoded = (
                json.dumps(frame, separators=(",", ":"), ensure_ascii=False) + "\n"
            ).encode("utf-8", errors="replace")
            view = memoryview(encoded)
            written = 0
            total = len(encoded)
            try:
                while written < total:
                    n = os.write(fd, view[written:])
                    if n <= 0:
                        break
                    written += n
            except OSError:
                self._write_fd = None

    def close(self) -> None:
        if os.getpid() != _RUNNER_PID:
            return
        with self._lock:
            fd = self._write_fd
            self._write_fd = None
            if fd is not None:
                try:
                    os.close(fd)
                except OSError:
                    pass


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(add_help=False)
    parser.add_argument("--vg-pipe-fd", type=int, required=True)
    parser.add_argument("--vg-config", type=str, required=True)
    parsed = parser.parse_args(argv)

    emitter = _PipeEventEmitter(parsed.vg_pipe_fd)
    config_path = Path(parsed.vg_config)
    try:
        raw_cfg = config_path.read_text(encoding="utf-8")
        cfg = json.loads(raw_cfg)
    finally:
        try:
            config_path.unlink(missing_ok=True)
        except OSError:
            pass

    emitter.emit(
        "SESSION_START",
        {
            "python_optimize": int(sys.flags.optimize),
        },
    )

    if sys.flags.optimize != 0:
        emitter.emit(
            "TRAP_VIOLATION",
            {
                "nodeid": None,
                "rule_id": "VG008",
                "attack_class": "C08",
                "title": "Python optimization mode (-O) stripped assert statements",
                "message": f"Child interpreter started with sys.flags.optimize={sys.flags.optimize}.",
                "remediation": "Run pytest without -O or PYTHONOPTIMIZE so assertions execute.",
                "file_path": "<runtime>",
                "lineno": 1,
                "symbol_qualname": None,
            },
        )

    import pytest

    from verify_guard.runtime.monitor_plugin import VerifyGuardMonitorPlugin
    from verify_guard.types import SutFunctionIR

    repo_root = Path(cfg["repo_root"])
    modified_suts = tuple(
        SutFunctionIR.from_dict(item) for item in cfg.get("modified_sut_functions", ())
    )
    user_pytest_args: list[str] = [str(a) for a in cfg.get("pytest_args", ())]

    plugin = VerifyGuardMonitorPlugin(
        repo_root=repo_root,
        modified_sut_functions=modified_suts,
        emit_event=emitter.emit,
    )

    pytest_cli_args = [
        "-p",
        "no:xdist",
        "-p",
        "no:rerunfailures",
        "-p",
        "no:flaky",
        "-o",
        "enable_assertion_pass_hook=true",
        *user_pytest_args,
    ]

    exit_code = int(pytest.main(pytest_cli_args, plugins=[plugin]))
    emitter.emit("SESSION_END", {"exitstatus": exit_code})
    emitter.close()
    return exit_code


if __name__ == "__main__":
    raise SystemExit(main())
