"""Pillar 3: PEP 669 sys.monitoring pipe-supervised subprocess runtime auditor."""

from __future__ import annotations

from verify_guard.runtime.sentinel import (
    SentinelProbeVerdict,
    get_sentinel_pair,
    is_in_sentinel_probe,
    probe_return_value_equality,
)
from verify_guard.runtime.supervisor import run_runtime_audit

__all__ = [
    "SentinelProbeVerdict",
    "get_sentinel_pair",
    "is_in_sentinel_probe",
    "probe_return_value_equality",
    "run_runtime_audit",
]
