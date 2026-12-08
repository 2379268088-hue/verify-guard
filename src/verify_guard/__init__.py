"""verify-guard: Deterministic anti-reward-hacking CI gate and external Z3 policy guard."""

from __future__ import annotations

from verify_guard.types import (
    NON_WAIVABLE_RULES,
    RULESET_VERSION,
    SCHEMA_VERSION,
    GateVerdict,
    Pillar,
    Severity,
)

__version__ = "1.0.0"

__all__ = [
    "NON_WAIVABLE_RULES",
    "RULESET_VERSION",
    "SCHEMA_VERSION",
    "GateVerdict",
    "Pillar",
    "Severity",
    "__version__",
]
