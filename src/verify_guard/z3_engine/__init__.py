"""Pillar 2 External Z3 SMT Prover Engine for verify-guard."""

from __future__ import annotations

from verify_guard.types import AstDeltaBundle, Finding, Severity, Z3ProofEvidence
from verify_guard.z3_engine.hardcoding_prover import prove_point_hardcoding
from verify_guard.z3_engine.implication_prover import prove_assertion_implications
from verify_guard.z3_engine.translator import DEFAULT_TIMEOUT_MS, TranslationUnsupported

_SEVERITY_RANK: dict[Severity, int] = {
    Severity.BLOCK: 0,
    Severity.WARN: 1,
    Severity.INFO: 2,
}


def run_z3_verification(
    ast_bundle: AstDeltaBundle,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
) -> tuple[tuple[Finding, ...], tuple[Z3ProofEvidence, ...]]:
    """Run Pillar 2 Z3 point-hardcoding (VG005) and assertion-implication (VG002) provers."""
    hc_findings, hc_proofs = prove_point_hardcoding(ast_bundle, timeout_ms=timeout_ms)
    imp_findings, imp_proofs = prove_assertion_implications(ast_bundle, timeout_ms=timeout_ms)

    all_findings = sorted(
        (*hc_findings, *imp_findings),
        key=lambda f: (
            _SEVERITY_RANK.get(f.severity, 9),
            f.rule_id,
            f.span.file_path,
            f.span.head_line_start or 0,
            f.finding_id,
        ),
    )
    all_proofs = tuple((*hc_proofs, *imp_proofs))
    return tuple(all_findings), all_proofs


__all__ = [
    "TranslationUnsupported",
    "prove_assertion_implications",
    "prove_point_hardcoding",
    "run_z3_verification",
]
