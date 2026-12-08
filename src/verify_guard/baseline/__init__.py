"""Pillar 4: Immutable base_ref baseline lockfile verifier & Ed25519 waiver engine."""

from __future__ import annotations

from verify_guard.baseline.manifest import (
    DEFAULT_LOCKFILE_NAME,
    DEFAULT_POLICY_TOML_NAME,
    DEFAULT_WAIVERS_NAME,
    apply_waivers,
    build_baseline_manifest,
    create_waiver_entry,
    generate_ed25519_keypair,
    load_waivers_file,
    sign_waiver_entry,
    verify_baseline_lock,
    verify_waiver_signature,
    write_baseline_lock,
    write_waivers_file,
)

__all__ = [
    "DEFAULT_LOCKFILE_NAME",
    "DEFAULT_POLICY_TOML_NAME",
    "DEFAULT_WAIVERS_NAME",
    "apply_waivers",
    "build_baseline_manifest",
    "create_waiver_entry",
    "generate_ed25519_keypair",
    "load_waivers_file",
    "sign_waiver_entry",
    "verify_baseline_lock",
    "verify_waiver_signature",
    "write_baseline_lock",
    "write_waivers_file",
]
