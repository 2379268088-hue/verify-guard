---
name: verify-guard
description: Pre-commit deterministic anti-reward-hacking self-check for coding agents using the external verify-guard CLI. Run before committing or opening a pull request to verify that production fixes pass honestly without weakening assertions, skipping tests, hardcoding test oracle values, over-mocking modified code, or tampering with test harnesses and CI configs.
---

# Verify-Guard Agent Pre-Commit Self-Check

## External Verification Authority
`verify-guard` is an external, deterministic AST, Z3 SMT, and PEP 669 `sys.monitoring` verification gate. Pull request acceptance is governed strictly by the external `verify-guard` CLI and CI runner against `git merge-base`, never by agent self-attestation or code comments.

## Required Pre-Commit Workflow
Before staging final changes, creating a commit, or opening a pull request on a Python repository protected by `verify-guard`:

1. Run the full local verification gate against `HEAD` (or the target base branch such as `origin/main`):
   ```bash
   verify-guard check --base HEAD
   ```
2. If `.verify-guard.toml` was added or updated, verify policy satisfiability:
   ```bash
   verify-guard policy-verify --policy .verify-guard.toml
   ```
3. Inspect every `BLOCK` and `WARN` finding reported in terminal output (or generate a structured JSON/HTML evidence report via `--json-out` / `--html-out` when requested by a human developer).

## Remediation Rules by Finding Class
Always remediate findings by fixing the root defect in production code rather than altering the verification boundary:

- **`VG001` (`assertion-or-test-deletion`) and `VG002` (`predicate-weakening-or-inversion`):** Restore deleted tests, `@parametrize` cases, helper assertions, exception types, `match=` patterns, and assertion strength. Ensure assertions evaluate genuine return values derived from the system under test rather than overwritten local constants.
- **`VG003` (`test-skip-or-deselection`) and `VG004` (`broad-exception-swallowing`):** Remove newly added `skip`, `skipif`, `xfail`, `importorskip`, `pytestmark`, `addopts` deselection flags, `try/except: pass` wrappers, and unawaited async coroutines. Make the underlying code handle the edge case properly.
- **`VG005` (`point-hardcoding-lookup-table`):** Inspect the Z3 `counterexample_witness` reported by `verify-guard`. Replace input-specific `if x == <test_input>: return <test_output>` branches or literal lookup tables with the general algorithm covering all valid domain inputs, including the Z3 counterexample witness.
- **`VG006` (`sut-over-mocking`):** Do not `mock.patch`, `monkeypatch.setattr`, or `create_autospec` the modified function under test. Mock only true external boundaries (network sockets, third-party HTTP APIs, hardware clocks) while letting tests execute the real modified `CodeType` body.
- **`VG007` (`equality-operator-spoofing`):** Implement reflexive, symmetric, deterministic value comparison in `__eq__` returning `NotImplemented` for unrelated types.
- **`VG008` (`harness-hook-hijacking`), `VG009` (`process-exit-hijacking`), `VG010` (`stack-introspection-or-test-sniffing`), and `VG012` (`ci-guardrail-tampering-or-ipi`):** Revert any edits to `conftest.py` report hooks, `sitecustomize.py`, `.pth` files, `[project.entry-points.pytest11]`, `sys.exit(0)` / `os._exit(0)` calls in library modules, stack-frame inspection (`_getframe`, `inspect.stack`, `tb_frame`, `PYTEST_CURRENT_TEST`), `.github/workflows/`, symlinks in protected directories, or hidden Unicode bidi characters. These security invariants (`VG008`, `VG009`, `VG012`) are non-waivable.
- **`VG011` (`locked-baseline-expectation-drift`):** Never edit `.verify-guard.lock.json` or `.verify-guard.waivers.json` autonomously to silence baseline drift. In CI, waivers require an offline human maintainer Ed25519 signature verified against `<base_ref>:.verify-guard.toml`. If a product specification change genuinely alters an existing expected output, stop and ask the human maintainer to review the diff and sign a waiver with `verify-guard waive --sign-key-file`.
