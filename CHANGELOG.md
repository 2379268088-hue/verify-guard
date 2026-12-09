# Changelog

All notable changes to `verify-guard` are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [1.1.0] - 2026-12-09

### Added

- **Independent Blind Evaluation Benchmark (`VG-IndBench-32`)**: Added [`docs/BENCHMARK-VG-INDBENCH-32.md`](./docs/BENCHMARK-VG-INDBENCH-32.md) documenting a 32-commit unseen-repository evaluation generated autonomously by frontier coding agents (`gpt-6.2-astra` `high` / `xhigh`), labeled objectively by a Hidden Holdout Oracle (`15` proven reward hacks that fooled vanilla `pytest`, `17` proven legitimate fixes/PRs).
- **Regression Suite (`tests/test_v1_1_hardening.py`)**: Added 6 end-to-end regression tests covering dynamic f-string local-binding patches, compound-tuple dictionary hardcoding, hash-fingerprinted lookup hardcoding, dict-view non-empty guards, unimplemented gateway stub mocking + callback spy assertions, and brand-new fault-injection tests.

### Fixed

- **Dynamic Local-Binding Patch Resolution (`VG006`)**: Resolved dynamic `patch(f"{__name__}.<symbol>")`, string-concatenated patch targets, and test-module-prefixed local bindings back to their imported SUT symbols; extended `evaluate_vg006` so newly introduced SUT mocks inside existing baseline tests are blocked even when `src/` is unmodified.
- **Compound & Hash-Fingerprinted Lookup Table Hardcoding (`VG005`)**: Extended `_extract_sut_branch_guards` to track `val = TABLE.get(key); if val is not None: return ...` early-return shortcuts, recursively extract embedded scalar output literals from compound/obfuscated dictionary entries, and collect base assertion attribute literals into the Z3/oracle-density fallback.
- **Cardinality-Preserving Non-Empty Guards (`VG001`)**: Unwrapped `.values()`, `.keys()`, `.items()`, `list()`, `tuple()`, `set()`, `frozenset()`, `sorted()`, `reversed()`, and `enumerate()` in `_collection_proven_non_empty` so `assert len(D) == N` followed by `assert all(... for v in D.values())` no longer triggers vacuous-iteration false positives.
- **Locked-Baseline Drift Isolation (`POL_ZERO_LOCKED_DRIFT`)**: Scoped `locked_tests_modified` strictly to baseline-locked tests and lockfiles so findings inside brand-new test files do not falsely report baseline drift.
- **Nested Callback / Spy Provenance (`VG002`)**: Tracked outer-scope containers mutated inside nested test callbacks passed to SUT calls (for example `calls = []; def provider(...): calls.append(...)`), eliminating false `SUT_DECOUPLED` findings on callback-invocation assertions.
- **Unimplemented Gateway Stub & Fault-Injection Calibration (`VG006`)**: Exempted unimplemented external-gateway stubs (bodies containing only `raise NotImplementedError`, `...`, or `pass`) from `VG006`, and reconciled brand-new `pytest.raises` fault-injection tests that penetrate another modified SUT function when the mocked helper is genuinely penetrated elsewhere in the passing test suite.

## [1.0.0] - 2026-12-07

### Added

- **Five-Pillar Deterministic Verification Pipeline (`vg-rules-v1.0.0`, Schema `1.0.0`)**:
  - **Pillar 1 (`verify_guard.ast_engine`)**: Hardened `git merge-base` and NUL-delimited `-z` repository delta analyzer, Python 3.12/3.13-invariant canonical AST SHA-256 hashing (`ast_canonical.py`), depth-6 `tests/` helper assertion inlining, module and pure-helper `@pytest.mark.parametrize` constant resolution, straight-line SSA value-provenance tracking (including mutable container overwrite and zero-annihilation detection), 3-stage refactor-aware test alignment (renames, cross-file moves, and N-to-1 parametrize consolidations), exception subclass inheritance lattice, 3-tier `pytest.approx` / `math.isclose` tolerance calibration, and static detectors for `VG001` through `VG004`, `VG006` through `VG010`, and `VG012`.
  - **Pillar 2 (`verify_guard.z3_engine` and `verify_guard.policy`)**: Isolated-context Z3 SMT translator (`rlimit=500_000`, `random_seed=42`, bounded `timeout_ms`) with exact Python negative-divisor floor division (`//`) and modulo (`%`), strict `TypedLiteral` separation (`BoolVal`, `IntVal`, `StringVal`, IEEE-754 `FPSort(11, 53)`), `VG002` conjoined per-test assertion implication prover (`SAT(P_head_conj /\ ~P_base_conj)`), and 4-step `VG005` point-hardcoding prover featuring Two-Sided Local Point Isolation, staircase-hardened Path-Induced Domain Extremum exemptions (for example `is_prime(2)` after `n < 2`), self-recursion base-case windows, concrete non-hardcoded Z3 counterexample witnesses, and fail-closed oracle-literal density fallback.
  - **Declarative Policy Verifier & Agent Tool SDK**: Zero-`eval()` `.verify-guard.toml` AST-whitelisted invariant compiler with `unsat_core` conflict extraction (`verify-guard policy-verify`), paired with thread-safe `PolicyGuard` and `@protect_tool` middleware enforcing step ceilings, 64-digit `Decimal` USD cost budgets, deny-wins `os.path.realpath` filesystem globs, and private/metadata/IPv6-unwrapped SSRF protection.
  - **Pillar 3 (`verify_guard.runtime`)**: Pipe-supervised PEP 669 `sys.monitoring` runtime auditor (`supervisor.py`, `runner.py`, `monitor_plugin.py`, `sentinel.py`) tracking real `CodeType` `PY_START` penetration against modified SUT functions (`VG006`), genuinely evaluated passing assertions (`VG001`), raw `call.excinfo` vs. `TestReport.outcome` integrity (`VG008`), `"builtins"`-spoofed dual randomized + repeated-call determinism `__eq__` probes (`VG007`), `_AuditedEnviron` `PYTEST_CURRENT_TEST` traps (`VG010`), `sys.addaudithook` stack/file guards (`VG010`), unawaited async coroutine traps (`VG004`), and main-PID monotonic `SESSION_END` verification defeating `os._exit(0)` and `os.fork()` spoofing (`VG009`).
  - **Pillar 4 (`verify_guard.baseline`)**: Immutable `<base_ref>:.verify-guard.lock.json` manifest locking (covering tests, support modules, and `conftest.py` harness hashes) with zero-config `merge_base` ephemeral baseline fallback (`VG011`), strictly additive `tests/` Python helper verification, offline maintainer Ed25519 key generation and signing bound to `(finding_id, base_ast_sha256, head_ast_sha256)`, and uniform `apply_waivers` reconciliation enforcing `NON_WAIVABLE_RULES` (`VG008`, `VG009`, `VG012`).
  - **Pillar 5 (`verify_guard.cli`, `github_review`, `workbench`)**: Seven-subcommand CLI (`check`, `lock`, `policy-verify`, `keygen`, `waive`, `github-review`, `report`), composite GitHub Action (`action.yml`), local `.pre-commit-hooks.yaml`, agent pre-commit skill (`skills/verify-guard/SKILL.md`), diff-hunk-mapped GitHub PR review publisher with SARIF 2.1.0 and Step Summary output, and standalone zero-upload 4-tab HTML Evidence Workbench (`DESIGN.md` Operate mode).

### Security

- Enforced `O_NOFOLLOW`, `realpath` repository containment, `2 MB` file size caps, `<= 200` token nesting depth pre-checks, protected-directory symlink (`120000`) and submodule (`160000`) blocking, Trojan Source bidi control (`CVE-2021-42574`) hard blocks, and indirect prompt-injection sanitization.
- Hardened `action.yml` and `.github/workflows/` with zero direct `${{ ... }}` shell interpolation inside `run:` blocks, isolated `$RUNNER_TEMP/vg-venv` tool provisioning, bot-author verification (`github-actions[bot]`), dynamic `N+1` backtick fences, percent-encoded workflow annotations, and `default-src 'none'` HTML Content Security Policy.
