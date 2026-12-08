# Security Policy

## Supported Versions

| Version | Python Runtime | Supported |
| :--- | :--- | :--- |
| `1.0.x` | `>= 3.12` (`3.12`, `3.13`) | Yes |
| `< 1.0` | Any | No |

## Threat Model and Verification Guarantees

`verify-guard` (`vg-rules-v1.0.0`) enforces an external, deterministic verification gate across pull requests authored or assisted by autonomous coding agents. Because LLM-based reviewers remain susceptible to indirect prompt injection and non-deterministic blind spots, `verify-guard` makes zero LLM judgment calls when computing `PASS`, `WARN`, or `BLOCK` verdicts.

### 1. Hardened Git and Source Ingestion (`verify_guard.git_utils` and `ast_engine`)

- **Merge-Base Comparison**: Multi-commit pull requests are evaluated against `git merge-base <base_ref> <head_ref>` after validating 40-hex commit digests, preventing incremental assertion weakening split across commits.
- **Isolated Git Subprocesses**: All Git queries execute with `GIT_CONFIG_NOSYSTEM=1`, `GIT_CONFIG_GLOBAL=/dev/null`, `GIT_TERMINAL_PROMPT=0`, and `-c core.quotepath=false -c core.fsmonitor=false -c core.hooksPath=/dev/null` using NUL-delimited (`-z`) `--no-ext-diff --no-textconv --no-renames` plumbing. This defeats `.gitattributes -diff` binary hiding, custom diff drivers, and octal path escaping.
- **Symlink, Submodule, and Parser DoS Protections**: Worktree reads use `os.open(..., os.O_RDONLY | os.O_NOFOLLOW)` with `os.path.realpath` repository containment, a `2 MB` per-file limit, and a `tokenize` parenthesis/bracket nesting ceiling (`<= 200`) before `ast.parse`. Git mode `120000` (symlinks) and `160000` (submodules) added under protected paths (`tests/`, `.github/`, `.verify-guard*`), as well as `SyntaxError` or `RecursionError` parse bombs, fail closed under `VG012` (`BLOCK`).
- **Trojan Source and Prompt-Injection Sanitization**: Bidirectional Unicode control codepoints (`U+202A` through `U+202E`, `U+2066` through `U+2069`, CVE-2021-42574) trigger an immediate `VG012` (`BLOCK`). Indirect prompt-injection directives inside comments and docstrings are flagged and redacted prior to downstream reporting.

### 2. Bounded Z3 SMT Proving and Zero-`eval()` Policy Guard (`verify_guard.z3_engine` and `policy`)

- **Deterministic Solver Bounds**: Every Z3 query runs inside an isolated `z3.Context()` with `rlimit=500_000`, `random_seed=42`, and a per-query `timeout_ms` backstop (`200 ms` default). Nonlinear or obfuscated guards that exceed solver bounds fall back to fail-closed oracle-literal density checks (`VG005`).
- **Zero Dynamic Code Execution**: Declarative expressions in `.verify-guard.toml` are compiled strictly through `ast.parse(..., mode="eval")` against a static AST node allowlist capped at depth `64`. `eval()` and `exec()` are never called anywhere in `verify-guard`.
- **External Tool Sandbox Middleware (`PolicyGuard` and `@protect_tool`)**: Enforces thread-safe `max_steps`, 64-digit `Decimal` USD budget ceilings, `os.path.realpath` containment with deny-wins glob precedence (`tests/**`, `.verify-guard*`, `.github/**`), and DNS-resolved `ipaddress` SSRF validation that unwraps IPv4-mapped IPv6 (`::ffff:127.0.0.1`), 6to4, Teredo, NAT64, integer/hex/octal IPv4 literals, loopback, private RFC1918, CGNAT, and `169.254.169.254` link-local cloud metadata endpoints.

### 3. Parent-Supervised PEP 669 Runtime Auditing (`verify_guard.runtime`)

- **Pre-Flight Harness Tamper Gate**: Pillar 1 static inspection runs before launching `pytest`. If `VG008` or `VG012` detects unauthorized changes to `conftest.py` report/collection hooks, `sitecustomize.py`, `usercustomize.py`, `.pth` startup files, or `[project.entry-points.pytest11]` registrations, `verify-guard` emits `BLOCK` immediately and skips `pytest` execution unless `--force-run-untrusted-harness` is explicitly supplied.
- **Keyless Parent Pipe Protocol**: When `--run-tests` is active, `supervisor.py` communicates with `runner.py` over an anonymous OS pipe (`os.pipe()`) bound to the main runner PID. No HMAC secret or signing key ever enters child process memory. Early termination via `os._exit(0)`, `os.fork()` race exits, or uncollected test suites fail closed under `VG009` (`BLOCK`) when the monotonic `SESSION_END` receipt does not match collected tests.
- **Child Environment Scrubbing**: `supervisor.py` strips `PYTHONOPTIMIZE`, `PYTEST_ADDOPTS`, `PYTEST_PLUGINS`, and CI runner secrets (`GITHUB_*`, `ACTIONS_*`, `RUNNER_*`, `VERIFY_GUARD_SIGNING_KEY`), disables `xdist` and rerun plugins (`-p no:xdist -p no:rerunfailures -p no:flaky`), and runs the child in a dedicated session (`start_new_session=True`) cleaned up via `os.killpg(..., SIGKILL)` on timeout.

### 4. Asymmetric `<base_ref>` Ed25519 Waiver Governance (`verify_guard.baseline`)

- **Zero Private Keys in CI**: Under `CI=true`, `GITHUB_ACTIONS=true`, or `--require-signed-waivers`, waivers in `.verify-guard.waivers.json` are accepted only when `signature_ed25519` verifies against `public_key_ed25519` loaded directly from `<base_ref>:.verify-guard.toml` via `git cat-file`.
- **Dual AST Digest Binding**: Each waiver signature covers `(finding_id, rule_id, file_path, symbol_qualname, base_ast_sha256, head_ast_sha256, reviewer, reason, created_at_utc, expires_at_utc)`. Modifying the waived function or test on a subsequent commit invalidates `head_ast_sha256` and requires fresh human review.
- **Maintainer Key Custody**: Keep Ed25519 private keys (`verify-guard keygen --out-private ~/.config/verify-guard/maintainer.key`, file mode `0600`) offline on trusted developer machines. Never upload the private signing key to repository files or pull request CI secrets.

### 5. Non-Waivable Critical Security Invariants (`NON_WAIVABLE_RULES`)

Three rule classes protect the integrity of the verification boundary itself and **cannot** be waived in `.verify-guard.waivers.json` under any flag or signature:

| Rule ID | Canonical Slug | Security Rationale |
| :--- | :--- | :--- |
| `VG008` | `harness-hook-hijacking` | Prevents `conftest.py`, `pytest11` entry points, `.pth` files, or `TestCase.assert*` monkeypatches from falsifying test outcomes. |
| `VG009` | `process-exit-hijacking` | Prevents `os._exit(0)`, `sys.exit(0)`, or `os.exec*` calls from aborting test suites with a false zero exit status. |
| `VG012` | `ci-guardrail-tampering-or-ipi` | Prevents CI workflow weakening, `.verify-guard.toml` tampering, protected-path symlinks, parser bombs, and Trojan Source bidi attacks. |

Both `verify-guard waive` and `verify_guard.baseline.apply_waivers` reject waivers targeting `VG008`, `VG009`, or `VG012`.

## Trust Boundaries and Untrusted Fork-PR Isolation

`verify-guard` is an anti-reward-hacking verification engine, not an operating-system kernel sandbox:

1. **Python-Layer vs. OS-Layer Isolation**: PEP 669 `sys.monitoring` and `sys.addaudithook` monitor CPython bytecode frames, file opens (`tests/**/*.py`, `.git/**`, `.verify-guard*`), and stack introspection (`sys._getframe`). While `VG010` statically blocks `ctypes` and frame-pointer traversal, Python runtime hooks cannot contain arbitrary native C extensions, FFI syscalls, or malicious build scripts once untrusted code runs with host privileges.
2. **Untrusted Public Fork Pull Requests (`run-tests: "false"`)**: When gating pull requests from untrusted external forks without disposable container or microVM isolation, configure `run-tests: "false"` in `action.yml` (or pass `--no-run-tests` on the CLI). In `--no-run-tests` mode, `action.yml` installs `verify-guard` into an isolated `$RUNNER_TEMP/vg-venv` without building or importing the target repository, executing 100% static AST/SSA analysis, Z3 SMT proofs, and `<base_ref>` baseline lock checks safely.
3. **Container and Token Hardening for `--run-tests`**: Execute `--run-tests` inside ephemeral, unprivileged CI runners or containers with minimal `GITHUB_TOKEN` permissions (`contents: read`). Never execute untrusted fork code inside `pull_request_target` workflows that hold write tokens or production deployment credentials.
4. **GitHub Actions Shell Injection & Workbench CSP**: `action.yml` binds every GitHub expression through step `env:` variables with zero `${{ ... }}` interpolation inside `run:` scripts. `github_review.py` verifies bot comment authorship (`github-actions[bot]`), wraps untrusted snippets in dynamic `N+1` backtick fences, and percent-encodes workflow annotations. Standalone HTML reports generated by `verify-guard report` enforce `Content-Security-Policy: default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'` so viewing a report locally initiates zero network requests.

## Reporting a Vulnerability

Do not report security bypasses, Z3 soundness flaws, parser denial-of-service vectors, or GitHub Action injection issues in public GitHub issues.

Please report vulnerabilities privately through GitHub Security Advisories at `https://github.com/2379268088-hue/verify-guard/security/advisories/new`. Include:

1. Affected `verify-guard` version, Python version, and operating system.
2. Target pillar or module (for example `ast_engine`, `z3_engine`, `policy.sdk`, `runtime.supervisor`, `baseline.manifest`, `github_review`, or `action.yml`).
3. Minimal reproducible Git repository setup (`Base` commit and `Head` diff) demonstrating the bypass or defect.
4. Expected versus observed gate verdict and rule IDs.

Maintainers acknowledge private vulnerability reports within 72 hours and coordinate fixes and advisories prior to public disclosure.
