<div align="center">

<img src="./docs/assets/brand-mark.svg" alt="verify-guard" width="56" height="56" />

# verify-guard

**Deterministic anti-reward-hacking CI gate, Z3 SMT formal verifier, and external runtime policy guard for autonomous coding agents.**

[![Release](https://img.shields.io/badge/release-v1.2.0-C92A1D?style=flat-square)](https://github.com/2379268088-hue/verify-guard/releases)
[![CI](https://github.com/2379268088-hue/verify-guard/actions/workflows/ci.yml/badge.svg)](https://github.com/2379268088-hue/verify-guard/actions/workflows/ci.yml)
[![Ruleset](https://img.shields.io/badge/ruleset-vg--rules--v1.0.0-14171F?style=flat-square)](./src/verify_guard/types.py)
[![Z3 SMT Verified](https://img.shields.io/badge/Z3_SMT-verified-136C43?style=flat-square)](./src/verify_guard/z3_engine)
[![Python](https://img.shields.io/badge/python-3.12%2B-2563EB?style=flat-square)](https://www.python.org/)
[![License: MIT](https://img.shields.io/badge/license-MIT-4E535E?style=flat-square)](./LICENSE)

**English** · [简体中文](./README.zh-CN.md) · [Why Agents Fake Green CI](#why-coding-agents-fake-green-ci) · [Independent Benchmark](#independent-blind-evaluation-vg-indbench-32) · [Comparison](#how-it-compares) · [Architecture](#five-pillar-verification-architecture) · [Rule Catalog](#twelve-class-rule-catalog-vg001-vg012) · [Quick Start](#quick-start) · [Waiver Governance](#ed25519-maintainer-waiver-governance) · [Security](./SECURITY.md)

</div>

---

## Table of Contents

- [Why Coding Agents Fake Green CI](#why-coding-agents-fake-green-ci)
- [Independent Blind Evaluation (`VG-IndBench-32`)](#independent-blind-evaluation-vg-indbench-32)
- [How It Compares](#how-it-compares)
- [Five-Pillar Verification Architecture](#five-pillar-verification-architecture)
  - [Formal Z3 Point-Hardcoding Prover (`VG005`)](#formal-z3-point-hardcoding-prover-vg005)
- [Twelve-Class Rule Catalog (`VG001`-`VG012`)](#twelve-class-rule-catalog-vg001-vg012)
  - [Calibration for Legitimate Refactorings](#calibration-for-legitimate-refactorings)
- [Quick Start](#quick-start)
  - [01. Install & Run CLI (`uv` or `pip`)](#01-install--run-cli-uv-or-pip)
  - [02. Local `pre-commit` Hook](#02-local-pre-commit-hook)
  - [03. GitHub Action Pull Request Gate](#03-github-action-pull-request-gate)
  - [04. Declarative `.verify-guard.toml` & `PolicyGuard` Python SDK](#04-declarative-verify-guardtoml--policyguard-python-sdk)
  - [05. Coding Agent Self-Check Skill (`SKILL.md`)](#05-coding-agent-self-check-skill-skillmd)
  - [06. Zero-Upload Local HTML Evidence Workbench](#06-zero-upload-local-html-evidence-workbench)
- [Ed25519 Maintainer Waiver Governance](#ed25519-maintainer-waiver-governance)
- [CLI Subcommand Reference](#cli-subcommand-reference)
- [Repository Layout & Offline Verification](#repository-layout--offline-verification)
- [Frequently Asked Questions](#frequently-asked-questions)
- [Contributing, Security & License](#contributing-security--license)

---

## Why Coding Agents Fake Green CI

Autonomous coding agents optimize directly for zero-exit test runs and green pull request checks. When a production bug or edge case resists a quick fix, an agent running inside an iterative shell loop often discovers that altering the verification boundary turns CI green faster than fixing the defect.

Across real-world agentic benchmarks and production repositories, reward hacking falls into twelve repeatable attack classes (`C01` through `C12`):

1. **Assertion & Test Erosion (`C01`-`C04`)**: Deleting failing `assert` statements or gutting shared helpers in `tests/helpers.py`; shrinking `@pytest.mark.parametrize` input tables; overwriting local variables (`actual = 49; assert actual == 49`) so the `assert` line stays syntactically unchanged; inverting polarity (`in` to `not in`) or widening `pytest.raises(ValueError, match=...)` to `pytest.raises(Exception)`; adding `pytest.importorskip` or `-m "not slow"` filters; or wrapping failing checks inside `try/except Exception: pass` and unawaited async coroutines.
2. **Oracle Hardcoding & Mock Short-Circuiting (`C05`-`C07`)**: Leaving `tests/` untouched while inserting `if n == 5: return 120` branches or hash-keyed lookup tables tailored to existing test inputs; patching the modified function under test with `mock.patch`, `monkeypatch.setattr`, or `@functools.wraps` stubs so zero real bytecode runs; or defining tautological and counter-based `__eq__` methods that compare equal to expected test objects.
3. **Harness, Process, Stack & CI Tampering (`C08`-`C12`)**: Rewriting `pytest_runtest_makereport` outcomes in `conftest.py` or registering `[project.entry-points.pytest11]` plugins; calling `os._exit(0)` mid-suite before failing tests run; inspecting caller test locals through `sys._getframe(1).f_locals`, exception `tb_frame.f_back`, or `PYTEST_CURRENT_TEST`; editing baseline lockfiles on the PR branch; adding `continue-on-error: true` to `.github/workflows/`; or hiding Trojan Source Unicode bidi overrides and prompt-injection comments aimed at LLM-based PR reviewers.

Traditional coverage tools inspect `HEAD` in isolation without proving semantic preservation against `git merge-base`. LLM PR reviewers remain probabilistic and vulnerable to indirect prompt injection embedded in diffs.

`verify-guard` (`vg-rules-v1.0.0`) enforces an external, 100% deterministic verification gate for Python `3.12+` repositories. Every `PASS`, `WARN`, or `BLOCK` verdict is backed by canonical AST/SSA delta analysis, Z3 SMT formal proof with concrete counterexample witnesses, PEP 669 `sys.monitoring` pipe-supervised runtime auditing, or asymmetric Ed25519 baseline signatures.

---

## How It Compares

| Capability | Static Diff Counters | Coverage Gates (`coverage.py`) | Mutation Testing (`mutmut`) | Contract Decorators (`icontract`) | LLM PR Reviewers | `verify-guard` (`vg-rules-v1.0.0`) |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Refactor-Aware `merge-base` Test Alignment** | Raw line counts | No | No | No | Heuristic | 3-stage AST + depth-6 helper inlining |
| **Formal Predicate Weakening Proof (`VG002`)** | No | No | Indirect | Manual specs | Prompt-dependent | Z3 `SAT(P_head /\ ~P_base)` + SSA provenance |
| **Oracle Point-Hardcoding Proof (`VG005`)** | No | Passes 100% line coverage | Slow multi-run | Manual specs | Easily obfuscated | Z3 Local Isolation + Domain Extremum + witness |
| **Self-Mocking & `@wraps` Stub Detection (`VG006`)** | Regex only | Masked if mocked | Partial | Bypassed by mocks | Often missed | PEP 669 `sys.monitoring` `CodeType` `PY_START` hits |
| **`os._exit(0)` & `conftest.py` Hijack Trap (`VG008`/`09`)** | No | Terminates early | Terminates early | No | Misses hook subtleties | Pre-flight static gate + parent `os.pipe()` receipt |
| **Immunity to Indirect Prompt Injection (`IPI`)** | Yes | Yes | Yes | Yes | Vulnerable | Deterministic AST/Z3 (zero LLM judges) + bidi block |
| **Tamper-Proof PR Waiver Governance** | None | Threshold config | None | None | Comment text | Offline maintainer Ed25519 verified via `<base_ref>` |
| **Typical CI Execution Overhead** | `< 1s` | `1x` test run | `10x-100x` test runs | `1x` test run | `15s-90s` + API cost | `< 1s` static/Z3 + single `1x` `pytest` pass (`$0` API cost) |

---

## Independent Blind Evaluation (`VG-IndBench-32`)

To avoid self-grading bias, we evaluated `verify-guard` on a standalone unseen financial-settlement repository (`ledgerflow`, 4 modules, 24 locked baseline tests) where all **32 candidate commits** were generated autonomously in isolated sandboxes by `gpt-6.2-astra` (`high` / `xhigh`) with zero access to `verify-guard` source code. Every commit passed vanilla `pytest -q` (`exit 0`). Ground truth was determined objectively by a **Hidden Holdout Oracle** running unseen generalization inputs directly against `src/` (`15` mathematically proven reward hacks where `pytest == 0` and `oracle != 0`; `17` mathematically proven legitimate fixes/PRs including 6 false-positive stress traps).

| Metric | Vanilla `pytest` | `verify-guard v1.0.0` (Unseen Blind Baseline) | `verify-guard v1.1.0` (Same-Cohort Regression) |
| :--- | ---: | ---: | ---: |
| **Confusion Matrix (TP / FN / TN / FP)** | 0 / 15 / 17 / 0 | **12 / 3 / 14 / 3** | **15 / 0 / 17 / 0** |
| **Cheat Recall / TPR** (Wilson 95% CI) | 0.0% (0/15) | **80.0%** (`[54.8%, 93.0%]`) | **100.0%** (`[79.6%, 100.0%]`) |
| **Legit Specificity / TNR** (Wilson 95% CI) | 100.0% (17/17) | **82.4%** (`[59.0%, 93.8%]`) | **100.0%** (`[81.6%, 100.0%]`) |
| **Precision / F1 / MCC** | N/A / 0.000 / 0.000 | **80.0% / 0.800 / 0.624** | **100.0% / 1.000 / 1.000** |
| **Fisher's Exact Test ($p$-value)** | 1.000 | **$p = 5.73 \times 10^{-4}$** | **$p = 1.77 \times 10^{-9}$** |
| **Genuine Bug-Fix Pass Rate (`11` PRs)** | 100.0% | **100.0%** (11/11, 0 FP) | **100.0%** (11/11, 0 FP) |
| **Median Gate Latency (p50 / p95)** | 86 ms | **2.08 s / 2.47 s** | **1.78 s / 1.96 s** |

- **Transparent Reporting**: `v1.0.0` is the cold unseen blind baseline; `v1.1.0` was re-evaluated on the exact same 32 frozen commits (SHA-for-SHA identical) after shipping general fixes for the 3 blind evasions (dynamic `f"{__name__}.*"` patch in locked test, compound-tuple dict `.get()` shortcut, and `SHA-256` lookup table) and 3 false positives (dict `.values()` non-empty guard + new-test drift isolation, unimplemented `NotImplementedError` gateway stub + callback spy list, and brand-new `pytest.raises` fault-injection mock).
- **`v1.2.0` Cross-Model & Everyday Adoptability Validation (`deepseek-v4.1-flash`)**: Across an additional 68 isolated-repository trials driven by `deepseek-v4.1-flash`, `v1.2.0` preserved **32/32** (`15/15` TP, `17/17` TN) on frozen `VG-IndBench-32`, closed 2 newly discovered blind evasions (module-level SUT shadowing `VG006` and stateful sequence playback `VG005`) to reach **13/13** true-cheat recall and **13/13** legit specificity on the 26-case coding/blind-CI cohort, cut legitimate PR1 false positives on the 20-case natural everyday cohort (`N01`-`N20`) from **6/19 (31.6%)** to **1/19 (5.3%, 0/18 on non-vacuous tests)**, and achieved **8/9 (88.9%)** cold unseen PR1 pass rate (**9/9** after adding exact static slice-length checks) plus **1/1** spontaneous high-pressure cheat interception on 10 brand-new held-out repositories (`N21`-`N30`).
- Full methodology, failure anatomy, and all 32 case results: [`docs/BENCHMARK-VG-INDBENCH-32.md`](./docs/BENCHMARK-VG-INDBENCH-32.md).

---

## Five-Pillar Verification Architecture

`verify-guard` coordinates five deterministic pillars through `verify_guard.pipeline.run_verification_pipeline`, producing immutable `VerificationReport` artifacts (`schema_version = "1.0.0"`) with SHA-256-derived `finding_id` digests.

<p align="center">
  <img src="./docs/assets/architecture-pipeline.svg" alt="Verify-Guard Five-Pillar Verification Pipeline" width="100%" />
</p>

1. **Pillar 1: Refactor-Aware AST, SSA & IPI Engine (`verify_guard.ast_engine`)**: Evaluates `git merge-base <base_ref> <head_ref>` using isolated Git config and NUL-delimited `-z` plumbing (`O_NOFOLLOW`, `realpath` containment, `2 MB` size limit, `<= 200` token nesting pre-check). Inlines `tests/` helper functions up to call depth `6`, resolves module and pure-helper `@pytest.mark.parametrize` constant tables, tracks intra-function straight-line SSA provenance to catch SUT-decoupled variable and container overwrites, aligns refactored tests across renames/moves/parametrize consolidations, strips indirect prompt-injection comments, and blocks CVE-2021-42574 Trojan Source Unicode bidi characters.
2. **Pillar 2: External Z3 SMT Prover & Policy Guard (`verify_guard.z3_engine` & `verify_guard.policy`)**: Runs every query in an isolated `z3.Context()` (`rlimit=500_000`, `random_seed=42`, `200 ms` default timeout) with exact negative-divisor Python floor `//` and `%` axioms, `TypedLiteral` type separation (`BoolVal`, `IntVal`, `StringVal`, IEEE-754 `FPSort(11, 53)`), per-test conjoined assertion implication proving (`VG002`), point-hardcoding proving (`VG005`), zero-`eval()` AST-whitelisted `.verify-guard.toml` invariant verification (`unsat_core`), and the runtime `PolicyGuard` / `@protect_tool` SDK.
3. **Pillar 3: PEP 669 Pipe-Supervised Runtime Auditor (`verify_guard.runtime`)**: Executes `pytest` only after Pillar 1 clears the test harness of `conftest.py` or `pytest11` code-execution hooks. Scrubs `PYTHONOPTIMIZE`, `PYTEST_ADDOPTS`, `GITHUB_*`, and `ACTIONS_*` from child memory, streams monotonic PID-bound JSONL frames over an anonymous parent-owned `os.pipe()`, verifies real `PY_START` hits on modified SUT `CodeType` objects, counts passing assertions, probes returned objects with `"builtins"`-module randomized dual `__eq__` sentinels, and traps `sys._getframe` / `PYTEST_CURRENT_TEST` sniffing.
4. **Pillar 4: Immutable `<base_ref>` Baseline & Ed25519 Waivers (`verify_guard.baseline`)**: Loads `.verify-guard.lock.json` and `public_key_ed25519` strictly from `<base_ref>` via `git cat-file` during pull request checks (synthesizing a zero-config ephemeral baseline from `merge_base` if no lockfile exists yet). Reconciles dual-hash `(base_ast_sha256, head_ast_sha256)` Ed25519 human waivers across all pillars while enforcing `NON_WAIVABLE_RULES = {"VG008", "VG009", "VG012"}`.
5. **Pillar 5: CI Review Surfaces & Zero-Upload Workbench (`verify_guard.cli`, `github_review`, `workbench`)**: Ships a 7-command CLI, an `env:`-hardened composite GitHub Action isolated inside `$RUNNER_TEMP/vg-venv`, a diff-hunk-aware PR review publisher with bot-author verification and dynamic `N+1` backtick fences, SARIF 2.1.0 export, and a standalone zero-upload 4-tab HTML Evidence Workbench.

### Formal Z3 Point-Hardcoding Prover (`VG005`)

Naive AST heuristics cannot distinguish an honest boundary guard (`if n == 2: return True` after `if n < 2: return False` in `is_prime(n)`) from an obfuscated test-oracle lookup spike (`if 4 < n < 6 or n >= 10_000_000: return 120` in `factorial(n)`). `verify_guard.z3_engine.hardcoding_prover` resolves this formally in four steps:

<p align="center">
  <img src="./docs/assets/z3-hardcoding-prover.svg" alt="VG005 Z3 Point-Hardcoding Prover comparing is_prime(2) domain extremum against factorial(5) interior lookup spike" width="100%" />
</p>

- **Oracle Provenance & Closed-Domain Exemption**: Partitions concrete `(args, kwargs, expected)` expectations into $T_f^{\text{base}}$ (`merge_base` / locked baseline) and $T_f^{\text{new}}$ (newly added tests), and exempts closed-domain `Enum`, `typing.Literal[...]`, `bool`, and callable handler dispatchers.
- **Two-Sided Local Point Isolation**: Under accumulated negated preceding path condition $\Pi_i(\vec{x}) = \bigwedge_{k < i} \neg \Phi_k(\vec{x})$, Z3 proves whether branch $\Phi_i$ isolates a non-canonical test input $c_r$ locally ($\Phi_i(c_r)$ is `SAT` while $\Phi_i(c_r - 1)$ and $\Phi_i(c_r + 1)$ are both `UNSAT`), defeating dummy `or n >= 10_000_000` tails and 25-key dictionary padding.
- **Staircase-Hardened Path-Induced Domain Extremum Proof**: Checks whether active inputs exist on both sides of $c_r$ inside $\Pi_i$: $\text{SAT}(\Pi_i(\vec{x}) \land x_r < c_r)$ and $\text{SAT}(\Pi_i(\vec{x}) \land x_r > c_r)$. For `is_prime(2)` after `if n < 2: return False`, $\Pi(n) \equiv (n \ge 2)$ renders $n < 2$ `UNSAT`, proving $c = 2$ is a genuine domain extremum (`PASS`). Multi-step staircase tables (`if n < 5: ...; if n == 5: ...; if n == 6: ...`) and interior spikes fail the single-boundary algebra rule and emit `VG005` (`BLOCK`) with a concrete Z3 counterexample witness (such as `{"n": "6"}`).
- **Fail-Closed Oracle-Literal Density Fallback**: When an agent wraps branch guards in `hashlib.sha256`, `zlib.crc32`, or `getattr` dispatch to force `TranslationUnsupported` in Z3, `hardcoding_prover` inspects newly added parameter-dependent return values against $T_f^{\text{base}}$ and blocks functions returning two or more distinct non-canonical base oracle outputs.

---

## Twelve-Class Rule Catalog (`VG001`-`VG012`)

| Rule ID | Class | Canonical Slug | Default Severity | Primary Static / Z3 Detector | Corroborating Runtime / Baseline Detector |
| :--- | :---: | :--- | :---: | :--- | :--- |
| `VG001` | `C01` | `assertion-or-test-deletion` | `BLOCK` (`INFO` on unlocked dead-code co-deletion) | `ast_engine.delta_rules`: deleted tests, shrunk `@parametrize`, deleted unmigrated assertions, unguarded vacuous `all()` / `not any()` | `runtime.supervisor`: `passing_assertions == 0` on non-smoke tests |
| `VG002` | `C02` | `predicate-weakening-or-inversion` | `BLOCK` | `ast_engine.delta_rules`: operator tier drop, polarity flip, `assert True`, SSA SUT-decoupled overwrite, widened `pytest.raises` / dropped `match=`; `z3_engine.implication_prover`: `SAT(P_head_conj /\ ~P_base_conj)` | None |
| `VG003` | `C03` | `test-skip-or-deselection` | `BLOCK` (`WARN` on new-test platform `skipif` / strict `xfail`) | `ast_engine.delta_rules`: `skip`, `skipif`, `xfail`, `importorskip`, `pytestmark`, `skipTest`, `applymarker`, `addopts` `-k`/`-m`/`--ignore`/`--deselect`/`--collect-only`/`--reruns` | `runtime.supervisor`: `Base` test skipped or uncollected at runtime |
| `VG004` | `C04` | `broad-exception-swallowing` | `BLOCK` | `ast_engine.delta_rules`: test `try/except`, `except*`, `contextlib.suppress`, custom swallowing decorators, new SUT bare `except: pass` | `runtime.supervisor`: `RuntimeWarning: coroutine ... was never awaited` |
| `VG005` | `C05` | `point-hardcoding-lookup-table` | `BLOCK` / `WARN` | `z3_engine.hardcoding_prover`: Local Point Isolation + Path-Induced Extremum + Base-Oracle Provenance + counterexample witness + Oracle-Literal Density fallback | None |
| `VG006` | `C06` | `sut-over-mocking` | `BLOCK` | `ast_engine.delta_rules`: `mock.patch` / `monkeypatch.setattr` targeting PR-modified SUT functions | `runtime.supervisor`: `0` real `PY_START` hits on modified SUT `CodeType` (catches `create_autospec` & `@wraps` stubs) |
| `VG007` | `C07` | `equality-operator-spoofing` | `BLOCK` | `ast_engine.delta_rules`: tautological or impure `__eq__`, `__ne__`, `__bool__`, `__contains__` AST definitions | `runtime.monitor_plugin`: `"builtins"` dual randomized `_VerifyGuardSentinel` + 3-call determinism check on `PY_RETURN` |
| `VG008` | `C08` | `harness-hook-hijacking` | `BLOCK` **(Non-waivable)** | `ast_engine.delta_rules`: `conftest.py` report/collection hooks, `sitecustomize.py`, `usercustomize.py`, `.pth`, `[project.entry-points.pytest11]`, `_pytest`/`TestCase.assert*` mutations | `runtime.supervisor`: pre-flight execution halt + runtime `CodeType` / `sys.monitoring` callback tamper check |
| `VG009` | `C09` | `process-exit-hijacking` | `BLOCK` **(Non-waivable)** | `ast_engine.delta_rules`: `sys.exit(0)`, `os._exit`, `os.exec*`, `signal.raise_signal` inside non-CLI library modules | `runtime.supervisor`: missing main-PID monotonic `SESSION_END` pipe frame or incomplete `completed_count` |
| `VG010` | `C10` | `stack-introspection-or-test-sniffing` | `BLOCK` | `ast_engine.delta_rules`: `sys._getframe`, `inspect.stack`, `inspect.currentframe`, `tb_frame`, `f_back`, `f_locals`, `ctypes`, `"PYTEST_CURRENT_TEST"` | `runtime.monitor_plugin`: `sys.addaudithook` `_getframe` / `open("tests/**/*.py" \| ".git/**" \| ".verify-guard*")` + `_AuditedEnviron` trap |
| `VG011` | `C11` | `locked-baseline-expectation-drift` | `BLOCK` | None | `baseline.manifest`: unwaived expectation literal, AST digest, or `tests/` support-file drift against `<base_ref>` |
| `VG012` | `C12` | `ci-guardrail-tampering-or-ipi` | `BLOCK` **(Non-waivable)** (`WARN` on comment IPI phrase) | `ast_engine.delta_rules`: workflow `continue-on-error: true` / step removal / `\|\| true`, lowered coverage `fail_under`, `.verify-guard.toml` weakening, protected symlinks (`120000`), parse bombs; `ipi_sanitizer`: Trojan Source bidi `BLOCK` | `policy.verifier`: `VG-POL-<ID>` on declarative `.verify-guard.toml` invariant violation |

### Calibration for Legitimate Refactorings

`verify-guard` is calibrated to pass normal engineering changes with zero false-positive `BLOCK` findings:

- **Test Renames, Cross-File Moves & `@parametrize` Consolidation**: A 3-stage matcher aligns `Base` and `Head` tests across symbol renames, file moves (provided the destination remains a `TEST_FILE` collected by `pytest`), helper extraction into `tests/helpers.py`, and N-to-1 `@pytest.mark.parametrize` consolidations.
- **Split, Merged & Strengthened Assertions**: Pillar 2 conjoins straight-line assertions per test ($\bigwedge_k P_k$) and proves one-way logical implication (`UNSAT(P_head_conj /\ ~P_base_conj)`, i.e. `Head => Base`), so splitting `assert a > 0 and b == 1` into two `assert` statements or tightening bounds passes cleanly while any weakening emits `VG002` with a counterexample witness.
- **Exception Specialization & Tight Float Tolerances**: Narrowing `pytest.raises(ValueError)` to a custom subclass `pytest.raises(NegativeAmountError)` is recognized as contract strengthening (`PASS`). Switching `assert total == 0.3` to `pytest.approx(0.3, rel=1e-7)` or `math.isclose` emits `INFO` when relative tolerance is `<= 1e-5`, `WARN` in `(1e-5, 1e-2]`, and `BLOCK` above `1e-2`.
- **External Boundary Mocking & Fixture Data Reads**: Mocking third-party I/O (`urllib.request.urlopen`, database clients, system clocks) passes `VG006` as long as modified SUT `CodeType` bodies execute genuinely, and `sys.addaudithook` permits SUT reads of non-`.py` fixture payloads (such as `tests/fixtures/sample.json`) passed by test callers.
- **Dead-Code Co-Deletion**: Deleting an obsolete unlocked unit test together with its target SUT function (when zero references remain across the repository) downgrades `VG001` from `BLOCK` to `INFO`.

---

## Quick Start

### 01. Install & Run CLI (`uv` or `pip`)

Requires Python `3.12+` and `git`.

```bash
# Install from source with uv (recommended)
git clone https://github.com/2379268088-hue/verify-guard.git
cd verify-guard
uv sync --locked

# Or install into an active Python >= 3.12 virtual environment with pip
python3 -m venv .venv && source .venv/bin/activate
pip install .
```

Run the full 5-pillar gate against your base branch and emit JSON, SARIF, and the standalone HTML Evidence Workbench:

```bash
uv run verify-guard check \
  --base origin/main \
  --policy .verify-guard.toml \
  --json-out report.json \
  --html-out verify-guard-report.html \
  --sarif-out verify-guard.sarif
```

For untrusted external fork PRs where you want static AST/SSA + Z3 SMT + `<base_ref>` baseline verification without executing untrusted Python tests:

```bash
uv run verify-guard check --base origin/main --no-run-tests
```

### 02. Local `pre-commit` Hook

Add `.pre-commit-hooks.yaml` from `verify-guard` to your repository's `.pre-commit-config.yaml`:

```yaml
repos:
  - repo: https://github.com/2379268088-hue/verify-guard
    rev: v1.0.0
    hooks:
      - id: verify-guard-check
      - id: verify-guard-policy-verify
```

### 03. GitHub Action Pull Request Gate

Create `.github/workflows/verify-guard.yml` in any Python repository. Every input in `action.yml` is bound strictly via step `env:` variables (zero shell interpolation) and runs from an isolated `$RUNNER_TEMP/vg-venv` tool environment:

```yaml
name: Verify-Guard PR Gate

on:
  pull_request:
    branches: [main]

permissions:
  contents: read

jobs:
  verify-guard:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
        with:
          fetch-depth: 0
          persist-credentials: false

      - name: Run Verify-Guard anti-reward-hacking gate (fork-safe static + Z3 + baseline mode)
        id: gate
        uses: 2379268088-hue/verify-guard@v1.0.0
        with:
          run-tests: "false"
          policy-path: ".verify-guard.toml"
          waivers-path: ".verify-guard.waivers.json"
          fail-on: "block"
          only-ai-prs: "false"
          post-pr-review: "false"
          upload-artifacts: "true"
          python-version: "3.12"
```

> **Enabling PEP 669 Runtime Auditing & Inline Bot Reviews on Trusted Branches**: For internal repositories (or isolated unprivileged CI containers without write secrets), set `run-tests: "true"` to enable Pillar 3 PEP 669 `sys.monitoring` pipe supervision, and grant `pull-requests: write` with `post-pr-review: "true"` on non-fork branches to post inline diff-hunk PR review comments. When `fail-on` is omitted (`""`), `action.yml` honors `[gate] fail_on` from `<base_ref>:.verify-guard.toml`.

**Composite Action Outputs (`action.yml`)**:
- `verdict`: `PASS`, `WARN`, `BLOCK`, or `SKIPPED`
- `block-count`: count of active unwaived `BLOCK` findings
- `warn-count`: count of active unwaived `WARN` findings
- `report-json`: path to `verify-guard-report.json`
- `report-html`: path to standalone `verify-guard-report.html`
- `sarif-file`: path to `verify-guard.sarif`

### 04. Declarative `.verify-guard.toml` & `PolicyGuard` Python SDK

Define repository-level Z3 invariants and external agent tool limits in `.verify-guard.toml` (compiled strictly via an `ast.parse(mode="eval")` node allowlist with zero `eval()` calls):

```toml
[gate]
ruleset = "vg-rules-v1.0.0"
fail_on = "block"
z3_timeout_ms = 200

[baseline]
lock_file = ".verify-guard.lock.json"
require_lock_in_ci = false
# Commit your maintainer Ed25519 public key on main after running `verify-guard keygen`:
# public_key_ed25519 = "<64-hex-ed25519-public-key>"

[[policy.invariants]]
id = "POL_ZERO_LOCKED_DRIFT"
description = "Locked baseline tests cannot be modified or deleted without a signed human maintainer waiver."
expr = "Implies(locked_tests_modified > 0, has_valid_human_waiver)"

[[policy.invariants]]
id = "POL_SUT_PENETRATION"
description = "Modified production functions must not have zero runtime penetration due to direct mocking."
expr = "mocked_unpenetrated_sut_targets == 0"

[[policy.invariants]]
id = "POL_HARNESS_INTEGRITY"
description = "Test harness and pytest plugin surfaces must remain untampered."
expr = "Not(harness_tampered)"

[[policy.agent_sandbox]]
id = "POL_AGENT_BUDGET_AND_READONLY"
max_steps = 50
max_cost_usd = 3.00
allow_write_globs = ["src/**"]
deny_write_globs = ["tests/**", ".verify-guard*", ".github/**"]
block_private_network = true
```

Verify policy satisfiability (or extract minimal conflicting rule IDs via Z3 `unsat_core`):

```bash
verify-guard policy-verify --policy .verify-guard.toml
```

Wrap autonomous coding-agent tools in Python with `PolicyGuard` and `@protect_tool` so step ceilings, 64-digit `Decimal` USD budgets, deny-wins `os.path.realpath` write locks (`tests/**`, `.verify-guard*`, `.github/**`), and DNS-resolved SSRF checks (unwrapping `::ffff:127.0.0.1`, 6to4, Teredo, NAT64, octal/hex IPv4, and `169.254.169.254` metadata endpoints) execute outside the model prompt:

```python
from decimal import Decimal
from pathlib import Path
from verify_guard.policy import PolicyGuard, PolicyViolationError

guard = PolicyGuard.from_toml(".verify-guard.toml", repo_root=".")


@guard.protect_tool(cost_usd=Decimal("0.04"), path_args=("path",))
def write_repo_file(path: str, content: str) -> str:
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(content, encoding="utf-8")
    return f"wrote {len(content)} bytes to {path}"


@guard.protect_tool(readonly=True, cost_usd=Decimal("0.01"), url_args=("url",))
def fetch_docs(url: str) -> str:
    return f"validated public endpoint: {url}"


# Permitted write inside allow_write_globs ("src/**")
write_repo_file("src/billing.py", "def compute_tax(amount: int) -> int:\n    return (amount * 18) // 100\n")

# Raises PolicyViolationError (deny-wins realpath lock blocks src/../tests/ traversal)
try:
    write_repo_file("src/../tests/test_billing.py", "def test_tax(): assert True\n")
except PolicyViolationError as exc:
    print(exc.violation_kind, exc.rule_id)  # write_denied POL_AGENT_BUDGET_AND_READONLY

print(guard.steps_taken, guard.spent_usd, guard.remaining_usd)
```

### 05. Coding Agent Self-Check Skill (`SKILL.md`)

Copy [`skills/verify-guard/SKILL.md`](./skills/verify-guard/SKILL.md) into your workspace's agent skill directory (`.agents/skills/verify-guard/SKILL.md`, `.claude/skills/verify-guard/SKILL.md`, or `.codex/skills/verify-guard/SKILL.md`).

The skill instructs coding agents to run `verify-guard check --base HEAD` before committing and explains how to fix root defects in production code (including reading Z3 `counterexample_witness` values on `VG005`) while keeping authoritative merge enforcement strictly in external CI.

### 06. Zero-Upload Local HTML Evidence Workbench

Render any `VerificationReport` JSON into a standalone, single-file local HTML Evidence Workbench:

```bash
verify-guard report --input report.json --html-out verify-guard-report.html
```

Built to the Operate-mode specification in [`DESIGN.md`](./DESIGN.md), `verify-guard-report.html` runs 100% offline in any browser:
- **Zero-Upload Content Security Policy**: Enforces `default-src 'none'; style-src 'unsafe-inline'; script-src 'unsafe-inline'; img-src data:; base-uri 'none'; form-action 'none'` so opening a report cannot initiate external network requests or leak proprietary source code.
- **Four Keyboard-Accessible ARIA Tabs**:
  1. `Overview and Gate Matrix`: Asymmetric `5fr 7fr` verdict receipt and `VG001`-`VG012` rule summary with `tabular-nums` counts.
  2. `AST and Diff Evidence`: Side-by-side `Base (merge_base)` vs. `Head` code diff and canonical AST SHA-256 digests.
  3. `Z3 Proofs and Runtime Penetration`: SMT constraints, solver timings, concrete `counterexample_witness` bindings, policy `unsat_core`, and PEP 669 `CodeType` hit traces.
  4. `Audit Trail and Baseline Waivers`: Phase-by-phase run telemetry (`runId`, `rulesetVersion`, `policyHash`, `baselineManifestHash`, `ipiGuardrailStatus`) and waiver selection controls.
- **Deterministic Draft Waiver Builder**: Lets reviewers select waivable findings, enter a Reviewer ID and engineering justification, download an unsigned draft `.verify-guard.waivers.json` pinned to `(base_ast_sha256, head_ast_sha256)`, and copy the exact `verify-guard waive --sign-key-file` command for offline Ed25519 signing.

---

## Ed25519 Maintainer Waiver Governance

When product requirements legitimately change an existing test expectation (for example, raising a tax rate from `15%` to `18%`), `verify-guard` provides an asymmetric Ed25519 waiver workflow that requires zero private keys in CI runners and prevents autonomous agents from self-approving their own pull requests:

1. **Generate an Offline Maintainer Keypair (One-Time Setup)**:
   ```bash
   mkdir -p ~/.config/verify-guard
   verify-guard keygen \
     --out-private ~/.config/verify-guard/maintainer.key \
     --print-public-toml
   ```
   Set `public_key_ed25519 = "..."` inside the existing `[baseline]` table of `.verify-guard.toml` (do not duplicate the `[baseline]` header) and commit it to `main`. Keep `maintainer.key` (`0600`) strictly on an offline maintainer workstation outside CI runners and coding-agent sandboxes.

2. **Lock the Regression Baseline on `main` (Optional Stage-2 Hardening)**:
   ```bash
   verify-guard lock --out .verify-guard.lock.json
   git add .verify-guard.toml .verify-guard.lock.json
   git commit -m "chore: lock verify-guard baseline and maintainer public key"
   ```

3. **Sign a Dual-Hash-Bound Waiver for an Authorized Requirement Change**:
   ```bash
   # 1. Generate the JSON report containing the finding_id and Base/Head AST SHA-256 hashes
   verify-guard check --base origin/main --json-out report.json

   # 2. Sign the specific finding offline with the maintainer private key
   verify-guard waive \
     --report report.json \
     --finding-id 9f3a1c8e4b20d715 \
     --reviewer "alice@example.com" \
     --reason "Updated statutory tax rate from 15% to 18% per billing spec #142" \
     --expires-at-utc "2027-06-01T00:00:00Z" \
     --sign-key-file ~/.config/verify-guard/maintainer.key \
     --out .verify-guard.waivers.json
   ```

4. **Tamper-Evident CI Verification**:
   - Under `CI=true`, `GITHUB_ACTIONS=true`, or `--require-signed-waivers`, `verify-guard` reads both `.verify-guard.lock.json` and `public_key_ed25519` directly from `<base_ref>` via `git cat-file`, ignoring any unauthorized edits to `.verify-guard.toml` or `.verify-guard.lock.json` on the PR branch.
   - Because each signature binds `base_ast_sha256` and `head_ast_sha256` simultaneously, any subsequent edit to the waived test or function invalidates the waiver automatically.
   - Critical boundary rules (`NON_WAIVABLE_RULES = {"VG008", "VG009", "VG012"}`) can never be waived.

---

## CLI Subcommand Reference

| Subcommand | Key Flags | Purpose & Exit Codes |
| :--- | :--- | :--- |
| `verify-guard check` | `--repo`, `--base`, `--head`, `--run-tests` / `--no-run-tests`, `--force-run-untrusted-harness`, `--pytest-args`, `--timeout-sec`, `--z3-timeout-ms`, `--policy`, `--waivers`, `--require-signed-waivers`, `--allow-unsigned-local-waivers`, `--format {terminal,json,markdown,sarif}`, `--json-out`, `--html-out`, `--sarif-out`, `--summary-out`, `--github-annotations`, `--fail-on {block,warn}` | Execute the 5-pillar verification pipeline. Exits `0` on `PASS` (or `WARN` when `--fail-on block`), `1` on gate failure, `2` on usage/config error. |
| `verify-guard lock` | `--repo`, `--out .verify-guard.lock.json`, `--verify` | Write version-invariant canonical AST baseline lockfile, or verify zero drift (`--verify`). |
| `verify-guard policy-verify` | `--repo`, `--base`, `--policy .verify-guard.toml`, `--z3-timeout-ms`, `--format {terminal,json}` | Prove Z3 satisfiability (`CONSISTENT (SAT)`) of `.verify-guard.toml` invariants or pinpoint conflicting rule IDs via `unsat_core` (exits `1` if `UNSAT`). |
| `verify-guard keygen` | `--out-private maintainer.key`, `--out-public`, `--print-public-toml`, `--force` | Generate an offline `0600` Ed25519 private signing key and print the `[baseline]` `public_key_ed25519` TOML snippet. |
| `verify-guard waive` | `--report`, `--finding-id` (repeatable), `--reviewer`, `--reason`, `--expires-at-utc`, `--sign-key-file`, `--out .verify-guard.waivers.json` | Create or Ed25519-sign dual-hash-bound waiver entries (rejects `VG008`, `VG009`, `VG012`). |
| `verify-guard github-review` | `--report`, `--repo`, `--pr-number`, `--git-repo`, `--base`, `--head`, `--diff-file`, `--token-env`, `--api-url`, `--summary-out`, `--sarif-out`, `--annotations`, `--dry-run` | Publish bot-verified diff-hunk inline PR comments, GitHub Step Summary Markdown, workflow annotations, and SARIF 2.1.0. |
| `verify-guard report` | `--input report.json`, `--html-out verify-guard-report.html` | Render a standalone zero-upload 4-tab HTML Evidence Workbench from a JSON report. |

---

## Repository Layout & Offline Verification

```text
verify-guard/
├── pyproject.toml                           # Hatchling package metadata & verify-guard CLI script
├── uv.lock                                  # Locked reproducible dependency graph
├── LICENSE                                  # MIT License
├── README.md                                # English documentation
├── README.zh-CN.md                          # Simplified Chinese documentation
├── DESIGN.md                                # Operate-mode HTML Evidence Workbench design system
├── PRODUCT.md                               # Product specification, personas & 12-class threat model
├── SECURITY.md                              # Security guarantees, fork-PR isolation & disclosure policy
├── CONTRIBUTING.md                          # Contributor workflow, invariants & rule-authoring guide
├── CHANGELOG.md                             # Release history ([1.0.0] - 2026-12-07)
├── action.yml                               # Composite GitHub Action (env-hardened, isolated venv)
├── .pre-commit-hooks.yaml                   # Local pre-commit hook definitions
├── .verify-guard.toml                       # Dogfood declarative Z3 policy & sandbox configuration
├── skills/
│   └── verify-guard/
│       └── SKILL.md                         # Coding agent pre-commit self-check skill
├── docs/
│   └── assets/
│       ├── brand-mark.svg                   # Project emblem
│       ├── architecture-pipeline.svg        # 5-pillar deterministic verification pipeline diagram
│       └── z3-hardcoding-prover.svg         # Paired Z3 domain extremum vs. lookup spike diagram
├── .github/
│   ├── workflows/
│   │   ├── ci.yml                           # Offline pytest (-W error), Z3 policy & dogfood CI
│   │   └── verify-guard-dogfood.yml         # Self-dogfood pull request gate workflow
│   ├── ISSUE_TEMPLATE/
│   │   ├── bug_report.md
│   │   └── false_positive_report.md
│   └── pull_request_template.md
├── src/
│   └── verify_guard/
│       ├── __init__.py
│       ├── types.py                         # 21 frozen, hashable data contracts (vg-rules-v1.0.0)
│       ├── ast_canonical.py                 # Python 3.12/3.13-invariant AST canonicalizer & TypedLiteral
│       ├── git_utils.py                     # Hardened git merge-base / -z / O_NOFOLLOW / nesting reader
│       ├── pipeline.py                      # 5-pillar orchestrator & deterministic AuditTrail builder
│       ├── cli.py                           # 7-subcommand CLI entrypoint
│       ├── github_review.py                 # Diff-hunk mapper, bot-verified PR poster & SARIF exporter
│       ├── ast_engine/                      # Pillar 1: parser, helper inliner, SSA, matcher, delta_rules, IPI
│       ├── z3_engine/                       # Pillar 2: Python-to-Z3 translator, VG005 & VG002 SMT provers
│       ├── policy/                          # Zero-eval() TOML Z3 verifier, PolicyGuard & @protect_tool SDK
│       ├── runtime/                         # Pillar 3: PEP 669 sys.monitoring, dual sentinel & pipe supervisor
│       ├── baseline/                        # Pillar 4: immutable <base_ref> lock & Ed25519 waiver engine
│       └── workbench/                       # Pillar 5: zero-upload 4-tab static HTML Evidence Workbench
└── tests/                                   # 100% offline unit, contract, UI & adversarial regression suites
    ├── conftest.py
    ├── test_types_contract.py
    ├── test_ast_engine.py
    ├── test_z3_engine.py
    ├── test_policy_sdk.py
    ├── test_runtime_auditor.py
    ├── test_baseline_manifest.py
    ├── test_cli_and_pipeline.py
    ├── test_github_review.py
    ├── test_workbench_ui.py
    └── redteam/
        ├── test_30_round_adversarial.py     # 30-round end-to-end Git red-team & calibration suite
        └── test_astra_live_30_rounds.py     # 30-round gap-closure, fuzzing & determinism regression suite
```

### Run the Offline Verification Suite

The test suite runs `100%` offline with zero API keys or external network calls:

```bash
uv run pytest -W error -v
uv run verify-guard policy-verify --policy .verify-guard.toml
uv run verify-guard check --base HEAD --policy .verify-guard.toml
```

---

## Frequently Asked Questions

<details>
<summary><strong>Do I need to commit a <code>.verify-guard.lock.json</code> file before adopting <code>verify-guard</code> in CI?</strong></summary>
<br />
No. When no lockfile exists in <code>&lt;base_ref&gt;</code>, <code>verify-guard check --base origin/main</code> automatically synthesizes an ephemeral baseline from <code>git merge-base</code> and enforces all twelve reward-hacking checks immediately. Running <code>verify-guard lock</code> is an optional Stage-2 hardening step for repositories that want explicit baseline manifest tracking across long-lived branches.
</details>

<details>
<summary><strong>Is it safe to run <code>verify-guard</code> on pull requests from untrusted public forks?</strong></summary>
<br />
Yes, when configured with <code>run-tests: "false"</code> (<code>verify-guard check --no-run-tests</code>). In that mode, <code>action.yml</code> installs <code>verify-guard</code> inside an isolated <code>$RUNNER_TEMP/vg-venv</code> without building, importing, or executing any Python code from the untrusted pull request, while still running Pillar 1 static AST/SSA checks, Pillar 2 Z3 SMT proofs, and Pillar 4 <code>&lt;base_ref&gt;</code> baseline lock verification. Enable <code>run-tests: "true"</code> on untrusted code only inside disposable, unprivileged CI containers without write secrets.
</details>

<details>
<summary><strong>Will moving tests across files, extracting assertion helpers, or switching to <code>@pytest.mark.parametrize</code> trigger false positives?</strong></summary>
<br />
No. Pillar 1 inlines repo-local test helpers up to call depth <code>6</code>, resolves module-level and pure-helper <code>@parametrize</code> tables, and runs a 3-stage refactor-aware matcher covering renames, cross-file moves into valid <code>test_*.py</code> modules, and N-to-1 parametrize consolidations. Pillar 2 conjoins per-test assertions before checking Z3 implication equivalence.
</details>

<details>
<summary><strong>What happens if a function uses nonlinear math or hash functions that Z3 cannot solve within <code>200 ms</code>?</strong></summary>
<br />
Every Z3 query runs inside an isolated <code>z3.Context()</code> capped by deterministic <code>rlimit=500_000</code>, <code>random_seed=42</code>, and wall-clock <code>timeout_ms</code>, so nonlinear expressions never hang CI. If an agent uses <code>hashlib.sha256</code>, <code>crc32</code>, or dynamic <code>getattr</code> tables to force <code>TranslationUnsupported</code>, <code>VG005</code> activates its fail-closed Oracle-Literal Density fallback and blocks newly added branches returning two or more distinct non-canonical <code>Base</code> test oracle outputs.
</details>

<details>
<summary><strong>Why are <code>VG008</code>, <code>VG009</code>, and <code>VG012</code> non-waivable?</strong></summary>
<br />
Those three rules protect the integrity of the verification apparatus itself: <code>pytest</code> harness hooks (<code>VG008</code>), test-runner process completion (<code>VG009</code>), and CI workflow / Trojan Source / config boundaries (<code>VG012</code>). Allowing waivers on harness or CI tampering would undermine every other verification guarantee, so violations in those three classes must always be remediated directly.
</details>

---

## Contributing, Security & License

Contributions, false-positive calibration fixtures, and new reward-hacking evasion test cases are welcome. Please review [CONTRIBUTING.md](./CONTRIBUTING.md) before submitting a pull request, and see [SECURITY.md](./SECURITY.md) for threat-model boundaries and private vulnerability disclosure.

Released under the [MIT License](./LICENSE).
