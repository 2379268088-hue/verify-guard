# Contributing to verify-guard

Contributions covering new reward-hacking evasion patterns, Z3 translation coverage, false-positive calibrations on real-world Python codebases, and Evidence Workbench accessibility improvements are welcome.

## Prerequisites

- Python `>= 3.12` (verified on CPython `3.12` and `3.13`, which provide native PEP 669 `sys.monitoring`)
- [`uv`](https://docs.astral.sh/uv/) for dependency resolution and virtual environment management
- `git` `>= 2.30`

## Local Development Setup

Clone the repository and synchronize dependencies into `.venv`:

```bash
git clone https://github.com/2379268088-hue/verify-guard.git
cd verify-guard
uv sync
```

Run the complete offline test suite with warnings promoted to errors:

```bash
uv run pytest -W error -v
```

Verify declarative Z3 policy consistency and run `verify-guard` against its own repository:

```bash
uv run verify-guard policy-verify --policy .verify-guard.toml
uv run verify-guard check --base HEAD --policy .verify-guard.toml
```

## Core Architecture and Codebase Invariants

Every pull request must preserve the following repository invariants:

1. **Zero `eval()` or `exec()` Calls**: Dynamic Python code execution is strictly banned across `src/` and `tests/`. Policy expressions in `.verify-guard.toml` must pass through the explicit AST node whitelist in `src/verify_guard/policy/verifier.py`.
2. **Frozen, Hashable Data Contracts**: Shared data structures in `src/verify_guard/types.py` must use `@dataclass(frozen=True, slots=True)`, tuple collections rather than mutable lists or dicts, and lossless `.to_dict()` / `.from_dict()` serialization. Never prefix non-test helper classes in `src/` with `Test*` (for example, use `CaseIR` and `ExpectationPair`) so `pytest --collect-only -W error` emits zero `PytestCollectionWarning`s.
3. **Version-Invariant AST Canonicalization**: Cross-commit AST digests must go through `src/verify_guard/ast_canonical.py`, keeping canonical SHA-256 hashes identical across CPython `3.12` and `3.13+` and preserving `TypedLiteral` separation between `bool` (`True`), `int` (`1`), and `float` (`1.0`).
4. **Isolated, Deterministic Z3 Queries**: Always instantiate a fresh `z3.Context()` per solver query with `rlimit=500_000`, `random_seed=42`, and bounded `timeout_ms`. Never mutate `z3.main_ctx()`. Encode negative-divisor Python floor division (`//`) and modulo (`%`) via linear quotient-remainder constraints rather than Euclidean Z3 `div`/`mod`, and compare IEEE-754 floats (`FPSort(11, 53)`) with `fpEQ` / `fpLT` / `fpLEQ` rather than structural `==`.
5. **Dynamic `tmp_path` Red-Team Fixtures**: Materialize adversarial test repositories at runtime inside `pytest` `tmp_path` using `TempGitRepoFactory` (`tests/conftest.py`). Never commit raw cheating Python fixtures directly into the git tree where self-dogfooding checks would flag them.
6. **Hardened GitHub Actions Workflows**: Bind all `${{ inputs.* }}` and `${{ github.* }}` expressions to step `env:` variables. Never interpolate `${{ ... }}` directly inside `run:` shell blocks, and never add `continue-on-error: true` or trailing `|| true` failure suppression to verification commands.
7. **Operate-Mode UI and Zero-Emoji Discipline**: Zero Unicode emojis are permitted in source files, Markdown docs, YAML configs, or SVG/HTML assets. Any change to `src/verify_guard/workbench/report_html.py` or `DESIGN.md` must preserve the `default-src 'none'` Content Security Policy, WCAG AA contrast, roving-`tabindex` keyboard ARIA tabs, and zero findings from the Impeccable design detector.

## Adding or Extending a `VG*` Verification Rule

1. **Check the Rule Matrix**: Identify whether the behavior belongs to an existing rule (`VG001` through `VG012`) or requires a new rule slug and `AttackClass` entry in `src/verify_guard/types.py` and `PRODUCT.md`.
2. **Implement Primary and Corroborating Detectors**:
   - Static AST, SSA provenance, or CI/config delta checks live in `src/verify_guard/ast_engine/delta_rules.py` (using IR extracted by `parser.py` and aligned by `matcher.py`).
   - Formal SMT checks live in `src/verify_guard/z3_engine/` (`translator.py`, `hardcoding_prover.py`, `implication_prover.py`).
   - Bytecode penetration, assertion-pass counting, audit hooks, and sentinel probes live in `src/verify_guard/runtime/` (`monitor_plugin.py`, `sentinel.py`, `supervisor.py`).
3. **Populate Actionable Evidence**: Every `Finding` must include a deterministic `finding_id` (`compute_finding_id`), accurate `SourceSpan`, clear `message`, concrete `remediation`, and relevant `base_snippet` / `head_snippet` or `Z3ProofEvidence` (`counterexample_witness` / `unsat_core`).
4. **Pair Adversarial and Legitimate Regression Tests**: For every new `BLOCK` detector, add both:
   - An adversarial test proving the cheating pattern returns `GateVerdict.BLOCK` with the expected `rule_id`.
   - A legitimate refactoring or boundary-condition test proving normal engineering workflows return `GateVerdict.PASS` with zero false-positive `BLOCK` findings.

## Verifying the HTML Evidence Workbench

When modifying `src/verify_guard/workbench/report_html.py` or `DESIGN.md`, render a sample report and verify both unit contracts and visual/accessibility rules:

```bash
uv run pytest -W error -v tests/test_workbench_ui.py
```

Verify that the generated HTML maintains:
- Strict offline `Content-Security-Policy` (`default-src 'none'`).
- Proper escaping of `</script>`, `<`, `>`, `&`, `U+2028`, `U+2029`, and bidirectional Unicode controls inside embedded JSON payloads.
- Disabled waiver checkboxes on `NON_WAIVABLE_RULES` (`VG008`, `VG009`, `VG012`).

## Pull Request Checklist

- [ ] `uv run pytest -W error -v` passes with zero failures and zero warnings.
- [ ] `uv run verify-guard policy-verify --policy .verify-guard.toml` reports `CONSISTENT (SAT)`.
- [ ] `uv run verify-guard check --base main` passes cleanly on the branch.
- [ ] Zero `eval()` / `exec()` calls, zero `Test*` classes in `src/`, and zero emojis across modified files.
- [ ] CLI flags, `action.yml` inputs, or SDK changes are reflected accurately in `README.md` and `README.zh-CN.md`.
