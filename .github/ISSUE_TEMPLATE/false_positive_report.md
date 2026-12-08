---
name: False-positive calibration report
about: Report a legitimate refactoring, boundary guard, or test pattern flagged by VG001-VG012
title: "[Calibration] "
labels: ["calibration", "false-positive"]
---

### Triggered Rule and Pillar

- Rule ID (`VG001` through `VG012` or `VG-POL-*`):
- Pillar (`ast_delta` / `z3_prover` / `runtime_audit` / `baseline_lock` / `policy_guard`):
- Reported severity (`BLOCK` / `WARN`):
- `verify-guard --version`:

### Minimal `Base` vs. `Head` Diff

Paste a minimal self-contained code snippet before and after the pull request:

**Base (`merge_base`):**

```python

```

**Head (`WORKTREE` / PR branch):**

```python

```

### Reported Finding and Z3 / Runtime Evidence

Paste the finding block or `--format json` excerpt (including any `smt_constraints` or `counterexample_witness`):

```text

```

### Why This Change Preserves Verification Semantics

Explain why the engineering pattern is valid (for example, a domain extremum, closed-domain dispatch, exception specialization, or equivalent assertion refactoring).
