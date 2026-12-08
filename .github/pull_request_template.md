## Summary

Describe the problem solved, the affected pillar (`ast_engine`, `z3_engine`, `policy`, `runtime`, `baseline`, `github_review`, or `workbench`), and any rule calibration impact.

## Verification Checklist

- [ ] `uv run pytest -W error -v` passes with `0` warnings.
- [ ] `uv run verify-guard policy-verify --policy .verify-guard.toml` reports `CONSISTENT (SAT)`.
- [ ] `uv run verify-guard check --base main` passes cleanly on this branch.
- [ ] Both adversarial (`BLOCK`) and legitimate (`PASS`) regression tests cover any new or modified `VG*` rule logic.
- [ ] Zero `eval()` / `exec()` calls, zero `Test*`-prefixed classes in `src/`, zero direct `${{ ... }}` interpolations inside workflow `run:` blocks, and zero emojis.
- [ ] `README.md` and `README.zh-CN.md` remain synchronized with any CLI, GitHub Action, or Python SDK changes.
