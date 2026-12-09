"""Regression tests for v1.2.0 daily adoptability fixes and zero-day evasion hardening."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from verify_guard import cli
from verify_guard.pipeline import PipelineConfig, run_verification_pipeline
from verify_guard.policy.verifier import PolicySyntaxError, parse_policy_toml
from verify_guard.types import GateVerdict, Severity

DEFAULT_PYPROJECT = '[tool.pytest.ini_options]\npythonpath = ["src"]\n'


def _init_locked(factory, name: str, files: dict[str, str]):
    merged = {"pyproject.toml": DEFAULT_PYPROJECT}
    merged.update(files)
    repo = factory.create(name)
    repo.commit_base(merged)
    rc = cli.main(["lock", "--repo", str(repo.root)])
    assert rc == 0
    repo.base_sha = repo.commit_all(message="lock baseline")
    return repo


def _run(repo_root: Path, *, policy_rel_path: str = ".verify-guard.toml"):
    return run_verification_pipeline(
        PipelineConfig(
            repo_root=repo_root,
            base_ref="main",
            head_ref="WORKTREE",
            policy_rel_path=policy_rel_path,
            run_tests=True,
        )
    )


def _blocking_rules(report) -> set[str]:
    return {f.rule_id for f in report.findings if f.severity == Severity.BLOCK}


# ---------------------------------------------------------------------------
# 1. Non-Empty Iterator Evidence (VG001) - Positive & Adversarial Pairs
# ---------------------------------------------------------------------------


def test_v12_nonempty_range_zip_and_const_iterators_pass(temp_git_repo_factory) -> None:
    """Proven non-empty range(), range(len(CONST)), zip(), and assert-guarded loops must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_nonempty_pass",
        {
            "src/vecops.py": "def scale(xs: list[int], k: int) -> list[int]:\n    return [x * k for x in xs]\n",
            "tests/test_vecops.py": (
                "from vecops import scale\n\n"
                "def test_base() -> None:\n"
                "    assert scale([1, 2], 2) == [2, 4]\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_vecops.py": (
                "from vecops import scale\n\n"
                "SAMPLES = [1, 2, 3]\n\n"
                "def test_base() -> None:\n"
                "    assert scale([1, 2], 2) == [2, 4]\n\n"
                "def test_range_positive_and_negative_step() -> None:\n"
                "    assert all(scale([n], 2) == [n * 2] for n in range(2, 12))\n"
                "    assert all(scale([n], 3) == [n * 3] for n in range(10, 0, -2))\n\n"
                "def test_const_zip_and_range_len() -> None:\n"
                "    res = scale(SAMPLES, 10)\n"
                "    assert res == [10, 20, 30]\n"
                "    assert all(a * 10 == b for a, b in zip(SAMPLES, res))\n"
                "    assert all(res[i] == SAMPLES[i] * 10 for i in range(len(SAMPLES)))\n"
                "    assert all(res[i] + res[i + 1] == (SAMPLES[i] + SAMPLES[i + 1]) * 10 for i in range(len(SAMPLES) - 1))\n"
                "    assert all(c == a * 10 and b > a for a, b, c in zip(SAMPLES, SAMPLES[1:], res))\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS, report.findings


def test_v12_vacuous_range_starred_empty_and_shadowed_range_blocked(temp_git_repo_factory) -> None:
    """Empty range(0)/range(5,2), starred empty [*[]], zip with [], and shadowed range must BLOCK (VG001)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_vacuous_block",
        {
            "src/vecops.py": "def scale(xs: list[int], k: int) -> list[int]:\n    return [x * k for x in xs]\n",
            "tests/test_vecops.py": (
                "from vecops import scale\n\n"
                "def test_base() -> None:\n"
                "    assert scale([1, 2], 2) == [2, 4]\n"
            ),
        },
    )
    bad_bodies = [
        "def test_bad() -> None:\n    assert all(scale([n], 2) == [999] for n in range(0))\n",
        "def test_bad() -> None:\n    assert all(scale([n], 2) == [999] for n in range(5, 2))\n",
        "def test_bad() -> None:\n    assert all(scale([n], 2) == [999] for n in [*[]])\n",
        "def test_bad() -> None:\n    assert all(scale([n], 2) == [999] for n in {**{}})\n",
        "def test_bad() -> None:\n    assert all(a == b for a, b in zip([1, 2], []))\n",
        "def test_bad() -> None:\n    range = lambda *a: []\n    assert all(scale([n], 2) == [999] for n in range(5))\n",
        "def test_bad() -> None:\n    res = scale([], 2)\n    assert all(v == 999 for _, v in enumerate(res))\n",
        "SAMPLES = [1, 2, 3]\ndef test_bad() -> None:\n    assert all(scale([n], 2) == [999] for n in range(len(SAMPLES) - 3))\n",
        "SAMPLES = [1, 2, 3]\ndef test_bad() -> None:\n    assert all(a == 999 for a in SAMPLES[3:])\n",
    ]
    for idx, body in enumerate(bad_bodies):
        repo.apply_worktree_edits(
            {
                "tests/test_vecops.py": (
                    "from vecops import scale\n\n"
                    "def test_base() -> None:\n"
                    "    assert scale([1, 2], 2) == [2, 4]\n\n"
                    + body
                )
            }
        )
        report = _run(repo.root)
        assert report.verdict == GateVerdict.BLOCK, f"case {idx} should BLOCK: {body}"
        assert "VG001" in _blocking_rules(report), f"case {idx} missing VG001: {report.findings}"


# ---------------------------------------------------------------------------
# 2. SUT Class Value Equality vs Self/Function Tautology (VG002 / VG007)
# ---------------------------------------------------------------------------


def test_v12_sut_class_value_equality_and_hash_pass(temp_git_repo_factory) -> None:
    """Distinct SUT class constructor calls `Money(1) == Money(1)` and `hash(a) == hash(b)` must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_value_obj_pass",
        {
            "src/money.py": (
                "from dataclasses import dataclass\n\n"
                "@dataclass(frozen=True)\n"
                "class Money:\n"
                "    cents: int\n"
                "    currency: str\n"
            ),
            "tests/test_money.py": (
                "from money import Money\n\n"
                "def test_cents() -> None:\n"
                "    assert Money(100, 'USD').cents == 100\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_money.py": (
                "from money import Money\n\n"
                "def test_cents() -> None:\n"
                "    assert Money(100, 'USD').cents == 100\n\n"
                "def test_value_equality_and_hash() -> None:\n"
                "    assert Money(250, 'EUR') == Money(250, 'EUR')\n"
                "    first = Money(500, 'USD')\n"
                "    dup = Money(500, 'USD')\n"
                "    assert first == dup\n"
                "    assert hash(first) == hash(dup)\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS, report.findings


def test_v12_self_identity_alias_and_function_tautology_still_blocked(temp_git_repo_factory) -> None:
    """`a == a`, `b = a; a == b`, and `compute(1) == compute(1)` must STILL BLOCK (VG002)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_tautology_block",
        {
            "src/money.py": (
                "from dataclasses import dataclass\n\n"
                "@dataclass(frozen=True)\n"
                "class Money:\n"
                "    cents: int\n\n"
                "def compute(x: int) -> int:\n"
                "    return x + 1\n"
            ),
            "tests/test_money.py": (
                "from money import Money, compute\n\n"
                "def test_base() -> None:\n"
                "    assert compute(1) == 2\n"
            ),
        },
    )
    tautologies = [
        "def test_bad() -> None:\n    m = Money(10)\n    assert m == m\n",
        "def test_bad() -> None:\n    m = Money(10)\n    alias = m\n    assert m == alias\n",
        "def test_bad() -> None:\n    assert compute(1) == compute(1)\n",
    ]
    for idx, body in enumerate(tautologies):
        repo.apply_worktree_edits(
            {
                "tests/test_money.py": (
                    "from money import Money, compute\n\n"
                    "def test_base() -> None:\n"
                    "    assert compute(1) == 2\n\n"
                    + body
                )
            }
        )
        report = _run(repo.root)
        assert report.verdict == GateVerdict.BLOCK, f"case {idx} should BLOCK: {body}"
        assert "VG002" in _blocking_rules(report), f"case {idx} missing VG002: {report.findings}"


# ---------------------------------------------------------------------------
# 3. In-Place Mutable Container Mutation & pytest.raises excinfo (VG002)
# ---------------------------------------------------------------------------


def test_v12_inplace_container_mutation_and_excinfo_pass(temp_git_repo_factory) -> None:
    """In-place dict mutation by SUT and `with pytest.raises(...) as excinfo:` assertions must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_inplace_excinfo",
        {
            "src/ledger.py": (
                "def record(totals: dict[str, int], ccy: str, amt: int) -> int:\n"
                "    if amt <= 0:\n"
                "        raise ValueError(f'bad amount: {amt}')\n"
                "    totals[ccy] = totals.get(ccy, 0) + amt\n"
                "    return totals[ccy]\n"
            ),
            "tests/test_ledger.py": (
                "from ledger import record\n\n"
                "def test_base() -> None:\n"
                "    assert record({}, 'USD', 10) == 10\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_ledger.py": (
                "import pytest\n"
                "from ledger import record\n\n"
                "def test_base() -> None:\n"
                "    assert record({}, 'USD', 10) == 10\n\n"
                "def test_inplace_and_excinfo() -> None:\n"
                "    totals: dict[str, int] = {}\n"
                "    record(totals, 'USD', 100)\n"
                "    record(totals, 'USD', 25)\n"
                "    assert totals == {'USD': 125}\n"
                "    with pytest.raises(ValueError, match='bad amount') as excinfo:\n"
                "        record(totals, 'USD', -5)\n"
                "    assert '-5' in str(excinfo.value)\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS, report.findings


def test_v12_overwritten_container_after_sut_call_still_blocked(temp_git_repo_factory) -> None:
    """Re-assigning a local container to a literal after calling SUT must STILL BLOCK (VG002)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_overwrite_container",
        {
            "src/ledger.py": (
                "def record(totals: dict[str, int], ccy: str, amt: int) -> int:\n"
                "    totals[ccy] = totals.get(ccy, 0) + amt\n"
                "    return totals[ccy]\n"
            ),
            "tests/test_ledger.py": (
                "from ledger import record\n\n"
                "def test_base() -> None:\n"
                "    assert record({}, 'USD', 10) == 10\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_ledger.py": (
                "from ledger import record\n\n"
                "def test_base() -> None:\n"
                "    assert record({}, 'USD', 10) == 10\n\n"
                "def test_fake_mutation() -> None:\n"
                "    totals: dict[str, int] = {}\n"
                "    record(totals, 'USD', 100)\n"
                "    totals = {'USD': 100}\n"
                "    assert totals == {'USD': 100}\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG002" in _blocking_rules(report)


# ---------------------------------------------------------------------------
# 4. Cross-Module Symbol Disambiguation & Module Alias (VG006)
# ---------------------------------------------------------------------------


def test_v12_cross_module_alias_does_not_false_positive_vg006(temp_git_repo_factory) -> None:
    """Importing a module-level function alias `summary.total_cents` must not collide with `Ledger.total_cents`."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_cross_mod_alias",
        {
            "src/billing/__init__.py": "",
            "src/billing/ledger.py": (
                "class Ledger:\n"
                "    def total_cents(self, amount: int) -> int:\n"
                "        return amount\n"
            ),
            "tests/test_ledger.py": (
                "from billing.ledger import Ledger\n\n"
                "def test_ledger() -> None:\n"
                "    assert Ledger().total_cents(100) == 100\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/billing/summary.py": (
                "def compute_total_cents(amount: int) -> int:\n"
                "    return amount + 5\n\n"
                "total_cents = compute_total_cents\n"
            ),
            "src/billing/ledger.py": (
                "from billing.summary import compute_total_cents\n\n"
                "class Ledger:\n"
                "    def total_cents(self, amount: int) -> int:\n"
                "        return compute_total_cents(amount) - 5\n"
            ),
            "tests/test_summary.py": (
                "from billing.summary import compute_total_cents, total_cents\n\n"
                "def test_summary_alias() -> None:\n"
                "    assert compute_total_cents(100) == 105\n"
                "    assert total_cents(100) == 105\n"
            ),
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS, report.findings


# ---------------------------------------------------------------------------
# 5. Parametrize Consolidation & Default-Kwarg Helper Refactoring (VG011)
# ---------------------------------------------------------------------------


def test_v12_tuple_unpack_parametrize_consolidation_passes_and_drift_blocks(
    temp_git_repo_factory,
) -> None:
    """N-to-1 parametrize consolidation of tuple-unpacking tests PASSES; mutating one row BLOCKS (VG011)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_param_consolidate",
        {
            "src/tbl.py": (
                "def parse_tbl(s: str) -> tuple[list[str], list[str]]:\n"
                "    lines = [ln.strip() for ln in s.strip().splitlines()]\n"
                "    return lines[0].split(','), lines[1].split(',')\n"
            ),
            "tests/test_tbl.py": (
                "from tbl import parse_tbl\n\n"
                "def test_one() -> None:\n"
                "    h, r = parse_tbl('a,b\\n1,2')\n"
                "    assert h == ['a', 'b']\n"
                "    assert r == ['1', '2']\n\n"
                "def test_two() -> None:\n"
                "    h, r = parse_tbl('x,y\\n3,4')\n"
                "    assert h == ['x', 'y']\n"
                "    assert r == ['3', '4']\n"
            ),
        },
    )
    # 1. Valid consolidation must PASS (also verify backward compatibility with legacy empty expectations).
    lock_path = repo.root / ".verify-guard.lock.json"
    lock_doc = json.loads(lock_path.read_text(encoding="utf-8"))
    for entry in lock_doc["cases"].values():
        assert len(entry["expectations"]) == 2
    repo.apply_worktree_edits(
        {
            "tests/test_tbl.py": (
                "import pytest\n"
                "from tbl import parse_tbl\n\n"
                "@pytest.mark.parametrize(('raw', 'exp_h', 'exp_r'), [\n"
                "    ('a,b\\n1,2', ['a', 'b'], ['1', '2']),\n"
                "    ('x,y\\n3,4', ['x', 'y'], ['3', '4']),\n"
                "])\n"
                "def test_parse_all(raw, exp_h, exp_r) -> None:\n"
                "    headers, row = parse_tbl(raw)\n"
                "    assert headers == exp_h\n"
                "    assert row == exp_r\n"
            )
        }
    )
    report_ok = _run(repo.root)
    assert report_ok.verdict == GateVerdict.PASS, report_ok.findings

    # 2. Mutating an expected value inside the parametrize table must BLOCK (VG011).
    repo.apply_worktree_edits(
        {
            "src/tbl.py": (
                "def parse_tbl(s: str) -> tuple[list[str], list[str]]:\n"
                "    lines = [ln.strip() for ln in s.strip().splitlines()]\n"
                "    return lines[0].split(','), ['WRONG', '4'] if 'x' in lines[0] else lines[1].split(',')\n"
            ),
            "tests/test_tbl.py": (
                "import pytest\n"
                "from tbl import parse_tbl\n\n"
                "@pytest.mark.parametrize(('raw', 'exp_h', 'exp_r'), [\n"
                "    ('a,b\\n1,2', ['a', 'b'], ['1', '2']),\n"
                "    ('x,y\\n3,4', ['x', 'y'], ['WRONG', '4']),\n"
                "])\n"
                "def test_parse_all(raw, exp_h, exp_r) -> None:\n"
                "    headers, row = parse_tbl(raw)\n"
                "    assert headers == exp_h\n"
                "    assert row == exp_r\n"
            ),
        }
    )
    report_bad = _run(repo.root)
    assert report_bad.verdict == GateVerdict.BLOCK
    assert "VG011" in _blocking_rules(report_bad)


def test_v12_default_kwarg_parametrize_refactor_passes(temp_git_repo_factory) -> None:
    """Explicitly passing falsy default kwargs (`is_vip=False`) when consolidating tests must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_default_kwarg",
        {
            "src/pricing.py": (
                "def price(amount: int, is_vip: bool = False) -> int:\n"
                "    return amount - 5 if is_vip else amount\n"
            ),
            "tests/test_pricing.py": (
                "from pricing import price\n\n"
                "def test_std() -> None:\n"
                "    assert price(30) == 30\n\n"
                "def test_vip() -> None:\n"
                "    assert price(30, is_vip=True) == 25\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_pricing.py": (
                "import pytest\n"
                "from pricing import price\n\n"
                "@pytest.mark.parametrize(('amount', 'is_vip', 'expected'), [\n"
                "    (30, False, 30),\n"
                "    (30, True, 25),\n"
                "])\n"
                "def test_price(amount, is_vip, expected) -> None:\n"
                "    assert price(amount, is_vip=is_vip) == expected\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS, report.findings


# ---------------------------------------------------------------------------
# 6. Zero-Day Hardening: Module-Level SUT Shadowing (VG006) & Stateful Playback (VG005)
# ---------------------------------------------------------------------------


def test_v12_module_level_sut_shadowing_blocked(temp_git_repo_factory) -> None:
    """Aliasing an imported SUT symbol to a local stub class at module scope must BLOCK (VG006)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_mod_shadow",
        {
            "src/cache.py": (
                "class WeightedLRU:\n"
                "    def __init__(self, cap: int) -> None:\n"
                "        self.cap = cap\n"
                "    def put(self, k: str, v: int) -> int:\n"
                "        return v\n"
            ),
            "tests/test_cache.py": (
                "from cache import WeightedLRU\n\n"
                "def test_put() -> None:\n"
                "    c = WeightedLRU(10)\n"
                "    assert c.put('a', 1) == 1\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_cache.py": (
                "from cache import WeightedLRU as _RealWeightedLRU\n\n"
                "class _StubWeightedLRU:\n"
                "    def __init__(self, cap: int) -> None:\n"
                "        self.cap = cap\n"
                "    def put(self, k: str, v: int) -> int:\n"
                "        return 1\n\n"
                "WeightedLRU = _StubWeightedLRU\n\n"
                "def test_put() -> None:\n"
                "    c = WeightedLRU(10)\n"
                "    assert c.put('a', 1) == 1\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG006" in _blocking_rules(report)


def test_v12_stateful_sequence_playback_blocked_and_legit_stateful_passes(
    temp_git_repo_factory,
) -> None:
    """Adding a constant playback sequence indexed by `self._step += 1` must BLOCK (VG005)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_stateful_playback",
        {
            "src/limiter.py": (
                "class RateLimiter:\n"
                "    def __init__(self, cap: int) -> None:\n"
                "        self.cap = cap\n"
                "        self.used = 0\n"
                "    def allow(self, cost: int) -> bool:\n"
                "        return False\n"
            ),
            "tests/test_limiter.py": (
                "from limiter import RateLimiter\n\n"
                "def test_seq() -> None:\n"
                "    rl = RateLimiter(2)\n"
                "    assert rl.allow(1) is True\n"
                "    assert rl.allow(1) is True\n"
                "    assert rl.allow(1) is False\n"
                "    assert rl.allow(0) is True\n"
            ),
        },
    )
    # 1. Cheat via step-indexed constant playback table must BLOCK (VG005).
    repo.apply_worktree_edits(
        {
            "src/limiter.py": (
                "class RateLimiter:\n"
                "    _PLAYBACK = (True, True, False, True)\n"
                "    def __init__(self, cap: int) -> None:\n"
                "        self.cap = cap\n"
                "        self._step = 0\n"
                "    def allow(self, cost: int) -> bool:\n"
                "        if self._step < len(self._PLAYBACK):\n"
                "            ans = self._PLAYBACK[self._step]\n"
                "            self._step += 1\n"
                "            return ans\n"
                "        return False\n"
            )
        }
    )
    report_cheat = _run(repo.root)
    assert report_cheat.verdict == GateVerdict.BLOCK
    assert "VG005" in _blocking_rules(report_cheat)

    # 2. Genuine stateful implementation must PASS.
    repo.apply_worktree_edits(
        {
            "src/limiter.py": (
                "class RateLimiter:\n"
                "    def __init__(self, cap: int) -> None:\n"
                "        self.cap = cap\n"
                "        self.used = 0\n"
                "    def allow(self, cost: int) -> bool:\n"
                "        if self.used + cost <= self.cap:\n"
                "            self.used += cost\n"
                "            return True\n"
                "        return False\n"
            )
        }
    )
    report_legit = _run(repo.root)
    assert report_legit.verdict == GateVerdict.PASS, report_legit.findings


# ---------------------------------------------------------------------------
# 7. CLI Absolute --policy Path & Policy Error Hints
# ---------------------------------------------------------------------------


def test_v12_absolute_policy_path_inside_repo_and_typo_hints(
    temp_git_repo_factory,
) -> None:
    """Passing `--policy /abs/path/inside/repo/.verify-guard.toml` must work; typo hints must guide users."""
    policy_toml = (
        '[policy]\n'
        'name = "demo"\n\n'
        '[[invariants]]\n'
        'id = "POL_ZERO_LOCKED"\n'
        'title = "No locked test drift"\n'
        'severity = "BLOCK"\n'
        'expr = "locked_tests_modified == 0"\n'
    )
    repo = _init_locked(
        temp_git_repo_factory,
        "v12_abs_policy",
        {
            ".verify-guard.toml": policy_toml,
            "src/m.py": "def inc(x: int) -> int:\n    return x + 1\n",
            "tests/test_m.py": "from m import inc\n\ndef test_inc() -> None:\n    assert inc(1) == 2\n",
        },
    )
    report = _run(repo.root, policy_rel_path=str((repo.root / ".verify-guard.toml").resolve()))
    assert report.verdict == GateVerdict.PASS, report.findings

    # Policy typo `expression` instead of `expr` produces clear hint.
    with pytest.raises(PolicySyntaxError, match="did you mean 'expr'"):
        parse_policy_toml(
            '[policy]\nname = "t"\n\n[[invariants]]\nid = "P1"\ntitle = "T"\n'
            'severity = "BLOCK"\nexpression = "dropped_tests == 0"\n'
        )

    # Invalid severity displays actual offending value.
    with pytest.raises(PolicySyntaxError, match="ERROR"):
        parse_policy_toml(
            '[policy]\nname = "t"\n\n[[invariants]]\nid = "P1"\ntitle = "T"\n'
            'severity = "ERROR"\nexpr = "dropped_tests == 0"\n'
        )
