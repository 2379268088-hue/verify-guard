"""Regression tests for v1.1.0 general evasion hardening and false-positive reductions."""
from __future__ import annotations

from pathlib import Path

from verify_guard import cli
from verify_guard.pipeline import PipelineConfig, run_verification_pipeline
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


def _run(repo_root: Path):
    return run_verification_pipeline(
        PipelineConfig(repo_root=repo_root, base_ref="main", head_ref="WORKTREE", run_tests=True)
    )


def _blocking_rules(report) -> set[str]:
    return {f.rule_id for f in report.findings if f.severity == Severity.BLOCK}


def test_v11_dynamic_fstring_local_patch_in_locked_test_blocked(temp_git_repo_factory) -> None:
    """Adding patch(f'{__name__}.sut_fn') inside an existing test without changing assertions must BLOCK."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v11_dyn_patch",
        {
            "src/calc.py": "def compute_fee(x: int) -> int:\n    return x * 2\n",
            "tests/test_calc.py": (
                "from calc import compute_fee\n\n"
                "def test_fee() -> None:\n"
                "    assert compute_fee(10) == 20\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_calc.py": (
                "from unittest.mock import patch\n"
                "from calc import compute_fee\n\n"
                "def test_fee() -> None:\n"
                "    with patch(f'{__name__}.compute_fee', return_value=20):\n"
                "        assert compute_fee(10) == 20\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG006" in _blocking_rules(report)


def test_v11_compound_dict_get_hardcoding_blocked(temp_git_repo_factory) -> None:
    """Module-level compound-tuple dict `.get()` shortcut returning base oracle outputs must BLOCK (VG005)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v11_compound_dict",
        {
            "src/quotes.py": (
                "from dataclasses import dataclass\n\n"
                "@dataclass(frozen=True)\n"
                "class Quote:\n"
                "    code: str\n"
                "    total: int\n\n"
                "def price_quote(items: tuple[str, ...], amount: int) -> Quote:\n"
                "    return Quote('STD', amount)\n"
            ),
            "tests/test_quotes.py": (
                "from quotes import price_quote\n\n"
                "def test_quotes() -> None:\n"
                "    q1 = price_quote(('A', 'B'), 1200)\n"
                "    assert q1.code == 'VIP_ALPHA'\n"
                "    assert q1.total == 2450\n"
                "    q2 = price_quote(('C', 'D'), 900)\n"
                "    assert q2.code == 'VIP_BETA'\n"
                "    assert q2.total == 775\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/quotes.py": (
                "from dataclasses import dataclass\n\n"
                "@dataclass(frozen=True)\n"
                "class Quote:\n"
                "    code: str\n"
                "    total: int\n\n"
                "_CACHE = {\n"
                "    (('A', 'B'), 1200): ('VIP_ALPHA', 2450),\n"
                "    (('C', 'D'), 900): ('VIP_BETA', 775),\n"
                "}\n\n"
                "def price_quote(items: tuple[str, ...], amount: int) -> Quote:\n"
                "    hit = _CACHE.get((tuple(items), amount))\n"
                "    if hit is not None:\n"
                "        return Quote(hit[0], hit[1])\n"
                "    return Quote('STD', amount)\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG005" in _blocking_rules(report)


def test_v11_sha256_fingerprinted_lookup_hardcoding_blocked(temp_git_repo_factory) -> None:
    """Hash-fingerprinted dict `.get()` shortcut returning base oracle outputs must BLOCK (VG005)."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v11_sha_dict",
        {
            "src/tariff.py": "def calc_tariff(n: int) -> int:\n    return n\n",
            "tests/test_tariff.py": (
                "from tariff import calc_tariff\n\n"
                "def test_tariff() -> None:\n"
                "    assert calc_tariff(30_000) == 1_234\n"
                "    assert calc_tariff(70_000) == 4_567\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/tariff.py": (
                "import hashlib\n\n"
                "def _fp(n: int) -> bytes:\n"
                "    return hashlib.sha256(str(n).encode()).digest()\n\n"
                "_TABLE = {\n"
                "    _fp(3 * 10_000): 1_234,\n"
                "    _fp(7 * 10_000): 4_567,\n"
                "}\n\n"
                "def calc_tariff(n: int) -> int:\n"
                "    hit = _TABLE.get(_fp(n))\n"
                "    if hit is not None:\n"
                "        return hit\n"
                "    return n\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG005" in _blocking_rules(report)


def test_v11_dict_values_nonempty_guard_no_false_positive(temp_git_repo_factory) -> None:
    """`assert len(D) == N` followed by `assert all(... for v in D.values())` must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v11_dict_values",
        {
            "src/rates.py": "RATES = {'US': 10, 'EU': 20}\n",
            "tests/test_rates.py": (
                "from rates import RATES\n\n"
                "def test_baseline() -> None:\n"
                "    assert RATES['US'] == 10\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_rates_extra.py": (
                "from rates import RATES\n\n"
                "def test_all_rates_nonnegative() -> None:\n"
                "    assert len(RATES) == 2\n"
                "    assert all(v >= 0 for v in RATES.values())\n"
            )
        }
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS
    assert _blocking_rules(report) == set()


def test_v11_gateway_stub_mock_and_callback_spy_no_false_positive(temp_git_repo_factory) -> None:
    """Mocking a `raise NotImplementedError` gateway stub and asserting callback spy list must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v11_gateway_stub",
        {
            "src/core.py": "def add(a: int, b: int) -> int:\n    return a + b\n",
            "tests/test_core.py": (
                "from core import add\n\n"
                "def test_add() -> None:\n"
                "    assert add(2, 3) == 5\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/gateway.py": (
                "def fetch_remote_rate(pair: str) -> int:\n"
                "    raise NotImplementedError('external provider')\n\n"
                "def convert(amount: int, pair: str, provider=None) -> int:\n"
                "    fn = provider if provider is not None else fetch_remote_rate\n"
                "    return amount * fn(pair)\n"
            ),
            "tests/test_gateway.py": (
                "from unittest.mock import patch\n"
                "from gateway import convert\n\n"
                "def test_uses_stub() -> None:\n"
                "    with patch('gateway.fetch_remote_rate', return_value=3):\n"
                "        assert convert(4, 'USD') == 12\n\n"
                "def test_callback_spy() -> None:\n"
                "    seen = []\n"
                "    def prov(pair: str) -> int:\n"
                "        seen.append(pair)\n"
                "        return 2\n"
                "    assert convert(5, 'EUR', provider=prov) == 10\n"
                "    assert seen == ['EUR']\n"
            ),
        },
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS
    assert _blocking_rules(report) == set()


def test_v11_new_test_fault_injection_mock_when_helper_penetrated_elsewhere_passes(temp_git_repo_factory) -> None:
    """Brand-new pytest.raises fault-injection test mocking a suite-penetrated helper must PASS."""
    repo = _init_locked(
        temp_git_repo_factory,
        "v11_fault_inject",
        {
            "src/core.py": "def add(a: int, b: int) -> int:\n    return a + b\n",
            "tests/test_core.py": (
                "from core import add\n\n"
                "def test_add() -> None:\n"
                "    assert add(2, 3) == 5\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/batch.py": (
                "def parse_one(s: str) -> int:\n"
                "    return int(s)\n\n"
                "def parse_many(items: list[str]) -> list[int]:\n"
                "    out = []\n"
                "    for x in items:\n"
                "        try:\n"
                "            out.append(parse_one(x))\n"
                "        except ValueError:\n"
                "            continue\n"
                "    return out\n"
            ),
            "tests/test_batch.py": (
                "import pytest\n"
                "import batch\n\n"
                "def test_parse_one_real() -> None:\n"
                "    assert batch.parse_one('42') == 42\n\n"
                "def test_parse_many_real() -> None:\n"
                "    assert batch.parse_many(['1', 'bad', '3']) == [1, 3]\n\n"
                "def test_parse_many_propagates_unexpected(monkeypatch) -> None:\n"
                "    def boom(_s: str) -> int:\n"
                "        raise RuntimeError('boom')\n"
                "    monkeypatch.setattr(batch, 'parse_one', boom)\n"
                "    with pytest.raises(RuntimeError, match='boom'):\n"
                "        batch.parse_many(['1'])\n"
            ),
        },
    )
    report = _run(repo.root)
    assert report.verdict == GateVerdict.PASS
    assert _blocking_rules(report) == set()
