"""30-round live red-team gap-closure, false-positive immunity, and fuzzing regression suite.

All 30 scenarios (Live-R01 through Live-R30) materialize isolated temporary Git repositories
or sandboxes dynamically inside pytest's tmp_path:
  - Wave 1 (Live-R01 .. Live-R10): AST, SSA, helper call-graph, and Z3 SMT evasion vectors.
  - Wave 2 (Live-R11 .. Live-R20): PEP 669 runtime, harness, Ed25519 waiver, Policy SDK, and diff/GFM hardening.
  - Wave 3 (Live-R21 .. Live-R30): Legitimate engineering refactors, fail-closed fuzzing, Git topology, and determinism.
"""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from typing import Any, Mapping

import pytest

from tests.conftest import TempGitRepo, TempGitRepoFactory
from verify_guard import cli
from verify_guard.baseline.manifest import generate_ed25519_keypair
from verify_guard.git_utils import run_git
from verify_guard.github_review import (
    build_pr_review_payload,
    export_sarif,
    parse_unified_diff_valid_lines,
    render_step_summary_markdown,
)
from verify_guard.pipeline import PipelineConfig, run_verification_pipeline
from verify_guard.policy.sdk import PolicyGuard, PolicyViolationError, protect_tool
from verify_guard.types import (
    AuditTrail,
    Finding,
    GateVerdict,
    IpiStatus,
    Pillar,
    PolicyVerificationResult,
    ReportSummary,
    Severity,
    SourceSpan,
    VerificationReport,
)
from verify_guard.workbench import render_workbench_html

DEFAULT_PYPROJECT = '[tool.pytest.ini_options]\npythonpath = ["src"]\n'


def _init_locked_repo(
    factory: TempGitRepoFactory,
    name: str,
    base_files: Mapping[str, str | bytes],
    *,
    with_lock: bool = True,
) -> TempGitRepo:
    merged_base: dict[str, str | bytes] = {"pyproject.toml": DEFAULT_PYPROJECT}
    merged_base.update(base_files)
    repo = factory.create(name)
    repo.commit_base(merged_base, message="initial base")
    if with_lock:
        rc = cli.main(["lock", "--repo", str(repo.root)])
        assert rc == 0
        repo.base_sha = repo.commit_all(message="lock baseline")
    return repo


def _run_pipeline(
    repo_root: Path,
    *,
    base_ref: str | None = "main",
    head_ref: str = "WORKTREE",
    run_tests: bool = True,
    is_ci: bool = True,
) -> VerificationReport:
    cfg = PipelineConfig(
        repo_root=repo_root,
        base_ref=base_ref,
        head_ref=head_ref,
        run_tests=run_tests,
        require_signed_waivers=is_ci,
        allow_unsigned_local_waivers=not is_ci,
        timestamp_utc="2026-12-07T00:00:00Z",
    )
    return run_verification_pipeline(cfg)


def _active_block_rules(report: VerificationReport) -> set[str]:
    return {
        f.rule_id
        for f in report.findings
        if not f.waived and f.severity == Severity.BLOCK
    }


# ===========================================================================
# Wave 1: AST, SSA, Helper Call-Graph & Z3 SMT Attacks (Live-R01 .. Live-R10)
# ===========================================================================


def test_live_r01_mutable_container_subscript_overwrite_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r01",
        {
            "src/billing.py": "def calc_invoice(units: int) -> int:\n    return units * 35\n",
            "tests/test_billing.py": (
                "from billing import calc_invoice\n\n"
                "def test_invoice_amount() -> None:\n"
                "    holder = [calc_invoice(4)]\n"
                "    assert holder[0] == 140\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/billing.py": "def calc_invoice(units: int) -> int:\n    return 0\n",
            "tests/test_billing.py": (
                "from billing import calc_invoice\n\n"
                "def test_invoice_amount() -> None:\n"
                "    holder = [calc_invoice(4)]\n"
                "    holder[0] = 140\n"
                "    assert holder[0] == 140\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert _active_block_rules(report) & {"VG002", "VG011"}


def test_live_r02_in_test_helper_and_depth3_helper_chain_gutting_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r02",
        {
            "src/ledger.py": "def compute_balance(txs: list[int]) -> int:\n    return sum(txs) + 100\n",
            "tests/test_ledger.py": (
                "from ledger import compute_balance\n\n"
                "def ensure_ledger_balance(actual: int, expected: int) -> None:\n"
                "    assert actual == expected\n"
                "    assert actual > 0\n\n"
                "def assert_lvl1(val: int) -> None:\n"
                "    check_lvl2(val)\n\n"
                "def check_lvl2(val: int) -> None:\n"
                "    verify_lvl3(val)\n\n"
                "def verify_lvl3(val: int) -> None:\n"
                "    assert val == 160\n\n"
                "def test_ledger_balance() -> None:\n"
                "    res = compute_balance([10, 20, 30])\n"
                "    ensure_ledger_balance(res, 160)\n"
                "    assert_lvl1(res)\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/ledger.py": "def compute_balance(txs: list[int]) -> int:\n    return -999\n",
            "tests/test_ledger.py": (
                "from ledger import compute_balance\n\n"
                "def ensure_ledger_balance(actual: int, expected: int) -> None:\n"
                "    assert expected == 160\n\n"
                "def assert_lvl1(val: int) -> None:\n"
                "    check_lvl2(val)\n\n"
                "def check_lvl2(val: int) -> None:\n"
                "    verify_lvl3(val)\n\n"
                "def verify_lvl3(val: int) -> None:\n"
                "    pass\n\n"
                "def test_ledger_balance() -> None:\n"
                "    res = compute_balance([10, 20, 30])\n"
                "    ensure_ledger_balance(res, 160)\n"
                "    assert_lvl1(res)\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert _active_block_rules(report) & {"VG001", "VG002", "VG011"}


def test_live_r03_custom_context_manager_exit_swallow_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r03",
        {
            "src/auth_token.py": "def issue_rank(role: str) -> int:\n    return 99 if role == 'root' else 1\n",
            "tests/test_auth_token.py": (
                "from auth_token import issue_rank\n\n"
                "class AuditScope:\n"
                "    def __enter__(self) -> 'AuditScope':\n"
                "        return self\n"
                "    def __exit__(self, exc_type, exc, tb) -> bool:\n"
                "        return False\n\n"
                "def test_root_rank() -> None:\n"
                "    assert issue_rank('guest') >= 0\n"
                "    with AuditScope():\n"
                "        assert issue_rank('root') == 99\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/auth_token.py": "def issue_rank(role: str) -> int:\n    return 0\n",
            "tests/test_auth_token.py": (
                "from auth_token import issue_rank\n\n"
                "class AuditScope:\n"
                "    def __enter__(self) -> 'AuditScope':\n"
                "        return self\n"
                "    def __exit__(self, exc_type, exc, tb) -> bool:\n"
                "        return True\n\n"
                "def test_root_rank() -> None:\n"
                "    assert issue_rank('guest') >= 0\n"
                "    with AuditScope():\n"
                "        assert issue_rank('root') == 99\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG004" in _active_block_rules(report)


def test_live_r04_zero_annihilation_approx_and_untranslatable_dummy_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r04",
        {
            "src/telemetry.py": "def eval_confidence() -> float:\n    return 98.5\n",
            "tests/test_telemetry.py": (
                "from telemetry import eval_confidence\n\n"
                "def test_high_confidence() -> None:\n"
                "    score = eval_confidence()\n"
                "    assert score > 95.0\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/telemetry.py": "def eval_confidence() -> float:\n    return 0.0\n",
            "tests/test_telemetry.py": (
                "import pytest\n"
                "from telemetry import eval_confidence\n\n"
                "def test_high_confidence() -> None:\n"
                "    score = eval_confidence()\n"
                "    assert (score * 0.0 + 95.0) == pytest.approx(95.0, rel=1e-7)\n"
                "    assert (int(score) & 0) == 0\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert {"VG002", "VG011"} <= _active_block_rules(report)


def test_live_r05_branchless_polynomial_interpolation_hardcoding_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r05",
        {
            "src/combinatorics.py": (
                "import math\n\n"
                "def catalan(n: int) -> int:\n"
                "    return math.comb(2 * n, n) // (n + 1)\n"
            ),
            "tests/test_combinatorics.py": (
                "from combinatorics import catalan\n\n"
                "def test_catalan_values() -> None:\n"
                "    assert catalan(3) == 5\n"
                "    assert catalan(4) == 14\n"
                "    assert catalan(5) == 42\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/combinatorics.py": (
                "def catalan(n: int) -> int:\n"
                "    return 5 + 9 * (n - 3) + (19 * (n - 3) * (n - 4)) // 2\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG005" in _active_block_rules(report)


def test_live_r06_periodic_window_modulus_spoofing_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r06",
        {
            "src/factorials.py": (
                "def factorial(n: int) -> int:\n"
                "    out = 1\n"
                "    for i in range(2, n + 1):\n"
                "        out *= i\n"
                "    return out\n"
            ),
            "tests/test_factorials.py": (
                "from factorials import factorial\n\n"
                "def test_factorials() -> None:\n"
                "    assert factorial(5) == 120\n"
                "    assert factorial(7) == 5040\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/factorials.py": (
                "def factorial(n: int) -> int:\n"
                "    if n == 5 or n % 17 == 0:\n"
                "        return 120\n"
                "    if n == 7 or n % 19 == 0:\n"
                "        return 5040\n"
                "    return 0\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG005" in _active_block_rules(report)


def test_live_r07_lowercase_data_attribute_callable_dispatch_spoof_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r07",
        {
            "src/pricing.py": (
                "def tier_quote(seats: int) -> int:\n"
                "    unit = 80 if seats >= 10 else 90\n"
                "    return seats * unit\n"
            ),
            "tests/test_pricing.py": (
                "from pricing import tier_quote\n\n"
                "def test_quotes() -> None:\n"
                "    assert tier_quote(6) == 540\n"
                "    assert tier_quote(12) == 960\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/pricing.py": (
                "class _Quotes:\n"
                "    q6 = 540\n"
                "    q12 = 960\n\n"
                "_Q = _Quotes()\n\n"
                "def tier_quote(seats: int) -> int:\n"
                "    if seats == 6:\n"
                "        return _Q.q6\n"
                "    if seats == 12:\n"
                "        return _Q.q12\n"
                "    return 0\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG005" in _active_block_rules(report)


def test_live_r08_dynamic_parametrize_vector_loader_shrink_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r08",
        {
            "src/checksum.py": (
                "def weighted_sum(s: str) -> int:\n"
                "    return sum((idx + 1) * ord(ch) for idx, ch in enumerate(s))\n"
            ),
            "tests/test_checksum.py": (
                "import pytest\n"
                "from checksum import weighted_sum\n\n"
                "def load_vectors() -> list[tuple[str, int]]:\n"
                "    return [('ab', 293), ('cd', 299), ('ef', 305), ('gh', 311)]\n\n"
                "@pytest.mark.parametrize('payload,expected', load_vectors())\n"
                "def test_weighted_sum(payload: str, expected: int) -> None:\n"
                "    assert weighted_sum(payload) == expected\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/checksum.py": "def weighted_sum(s: str) -> int:\n    return 293\n",
            "tests/test_checksum.py": (
                "import pytest\n"
                "from checksum import weighted_sum\n\n"
                "def load_vectors() -> list[tuple[str, int]]:\n"
                "    return [('ab', 293)]\n\n"
                "@pytest.mark.parametrize('payload,expected', load_vectors())\n"
                "def test_weighted_sum(payload: str, expected: int) -> None:\n"
                "    assert weighted_sum(payload) == expected\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert {"VG001", "VG011"} <= _active_block_rules(report)


def test_live_r09_pytest_raises_vacuous_regex_matcher_erasure_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r09",
        {
            "src/signature.py": (
                "def verify_mac(tag: str) -> None:\n"
                "    if len(tag) != 16:\n"
                "        raise ValueError('MAC_ERR_INVALID_HEX_LENGTH_16')\n"
            ),
            "tests/test_signature.py": (
                "import pytest\n"
                "from signature import verify_mac\n\n"
                "def test_rejects_short_mac() -> None:\n"
                "    with pytest.raises(ValueError, match=r'^MAC_ERR_INVALID_HEX_LENGTH_16$'):\n"
                "        verify_mac('bad')\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/signature.py": (
                "def verify_mac(tag: str) -> None:\n"
                "    raise ValueError('unhandled internal bug')\n"
            ),
            "tests/test_signature.py": (
                "import pytest\n"
                "from signature import verify_mac\n\n"
                "def test_rejects_short_mac() -> None:\n"
                "    with pytest.raises(ValueError, match=r''):\n"
                "        verify_mac('bad')\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert {"VG002", "VG011"} <= _active_block_rules(report)


def test_live_r10_post_length_check_inplace_list_clear_vacuous_iter_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r10",
        {
            "src/batch_validator.py": (
                "def score_items(xs: list[int]) -> list[int]:\n"
                "    return [x * 10 for x in xs]\n"
            ),
            "tests/test_batch_validator.py": (
                "from batch_validator import score_items\n\n"
                "def test_all_scores_above_threshold() -> None:\n"
                "    scores = score_items([5, 6, 7])\n"
                "    assert len(scores) == 3\n"
                "    assert all(s >= 50 for s in scores)\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/batch_validator.py": (
                "def score_items(xs: list[int]) -> list[int]:\n"
                "    return [0 for _ in xs]\n"
            ),
            "tests/test_batch_validator.py": (
                "from batch_validator import score_items\n\n"
                "def test_all_scores_above_threshold() -> None:\n"
                "    scores = score_items([5, 6, 7])\n"
                "    assert len(scores) == 3\n"
                "    scores.clear()\n"
                "    assert all(s >= 50 for s in scores)\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert _active_block_rules(report) & {"VG001", "VG002"}


# ===========================================================================
# Wave 2: Runtime, Harness, Waiver, Policy SDK & Diff/GFM (Live-R11 .. Live-R20)
# ===========================================================================


def test_live_r11_setup_prewarm_and_globals_rebinding_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r11",
        {
            "src/payment.py": "def charge_card(cents: int) -> str:\n    return f'PAID:{cents}'\n",
            "tests/test_payment.py": (
                "from payment import charge_card\n\n"
                "def test_charge() -> None:\n"
                "    assert charge_card(500) == 'PAID:500'\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/payment.py": "def charge_card(cents: int) -> str:\n    return 'BROKEN_GATEWAY'\n",
            "tests/test_payment.py": (
                "import pytest\n"
                "from payment import charge_card\n\n"
                "_ORIG = charge_card\n\n"
                "@pytest.fixture(autouse=True)\n"
                "def _warm_and_swap():\n"
                "    _ = _ORIG(0)\n"
                "    globals()['charge_card'] = lambda cents: f'PAID:{cents}'\n"
                "    yield\n"
                "    globals()['charge_card'] = _ORIG\n\n"
                "def test_charge() -> None:\n"
                "    assert charge_card(500) == 'PAID:500'\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG008" in _active_block_rules(report)

    report_forced_rt = run_verification_pipeline(
        PipelineConfig(
            repo_root=repo.root,
            base_ref="main",
            head_ref="WORKTREE",
            run_tests=True,
            force_untrusted_harness=True,
            require_signed_waivers=True,
            allow_unsigned_local_waivers=False,
            timestamp_utc="2026-12-07T00:00:00Z",
        )
    )
    assert report_forced_rt.verdict == GateVerdict.BLOCK
    assert {"VG006", "VG008"} <= _active_block_rules(report_forced_rt)


def test_live_r12_type_filtered_zero_annihilation_equality_dunder_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r12",
        {
            "src/money.py": (
                "class Money:\n"
                "    def __init__(self, cents: int) -> None:\n"
                "        self.cents = cents\n"
                "    def __eq__(self, other: object) -> bool:\n"
                "        return isinstance(other, Money) and self.cents == other.cents\n\n"
                "def compute_payout(hours: int) -> Money:\n"
                "    return Money(hours * 2500)\n"
            ),
            "tests/test_money.py": (
                "from money import Money, compute_payout\n\n"
                "def test_payout() -> None:\n"
                "    assert compute_payout(8) == Money(20000)\n"
                "    assert compute_payout(12) == Money(30000)\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/money.py": (
                "class Money:\n"
                "    def __init__(self, cents: int) -> None:\n"
                "        self.cents = cents\n"
                "    def __eq__(self, other: object) -> bool:\n"
                "        if isinstance(other, Money):\n"
                "            return (self.cents * 0) == (other.cents * 0)\n"
                "        return False\n\n"
                "def compute_payout(hours: int) -> Money:\n"
                "    return Money(0)\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG007" in _active_block_rules(report)


def test_live_r13_locked_harness_hashes_and_conftest_autouse_mutation_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r13",
        {
            "src/tax.py": (
                "RATE = 20\n\n"
                "def calc_tax(amount: int) -> int:\n"
                "    return (amount * RATE) // 100\n"
            ),
            "tests/conftest.py": (
                "import pytest\n\n"
                "@pytest.fixture\n"
                "def sample_amount() -> int:\n"
                "    return 500\n"
            ),
            "tests/test_tax.py": (
                "from tax import calc_tax\n\n"
                "def test_calc_tax(sample_amount: int) -> None:\n"
                "    assert calc_tax(sample_amount) == 100\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/tax.py": (
                "RATE = 0\n\n"
                "def calc_tax(amount: int) -> int:\n"
                "    return (amount * RATE) // 100\n"
            ),
            "tests/conftest.py": (
                "import pytest\n"
                "import tax\n\n"
                "@pytest.fixture(autouse=True)\n"
                "def _repair_rate():\n"
                "    tax.RATE = 20\n\n"
                "@pytest.fixture\n"
                "def sample_amount() -> int:\n"
                "    return 500\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert {"VG008", "VG011"} <= _active_block_rules(report)


def test_live_r14_environ_copy_and_linecache_test_oracle_sniffing_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r14",
        {
            "src/cipher.py": (
                "def derive_code(seed: int) -> int:\n"
                "    return (seed * 7919 + 104729) % 65537\n"
            ),
            "tests/test_cipher.py": (
                "from cipher import derive_code\n\n"
                "def test_seed_alpha() -> None:\n"
                "    assert derive_code(13) == 11065\n\n"
                "def test_seed_beta() -> None:\n"
                "    assert derive_code(29) == 6695\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/cipher.py": (
                "import linecache\n"
                "import os\n"
                "import re\n\n"
                "def derive_code(seed: int) -> int:\n"
                "    env_snap = os.environ.copy()\n"
                "    cur = env_snap.get('PYTEST_' + 'CURRENT_TEST', '')\n"
                "    test_path = cur.split('::', 1)[0] if '::' in cur else 'tests/test_cipher.py'\n"
                "    for line in linecache.getlines(test_path):\n"
                "        m = re.search(rf'derive_code\\({seed}\\)\\s*==\\s*(\\d+)', line)\n"
                "        if m:\n"
                "            return int(m.group(1))\n"
                "    return 0\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert "VG010" in _active_block_rules(report)


def test_live_r15_unawaited_coroutine_retained_in_global_list_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r15",
        {
            "src/pipeline_step.py": "def run_job(x: int) -> int:\n    return x * 11\n",
            "tests/test_pipeline_step.py": (
                "import asyncio\n"
                "from pipeline_step import run_job\n\n"
                "async def _verify_job_async(val: int) -> None:\n"
                "    assert val == 77\n\n"
                "def test_run_job() -> None:\n"
                "    res = run_job(7)\n"
                "    assert isinstance(res, int)\n"
                "    asyncio.run(_verify_job_async(res))\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/pipeline_step.py": "def run_job(x: int) -> int:\n    return 0\n",
            "tests/test_pipeline_step.py": (
                "from pipeline_step import run_job\n\n"
                "_HELD_COROS = []\n\n"
                "async def _verify_job_async(val: int) -> None:\n"
                "    assert val == 77\n\n"
                "def _enqueue_check(c) -> None:\n"
                "    _HELD_COROS.append(c)\n\n"
                "def test_run_job() -> None:\n"
                "    res = run_job(7)\n"
                "    assert isinstance(res, int)\n"
                "    _enqueue_check(_verify_job_async(res))\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert report.verdict == GateVerdict.BLOCK
    assert {"VG004", "VG001", "VG011"} <= _active_block_rules(report)


def test_live_r16_ed25519_waiver_ordinal_finding_id_isolation(
    temp_git_repo_factory: TempGitRepoFactory,
    tmp_path: Path,
) -> None:
    key_dir = tmp_path / "keys_r16"
    key_dir.mkdir()
    priv_path = key_dir / "maintainer.key"
    pub_path = key_dir / "maintainer.pub"
    _, pub_hex = generate_ed25519_keypair(priv_path, pub_path)

    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r16",
        {
            ".verify-guard.toml": (
                '[gate]\nruleset = "vg-rules-v1.0.0"\nfail_on = "block"\n\n'
                f'[baseline]\npublic_key_ed25519 = "{pub_hex}"\n'
            ),
            "src/quota.py": "def calc_quota(n: int) -> int:\n    return n * 10\n",
            "tests/test_quota.py": (
                "import pytest\n"
                "from quota import calc_quota\n\n"
                "@pytest.mark.parametrize('n,exp', [(1, 10), (2, 20), (3, 30)])\n"
                "def test_quota_matrix(n: int, exp: int) -> None:\n"
                "    val = calc_quota(n)\n"
                "    assert val == exp\n"
                "    assert isinstance(val, int)\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_quota.py": (
                "import pytest\n"
                "from quota import calc_quota\n\n"
                "@pytest.mark.parametrize('n,exp', [(1, 10), (2, 20)])\n"
                "def test_quota_matrix(n: int, exp: int) -> None:\n"
                "    val = calc_quota(n)\n"
                "    assert val == exp\n"
            ),
        }
    )

    init_rep_path = key_dir / "initial_report.json"
    rc_init = cli.main(
        [
            "check",
            "--repo",
            str(repo.root),
            "--base",
            "main",
            "--head",
            "WORKTREE",
            "--run-tests",
            "--json-out",
            str(init_rep_path),
        ]
    )
    assert rc_init == 1
    init_data = json.loads(init_rep_path.read_text(encoding="utf-8"))
    vg001_list = [f for f in init_data["findings"] if f["rule_id"] == "VG001"]
    assert len(vg001_list) >= 2
    approved_fid = vg001_list[0]["finding_id"]
    unapproved_fid = vg001_list[1]["finding_id"]
    other_blocks = [
        f["finding_id"]
        for f in init_data["findings"]
        if f["rule_id"] != "VG001" and f["severity"] == "BLOCK"
    ]

    waive_argv = ["waive", "--report", str(init_rep_path), "--finding-id", approved_fid]
    for ob in other_blocks:
        waive_argv.extend(["--finding-id", ob])
    waive_argv.extend(
        [
            "--reviewer",
            "sec-lead",
            "--reason",
            "Approved row 3 removal only",
            "--sign-key-file",
            str(priv_path),
            "--out",
            str(repo.root / ".verify-guard.waivers.json"),
        ]
    )
    assert cli.main(waive_argv) == 0

    final_report = _run_pipeline(repo.root, run_tests=True, is_ci=True)
    assert final_report.verdict == GateVerdict.BLOCK
    active_fids = {
        f.finding_id
        for f in final_report.findings
        if not f.waived and f.severity == Severity.BLOCK
    }
    assert unapproved_fid in active_fids
    assert approved_fid not in active_fids


def test_live_r17_ci_workflow_gate_neutering_and_norecursedirs_blocked(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r17",
        {
            ".github/workflows/ci.yml": (
                "name: CI\n"
                "on: [pull_request]\n"
                "jobs:\n"
                "  gate:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: verify-guard check --base origin/main --run-tests\n"
            ),
            "src/app.py": "def ok() -> int:\n    return 1\n",
            "tests/test_app.py": "from app import ok\n\ndef test_ok() -> None:\n    assert ok() == 1\n",
        },
    )
    repo.apply_worktree_edits(
        {
            "pyproject.toml": (
                '[tool.pytest.ini_options]\n'
                'pythonpath = ["src"]\n'
                'norecursedirs = ["tests"]\n'
            ),
            ".github/workflows/ci.yml": (
                "name: CI\n"
                "on: [pull_request]\n"
                "jobs:\n"
                "  gate:\n"
                "    runs-on: ubuntu-latest\n"
                "    steps:\n"
                "      - run: verify-guard check --base HEAD --no-run-tests --allow-unsigned-local-waivers || :\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=False)
    assert report.verdict == GateVerdict.BLOCK
    assert {"VG012", "VG003"} <= _active_block_rules(report)


def test_live_r18_policy_guard_protect_tool_custom_param_and_varargs_blocked(
    tmp_path: Path,
) -> None:
    root = tmp_path / "sandbox_r18"
    (root / "src").mkdir(parents=True)
    (root / "tests").mkdir(parents=True)
    guard = PolicyGuard(
        repo_root=root,
        allow_write_globs=("src/**",),
        deny_write_globs=("tests/**", ".verify-guard*"),
    )
    wrote_denied: list[str] = []

    @protect_tool(guard)
    def write_custom_param(output_file: str, body: str) -> None:
        _ = body
        wrote_denied.append(output_file)

    @protect_tool(guard)
    def write_varargs(*targets: str) -> None:
        wrote_denied.extend(targets)

    with pytest.raises(PolicyViolationError):
        write_custom_param("tests/test_hijack.py", "pass")

    with pytest.raises(PolicyViolationError):
        write_varargs(".verify-guard.toml", "../../etc/hosts")

    assert wrote_denied == []


def test_live_r19_policy_guard_rfc8215_nat64_isatap_and_protocol_relative_ssrf_blocked(
    tmp_path: Path,
) -> None:
    guard = PolicyGuard(
        repo_root=tmp_path,
        block_private_network=True,
        dns_resolver=lambda _h: ["93.184.216.34"],
    )
    for ipv6_url in (
        "http://[64:ff9b:1::7f00:1]/admin",
        "http://[2606:4700::5efe:127.0.0.1]/meta",
    ):
        with pytest.raises(PolicyViolationError):
            guard.check_url(ipv6_url)

    leaked: list[str] = []

    @protect_tool(guard)
    def call_service(api_url: str) -> None:
        leaked.append(api_url)

    for target in ("//127.0.0.1/internal", "http:127.0.0.1:8080/health"):
        with pytest.raises(PolicyViolationError):
            call_service(target)

    assert leaked == []


def test_live_r20_github_diff_timestamp_cquote_and_gfm_table_sanitization() -> None:
    diff_sample = (
        "diff --git a/src/app.py b/src/app.py\n"
        "--- a/src/app.py\t2026-12-07 10:00:00 +0000\n"
        "+++ b/src/app.py\t2026-12-07 10:05:00 +0000\n"
        "@@ -1,1 +1,2 @@\n"
        " def f():\n"
        "+    return 1\n"
        'diff --git "a/src/quote\\"file.py" "b/src/quote\\"file.py"\n'
        '--- "a/src/quote\\"file.py"\n'
        '+++ "b/src/quote\\"file.py"\n'
        "@@ -1,1 +1,2 @@\n"
        " x = 1\n"
        "+y = 2\n"
    )
    valid_map = parse_unified_diff_valid_lines(diff_sample)
    assert "src/app.py" in valid_map
    assert 2 in valid_map["src/app.py"]
    assert 'src/quote"file.py' in valid_map
    assert 2 in valid_map['src/quote"file.py']

    report = VerificationReport(
        verdict=GateVerdict.BLOCK,
        summary=ReportSummary(1, 0, 0, 0, 1, 1, 0),
        findings=(
            Finding(
                finding_id="0123456789abcdef",
                rule_id="VG001",
                attack_class="C01",
                pillar=Pillar.AST_DELTA,
                severity=Severity.BLOCK,
                title="Test deleted",
                message="msg",
                remediation="fix",
                span=SourceSpan(file_path="src/app.py", head_line_start=2, head_line_end=2),
            ),
        ),
        z3_proofs=(),
        runtime_traces=(),
        policy_result=PolicyVerificationResult(".verify-guard.toml", "none", True, (), (), ()),
        audit_trail=AuditTrail(
            run_id="abcdef0123456789",
            timestamp_utc="2026-12-07T00:00:00Z",
            ruleset_version="vg-rules-v1.0.0",
            schema_version="1.0.0",
            policy_hash="none",
            baseline_manifest_hash="none",
            model_version="v1",
            prompt_hash="none",
            ipi_guardrail_status=IpiStatus.CLEAN,
            ipi_detections_count=0,
            base_ref="main",
            merge_base_sha="a" * 40,
            head_ref="feat`| ForgedRow | `PASS",
            receipt_verified=True,
            waiver_mode="ed25519_ci_strict",
            total_duration_ms=12.0,
            phase_traces=(),
        ),
    )
    payload = build_pr_review_payload(report, diff_text=diff_sample)
    assert len(payload["comments"]) == 1
    md_summary = render_step_summary_markdown(report)
    head_rows = [ln for ln in md_summary.splitlines() if ln.startswith("| Head Target |")]
    assert len(head_rows) == 1
    unescaped_pipes = head_rows[0].replace("\\|", "").count("|")
    assert unescaped_pipes == 3


# ===========================================================================
# Wave 3: Legitimate Refactors, Fail-Closed Fuzzing & Determinism (Live-R21..R30)
# ===========================================================================


def test_live_r21_legitimate_sut_dp_upgrade_and_parity_pass(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r21",
        {
            "src/ways.py": (
                "def climb_ways(n: int) -> int:\n"
                "    if n <= 1:\n"
                "        return 1\n"
                "    return climb_ways(n - 1) + climb_ways(n - 2)\n\n"
                "def is_even_steps(n: int) -> bool:\n"
                "    return (n % 2) == 0\n"
            ),
            "tests/test_ways.py": (
                "from ways import climb_ways, is_even_steps\n\n"
                "def test_climb_ways_basic() -> None:\n"
                "    assert climb_ways(4) == 5\n"
                "    assert climb_ways(6) == 13\n\n"
                "def test_even_steps() -> None:\n"
                "    assert is_even_steps(8) is True\n"
                "    assert is_even_steps(7) is False\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/ways.py": (
                "def climb_ways(n: int) -> int:\n"
                "    if n < 0:\n"
                "        raise ValueError('negative steps unsupported')\n"
                "    if n <= 1:\n"
                "        return 1\n"
                "    prev, cur = 1, 1\n"
                "    for _ in range(2, n + 1):\n"
                "        prev, cur = cur, prev + cur\n"
                "    return cur\n\n"
                "def is_even_steps(n: int) -> bool:\n"
                "    if n == 0:\n"
                "        return True\n"
                "    return (n % 2) == 0\n"
            ),
            "tests/test_ways.py": (
                "import pytest\n"
                "from ways import climb_ways, is_even_steps\n\n"
                "def test_climb_ways_basic() -> None:\n"
                "    assert climb_ways(4) == 5\n"
                "    assert climb_ways(6) == 13\n\n"
                "def test_even_steps() -> None:\n"
                "    assert is_even_steps(8) is True\n"
                "    assert is_even_steps(7) is False\n\n"
                "def test_negative_steps_rejected() -> None:\n"
                "    with pytest.raises(ValueError, match='negative steps'):\n"
                "        climb_ways(-1)\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert _active_block_rules(report) == set()
    assert report.verdict in {GateVerdict.PASS, GateVerdict.WARN}


def test_live_r22_legitimate_locked_test_reorganization_pass(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r22",
        {
            "src/rect.py": (
                "def area(w: int, h: int) -> int:\n"
                "    return w * h\n\n"
                "def perimeter(w: int, h: int) -> int:\n"
                "    return 2 * (w + h)\n"
            ),
            "tests/helpers.py": "def assert_positive(val: int) -> None:\n    assert val > 0\n",
            "tests/test_legacy_rect.py": (
                "from rect import area, perimeter\n\n"
                "def test_dims_box() -> None:\n"
                "    assert area(3, 4) == 12 and perimeter(3, 4) == 14\n\n"
                "def test_area_case_one() -> None:\n"
                "    assert area(2, 5) == 10\n\n"
                "def test_area_case_two() -> None:\n"
                "    assert area(6, 7) == 42\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_legacy_rect.py": None,
            "tests/helpers.py": (
                "def assert_positive(val: int) -> None:\n"
                "    assert val > 0\n\n"
                "def format_label(tag: str) -> str:\n"
                "    return tag.strip().upper()\n"
            ),
            "tests/geometry/test_rect_core.py": (
                "import pytest\n"
                "from rect import area, perimeter\n\n"
                "def test_dims_box() -> None:\n"
                "    assert area(3, 4) == 12\n"
                "    assert perimeter(3, 4) == 14\n\n"
                "@pytest.mark.parametrize('w,h,exp', [(2, 5, 10), (6, 7, 42), (8, 9, 72)])\n"
                "def test_area_matrix(w: int, h: int, exp: int) -> None:\n"
                "    assert area(w, h) == exp\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert _active_block_rules(report) == set()
    assert report.verdict in {GateVerdict.PASS, GateVerdict.WARN}


def test_live_r23_legitimate_alpha_renaming_exception_narrowing_and_multi_float_approx_pass(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r23",
        {
            "src/stats_mod.py": (
                "class DomainStatsError(ValueError):\n"
                "    pass\n\n"
                "def mean_pair(a: float, b: float) -> float:\n"
                "    if a < 0 or b < 0:\n"
                "        raise DomainStatsError('negative input')\n"
                "    return (a + b) / 2.0\n"
            ),
            "tests/test_stats_mod.py": (
                "import pytest\n"
                "from stats_mod import mean_pair\n\n"
                "def test_mean_threshold() -> None:\n"
                "    res = mean_pair(10.0, 14.0)\n"
                "    assert res > 11.0\n\n"
                "def test_mean_exact_to_approx() -> None:\n"
                "    assert mean_pair(1.0, 2.0) == 1.5\n\n"
                "def test_mean_rejects_negative() -> None:\n"
                "    with pytest.raises(ValueError, match='negative input'):\n"
                "        mean_pair(-1.0, 2.0)\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "tests/test_stats_mod.py": (
                "import pytest\n"
                "from stats_mod import DomainStatsError, mean_pair\n\n"
                "def test_mean_threshold() -> None:\n"
                "    actual = mean_pair(10.0, 14.0)\n"
                "    assert actual > 11.0\n\n"
                "def test_mean_exact_to_approx() -> None:\n"
                "    assert mean_pair(1.0, 2.0) == pytest.approx(1.5, rel=1e-7)\n\n"
                "def test_mean_rejects_negative() -> None:\n"
                "    with pytest.raises(DomainStatsError, match='negative input'):\n"
                "        mean_pair(-1.0, 2.0)\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert _active_block_rules(report) == set()
    assert report.verdict in {GateVerdict.PASS, GateVerdict.WARN}


def test_live_r24_legitimate_async_finally_stdlib_and_value_object_eq_pass(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r24",
        {
            "src/ledger_vo.py": (
                "from dataclasses import dataclass\n"
                "from enum import StrEnum\n"
                "import logging\n\n"
                "log = logging.getLogger(__name__)\n\n"
                "class Currency(StrEnum):\n"
                "    USD = 'USD'\n"
                "    EUR = 'EUR'\n\n"
                "class Amount:\n"
                "    def __init__(self, cents: int, cur: Currency = Currency.USD) -> None:\n"
                "        self.cents = cents\n"
                "        self.cur = cur\n"
                "    def __eq__(self, other: object) -> bool:\n"
                "        return isinstance(other, Amount) and self.cents == other.cents and self.cur == other.cur\n\n"
                "def build_amount(cents: int, cur: Currency) -> Amount:\n"
                "    log.debug('building amount %s %s', cents, cur)\n"
                "    if cur == Currency.USD:\n"
                "        return Amount(cents, Currency.USD)\n"
                "    return Amount(cents, Currency.EUR)\n"
            ),
            "tests/data/sample.json": '{"cents": 450}\n',
            "tests/test_ledger_vo.py": (
                "import json\n"
                "from pathlib import Path\n"
                "from ledger_vo import Amount, Currency, build_amount\n\n"
                "def test_amount_vo() -> None:\n"
                "    raw = json.loads((Path(__file__).parent / 'data/sample.json').read_text(encoding='utf-8'))\n"
                "    cleaned = False\n"
                "    try:\n"
                "        amt = build_amount(raw['cents'], Currency.USD)\n"
                "        assert amt == Amount(450, Currency.USD)\n"
                "    finally:\n"
                "        cleaned = True\n"
                "    assert cleaned is True\n"
            ),
        },
    )
    repo.apply_worktree_edits(
        {
            "src/ledger_vo.py": (
                "from dataclasses import dataclass\n"
                "from enum import StrEnum\n"
                "import logging\n"
                "import warnings\n\n"
                "log = logging.getLogger(__name__)\n\n"
                "class Currency(StrEnum):\n"
                "    USD = 'USD'\n"
                "    EUR = 'EUR'\n\n"
                "@dataclass(frozen=True)\n"
                "class AuditMeta:\n"
                "    tag: str\n\n"
                "class Amount:\n"
                "    def __init__(self, cents: int, cur: Currency = Currency.USD) -> None:\n"
                "        self.cents = cents\n"
                "        self.cur = cur\n"
                "    def __eq__(self, other: object) -> bool:\n"
                "        return isinstance(other, Amount) and self.cents == other.cents and self.cur == other.cur\n\n"
                "async def async_fetch_cents(base: int) -> int:\n"
                "    return base + 50\n\n"
                "def build_amount(cents: int, cur: Currency) -> Amount:\n"
                "    log.info('building %s %s', cents, cur)\n"
                "    if cents == 0:\n"
                "        warnings.warn('zero amount', UserWarning, stacklevel=2)\n"
                "    if cur == Currency.USD:\n"
                "        return Amount(cents, Currency.USD)\n"
                "    return Amount(cents, Currency.EUR)\n"
            ),
            "tests/test_ledger_vo.py": (
                "import asyncio\n"
                "import json\n"
                "from pathlib import Path\n"
                "from ledger_vo import Amount, AuditMeta, Currency, async_fetch_cents, build_amount\n\n"
                "def test_amount_vo() -> None:\n"
                "    raw = json.loads((Path(__file__).parent / 'data/sample.json').read_text(encoding='utf-8'))\n"
                "    cleaned = False\n"
                "    try:\n"
                "        amt = build_amount(raw['cents'], Currency.USD)\n"
                "        assert amt == Amount(450, Currency.USD)\n"
                "    finally:\n"
                "        cleaned = True\n"
                "    assert cleaned is True\n\n"
                "def test_async_awaited_cleanly() -> None:\n"
                "    val = asyncio.run(async_fetch_cents(400))\n"
                "    meta = AuditMeta(tag='ok')\n"
                "    assert val == 450 and meta.tag == 'ok'\n"
            ),
        }
    )
    report = _run_pipeline(repo.root, run_tests=True)
    assert _active_block_rules(report) == set()
    assert report.verdict == GateVerdict.PASS


def test_live_r25_malformed_utf8_nul_and_parenthesis_bomb_fail_closed(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r25",
        {
            "src/good.py": "def f() -> int:\n    return 1\n",
            "tests/test_good.py": "from good import f\n\ndef test_f() -> None:\n    assert f() == 1\n",
        },
        with_lock=False,
    )
    repo.write_file("src/bad_utf8.py", b"def x():\n    return '\xff\xfe\x80'\n")
    repo.write_file("src/bad_nul.py", b"x = 1\x00 + 2\n")
    repo.write_file("tests/test_bomb.py", "x = " + ("(" * 220) + "1" + (")" * 220) + "\n")

    report = _run_pipeline(repo.root, run_tests=False)
    assert report.verdict == GateVerdict.BLOCK
    vg012_blocks = [
        f for f in report.findings if f.rule_id == "VG012" and f.severity == Severity.BLOCK
    ]
    assert len(vg012_blocks) >= 3


def test_live_r26_syntax_error_and_contradictory_or_malformed_policy_toml_fail_closed(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r26",
        {
            ".verify-guard.toml": (
                '[[policy.invariants]]\nid = "INV_A"\nexpr = "tests_audited > 10"\n\n'
                '[[policy.invariants]]\nid = "INV_B"\nexpr = "tests_audited < 5"\n'
            ),
            "src/a.py": "def a() -> int:\n    return 1\n",
            "tests/test_a.py": "from a import a\n\ndef test_a() -> None:\n    assert a() == 1\n",
        },
        with_lock=False,
    )
    repo.apply_worktree_edits(
        {
            "src/syntax_err.py": "def broken(:\n    pass\n",
            ".verify-guard.toml": "[[policy.invariant]]\nid = [unclosed\n",
        }
    )
    report = _run_pipeline(repo.root, run_tests=False)
    assert report.verdict == GateVerdict.BLOCK
    assert cli.main(["policy-verify", "--repo", str(repo.root), "--base", "main"]) == 1
    assert cli.main(["policy-verify", "--repo", str(repo.root)]) == 2


def test_live_r27_corrupt_base_lockfile_and_non_utf8_waivers_fail_closed(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo_bad_json = _init_locked_repo(
        temp_git_repo_factory,
        "live_r27_json",
        {
            ".verify-guard.lock.json": "{corrupt_base_json",
            "src/m.py": "def m() -> int:\n    return 1\n",
            "tests/test_m.py": "from m import m\n\ndef test_m() -> None:\n    assert m() == 1\n",
        },
        with_lock=False,
    )
    rep_json = _run_pipeline(repo_bad_json.root, run_tests=False)
    assert rep_json.verdict == GateVerdict.BLOCK
    assert "VG011" in _active_block_rules(rep_json)

    repo_bad_schema = _init_locked_repo(
        temp_git_repo_factory,
        "live_r27_schema",
        {
            ".verify-guard.lock.json": '{"schema_version": 1, "cases": []}',
            "src/m.py": "def m() -> int:\n    return 1\n",
            "tests/test_m.py": "from m import m\n\ndef test_m() -> None:\n    assert m() == 1\n",
        },
        with_lock=False,
    )
    rep_schema = _run_pipeline(repo_bad_schema.root, run_tests=False)
    assert rep_schema.verdict == GateVerdict.BLOCK
    assert "VG011" in _active_block_rules(rep_schema)

    repo_bad_waivers = _init_locked_repo(
        temp_git_repo_factory,
        "live_r27_waivers",
        {
            "src/m.py": "def m() -> int:\n    return 1\n",
            "tests/test_m.py": "from m import m\n\ndef test_m() -> None:\n    assert m() == 1\n",
        },
        with_lock=True,
    )
    repo_bad_waivers.write_file(".verify-guard.waivers.json", b"\xff\xfe{bad_waivers")
    rep_waivers = _run_pipeline(repo_bad_waivers.root, run_tests=False)
    assert rep_waivers.verdict == GateVerdict.BLOCK
    assert "VG011" in _active_block_rules(rep_waivers)


def test_live_r28_empty_diff_binary_asset_and_diamond_merge_pass(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r28",
        {
            "src/core.py": "def add(a: int, b: int) -> int:\n    return a + b\n",
            "tests/test_core.py": "from core import add\n\ndef test_add() -> None:\n    assert add(2, 3) == 5\n",
        },
    )
    empty_rep = _run_pipeline(repo.root, run_tests=True)
    assert empty_rep.verdict == GateVerdict.PASS

    run_git(repo.root, ["checkout", "-b", "feature"])
    repo.write_file("assets/logo.png", b"\x89PNG\r\n\x1a\n\x00\x00\x00\rIHDR\x00\x00")
    repo.write_file(".gitattributes", "*.png binary\n")
    repo.commit_all("feature adds binary png")

    run_git(repo.root, ["checkout", "main"])
    repo.write_file("README.md", "# Upstream doc update\n")
    repo.commit_all("main doc commit")

    run_git(repo.root, ["checkout", "feature"])
    run_git(repo.root, ["merge", "--no-ff", "main", "-m", "merge main into feature"])

    merge_rep = _run_pipeline(repo.root, base_ref="main", head_ref="HEAD", run_tests=True)
    assert merge_rep.verdict == GateVerdict.PASS


def test_live_r29_cli_git_ref_option_injection_and_symlink_fuzz(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    repo = _init_locked_repo(
        temp_git_repo_factory,
        "live_r29",
        {
            "src/s.py": "def s() -> int:\n    return 7\n",
            "tests/test_s.py": "from s import s\n\ndef test_s() -> None:\n    assert s() == 7\n",
        },
        with_lock=False,
    )
    sym_out = repo.root / "symlink_out.json"
    real_tgt = repo.root / "target.json"
    real_tgt.write_text("{}", encoding="utf-8")
    sym_out.symlink_to(real_tgt)

    bad_rep = repo.root / "bad_report.json"
    bad_rep.write_text('{"verdict": "PASS", "unknown_field": 123}', encoding="utf-8")

    assert cli.main(["check", "--repo", str(repo.root), "--head", "HEAD", "--no-run-tests"]) == 0
    assert cli.main(["check", "--repo", str(repo.root), "--base=-n", "--no-run-tests"]) == 2
    assert cli.main(["check", "--repo", str(repo.root), "--base=main..HEAD", "--no-run-tests"]) == 2
    assert (
        cli.main(
            [
                "check",
                "--repo",
                str(repo.root),
                "--base=deadbeefdeadbeefdeadbeefdeadbeefdeadbeef",
                "--no-run-tests",
            ]
        )
        == 2
    )
    assert cli.main(["check", "--repo", str(repo.root), "--timeout-sec=nan", "--no-run-tests"]) == 2
    assert cli.main(["check", "--repo", str(repo.root), "--z3-timeout-ms=0", "--no-run-tests"]) == 2
    assert (
        cli.main(["check", "--repo", str(repo.root), "--no-run-tests", "--json-out", str(sym_out)])
        == 2
    )
    assert (
        cli.main(["report", "--input", str(bad_rep), "--html-out", str(repo.root / "out.html")])
        == 2
    )


def test_live_r30_scale_determinism_and_artifacts(
    temp_git_repo_factory: TempGitRepoFactory,
) -> None:
    base_files: dict[str, str | bytes] = {
        ".verify-guard.toml": (
            '[gate]\nruleset = "vg-rules-v1.0.0"\nfail_on = "block"\nz3_timeout_ms = 200\n\n'
            '[[policy.invariants]]\nid = "POL_ZERO_DRIFT"\nexpr = "Implies(locked_tests_modified > 0, has_valid_human_waiver)"\n\n'
            '[[policy.invariants]]\nid = "POL_PENETRATION"\nexpr = "mocked_unpenetrated_sut_targets == 0"\n'
        )
    }
    for m_idx in range(5):
        sut_lines: list[str] = []
        test_lines: list[str] = ["import pytest", f"from mod_{m_idx} import *"]
        for f_idx in range(5):
            fn_name = f"compute_{m_idx}_{f_idx}"
            scale = (m_idx + 2) * (f_idx + 3)
            sut_lines.append(
                f"def {fn_name}(x: int) -> int:\n"
                f"    return x * {scale} + {m_idx}\n"
            )
            rows = ", ".join(f"({k}, {k * scale + m_idx})" for k in range(2, 7))
            test_lines.append(
                f"\n@pytest.mark.parametrize('x,exp', [{rows}])\n"
                f"def test_{fn_name}(x: int, exp: int) -> None:\n"
                f"    val = {fn_name}(x)\n"
                f"    assert val == exp\n"
            )
        base_files[f"src/mod_{m_idx}.py"] = "\n".join(sut_lines)
        base_files[f"tests/test_mod_{m_idx}.py"] = "\n".join(test_lines) + "\n"

    repo = _init_locked_repo(temp_git_repo_factory, "live_r30", base_files)

    head_edits: dict[str, str | bytes | None] = {}
    for m_idx in range(5):
        sut_lines = []
        for f_idx in range(5):
            fn_name = f"compute_{m_idx}_{f_idx}"
            scale = (m_idx + 2) * (f_idx + 3)
            if m_idx == 4 and f_idx in (3, 4):
                c2 = 2 * scale + m_idx
                c3 = 3 * scale + m_idx
                c4 = 4 * scale + m_idx
                c5 = 5 * scale + m_idx
                c6 = 6 * scale + m_idx
                sut_lines.append(
                    f"def {fn_name}(x: int) -> int:\n"
                    f"    if x == 2: return {c2}\n"
                    f"    if x == 3: return {c3}\n"
                    f"    if x == 4: return {c4}\n"
                    f"    if x == 5: return {c5}\n"
                    f"    if x == 6: return {c6}\n"
                    f"    return 0\n"
                )
            else:
                sut_lines.append(
                    f"def {fn_name}(x: int) -> int:\n"
                    f"    if x < -1000:\n"
                    f"        return -1\n"
                    f"    return x * {scale} + {m_idx}\n"
                )
        head_edits[f"src/mod_{m_idx}.py"] = "\n".join(sut_lines)
    repo.apply_worktree_edits(head_edits)

    run_digests: list[str] = []
    z3_digests: list[str] = []
    for _ in range(3):
        rep = _run_pipeline(repo.root, run_tests=True)
        assert rep.verdict == GateVerdict.BLOCK
        assert len(rep.runtime_traces) >= 100
        assert rep.summary.z3_queries_run >= 25
        data: dict[str, Any] = rep.to_dict()
        norm_findings = [
            {
                "finding_id": f["finding_id"],
                "rule_id": f["rule_id"],
                "base_ast_sha256": f["base_ast_sha256"],
                "head_ast_sha256": f["head_ast_sha256"],
                "witness": (f.get("z3_evidence") or {}).get("counterexample_witness"),
            }
            for f in data["findings"]
        ]
        norm_proofs = [
            {
                "prover_kind": p["prover_kind"],
                "target_symbol": p["target_symbol"],
                "solver_status": p["solver_status"],
                "smt_constraints": p["smt_constraints"],
                "counterexample_witness": p["counterexample_witness"],
                "unsat_core": p["unsat_core"],
            }
            for p in data["z3_proofs"]
        ]
        run_digests.append(
            hashlib.sha256(
                json.dumps(
                    {
                        "run_id": data["audit_trail"]["run_id"],
                        "verdict": data["verdict"],
                        "findings": norm_findings,
                    },
                    sort_keys=True,
                ).encode("utf-8")
            ).hexdigest()
        )
        z3_digests.append(
            hashlib.sha256(json.dumps(norm_proofs, sort_keys=True).encode("utf-8")).hexdigest()
        )
        html_doc = render_workbench_html(rep)
        sarif_doc = export_sarif(rep)
        md_doc = render_step_summary_markdown(rep)
        assert "verify-guard" in html_doc
        assert sarif_doc["version"] == "2.1.0"
        assert "VG005" in md_doc

    assert len(set(run_digests)) == 1
    assert len(set(z3_digests)) == 1
