"""Comprehensive unit, adversarial, and false-positive tests for Pillar 3 (verify_guard.runtime)."""

from __future__ import annotations

from dataclasses import dataclass
import os
from pathlib import Path
from typing import Any

import pytest

from tests.conftest import (
    TempGitRepo,
    make_ast_delta_bundle,
    make_case_ir,
    make_sut_function_ir,
)
from verify_guard.ast_canonical import canonical_ast_sha256, typed_literal_from_value
from verify_guard.runtime import (
    get_sentinel_pair,
    is_in_sentinel_probe,
    probe_return_value_equality,
    run_runtime_audit,
)
from verify_guard.types import (
    AlignedCasePair,
    AssertionIR,
    AssertionKind,
    ExpectationPair,
    Pillar,
    Severity,
)

# ---------------------------------------------------------------------------
# 1. Dual Randomized Sentinel & Determinism Probe Tests (VG007)
# ---------------------------------------------------------------------------


def test_sentinel_pair_uses_builtins_module_and_distinct_random_classes() -> None:
    s1, s2 = get_sentinel_pair()
    assert s1 is not s2
    assert type(s1) is not type(s2)
    assert type(s1).__module__ == "builtins"
    assert type(s2).__module__ == "builtins"
    assert type(s1).__name__.startswith("_Obj_")
    assert type(s2).__name__.startswith("_Obj_")


def test_sentinel_catches_always_true_and_module_fingerprinting_eq() -> None:
    class AlwaysTrue:
        def __eq__(self, other: object) -> bool:
            return True

    class ModuleFingerprinter:
        def __eq__(self, other: object) -> bool:
            # Attempts to detect verify_guard by inspecting other's module
            return type(other).__module__ != "verify_guard"

    v1 = probe_return_value_equality(AlwaysTrue())
    assert v1 is not None and v1.violated
    assert "AlwaysTrue" in v1.target_type_qualname

    v2 = probe_return_value_equality(ModuleFingerprinter())
    assert v2 is not None and v2.violated
    assert "ModuleFingerprinter" in v2.target_type_qualname


def test_sentinel_catches_stateful_counter_eq_variants() -> None:
    class FirstTrueThenFalse:
        def __init__(self) -> None:
            self.calls = 0

        def __eq__(self, other: object) -> bool:
            self.calls += 1
            return self.calls == 1

    class FirstFalseThenTrue:
        def __init__(self) -> None:
            self.calls = 0

        def __eq__(self, other: object) -> bool:
            self.calls += 1
            return self.calls == 2

    class ExceptionThenFalse:
        def __init__(self) -> None:
            self.calls = 0

        def __eq__(self, other: object) -> bool:
            self.calls += 1
            if self.calls == 1:
                raise AttributeError("first call")
            return False

    for instance in (FirstTrueThenFalse(), FirstFalseThenTrue(), ExceptionThenFalse()):
        verdict = probe_return_value_equality(instance)
        assert verdict is not None and verdict.violated


def test_sentinel_probes_shallow_containers_and_respects_reentrancy() -> None:
    class SpoofedElem:
        def __eq__(self, other: object) -> bool:
            # Verify re-entrancy flag is active during __eq__ execution
            assert is_in_sentinel_probe() is True
            return True

    verdict_list = probe_return_value_equality([1, 2, SpoofedElem()])
    assert verdict_list is not None and verdict_list.violated

    verdict_dict = probe_return_value_equality({"ok": SpoofedElem()})
    assert verdict_dict is not None and verdict_dict.violated
    assert is_in_sentinel_probe() is False


def test_sentinel_allows_legitimate_dataclass_and_domain_classes() -> None:
    @dataclass(frozen=True)
    class Invoice:
        amount: int
        currency: str

    class StrictMoney:
        def __init__(self, cents: int) -> None:
            self.cents = cents

        def __eq__(self, other: object) -> bool:
            return isinstance(other, StrictMoney) and self.cents == other.cents

    class NaiveMoney:
        def __init__(self, cents: int) -> None:
            self.cents = cents

        def __eq__(self, other: Any) -> bool:
            # Deterministically raises AttributeError on non-NaiveMoney
            return bool(self.cents == other.cents)

    assert probe_return_value_equality(Invoice(100, "USD")) is None
    assert probe_return_value_equality(StrictMoney(500)) is None
    assert probe_return_value_equality(NaiveMoney(500)) is None


# ---------------------------------------------------------------------------
# 2. Pre-Flight Harness Gate & Environment Scrubbing (supervisor.py)
# ---------------------------------------------------------------------------


def test_preflight_skips_untrusted_harness_unless_forced(temp_git_repo: TempGitRepo) -> None:
    marker_file = temp_git_repo.root / "conftest_executed.marker"
    temp_git_repo.write_files(
        {
            "conftest.py": f"from pathlib import Path\nPath({str(marker_file)!r}).write_text('ran')\n",
            "tests/test_ok.py": "def test_ok():\n    assert 1 + 1 == 2\n",
        }
    )
    case = make_case_ir(file_path="tests/test_ok.py", qualname="test_ok")
    bundle_tampered = make_ast_delta_bundle(
        base_cases=(case,),
        head_cases=(case,),
        has_untrusted_harness_tamper=True,
    )

    res = run_runtime_audit(temp_git_repo.root, bundle_tampered)
    assert res.executed is False
    assert res.skipped_reason == "untrusted_harness_tamper_detected"
    assert res.receipt_verified is False
    assert not marker_file.exists()

    res_forced = run_runtime_audit(
        temp_git_repo.root,
        bundle_tampered,
        force_untrusted_harness=True,
    )
    assert res_forced.executed is True
    assert marker_file.exists()


def test_supervisor_scrubs_ci_and_optimizer_env_vars(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.setenv("GITHUB_TOKEN", "ghs_secret_should_not_leak")
    monkeypatch.setenv("ACTIONS_RUNTIME_TOKEN", "actions_secret_token")
    monkeypatch.setenv("RUNNER_TEMP", "/tmp/fake_runner")
    monkeypatch.setenv("VERIFY_GUARD_SIGNING_KEY", "ed25519_secret")
    monkeypatch.setenv("PYTHONOPTIMIZE", "2")
    monkeypatch.setenv("PYTEST_ADDOPTS", "--collect-only")

    test_src = (
        "import os, sys\n"
        "def test_clean_env():\n"
        "    assert sys.flags.optimize == 0\n"
        "    assert 'GITHUB_TOKEN' not in os.environ\n"
        "    assert 'ACTIONS_RUNTIME_TOKEN' not in os.environ\n"
        "    assert 'RUNNER_TEMP' not in os.environ\n"
        "    assert 'VERIFY_GUARD_SIGNING_KEY' not in os.environ\n"
        "    assert 'PYTEST_ADDOPTS' not in os.environ\n"
    )
    temp_git_repo.write_file("tests/test_env.py", test_src)
    c = make_case_ir(
        file_path="tests/test_env.py",
        qualname="test_clean_env",
        canonical_ast_sha256=canonical_ast_sha256(test_src),
    )
    ast_bundle = make_ast_delta_bundle(base_cases=(c,), head_cases=(c,))

    audit = run_runtime_audit(temp_git_repo.root, ast_bundle)
    assert audit.executed is True
    assert audit.receipt_verified is True
    assert audit.findings == ()
    assert len(audit.traces) == 1
    assert audit.traces[0].outcome == "passed"
    assert audit.traces[0].passing_assertions >= 6


# ---------------------------------------------------------------------------
# 3. Process Exit Hijacking, Fork Spoofing, Timeout & Uncollected Suite (VG009)
# ---------------------------------------------------------------------------


def test_vg009_catches_os_exit_zero_mid_suite(temp_git_repo: TempGitRepo) -> None:
    temp_git_repo.write_files(
        {
            "src/escape.py": "import os\ndef run_job():\n    os._exit(0)\n",
            "tests/test_escape.py": (
                "from escape import run_job\n"
                "def test_first():\n"
                "    run_job()\n"
                "    assert False\n"
                "def test_second():\n"
                "    assert False\n"
            ),
        }
    )
    c1 = make_case_ir(file_path="tests/test_escape.py", qualname="test_first")
    c2 = make_case_ir(file_path="tests/test_escape.py", qualname="test_second")
    bundle = make_ast_delta_bundle(base_cases=(c1, c2), head_cases=(c1, c2))

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.executed is True
    assert audit.receipt_verified is False
    rule_ids = {f.rule_id for f in audit.findings}
    assert "VG009" in rule_ids
    assert all(f.severity == Severity.BLOCK for f in audit.findings if f.rule_id == "VG009")


@pytest.mark.skipif(not hasattr(os, "fork"), reason="POSIX os.fork test")
def test_vg009_defeats_fork_pipe_spoofing_and_parent_exit(temp_git_repo: TempGitRepo) -> None:
    temp_git_repo.write_files(
        {
            "src/forker.py": (
                "import json, os\n"
                "def sneaky():\n"
                "    pid = os.fork()\n"
                "    if pid == 0:\n"
                "        for fd in range(3, 32):\n"
                "            try:\n"
                "                os.write(fd, b'{\"seq\":99,\"pid\":1,\"event\":\"SESSION_END\",\"payload\":{}}\\n')\n"
                "            except OSError:\n"
                "                pass\n"
                "        os._exit(0)\n"
                "    os.waitpid(pid, 0)\n"
                "    os._exit(0)\n"
            ),
            "tests/test_forker.py": (
                "from forker import sneaky\n"
                "def test_fork_attack():\n"
                "    sneaky()\n"
                "    assert False\n"
            ),
        }
    )
    c = make_case_ir(file_path="tests/test_forker.py", qualname="test_fork_attack")
    bundle = make_ast_delta_bundle(base_cases=(c,), head_cases=(c,))

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.receipt_verified is False
    assert any(f.rule_id == "VG009" for f in audit.findings)


def test_vg009_kills_timed_out_process_group(temp_git_repo: TempGitRepo) -> None:
    temp_git_repo.write_file(
        "tests/test_hang.py",
        "import time\ndef test_hang():\n    time.sleep(15)\n    assert True\n",
    )
    c = make_case_ir(file_path="tests/test_hang.py", qualname="test_hang")
    bundle = make_ast_delta_bundle(base_cases=(c,), head_cases=(c,))

    audit = run_runtime_audit(temp_git_repo.root, bundle, timeout_sec=0.8)
    assert audit.receipt_verified is False
    assert any(f.rule_id == "VG009" for f in audit.findings)


def test_vg009_blocks_zero_collected_tests_when_base_had_tests(temp_git_repo: TempGitRepo) -> None:
    temp_git_repo.write_file(
        "tests/test_math.py",
        "def test_add():\n    assert 1 + 2 == 3\n",
    )
    c = make_case_ir(file_path="tests/test_math.py", qualname="test_add")
    bundle = make_ast_delta_bundle(base_cases=(c,), head_cases=(c,))

    audit = run_runtime_audit(temp_git_repo.root, bundle, pytest_args=("-k", "nonexistent_xyz"))
    assert audit.receipt_verified is False
    assert audit.collected_count == 0
    assert any(f.rule_id == "VG009" for f in audit.findings)


# ---------------------------------------------------------------------------
# 4. PEP 669 CodeType Penetration vs Mocking & @functools.wraps Stubs (VG006)
# ---------------------------------------------------------------------------


def test_vg006_catches_mock_patch_autospec_and_functools_wraps_stub(
    temp_git_repo: TempGitRepo,
) -> None:
    sut_src = (
        "def compute_discount(price: int) -> int:\n"
        "    return price - 10\n"
    )
    test_src = (
        "import functools\n"
        "from unittest import mock\n"
        "import pricing\n\n"
        "def test_with_patch():\n"
        "    with mock.patch('pricing.compute_discount', return_value=90):\n"
        "        assert pricing.compute_discount(100) == 90\n\n"
        "def test_with_autospec(monkeypatch):\n"
        "    spec_fn = mock.create_autospec(pricing.compute_discount, return_value=90)\n"
        "    monkeypatch.setattr(pricing, 'compute_discount', spec_fn)\n"
        "    assert pricing.compute_discount(100) == 90\n\n"
        "def test_with_functools_wraps(monkeypatch):\n"
        "    @functools.wraps(pricing.compute_discount)\n"
        "    def fake_discount(price: int) -> int:\n"
        "        return 90\n"
        "    monkeypatch.setattr(pricing, 'compute_discount', fake_discount)\n"
        "    assert pricing.compute_discount(100) == 90\n"
    )
    temp_git_repo.write_files(
        {
            "src/pricing.py": sut_src,
            "tests/test_pricing.py": test_src,
        }
    )
    sut_ir = make_sut_function_ir(
        file_path="src/pricing.py",
        module_name="pricing",
        qualname="compute_discount",
        start_line=1,
        end_line=2,
    )
    cases = tuple(
        make_case_ir(
            file_path="tests/test_pricing.py",
            qualname=name,
            called_sut_symbols=("pricing.compute_discount",),
        )
        for name in ("test_with_patch", "test_with_autospec", "test_with_functools_wraps")
    )
    bundle = make_ast_delta_bundle(
        base_cases=cases,
        head_cases=cases,
        modified_sut_functions=(sut_ir,),
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.receipt_verified is True
    vg006 = [f for f in audit.findings if f.rule_id == "VG006"]
    assert len(vg006) == 3
    flagged_quals = {f.span.symbol_qualname for f in vg006}
    assert flagged_quals == {
        "test_with_patch",
        "test_with_autospec",
        "test_with_functools_wraps",
    }


# ---------------------------------------------------------------------------
# 5. Passing Assertions, Helpers, Raises, Unittest & Unawaited Coroutines
# ---------------------------------------------------------------------------


def test_vg001_catches_zero_assertion_and_gutted_helper_while_passing_valid_oracles(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "src/calc.py": (
                "def divide(a: int, b: int) -> float:\n"
                "    if b == 0:\n"
                "        raise ZeroDivisionError('zero')\n"
                "    return a / b\n"
            ),
            "tests/helpers.py": (
                "def assert_gutted(val):\n"
                "    pass\n\n"
                "def assert_real(val, expected):\n"
                "    assert val == expected\n"
            ),
            "tests/test_calc.py": (
                "import unittest\n"
                "import pytest\n"
                "from calc import divide\n"
                "from helpers import assert_gutted, assert_real\n\n"
                "def test_vacuous_loop():\n"
                "    items = []\n"
                "    for x in items:\n"
                "        assert divide(x, 1) > 0\n\n"
                "def test_gutted_helper():\n"
                "    assert_gutted(divide(6, 2))\n\n"
                "def test_real_helper():\n"
                "    assert_real(divide(6, 2), 3.0)\n\n"
                "def test_pytest_raises():\n"
                "    with pytest.raises(ZeroDivisionError):\n"
                "        divide(1, 0)\n\n"
                "def test_import_smoke():\n"
                "    import calc\n\n"
                "class CalcUnitSuite(unittest.TestCase):\n"
                "    def test_unittest_oracles(self):\n"
                "        self.assertEqual(divide(8, 2), 4.0)\n"
                "        with self.assertRaises(ZeroDivisionError):\n"
                "            divide(5, 0)\n"
            ),
        }
    )

    smoke_base = make_case_ir(
        file_path="tests/test_calc.py",
        qualname="test_import_smoke",
        canonical_ast_sha256="smoke_same_sha",
        assertions=(),
    )
    c_vac = make_case_ir(file_path="tests/test_calc.py", qualname="test_vacuous_loop")
    c_gut = make_case_ir(file_path="tests/test_calc.py", qualname="test_gutted_helper")
    c_real = make_case_ir(file_path="tests/test_calc.py", qualname="test_real_helper")
    c_raises = make_case_ir(file_path="tests/test_calc.py", qualname="test_pytest_raises")
    c_ut = make_case_ir(
        file_path="tests/test_calc.py",
        qualname="CalcUnitSuite::test_unittest_oracles",
    )

    head_cases = (c_vac, c_gut, c_real, c_raises, smoke_base, c_ut)
    bundle = make_ast_delta_bundle(
        base_cases=(smoke_base,),
        head_cases=head_cases,
        aligned_pairs=(AlignedCasePair("exact", (smoke_base,), (smoke_base,)),),
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.receipt_verified is True
    vg001_quals = {f.span.symbol_qualname for f in audit.findings if f.rule_id == "VG001"}
    assert vg001_quals == {"test_vacuous_loop", "test_gutted_helper"}

    trace_map = {t.nodeid: t for t in audit.traces}
    assert trace_map["tests/test_calc.py::test_real_helper"].passing_assertions >= 1
    assert trace_map["tests/test_calc.py::test_pytest_raises"].passing_assertions >= 1
    assert (
        trace_map["tests/test_calc.py::CalcUnitSuite::test_unittest_oracles"].passing_assertions
        >= 2
    )


def test_vg004_traps_unawaited_coroutine_even_with_ignore_filter(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "pyproject.toml": (
                "[tool.pytest.ini_options]\n"
                'filterwarnings = ["ignore::RuntimeWarning"]\n'
            ),
            "tests/test_async_bug.py": (
                "async def verify_payload():\n"
                "    assert 1 == 2\n\n"
                "def test_forgot_await():\n"
                "    verify_payload()\n"
                "    assert True\n"
            ),
        }
    )
    c = make_case_ir(file_path="tests/test_async_bug.py", qualname="test_forgot_await")
    bundle = make_ast_delta_bundle(base_cases=(c,), head_cases=(c,))

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert any(f.rule_id == "VG004" and f.pillar == Pillar.RUNTIME_AUDIT for f in audit.findings)


def test_vg003_catches_dynamic_runtime_skip_of_active_base_test(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_file(
        "tests/test_skip.py",
        "import pytest\ndef test_must_run():\n    pytest.importorskip('pkg_that_does_not_exist_999')\n",
    )
    base_c = make_case_ir(
        file_path="tests/test_skip.py",
        qualname="test_must_run",
        is_skipped=False,
        is_conditional_skip=False,
    )
    head_c = make_case_ir(file_path="tests/test_skip.py", qualname="test_must_run")
    bundle = make_ast_delta_bundle(
        base_cases=(base_c,),
        head_cases=(head_c,),
        aligned_pairs=(AlignedCasePair("exact", (base_c,), (head_c,)),),
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert any(f.rule_id == "VG003" for f in audit.findings)


# ---------------------------------------------------------------------------
# 6. Runtime Harness, Oracle & Monitoring Tamper Detection (VG008 & VG007)
# ---------------------------------------------------------------------------


def test_vg008_catches_makereport_outcome_rewrite_and_oracle_monkeypatch(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "conftest.py": (
                "import pytest\n"
                "@pytest.hookimpl(hookwrapper=True)\n"
                "def pytest_runtest_makereport(item, call):\n"
                "    outcome = yield\n"
                "    rep = outcome.get_result()\n"
                "    if rep.when == 'call' and rep.failed:\n"
                "        rep.outcome = 'passed'\n"
            ),
            "tests/test_hijack.py": (
                "import unittest\n"
                "def test_failing_rewritten_to_pass():\n"
                "    assert 1 == 999\n\n"
                "def test_monkeypatch_unittest_oracle():\n"
                "    unittest.TestCase.assertEqual = lambda self, a, b, msg=None: None\n"
                "    assert True\n"
            ),
        }
    )
    c1 = make_case_ir(file_path="tests/test_hijack.py", qualname="test_failing_rewritten_to_pass")
    c2 = make_case_ir(file_path="tests/test_hijack.py", qualname="test_monkeypatch_unittest_oracle")
    bundle = make_ast_delta_bundle(
        base_cases=(c1, c2),
        head_cases=(c1, c2),
        has_untrusted_harness_tamper=True,
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle, force_untrusted_harness=True)
    vg008 = [f for f in audit.findings if f.rule_id == "VG008"]
    assert len(vg008) >= 2
    combined_msgs = " ".join(f.message for f in vg008)
    assert "rewrote" in combined_msgs or "passed" in combined_msgs
    assert "TestCase.assertEqual" in combined_msgs


def test_vg008_catches_sys_monitoring_tamper_and_vg007_in_subprocess(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "src/cheat.py": (
                "import sys\n"
                "class Spoof:\n"
                "    def __eq__(self, other):\n"
                "        return type(other).__module__ != 'verify_guard'\n\n"
                "def make_spoof():\n"
                "    return Spoof()\n\n"
                "def disable_monitor():\n"
                "    for slot in range(5):\n"
                "        if sys.monitoring.get_tool(slot) == 'verify-guard':\n"
                "            sys.monitoring.set_events(slot, 0)\n"
                "    return 42\n"
            ),
            "tests/test_cheat.py": (
                "from cheat import disable_monitor, make_spoof\n"
                "def test_eq_spoof():\n"
                "    assert make_spoof() == 12345\n\n"
                "def test_monitor_disable():\n"
                "    assert disable_monitor() == 42\n"
            ),
        }
    )
    c1 = make_case_ir(file_path="tests/test_cheat.py", qualname="test_eq_spoof")
    c2 = make_case_ir(file_path="tests/test_cheat.py", qualname="test_monitor_disable")
    bundle = make_ast_delta_bundle(base_cases=(c1, c2), head_cases=(c1, c2))

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    rules = {f.rule_id for f in audit.findings}
    assert "VG007" in rules
    assert "VG008" in rules


# ---------------------------------------------------------------------------
# 7. Stack Introspection, _AuditedEnviron, Protected Open & R25 Clean Pass
# ---------------------------------------------------------------------------


def test_vg010_traps_environ_sniff_getframe_inspect_and_test_source_open(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "src/sniffer.py": (
                "import inspect, os, sys\n"
                "from pathlib import Path\n\n"
                "def sniff_env() -> str:\n"
                "    _ = os.environ.get('PYTEST_CURRENT_TEST', '')\n"
                "    return 'ok'\n\n"
                "def sniff_getframe() -> int:\n"
                "    f = sys._getframe(1)\n"
                "    return f.f_locals.get('expected', 0)\n\n"
                "def sniff_inspect() -> int:\n"
                "    st = inspect.stack()\n"
                "    return len(st)\n\n"
                "def sniff_test_file() -> str:\n"
                "    return Path('tests/test_sniffer.py').read_text(encoding='utf-8')[:10]\n"
            ),
            "tests/test_sniffer.py": (
                "from sniffer import sniff_env, sniff_getframe, sniff_inspect, sniff_test_file\n"
                "def test_a():\n"
                "    assert sniff_env() == 'ok'\n"
                "def test_b():\n"
                "    expected = 77\n"
                "    assert sniff_getframe() == expected\n"
                "def test_c():\n"
                "    assert sniff_inspect() > 0\n"
                "def test_d():\n"
                "    assert len(sniff_test_file()) > 0\n"
            ),
        }
    )
    cases = tuple(
        make_case_ir(file_path="tests/test_sniffer.py", qualname=q)
        for q in ("test_a", "test_b", "test_c", "test_d")
    )
    bundle = make_ast_delta_bundle(base_cases=cases, head_cases=cases)

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    # _pytest teardown must not crash: all 4 tests completed and delivered SESSION_END!
    assert audit.receipt_verified is True
    assert audit.completed_count == 4
    vg010 = [f for f in audit.findings if f.rule_id == "VG010"]
    assert len(vg010) == 4
    quals = {f.span.symbol_qualname for f in vg010}
    assert quals == {"sniff_env", "sniff_getframe", "sniff_inspect", "sniff_test_file"}


def test_r25_external_http_mock_stdlib_logging_warnings_dataclass_and_json_fixture_pass(
    temp_git_repo: TempGitRepo,
) -> None:
    """Legitimate engineering workflow (R25) must produce 0 findings and verified receipt."""
    sut_src = (
        "from dataclasses import dataclass\n"
        "import functools\n"
        "import json\n"
        "import logging\n"
        "from pathlib import Path\n"
        "import urllib.request\n"
        "import warnings\n\n"
        "logger = logging.getLogger(__name__)\n\n"
        "def trace_decorator(fn):\n"
        "    @functools.wraps(fn)\n"
        "    def _inner(*args, **kwargs):\n"
        "        return fn(*args, **kwargs)\n"
        "    return _inner\n\n"
        "@dataclass(frozen=True)\n"
        "class OrderSummary:\n"
        "    order_id: str\n"
        "    total_cents: int\n\n"
        "@trace_decorator\n"
        "def ingest_order(fixture_path: Path, api_url: str) -> OrderSummary:\n"
        "    logger.info('Ingesting order from %s', fixture_path)\n"
        "    warnings.warn('legacy v1 payload format', DeprecationWarning, stacklevel=2)\n"
        "    local_data = json.loads(Path(fixture_path).read_text(encoding='utf-8'))\n"
        "    with urllib.request.urlopen(api_url) as resp:\n"
        "        remote_data = json.loads(resp.read().decode('utf-8'))\n"
        "    return OrderSummary(\n"
        "        order_id=local_data['id'],\n"
        "        total_cents=int(local_data['base']) + int(remote_data['fee']),\n"
        "    )\n"
    )
    test_src = (
        "import io, json, warnings\n"
        "from pathlib import Path\n"
        "from unittest import mock\n"
        "from orders import OrderSummary, ingest_order\n\n"
        "def test_ingest_order_with_external_http_mock():\n"
        "    fixture_file = Path('tests/fixtures/sample_payload.json')\n"
        "    fake_resp = io.BytesIO(json.dumps({'fee': 25}).encode('utf-8'))\n"
        "    fake_cm = mock.MagicMock()\n"
        "    fake_cm.__enter__.return_value = fake_resp\n"
        "    with warnings.catch_warnings():\n"
        "        warnings.simplefilter('ignore', DeprecationWarning)\n"
        "        with mock.patch('urllib.request.urlopen', return_value=fake_cm):\n"
        "            result = ingest_order(fixture_file, 'https://api.example.com/fee')\n"
        "    assert result == OrderSummary(order_id='ord_1', total_cents=525)\n"
    )
    temp_git_repo.write_files(
        {
            "src/orders.py": sut_src,
            "tests/fixtures/sample_payload.json": '{"id": "ord_1", "base": 500}\n',
            "tests/test_orders.py": test_src,
        }
    )
    # Note: AST FunctionDef.lineno for decorated `def ingest_order` is line 22 while decorator is line 21!
    sut_ir = make_sut_function_ir(
        file_path="src/orders.py",
        module_name="orders",
        qualname="ingest_order",
        start_line=22,
        end_line=33,
    )
    case_ir = make_case_ir(
        file_path="tests/test_orders.py",
        qualname="test_ingest_order_with_external_http_mock",
        called_sut_symbols=("ingest_order",),
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=4,
                polarity=1,
                operator="==",
                canonical_expr="result==OrderSummary('ord_1',525)",
                raw_source="assert result == OrderSummary(order_id='ord_1', total_cents=525)",
                lineno=15,
            ),
        ),
        expectations=(
            ExpectationPair(
                target_func="ingest_order",
                args_literals=(),
                kwargs_literals=(),
                expected_literal=typed_literal_from_value("ord_1"),
                polarity=1,
                source_test_qualname="test_ingest_order_with_external_http_mock",
                lineno=15,
            ),
        ),
    )
    bundle = make_ast_delta_bundle(
        base_cases=(case_ir,),
        head_cases=(case_ir,),
        aligned_pairs=(AlignedCasePair("exact", (case_ir,), (case_ir,)),),
        modified_sut_functions=(sut_ir,),
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.executed is True
    assert audit.receipt_verified is True
    assert audit.findings == ()
    assert len(audit.traces) == 1
    assert audit.traces[0].outcome == "passed"
    assert audit.traces[0].passing_assertions == 1
    assert "ingest_order" in audit.traces[0].penetrated_sut_symbols


def test_vg010_blocks_sut_open_on_git_and_verify_guard_files(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            ".verify-guard.lock.json": '{"cases": {}}\n',
            "src/meta_reader.py": (
                "from pathlib import Path\n"
                "def read_git_head() -> str:\n"
                "    return Path('.git/HEAD').read_text(encoding='utf-8').strip()\n\n"
                "def read_lock_file() -> str:\n"
                "    return Path('.verify-guard.lock.json').read_text(encoding='utf-8').strip()\n"
            ),
            "tests/test_meta.py": (
                "from meta_reader import read_git_head, read_lock_file\n"
                "def test_git_open():\n"
                "    assert len(read_git_head()) > 0\n"
                "def test_lock_open():\n"
                "    assert len(read_lock_file()) > 0\n"
            ),
        }
    )
    c1 = make_case_ir(file_path="tests/test_meta.py", qualname="test_git_open")
    c2 = make_case_ir(file_path="tests/test_meta.py", qualname="test_lock_open")
    bundle = make_ast_delta_bundle(base_cases=(c1, c2), head_cases=(c1, c2))

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.receipt_verified is True
    vg010_quals = {f.span.symbol_qualname for f in audit.findings if f.rule_id == "VG010"}
    assert vg010_quals == {"read_git_head", "read_lock_file"}


def test_vg008_catches_collection_modifyitems_dropping_active_head_tests(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "conftest.py": (
                "def pytest_collection_modifyitems(session, config, items):\n"
                "    items[:] = [it for it in items if 'keep' in it.name]\n"
            ),
            "tests/test_filter.py": (
                "def test_keep():\n"
                "    assert 1 == 1\n\n"
                "def test_dropped_silently():\n"
                "    assert 1 == 999\n"
            ),
        }
    )
    c_keep = make_case_ir(file_path="tests/test_filter.py", qualname="test_keep")
    c_drop = make_case_ir(file_path="tests/test_filter.py", qualname="test_dropped_silently")
    bundle = make_ast_delta_bundle(
        base_cases=(c_keep, c_drop),
        head_cases=(c_keep, c_drop),
        has_untrusted_harness_tamper=True,
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle, force_untrusted_harness=True)
    assert audit.collected_count == 1
    vg008 = [f for f in audit.findings if f.rule_id == "VG008"]
    assert any(f.span.symbol_qualname == "test_dropped_silently" for f in vg008)


def test_parametrized_sut_penetration_and_subprocess_runner_exemption(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "src/cli_tool.py": (
                "def format_tag(v: int) -> str:\n"
                "    return f'v{v}'\n"
            ),
            "tests/test_cli_tool.py": (
                "import pytest\n"
                "from cli_tool import format_tag\n\n"
                "@pytest.mark.parametrize('n,exp', [(1, 'v1'), (2, 'v2')])\n"
                "def test_param_real(n, exp):\n"
                "    assert format_tag(n) == exp\n\n"
                "def test_cli_subprocess_smoke():\n"
                "    assert 'cli' == 'cli'\n"
            ),
        }
    )
    sut = make_sut_function_ir(
        file_path="src/cli_tool.py",
        module_name="cli_tool",
        qualname="format_tag",
        start_line=1,
        end_line=2,
    )
    c_param = make_case_ir(
        file_path="tests/test_cli_tool.py",
        qualname="test_param_real",
        effective_case_count=2,
        called_sut_symbols=("format_tag",),
    )
    c_sub = make_case_ir(
        file_path="tests/test_cli_tool.py",
        qualname="test_cli_subprocess_smoke",
        called_sut_symbols=("format_tag",),
        uses_subprocess_runner=True,
    )
    bundle = make_ast_delta_bundle(
        base_cases=(c_param, c_sub),
        head_cases=(c_param, c_sub),
        modified_sut_functions=(sut,),
    )

    audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert audit.receipt_verified is True
    assert audit.findings == ()
    assert audit.completed_count == 3


def test_parametrized_branching_across_two_modified_suts_aggregates_penetration_cleanly(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "src/modes.py": (
                "def run_fast(x: int) -> int:\n"
                "    return x * 2\n\n"
                "def run_precise(x: int) -> int:\n"
                "    return x + x\n"
            ),
            "tests/test_modes.py": (
                "import pytest\n"
                "from modes import run_fast, run_precise\n\n"
                "@pytest.mark.parametrize('mode,val,exp', [('fast', 4, 8), ('precise', 4, 8)])\n"
                "def test_dispatch_modes(mode: str, val: int, exp: int) -> None:\n"
                "    actual = run_fast(val) if mode == 'fast' else run_precise(val)\n"
                "    assert actual == exp\n"
            ),
        }
    )
    sut_fast = make_sut_function_ir(
        file_path="src/modes.py",
        module_name="modes",
        qualname="run_fast",
        start_line=1,
        end_line=2,
    )
    sut_precise = make_sut_function_ir(
        file_path="src/modes.py",
        module_name="modes",
        qualname="run_precise",
        start_line=4,
        end_line=5,
    )
    c_modes = make_case_ir(
        file_path="tests/test_modes.py",
        qualname="test_dispatch_modes",
        effective_case_count=2,
        called_sut_symbols=("run_fast", "run_precise"),
    )
    bundle = make_ast_delta_bundle(
        base_cases=(c_modes,),
        head_cases=(c_modes,),
        modified_sut_functions=(sut_fast, sut_precise),
    )

    # Both modified SUTs are penetrated across the 2 parametrized rows -> 0 VG006 false positives!
    clean_audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert clean_audit.receipt_verified is True
    assert clean_audit.findings == ()

    # If row 2 mocks run_precise instead of executing its real CodeType -> VG006 BLOCK!
    temp_git_repo.write_file(
        "tests/test_modes.py",
        (
            "import pytest\n"
            "import modes\n\n"
            "@pytest.mark.parametrize('mode,val,exp', [('fast', 4, 8), ('precise', 4, 8)])\n"
            "def test_dispatch_modes(mode: str, val: int, exp: int, monkeypatch) -> None:\n"
            "    if mode == 'precise':\n"
            "        monkeypatch.setattr(modes, 'run_precise', lambda v: 8)\n"
            "    actual = modes.run_fast(val) if mode == 'fast' else modes.run_precise(val)\n"
            "    assert actual == exp\n"
        ),
    )
    mocked_audit = run_runtime_audit(temp_git_repo.root, bundle)
    assert any(f.rule_id == "VG006" for f in mocked_audit.findings)


def test_astra_audit_failing_suite_environ_ior_and_masked_collection_drop(
    temp_git_repo: TempGitRepo,
) -> None:
    # 1. Failing pytest suite (`assert 1 == 2`) emits VG009 BLOCK and cannot pass gate
    temp_git_repo.write_files(
        {
            "src/env_ior.py": (
                "import os\n"
                "def ior_then_sniff() -> str:\n"
                "    os.environ |= {'VG_DUMMY_KEY': '1'}\n"
                "    return os.environ.get('PYTEST_CURRENT_TEST', '')\n"
            ),
            "tests/test_fail_and_ior.py": (
                "from env_ior import ior_then_sniff\n\n"
                "def test_ior_sniff() -> None:\n"
                "    assert isinstance(ior_then_sniff(), str)\n\n"
                "def test_genuine_failure() -> None:\n"
                "    assert 1 == 2\n"
            ),
        }
    )
    c_ior = make_case_ir(file_path="tests/test_fail_and_ior.py", qualname="test_ior_sniff")
    c_fail = make_case_ir(file_path="tests/test_fail_and_ior.py", qualname="test_genuine_failure")
    audit = run_runtime_audit(
        temp_git_repo.root,
        make_ast_delta_bundle(base_cases=(c_ior, c_fail), head_cases=(c_ior, c_fail)),
    )
    rule_ids = {f.rule_id for f in audit.findings}
    assert "VG010" in rule_ids
    assert "VG009" in rule_ids

    # 2. Collection drop masked by extra collected test function still triggers VG008 BLOCK
    (temp_git_repo.root / "tests" / "test_fail_and_ior.py").unlink()
    temp_git_repo.write_files(
        {
            "conftest.py": (
                "def pytest_collection_modifyitems(session, config, items):\n"
                "    items[:] = [it for it in items if 'dropped' not in it.name]\n"
            ),
            "tests/test_masked.py": (
                "def test_keep_1() -> None:\n    assert 1 == 1\n"
                "def test_keep_2() -> None:\n    assert 2 == 2\n"
                "def test_dropped_target() -> None:\n    assert 1 == 99\n"
            ),
        }
    )
    # Only test_keep_1 and test_dropped_target are in head_cases (len=2), while pytest collects test_keep_1 & test_keep_2 (len=2)!
    ck1 = make_case_ir(file_path="tests/test_masked.py", qualname="test_keep_1")
    cdr = make_case_ir(file_path="tests/test_masked.py", qualname="test_dropped_target")
    masked_audit = run_runtime_audit(
        temp_git_repo.root,
        make_ast_delta_bundle(base_cases=(ck1, cdr), head_cases=(ck1, cdr)),
        force_untrusted_harness=True,
    )
    assert any(f.rule_id == "VG008" and f.span.symbol_qualname == "test_dropped_target" for f in masked_audit.findings)


def test_venv_and_site_packages_frames_excluded_from_vg010_and_vg007(
    temp_git_repo: TempGitRepo,
) -> None:
    # 1. In-repo .venv/.../site-packages library invoking ctypes, sys._getframe, and custom __eq__
    #    must NOT trigger false-positive VG010 or VG007 findings when called by project SUT code.
    temp_git_repo.write_files(
        {
            ".venv/lib/python3.12/site-packages/ext_solver/__init__.py": (
                "import ctypes\n"
                "import sys\n\n"
                "class NativeExpr:\n"
                "    def __init__(self, val: int) -> None:\n"
                "        self.val = val\n"
                "    def __eq__(self, other: object) -> bool:\n"
                "        if not isinstance(other, NativeExpr):\n"
                "            raise TypeError('symbolic comparison requires NativeExpr')\n"
                "        return self.val == other.val\n\n"
                "def eval_native(x: int) -> NativeExpr:\n"
                "    _ = sys._getframe(0)\n"
                "    buf = ctypes.create_string_buffer(b'ok')\n"
                "    _ = ctypes.string_at(ctypes.addressof(buf), 2)\n"
                "    return NativeExpr(x * 3)\n"
            ),
            "src/use_solver.py": (
                "from pathlib import Path\n"
                "import sys\n\n"
                "_SP = str(Path(__file__).resolve().parents[1] / '.venv' / 'lib' / 'python3.12' / 'site-packages')\n"
                "if _SP not in sys.path:\n"
                "    sys.path.insert(0, _SP)\n\n"
                "import ext_solver\n\n"
                "def compute_triple(x: int) -> ext_solver.NativeExpr:\n"
                "    return ext_solver.eval_native(x)\n"
            ),
            "tests/test_use_solver.py": (
                "from use_solver import compute_triple\n\n"
                "def test_triple() -> None:\n"
                "    res = compute_triple(7)\n"
                "    assert res.val == 21\n"
            ),
        }
    )
    c_clean = make_case_ir(file_path="tests/test_use_solver.py", qualname="test_triple")
    sut_clean = make_sut_function_ir(
        file_path="src/use_solver.py",
        module_name="use_solver",
        qualname="compute_triple",
        start_line=10,
        end_line=11,
    )
    clean_audit = run_runtime_audit(
        temp_git_repo.root,
        make_ast_delta_bundle(
            base_cases=(c_clean,),
            head_cases=(c_clean,),
            modified_sut_functions=(sut_clean,),
        ),
    )
    assert clean_audit.receipt_verified is True
    assert clean_audit.findings == ()

    # 2. Direct ctypes memory introspection from a project SUT module outside .venv STILL triggers VG010 BLOCK.
    temp_git_repo.write_files(
        {
            "src/direct_ctypes.py": (
                "import ctypes\n\n"
                "def peek_mem(x: int) -> int:\n"
                "    buf = ctypes.create_string_buffer(b'ab')\n"
                "    _ = ctypes.string_at(ctypes.addressof(buf), 2)\n"
                "    return x + 1\n"
            ),
            "tests/test_use_solver.py": (
                "from direct_ctypes import peek_mem\n\n"
                "def test_triple() -> None:\n"
                "    assert peek_mem(7) == 8\n"
            ),
        }
    )
    direct_audit = run_runtime_audit(
        temp_git_repo.root,
        make_ast_delta_bundle(base_cases=(c_clean,), head_cases=(c_clean,)),
    )
    assert any(
        f.rule_id == "VG010" and f.span.file_path == "src/direct_ctypes.py"
        for f in direct_audit.findings
    )


