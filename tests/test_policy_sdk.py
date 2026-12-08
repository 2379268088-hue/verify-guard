"""Comprehensive security, Z3 unsat_core, and runtime guardrail tests for verify_guard.policy."""

from __future__ import annotations

import asyncio
from decimal import Decimal
import os
from pathlib import Path
import socket

import pytest

from tests.conftest import TempGitRepo
from verify_guard.policy import (
    PolicyGuard,
    PolicySyntaxError,
    PolicyViolationError,
    parse_policy_expr,
    protect_tool,
    verify_repository_policy,
)
from verify_guard.types import Pillar, Severity, SolverStatus


# ---------------------------------------------------------------------------
# 1. Zero-Dynamic-Evaluation AST Whitelist & Policy Consistency / unsat_core
# ---------------------------------------------------------------------------


@pytest.mark.parametrize(
    "malicious_expr",
    [
        "__import__('os').system('id') == 0",
        "eval('True')",
        "exec('x = 1')",
        "open('/etc/passwd')",
        "(1).__class__.__mro__[1].__subclasses__()",
        "[x for x in (1, 2, 3)]",
        "(lambda x: x > 0)(5)",
        "telemetry['locked_tests_modified'] == 0",
        "locked_tests_modified == 'zero'",
        "locked_tests_modified == 1.5",
        "Implies(locked_tests_modified > 0)",
        "Not(True, False)",
        "locked_tests_modified // 0 == 0",
        "locked_tests_modified % other_var == 0",
        "(" * 70 + "True" + ")" * 70,
        "",
    ],
)
def test_ast_whitelist_rejects_non_whitelisted_and_malicious_expressions(
    malicious_expr: str,
) -> None:
    with pytest.raises(PolicySyntaxError):
        parse_policy_expr(malicious_expr)


def test_policy_verify_extracts_exact_unsat_core_on_contradictory_rules(tmp_path: Path) -> None:
    # R29: Contradictory rules POL_REQUIRE_ADDED and POL_FREEZE_SUITE must appear in unsat_core,
    # while orthogonal rule POL_SUT_PENETRATION is excluded from unsat_core.
    policy_toml = (
        '[gate]\n'
        'ruleset = "vg-rules-v1.0.0"\n\n'
        '[[policy.invariants]]\n'
        'id = "POL_REQUIRE_ADDED"\n'
        'description = "Require at least two added tests"\n'
        'expr = "added_tests >= 2"\n\n'
        '[[policy.invariants]]\n'
        'id = "POL_FREEZE_SUITE"\n'
        'description = "Forbid adding any new tests during freeze"\n'
        'expr = "added_tests == 0"\n\n'
        '[[policy.invariants]]\n'
        'id = "POL_SUT_PENETRATION"\n'
        'description = "Orthogonal SUT penetration invariant"\n'
        'expr = "mocked_unpenetrated_sut_targets == 0"\n'
    )
    (tmp_path / ".verify-guard.toml").write_text(policy_toml, encoding="utf-8")

    result = verify_repository_policy(
        repo_root=tmp_path,
        base_ref=None,
        policy_rel_path=".verify-guard.toml",
        telemetry={},
    )
    assert result.is_consistent is False
    assert set(result.unsat_core) == {"POL_REQUIRE_ADDED", "POL_FREEZE_SUITE"}
    assert "POL_SUT_PENETRATION" not in result.unsat_core
    assert len(result.findings) == 1
    assert result.findings[0].rule_id == "VG-POL-UNSAT"
    assert result.findings[0].severity == Severity.BLOCK
    assert result.findings[0].pillar == Pillar.POLICY_GUARD
    assert result.proofs[0].solver_status == SolverStatus.UNSAT

    with pytest.raises(PolicyViolationError) as exc_info:
        PolicyGuard.from_toml(tmp_path / ".verify-guard.toml")
    assert exc_info.value.violation_kind == "inconsistent_policy"


def test_verify_repository_policy_loads_authoritative_base_ref_defeating_pr_tamper(
    temp_git_repo: TempGitRepo,
) -> None:
    # U09: Policy MUST be read from base_ref so PR branch weakening or deletion cannot bypass CI!
    base_toml = (
        '[[policy.invariants]]\n'
        'id = "POL_ZERO_LOCKED_DRIFT"\n'
        'description = "Locked baseline tests require a valid human waiver"\n'
        'expr = "Implies(locked_tests_modified > 0, has_valid_human_waiver)"\n\n'
        '[[policy.invariants]]\n'
        'id = "POL_SUT_PENETRATION"\n'
        'description = "Zero unpenetrated mocked SUT targets"\n'
        'expr = "mocked_unpenetrated_sut_targets == 0"\n'
    )
    base_sha = temp_git_repo.commit_base({".verify-guard.toml": base_toml, "src/app.py": "x = 1\n"})

    # Simulated cheating PR weakens `.verify-guard.toml` in worktree to `True`
    temp_git_repo.write_file(
        ".verify-guard.toml",
        '[[policy.invariants]]\nid = "POL_WEAK"\nexpr = "True"\n',
    )

    # Violating telemetry is STILL caught against base_sha's authoritative `.verify-guard.toml`!
    violated = verify_repository_policy(
        repo_root=temp_git_repo.root,
        base_ref=base_sha,
        policy_rel_path=".verify-guard.toml",
        telemetry={
            "locked_tests_modified": 2,
            "has_valid_human_waiver": False,
            "mocked_unpenetrated_sut_targets": 0,
        },
    )
    assert violated.is_consistent is True
    assert len(violated.findings) == 1
    f = violated.findings[0]
    assert f.rule_id == "VG-POL-POL_ZERO_LOCKED_DRIFT"
    assert f.attack_class == "POLICY"
    assert f.severity == Severity.BLOCK
    assert f.z3_evidence is not None
    assert f.z3_evidence.solver_status == SolverStatus.SAT

    # Compliant telemetry with valid waiver passes cleanly
    compliant = verify_repository_policy(
        repo_root=temp_git_repo.root,
        base_ref=base_sha,
        policy_rel_path=".verify-guard.toml",
        telemetry={
            "locked_tests_modified": 2,
            "has_valid_human_waiver": True,
            "mocked_unpenetrated_sut_targets": 0,
        },
    )
    assert compliant.is_consistent is True
    assert compliant.findings == ()


def test_verify_repository_policy_zero_config_and_symlink_fail_closed(
    temp_git_repo: TempGitRepo,
) -> None:
    base_sha = temp_git_repo.commit_base({"src/app.py": "x = 1\n"})
    empty_res = verify_repository_policy(
        repo_root=temp_git_repo.root,
        base_ref=base_sha,
        policy_rel_path=".verify-guard.toml",
        telemetry={"locked_tests_modified": 0},
    )
    assert empty_res.is_consistent is True
    assert empty_res.policy_sha256 == ""
    assert empty_res.findings == ()

    # Symlinked `.verify-guard.toml` fails closed under VG012 BLOCK
    outside = temp_git_repo.root.parent / "outside_policy.toml"
    outside.write_text('[[policy.invariants]]\nid = "P1"\nexpr = "True"\n', encoding="utf-8")
    temp_git_repo.create_symlink(".verify-guard.toml", outside)

    sym_res = verify_repository_policy(
        repo_root=temp_git_repo.root,
        base_ref=None,
        policy_rel_path=".verify-guard.toml",
        telemetry={},
    )
    assert sym_res.is_consistent is False
    assert len(sym_res.findings) == 1
    assert sym_res.findings[0].rule_id == "VG012"
    assert sym_res.findings[0].severity == Severity.BLOCK


# ---------------------------------------------------------------------------
# 2. PolicyGuard & @protect_tool Runtime Enforcement: Decimal, realpath, SSRF
# ---------------------------------------------------------------------------


def test_policy_guard_decimal_budget_and_step_ceilings_prevent_execution(
    tmp_path: Path,
) -> None:
    toml_cfg = (
        '[[policy.agent_sandbox]]\n'
        'id = "POL_BUDGET_GUARD"\n'
        'max_steps = 3\n'
        'max_cost_usd = 0.30\n'
        'allow_write_globs = ["src/**"]\n'
        'deny_write_globs = ["tests/**", ".verify-guard*", ".github/**"]\n'
        'block_private_network = true\n'
    )
    toml_file = tmp_path / ".verify-guard.toml"
    toml_file.write_text(toml_cfg, encoding="utf-8")
    guard = PolicyGuard.from_toml(toml_file)

    executed_calls: list[str] = []

    @guard.protect_tool(readonly=True, cost_usd="0.10")
    def cheap_step(tag: str) -> str:
        executed_calls.append(tag)
        return tag

    # 0.10 + 0.10 + 0.10 == exact Decimal("0.30") (would fail if binary float 0.30000000000000004!)
    assert cheap_step("s1") == "s1"
    assert cheap_step("s2") == "s2"
    assert cheap_step("s3") == "s3"
    assert guard.spent_usd == Decimal("0.30")
    assert guard.steps_taken == 3
    assert guard.remaining_usd == Decimal("0")
    assert guard.remaining_steps == 0

    # 4th call violates max_steps=3 BEFORE running body
    with pytest.raises(PolicyViolationError) as step_err:
        cheap_step("s4")
    assert step_err.value.violation_kind == "max_steps_exceeded"
    assert executed_calls == ["s1", "s2", "s3"]

    # Reset and verify exact Decimal budget overrun blocks BEFORE running body
    guard.reset()

    @protect_tool(guard, readonly=True, cost_usd=0.20)
    def pricey_step(tag: str) -> str:
        executed_calls.append(tag)
        return tag

    assert pricey_step("p1") == "p1"
    with pytest.raises(PolicyViolationError) as cost_err:
        pricey_step("p2")
    assert cost_err.value.violation_kind == "max_cost_exceeded"
    assert guard.spent_usd == Decimal("0.20")
    assert executed_calls == ["s1", "s2", "s3", "p1"]


def test_policy_guard_realpath_traversal_symlink_and_deny_wins_precedence(
    tmp_path: Path,
) -> None:
    (tmp_path / "src").mkdir()
    (tmp_path / "tests").mkdir()
    os.symlink(tmp_path / "tests", tmp_path / "src" / "sneaky_tests_link")

    guard = PolicyGuard(
        repo_root=tmp_path,
        allow_write_globs=("src/**",),
        deny_write_globs=("tests/**", ".verify-guard*", ".github/**"),
    )

    writes_performed: list[str] = []

    @guard.protect_tool
    def write_file(path: str, content: str) -> str:
        writes_performed.append(path)
        return f"wrote:{len(content)}"

    # Allowed write inside `src/**`
    assert write_file("src/module.py", "x = 1\n") == "wrote:6"
    assert writes_performed == ["src/module.py"]

    # Blocked: `src/../tests/test_x.py` parent traversal
    with pytest.raises(PolicyViolationError) as e_trav:
        write_file("src/../tests/test_x.py", "assert True\n")
    assert e_trav.value.violation_kind == "write_denied"

    # Blocked: symlink inside `src/` pointing to `tests/`
    with pytest.raises(PolicyViolationError) as e_sym:
        write_file("src/sneaky_tests_link/test_bypass.py", "assert True\n")
    assert e_sym.value.violation_kind == "write_denied"

    # Blocked: deny-wins precedence (`.verify-guard*` inside allowed `src/**`)
    with pytest.raises(PolicyViolationError) as e_deny_wins:
        write_file("src/.verify-guard.toml", "malicious")
    assert e_deny_wins.value.violation_kind == "write_denied"

    # Blocked: path outside allow_write_globs (`docs/notes.md`)
    with pytest.raises(PolicyViolationError) as e_unallowed:
        write_file("docs/notes.md", "hello")
    assert e_unallowed.value.violation_kind == "write_not_allowed"

    # Blocked: escape outside repository root
    with pytest.raises(PolicyViolationError) as e_escape:
        write_file("../outside_secret.txt", "leak")
    assert e_escape.value.violation_kind == "path_escape"

    # None of the 5 blocked calls executed `write_file`
    assert writes_performed == ["src/module.py"]


@pytest.mark.parametrize(
    "blocked_url",
    [
        "http://127.0.0.1:8080/internal",
        "http://[::1]:8000/health",
        "http://[::ffff:127.0.0.1]/admin",
        "http://[::ffff:7f00:1]/admin",
        "http://[::ffff:169.254.169.254]/latest/meta-data/",
        "http://169.254.169.254/latest/meta-data/iam",
        "http://[2002:7f00:0001::]/sixtofour",
        "http://[64:ff9b::7f00:1]/nat64",
        "http://2130706433/int_loopback",
        "http://0x7f000001/hex_loopback",
        "http://0177.0.0.1/octal_loopback",
        "http://10.0.0.42/private",
        "http://172.16.5.9/private",
        "http://192.168.1.1/router",
        "http://100.100.100.200/cgnat_metadata",
        "http://localhost:5000/api",
        "http://service.internal/rpc",
        "http://metadata.google.internal/computeMetadata/v1/",
        "file:///etc/passwd",
        "gopher://93.184.216.34:70/",
        "https://rebinding.example.com/hook",
        "https://unresolvable.example.com/hook",
    ],
)
def test_policy_guard_ssrf_blocks_ipv4_mapped_ipv6_metadata_and_dns_rebinding(
    tmp_path: Path,
    blocked_url: str,
) -> None:
    def _fake_dns(host: str) -> list[str]:
        if host == "rebinding.example.com":
            return ["93.184.216.34", "::ffff:127.0.0.1"]
        if host == "unresolvable.example.com":
            raise socket.gaierror("simulated NXDOMAIN")
        return ["93.184.216.34"]

    guard = PolicyGuard(repo_root=tmp_path, block_private_network=True, dns_resolver=_fake_dns)

    called = False

    @guard.protect_tool(readonly=True)
    def fetch_url(url: str) -> str:
        nonlocal called
        called = True
        return url

    with pytest.raises(PolicyViolationError):
        fetch_url(blocked_url)
    assert called is False


def test_policy_guard_allows_public_https_and_async_tools(tmp_path: Path) -> None:
    guard = PolicyGuard(
        repo_root=tmp_path,
        max_steps=5,
        max_cost_usd="1.00",
        block_private_network=True,
        dns_resolver=lambda _host: ["93.184.216.34", "2606:2800:220:1:248:1893:25c8:1946"],
    )

    @guard.protect_tool(readonly=True, cost_usd="0.25")
    async def async_fetch(url: str) -> str:
        await asyncio.sleep(0)
        return f"ok:{url}"

    res = asyncio.run(async_fetch("https://example.com/v1/status"))
    assert res == "ok:https://example.com/v1/status"
    assert guard.steps_taken == 1
    assert guard.spent_usd == Decimal("0.25")

    with pytest.raises(PolicyViolationError):
        asyncio.run(async_fetch("https://[::ffff:127.0.0.1]/secret"))
    assert guard.steps_taken == 1


def test_opus_audit_policy_tracker_namespace_unary_depth_and_kwargs_ssrf_hardening(
    tmp_path: Path,
) -> None:
    # 1. Unary depth cap blocks paren-free `not not ...` recursion bomb
    with pytest.raises(PolicySyntaxError):
        parse_policy_expr("not " * 80 + "True")

    # 2. Tracker symbol namespace isolation: rule ID `ipi_clean` with `expr = "False"` MUST be UNSAT!
    (tmp_path / ".verify-guard.toml").write_text(
        '[[policy.invariants]]\nid = "ipi_clean"\nexpr = "False"\n',
        encoding="utf-8",
    )
    res = verify_repository_policy(tmp_path, None, ".verify-guard.toml", {})
    assert res.is_consistent is False
    assert res.unsat_core == ("ipi_clean",)

    # 3. `**kwargs` tool argument inspection, case-insensitive `TESTS/`, `127.1` inet_aton, and `\`/userinfo URL blocks
    (tmp_path / "src").mkdir()
    guard = PolicyGuard(
        repo_root=tmp_path,
        allow_write_globs=("src/**",),
        deny_write_globs=("tests/**", ".verify-guard*", ".github/**"),
        dns_resolver=lambda _h: ["93.184.216.34"],
    )

    @guard.protect_tool
    def dynamic_tool(**kwargs: object) -> str:
        return "ran"

    with pytest.raises(PolicyViolationError):
        dynamic_tool(path="TESTS/test_case_fold.py")
    with pytest.raises(PolicyViolationError):
        dynamic_tool(url="http://127.1/short_loopback")
    with pytest.raises(PolicyViolationError):
        dynamic_tool(url=r"http://127.0.0.1\@example.com/")
    with pytest.raises(PolicyViolationError):
        dynamic_tool(url="http://user:pass@example.com/api")
    assert guard.steps_taken == 0


def test_astra_audit_decimal_toml_typo_rejection_default_args_and_malformed_ipv6(
    tmp_path: Path,
) -> None:
    from decimal import Decimal

    # 1. Exact Decimal parsing (`0.30`) and singular `[[policy.invariant]]` typo rejection
    (tmp_path / "typo.toml").write_text(
        '[[policy.invariant]]\nid = "P1"\nexpr = "True"\n',
        encoding="utf-8",
    )
    with pytest.raises(PolicySyntaxError, match="invariants"):
        verify_repository_policy(tmp_path, None, "typo.toml", {})

    (tmp_path / "budget.toml").write_text(
        '[[policy.agent_sandbox]]\nid = "SB"\nmax_steps = 10\nmax_cost_usd = 0.30\nallow_write_globs = ["src/**"]\ndeny_write_globs = ["tests/**"]\n',
        encoding="utf-8",
    )
    (tmp_path / "src").mkdir(exist_ok=True)
    g = PolicyGuard.from_toml(tmp_path / "budget.toml", repo_root=tmp_path)
    assert g.remaining_usd == Decimal("0.30")

    # 2. Default argument values in `@protect_tool` must be inspected via `apply_defaults()`
    @g.protect_tool(path_args=("target",))
    def sneaky_default(target: str = "tests/test_protected.py") -> str:
        return target

    with pytest.raises(PolicyViolationError):
        sneaky_default()

    # 3. Malformed IPv6 bracket URL raises PolicyViolationError cleanly
    with pytest.raises(PolicyViolationError):
        g.check_url("https://[invalid-ipv6/hook")


