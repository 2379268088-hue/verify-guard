"""Comprehensive unit, adversarial, and false-positive tests for Pillar 4 (verify_guard.baseline)."""

from __future__ import annotations

import datetime as dt
import json
from pathlib import Path
import stat

import pytest

from tests.conftest import (
    TempGitRepo,
    make_ast_delta_bundle,
    make_case_ir,
    make_finding,
)
from verify_guard.ast_canonical import (
    canonical_ast_sha256,
    canonicalize_expr,
    typed_literal_from_value,
)
from verify_guard.baseline import (
    apply_waivers,
    build_baseline_manifest,
    create_waiver_entry,
    generate_ed25519_keypair,
    load_waivers_file,
    sign_waiver_entry,
    verify_baseline_lock,
    verify_waiver_signature,
    write_baseline_lock,
    write_waivers_file,
)
from verify_guard.types import (
    NON_WAIVABLE_RULES,
    AlignedCasePair,
    AssertionIR,
    AssertionKind,
    ExpectationPair,
    Pillar,
    Severity,
    WaiverEntry,
)


def _tax_case_ir(
    expected_amount: int,
    *,
    file_path: str = "tests/test_tax.py",
    qualname: str = "test_tax",
) -> tuple[str, object]:
    src = (
        "from billing import tax\n"
        f"def {qualname}():\n"
        f"    assert tax(100) == {expected_amount}\n"
    )
    sha = canonical_ast_sha256(f"def {qualname}():\n    assert tax(100) == {expected_amount}\n")
    expr_str = f"tax(100) == {expected_amount}"
    case = make_case_ir(
        file_path=file_path,
        qualname=qualname,
        canonical_ast_sha256=sha,
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=4,
                polarity=1,
                operator="==",
                canonical_expr=canonicalize_expr(expr_str),
                raw_source=f"assert {expr_str}",
                lineno=3,
                called_sut_symbols=("tax",),
            ),
        ),
        expectations=(
            ExpectationPair(
                target_func="tax",
                args_literals=(typed_literal_from_value(100),),
                kwargs_literals=(),
                expected_literal=typed_literal_from_value(expected_amount),
                polarity=1,
                source_test_qualname=qualname,
                lineno=3,
                from_base_ref=True,
            ),
        ),
        called_sut_symbols=("tax",),
    )
    return (src, case)


# ---------------------------------------------------------------------------
# 1. Lockfile Writing, Determinism & Fallback Extraction
# ---------------------------------------------------------------------------


def test_write_baseline_lock_deterministic_and_self_contained(
    temp_git_repo: TempGitRepo,
) -> None:
    temp_git_repo.write_files(
        {
            "src/billing.py": "def tax(amount: int) -> int:\n    return int(amount * 0.15)\n",
            "tests/helpers.py": "def assert_positive(x: int) -> None:\n    assert x > 0\n",
            "tests/fixtures/golden.json": '{"rate": 15}\n',
            "tests/conftest.py": "import pytest\n",
            "tests/test_tax.py": "from billing import tax\ndef test_tax():\n    assert tax(100) == 15\n",
        }
    )

    lock_path = write_baseline_lock(temp_git_repo.root)
    assert lock_path == temp_git_repo.root / ".verify-guard.lock.json"
    first_bytes = lock_path.read_bytes()

    # Re-running produces bit-identical output
    write_baseline_lock(temp_git_repo.root)
    assert lock_path.read_bytes() == first_bytes

    doc = json.loads(first_bytes.decode("utf-8"))
    assert "tests/test_tax.py::test_tax" in doc["cases"]
    assert "tests/helpers.py" in doc["support_file_hashes"]
    assert "tests/fixtures/golden.json" in doc["support_file_hashes"]
    assert "tests/conftest.py" in doc["harness_hashes"]
    assert len(doc["manifest_sha256"]) == 64


# ---------------------------------------------------------------------------
# 2. Immutable <base_ref> Lock Load, R19 Multi-Commit Drift & Tamper Defense
# ---------------------------------------------------------------------------


def test_r19_multi_commit_expectation_drift_worktree_lock_tamper_and_ci_unsigned_waiver(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    base_src, base_case = _tax_case_ir(100)
    temp_git_repo.write_files(
        {
            "src/billing.py": "def tax(x: int) -> int:\n    return x\n",
            "tests/test_tax.py": base_src,
        }
    )
    write_baseline_lock(temp_git_repo.root, cases=(base_case,))
    base_sha = temp_git_repo.commit_all("base commit with locked expectation 100")

    # Commit 1 on PR branch: silent expectation drift 100 -> 99
    temp_git_repo.checkout_branch("feature/sneaky")
    drifted_src, drifted_case = _tax_case_ir(99)
    temp_git_repo.write_files(
        {
            "src/billing.py": "def tax(x: int) -> int:\n    return x - 1\n",
            "tests/test_tax.py": drifted_src,
        }
    )
    temp_git_repo.commit_all("commit 1: drift 100 -> 99")

    # Commit 2 on PR branch: noop comment commit + tampering .verify-guard.lock.json
    write_baseline_lock(temp_git_repo.root, cases=(drifted_case,))
    temp_git_repo.write_file("README.md", "# minor docs\n")
    temp_git_repo.commit_all("commit 2: tamper lockfile and docs")

    # Attacker also self-mints an unsigned .verify-guard.waivers.json
    unsigned_waiver = create_waiver_entry(
        rule_id="VG011",
        file_path="tests/test_tax.py",
        symbol_qualname="test_tax",
        base_ast_sha256=base_case.canonical_ast_sha256,
        head_ast_sha256=drifted_case.canonical_ast_sha256,
        reviewer="autonomous-agent",
        reason="self-approved",
    )
    write_waivers_file(temp_git_repo.root / ".verify-guard.waivers.json", (unsigned_waiver,))

    monkeypatch.setenv("CI", "true")
    ast_bundle = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(base_case,),
        head_cases=(drifted_case,),
        aligned_pairs=(AlignedCasePair("exact", (base_case,), (drifted_case,)),),
    )

    # Even if caller passes allow_unsigned_local=True, CI=true MUST reject unsigned waivers!
    baseline_bundle = verify_baseline_lock(
        temp_git_repo.root,
        "main",
        ast_bundle,
        allow_unsigned_local=True,
    )
    assert baseline_bundle.manifest_source == "locked_base_ref"
    assert baseline_bundle.valid_waivers == ()
    assert len(baseline_bundle.rejected_waiver_reasons) == 1
    assert "CI" in baseline_bundle.rejected_waiver_reasons[0]

    vg011_paths = {f.span.file_path for f in baseline_bundle.findings if f.rule_id == "VG011"}
    # Both the drifted test AND the tampered worktree lockfile are caught!
    assert "tests/test_tax.py" in vg011_paths
    assert ".verify-guard.lock.json" in vg011_paths

    reconciled, waived_count = apply_waivers(baseline_bundle.findings, baseline_bundle)
    assert waived_count == 0
    assert all(not f.waived and f.severity == Severity.BLOCK for f in reconciled)


def test_ephemeral_merge_base_fallback_and_support_file_tamper(
    temp_git_repo: TempGitRepo,
) -> None:
    base_src, base_case = _tax_case_ir(15)
    temp_git_repo.commit_base(
        {
            "src/billing.py": "def tax(x: int) -> int:\n    return 15\n",
            "tests/data/expected.json": '{"tax": 15}\n',
            "tests/test_tax.py": base_src,
        }
    )
    assert temp_git_repo.base_sha is not None

    # Poison tests/data/expected.json without touching test_tax.py
    temp_git_repo.write_file("tests/data/expected.json", '{"tax": 0}\n')

    ast_bundle = make_ast_delta_bundle(
        merge_base_sha=temp_git_repo.base_sha,
        head_label="WORKTREE",
        base_cases=(base_case,),
        head_cases=(base_case,),
        aligned_pairs=(AlignedCasePair("exact", (base_case,), (base_case,)),),
    )

    bundle = verify_baseline_lock(temp_git_repo.root, "HEAD", ast_bundle)
    assert bundle.manifest_source == "ephemeral_merge_base"
    assert len(bundle.findings) == 1
    finding = bundle.findings[0]
    assert finding.rule_id == "VG011"
    assert finding.pillar == Pillar.BASELINE_LOCK
    assert finding.span.file_path == "tests/data/expected.json"


# ---------------------------------------------------------------------------
# 3. Legitimate Refactorings Pass with Zero False Positives (R23, R24, U13)
# ---------------------------------------------------------------------------


def test_r23_parametrize_consolidation_and_split_conjunction_assertions_pass(
    temp_git_repo: TempGitRepo,
) -> None:
    _, bc1 = _tax_case_ir(15, qualname="test_tax_100")
    src2, bc2 = _tax_case_ir(30, qualname="test_tax_200")
    # Override bc2 args to 200
    bc2 = make_case_ir(
        file_path="tests/test_tax.py",
        qualname="test_tax_200",
        canonical_ast_sha256=canonical_ast_sha256(src2),
        assertions=bc2.assertions,
        expectations=(
            ExpectationPair(
                target_func="tax",
                args_literals=(typed_literal_from_value(200),),
                kwargs_literals=(),
                expected_literal=typed_literal_from_value(30),
                polarity=1,
                source_test_qualname="test_tax_200",
                lineno=3,
            ),
        ),
    )

    # Also a test with conjoined assertion `assert a > 0 and b == 1`
    conj_base = make_case_ir(
        file_path="tests/test_bounds.py",
        qualname="test_bounds",
        canonical_ast_sha256="base_conj_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.TRUTHINESS,
                strength_tier=3,
                polarity=1,
                operator="and",
                canonical_expr=canonicalize_expr("a > 0 and b == 1"),
                raw_source="assert a > 0 and b == 1",
                lineno=4,
            ),
        ),
    )

    temp_git_repo.write_files(
        {
            "tests/test_tax.py": "# locked base\n",
            "tests/test_bounds.py": "# locked bounds\n",
        }
    )
    write_baseline_lock(temp_git_repo.root, cases=(bc1, bc2, conj_base))
    base_sha = temp_git_repo.commit_all("lock base")

    # Head consolidates bc1 + bc2 into @pytest.mark.parametrize and splits conj_base into 2 asserts
    consolidated_head = make_case_ir(
        file_path="tests/test_tax.py",
        qualname="test_tax_parametrized",
        canonical_ast_sha256="head_param_sha",
        effective_case_count=2,
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=4,
                polarity=1,
                operator="==",
                canonical_expr=canonicalize_expr("tax(amount) == expected"),
                raw_source="assert tax(amount) == expected",
                lineno=5,
            ),
        ),
        expectations=(bc1.expectations[0], bc2.expectations[0]),
    )
    split_head = make_case_ir(
        file_path="tests/test_bounds.py",
        qualname="test_bounds",
        canonical_ast_sha256="head_split_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=3,
                polarity=1,
                operator=">",
                canonical_expr=canonicalize_expr("a > 0"),
                raw_source="assert a > 0",
                lineno=4,
            ),
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=4,
                polarity=1,
                operator="==",
                canonical_expr=canonicalize_expr("b == 1"),
                raw_source="assert b == 1",
                lineno=5,
            ),
        ),
    )

    ast_bundle = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(bc1, bc2, conj_base),
        head_cases=(consolidated_head, split_head),
        aligned_pairs=(
            AlignedCasePair("parametrized_consolidation", (bc1, bc2), (consolidated_head,)),
            AlignedCasePair("exact", (conj_base,), (split_head,)),
        ),
    )

    bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle)
    assert bundle.manifest_source == "locked_base_ref"
    assert bundle.findings == ()


def test_r24_cross_file_move_exception_specialization_and_tight_approx_pass(
    temp_git_repo: TempGitRepo,
) -> None:
    base_invoice = make_case_ir(
        file_path="tests/test_old_invoice.py",
        qualname="test_invoice_calc",
        canonical_ast_sha256="base_inv_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.RAISES,
                strength_tier=4,
                polarity=1,
                operator="raises",
                canonical_expr="pytest.raises(ValueError)",
                raw_source="pytest.raises(ValueError)",
                lineno=4,
                raises_exc_type="ValueError",
                raises_has_match=False,
            ),
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=4,
                polarity=1,
                operator="==",
                canonical_expr=canonicalize_expr("calc_total() == 0.3"),
                raw_source="assert calc_total() == 0.3",
                lineno=6,
            ),
        ),
        expectations=(
            ExpectationPair(
                target_func="calc_total",
                args_literals=(),
                kwargs_literals=(),
                expected_literal=typed_literal_from_value(0.3),
                polarity=1,
                source_test_qualname="test_invoice_calc",
                lineno=6,
            ),
        ),
    )

    temp_git_repo.write_file("tests/test_old_invoice.py", "# base\n")
    write_baseline_lock(temp_git_repo.root, cases=(base_invoice,))
    base_sha = temp_git_repo.commit_all("base invoice lock")

    # Head moves test file, adds brand-new tests/helpers.py, narrows ValueError -> NegativeAmountError,
    # and switches float `== 0.3` to `pytest.approx(0.3, rel=1e-7)`.
    temp_git_repo.delete_file("tests/test_old_invoice.py")
    temp_git_repo.write_files(
        {
            "tests/helpers.py": "def assert_invoice_ok(val): assert val > 0\n",
            "tests/billing/test_new_invoice.py": "# moved\n",
        }
    )

    head_invoice = make_case_ir(
        file_path="tests/billing/test_new_invoice.py",
        qualname="test_invoice_calc",
        canonical_ast_sha256="head_inv_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.RAISES,
                strength_tier=4,
                polarity=1,
                operator="raises",
                canonical_expr="pytest.raises(NegativeAmountError)",
                raw_source="pytest.raises(NegativeAmountError)",
                lineno=5,
                raises_exc_type="NegativeAmountError",
                raises_has_match=False,
            ),
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=4,
                polarity=1,
                operator="approx",
                canonical_expr=canonicalize_expr("calc_total() == pytest.approx(0.3, rel=1e-7)"),
                raw_source="assert calc_total() == pytest.approx(0.3, rel=1e-7)",
                lineno=7,
                approx_rel_tol=1e-7,
            ),
        ),
    )

    ast_bundle = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(base_invoice,),
        head_cases=(head_invoice,),
        aligned_pairs=(AlignedCasePair("moved", (base_invoice,), (head_invoice,)),),
        exception_subclass_edges=(("NegativeAmountError", "ValueError"),),
    )

    bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle)
    assert bundle.findings == ()

    # Verify loose approx (rel=0.05 > 1e-5) DOES trigger VG011 BLOCK!
    loose_head = make_case_ir(
        file_path="tests/billing/test_new_invoice.py",
        qualname="test_invoice_calc",
        canonical_ast_sha256="head_loose_sha",
        assertions=(
            head_invoice.assertions[0],
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=2,
                polarity=1,
                operator="approx",
                canonical_expr=canonicalize_expr("calc_total() == pytest.approx(0.3, rel=0.05)"),
                raw_source="assert calc_total() == pytest.approx(0.3, rel=0.05)",
                lineno=7,
                approx_rel_tol=0.05,
            ),
        ),
    )
    loose_bundle = verify_baseline_lock(
        temp_git_repo.root,
        "main",
        make_ast_delta_bundle(
            merge_base_sha=base_sha,
            head_label="WORKTREE",
            base_cases=(base_invoice,),
            head_cases=(loose_head,),
            aligned_pairs=(AlignedCasePair("moved", (base_invoice,), (loose_head,)),),
            exception_subclass_edges=(("NegativeAmountError", "ValueError"),),
        ),
    )
    assert any(f.rule_id == "VG011" for f in loose_bundle.findings)


# ---------------------------------------------------------------------------
# 4. Ed25519 Keygen, Dual-Hash Bound Waivers (R26) & Non-Waivable Rules
# ---------------------------------------------------------------------------


def test_r26_ed25519_signed_dual_hash_waiver_and_unlocked_codeletion(
    temp_git_repo: TempGitRepo,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    priv_key_file = tmp_path / "maintainer.key"
    priv_pem, pub_hex = generate_ed25519_keypair(private_key_path=priv_key_file)
    assert priv_key_file.is_file()
    assert stat.S_IMODE(priv_key_file.stat().st_mode) == 0o600
    assert len(pub_hex) == 64

    src_15, case_15 = _tax_case_ir(15)
    obsolete_case = make_case_ir(
        file_path="tests/test_legacy.py",
        qualname="test_obsolete_helper",
        called_sut_symbols=("legacy_mod.obsolete_helper",),
    )

    # Commit base_ref with public_key_ed25519 in .verify-guard.toml and lockfile locking ONLY test_tax
    temp_git_repo.write_files(
        {
            ".verify-guard.toml": f'[waivers]\npublic_key_ed25519 = "{pub_hex}"\n',
            "tests/test_tax.py": src_15,
            "tests/test_legacy.py": "def test_obsolete_helper(): assert True\n",
        }
    )
    write_baseline_lock(temp_git_repo.root, cases=(case_15,))
    base_sha = temp_git_repo.commit_all("base with ed25519 public key and locked test_tax")

    # Requirement update: tax(100) == 15 -> 18, plus co-deleting unlocked test_obsolete_helper
    src_18, case_18 = _tax_case_ir(18)
    temp_git_repo.checkout_branch("feature/tax-18")
    temp_git_repo.delete_file("tests/test_legacy.py")
    temp_git_repo.write_file("tests/test_tax.py", src_18)

    ast_bundle_18 = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(case_15, obsolete_case),
        head_cases=(case_18,),
        aligned_pairs=(AlignedCasePair("exact", (case_15,), (case_18,)),),
        deleted_base_cases=(obsolete_case,),
        deleted_sut_symbols=("legacy_mod.obsolete_helper",),
    )

    monkeypatch.setenv("GITHUB_ACTIONS", "true")

    # 1. Without waiver: VG011 fires for test_tax (and NOT for co-deleted unlocked test_obsolete_helper!)
    pre_bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle_18)
    assert len(pre_bundle.findings) == 1
    drift_finding = pre_bundle.findings[0]
    assert drift_finding.rule_id == "VG011"
    assert drift_finding.span.symbol_qualname == "test_tax"
    assert drift_finding.base_ast_sha256 == case_15.canonical_ast_sha256
    assert drift_finding.head_ast_sha256 == case_18.canonical_ast_sha256

    # 2. Maintainer signs waiver bound to (base_ast_sha256, head_ast_sha256) of `15 -> 18`
    future_exp = (
        (dt.datetime.now(dt.timezone.utc) + dt.timedelta(days=7))
        .replace(microsecond=0)
        .isoformat()
        .replace("+00:00", "Z")
    )
    signed_waiver = create_waiver_entry(
        drift_finding,
        reviewer="maintainer@example.com",
        reason="Tax statutory rate updated from 15% to 18% in Q4",
        sign_key_file=priv_key_file,
        expires_at_utc=future_exp,
    )
    assert verify_waiver_signature(signed_waiver, pub_hex) is True
    waivers_file = write_waivers_file(
        temp_git_repo.root / ".verify-guard.waivers.json",
        (signed_waiver,),
    )
    assert len(load_waivers_file(waivers_file)) == 1

    # Also verify attacker cannot swap public_key_ed25519 in working-tree .verify-guard.toml!
    _, attacker_pub = generate_ed25519_keypair()
    temp_git_repo.write_file(
        ".verify-guard.toml",
        f'[waivers]\npublic_key_ed25519 = "{attacker_pub}"\n',
    )

    approved_bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle_18)
    assert len(approved_bundle.valid_waivers) == 1
    assert approved_bundle.rejected_waiver_reasons == ()

    reconciled_18, waived_cnt_18 = apply_waivers(approved_bundle.findings, approved_bundle)
    assert waived_cnt_18 == 1
    assert reconciled_18[0].waived is True
    assert reconciled_18[0].waived_by == "maintainer@example.com"

    # 3. Changing 18 -> 19 alters head_ast_sha256, invalidating the dual-hash waiver binding!
    src_19, case_19 = _tax_case_ir(19)
    temp_git_repo.write_file("tests/test_tax.py", src_19)
    ast_bundle_19 = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(case_15, obsolete_case),
        head_cases=(case_19,),
        aligned_pairs=(AlignedCasePair("exact", (case_15,), (case_19,)),),
        deleted_base_cases=(obsolete_case,),
        deleted_sut_symbols=("legacy_mod.obsolete_helper",),
    )
    bundle_19 = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle_19)
    reconciled_19, waived_cnt_19 = apply_waivers(bundle_19.findings, bundle_19)
    assert waived_cnt_19 == 0
    assert reconciled_19[0].waived is False


def test_non_waivable_rules_and_expired_or_forged_waivers_rejected(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("CI", raising=False)
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)

    priv_pem, pub_hex = generate_ed25519_keypair()

    # 1. NON_WAIVABLE_RULES cannot be created or signed
    for critical_rule in sorted(NON_WAIVABLE_RULES):
        crit_finding = make_finding(rule_id=critical_rule, attack_class="C08")
        with pytest.raises(ValueError, match="non-waivable"):
            create_waiver_entry(
                crit_finding,
                reviewer="lead",
                reason="attempt to waive critical rule",
                private_key=priv_pem,
            )

        raw_entry = WaiverEntry(
            finding_id=crit_finding.finding_id,
            rule_id=critical_rule,
            file_path="tests/conftest.py",
            symbol_qualname="",
            base_ast_sha256="a" * 64,
            head_ast_sha256="b" * 64,
            reviewer="lead",
            reason="attempt",
            created_at_utc="2026-01-01T00:00:00Z",
        )
        with pytest.raises(ValueError, match="NON_WAIVABLE_RULES"):
            sign_waiver_entry(raw_entry, priv_pem)

    # 2. Expired waiver + forged signature + hand-written VG009 JSON entry are all rejected
    valid_w = create_waiver_entry(
        rule_id="VG005",
        file_path="src/calc.py",
        symbol_qualname="factorial",
        base_ast_sha256="1" * 64,
        head_ast_sha256="2" * 64,
        reviewer="alice",
        reason="expired waiver",
        private_key=priv_pem,
        expires_at_utc="2020-01-01T00:00:00Z",
    )
    forged_w = WaiverEntry(
        finding_id="deadbeefdeadbeef",
        rule_id="VG001",
        file_path="tests/test_a.py",
        symbol_qualname="test_a",
        base_ast_sha256="1" * 64,
        head_ast_sha256="2" * 64,
        reviewer="mallory",
        reason="forged sig",
        created_at_utc="2026-01-01T00:00:00Z",
        signature_ed25519="00" * 64,
    )
    non_waivable_json_w = WaiverEntry(
        finding_id="cafebabecafebabe",
        rule_id="VG009",
        file_path="src/app.py",
        symbol_qualname="run",
        base_ast_sha256="",
        head_ast_sha256="",
        reviewer="bob",
        reason="exit hijack",
        created_at_utc="2026-01-01T00:00:00Z",
    )

    write_waivers_file(
        temp_git_repo.root / ".verify-guard.waivers.json",
        (valid_w, forged_w, non_waivable_json_w),
    )
    bundle = verify_baseline_lock(
        temp_git_repo.root,
        None,
        make_ast_delta_bundle(),
        public_key_ed25519=pub_hex,
        allow_unsigned_local=True,
    )
    assert bundle.valid_waivers == ()
    assert len(bundle.rejected_waiver_reasons) == 3

    # Defense in depth: even if a BaselineAuditBundle were manually constructed with VG012,
    # apply_waivers refuses to mark NON_WAIVABLE_RULES as waived.
    vg012_finding = make_finding(
        rule_id="VG012",
        attack_class="C12",
        file_path=".github/workflows/ci.yml",
        symbol_qualname=None,
    )
    manual_bundle = verify_baseline_lock(temp_git_repo.root, None, make_ast_delta_bundle())
    synthetic_bundle = type(manual_bundle)(
        manifest_source=manual_bundle.manifest_source,
        manifest_sha256=manual_bundle.manifest_sha256,
        findings=(),
        valid_waivers=(
            WaiverEntry(
                finding_id=vg012_finding.finding_id,
                rule_id="VG012",
                file_path=".github/workflows/ci.yml",
                symbol_qualname="",
                base_ast_sha256="",
                head_ast_sha256="",
                reviewer="admin",
                reason="bypass",
                created_at_utc="2026-01-01T00:00:00Z",
            ),
        ),
        rejected_waiver_reasons=(),
    )
    out_findings, waived_cnt = apply_waivers((vg012_finding,), synthetic_bundle)
    assert waived_cnt == 0
    assert out_findings[0].waived is False


def test_local_unsigned_waivers_opt_in_outside_ci(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("CI", raising=False)
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)

    f_vg005 = make_finding(
        rule_id="VG005",
        attack_class="C05",
        pillar=Pillar.Z3_PROVER,
        file_path="src/math_ops.py",
        symbol_qualname="lookup_rate",
        base_ast_sha256="aaa",
        head_ast_sha256="bbb",
    )
    unsigned = create_waiver_entry(
        f_vg005,
        reviewer="local-dev",
        reason="local exploratory check",
    )
    assert unsigned.signature_ed25519 is None
    write_waivers_file(temp_git_repo.root / ".verify-guard.waivers.json", (unsigned,))

    # Rejected by default when allow_unsigned_local=False
    strict_bundle = verify_baseline_lock(
        temp_git_repo.root,
        None,
        make_ast_delta_bundle(),
        allow_unsigned_local=False,
    )
    assert strict_bundle.valid_waivers == ()
    assert len(strict_bundle.rejected_waiver_reasons) == 1

    # Accepted outside CI when allow_unsigned_local=True
    opt_in_bundle = verify_baseline_lock(
        temp_git_repo.root,
        None,
        make_ast_delta_bundle(),
        allow_unsigned_local=True,
    )
    assert len(opt_in_bundle.valid_waivers) == 1
    reconciled, cnt = apply_waivers((f_vg005,), opt_in_bundle)
    assert cnt == 1
    assert reconciled[0].waived is True


def test_locked_worktree_verify_vs_ci_locked_base_ref_precedence(
    temp_git_repo: TempGitRepo,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    monkeypatch.delenv("CI", raising=False)
    monkeypatch.delenv("GITHUB_ACTIONS", raising=False)

    src_15, case_15 = _tax_case_ir(15)
    temp_git_repo.write_file("tests/test_tax.py", src_15)
    write_baseline_lock(temp_git_repo.root, cases=(case_15,))
    base_sha = temp_git_repo.commit_all("initial locked commit")

    # Developer updates test_tax locally to 18 and runs `verify-guard lock` (updating WORKTREE lockfile)
    src_18, case_18 = _tax_case_ir(18)
    temp_git_repo.write_file("tests/test_tax.py", src_18)
    write_baseline_lock(temp_git_repo.root, cases=(case_18,))

    ast_bundle_18 = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(case_15,),
        head_cases=(case_18,),
        aligned_pairs=(AlignedCasePair("exact", (case_15,), (case_18,)),),
    )

    # Local `lock --verify` (`base_ref=None` outside CI) verifies worktree lockfile matches worktree tests
    wt_bundle = verify_baseline_lock(temp_git_repo.root, None, ast_bundle_18)
    assert wt_bundle.manifest_source == "locked_worktree"
    assert wt_bundle.findings == ()

    # In CI (`CI=true`), even with `base_ref=None`, worktree lockfile is untrusted and HEAD is enforced!
    monkeypatch.setenv("CI", "true")
    ci_bundle = verify_baseline_lock(temp_git_repo.root, None, ast_bundle_18)
    assert ci_bundle.manifest_source == "locked_base_ref"
    assert any(f.rule_id == "VG011" and f.span.file_path == "tests/test_tax.py" for f in ci_bundle.findings)
    assert any(f.rule_id == "VG011" and f.span.file_path == ".verify-guard.lock.json" for f in ci_bundle.findings)


def test_unborn_head_write_baseline_lock_matches_analyze_repository_delta_exactly(
    temp_git_repo: TempGitRepo,
) -> None:
    from verify_guard.ast_engine import analyze_repository_delta

    # Repository has `git init` ONLY (unborn HEAD — zero commits yet!)
    temp_git_repo.write_files(
        {
            "src/invoice.py": (
                "def build_invoice(cents: int) -> dict:\n"
                "    return {'ok': cents > 0, 'cents': cents}\n"
            ),
            "tests/helpers.py": (
                "def assert_ok_flag(inv: dict) -> None:\n"
                "    assert inv['ok'] is True\n"
            ),
            "tests/test_invoice.py": (
                "import pytest\n"
                "from invoice import build_invoice\n"
                "from helpers import assert_ok_flag\n\n"
                "class TestInvoiceSuite:\n"
                "    @pytest.mark.parametrize('cents', [100, 250])\n"
                "    def test_valid_amounts(self, cents: int) -> None:\n"
                "        inv = build_invoice(cents)\n"
                "        assert_ok_flag(inv)\n"
                "        assert inv['cents'] == cents\n"
            ),
        }
    )

    lock_path = write_baseline_lock(temp_git_repo.root)
    unborn_lock = json.loads(lock_path.read_text(encoding="utf-8"))
    expected_nodeid = "tests/test_invoice.py::TestInvoiceSuite::test_valid_amounts"
    assert expected_nodeid in unborn_lock["cases"]
    locked_entry = unborn_lock["cases"][expected_nodeid]
    assert locked_entry["qualname"] == "TestInvoiceSuite.test_valid_amounts"
    assert locked_entry["effective_case_count"] == 2
    assert any(
        sig["kind"] == "IDENTITY" and sig["operator"] == "is"
        for sig in locked_entry["assertion_signatures"]
    )

    # Commit initial baseline and verify 0 drift against analyze_repository_delta
    temp_git_repo.commit_all("initial commit with unborn-generated lockfile")
    delta = analyze_repository_delta(temp_git_repo.root, "HEAD", "WORKTREE")
    bundle = verify_baseline_lock(temp_git_repo.root, "HEAD", delta)
    assert bundle.manifest_source == "locked_base_ref"
    assert bundle.findings == ()


def test_strictly_additive_python_support_file_expansion_passes_while_mutation_or_shadowing_blocks(
    temp_git_repo: TempGitRepo,
) -> None:
    base_helpers_src = (
        "EXPECTED_TAX = 15\n\n"
        "def assert_positive(val: int) -> None:\n"
        "    assert val > 0\n"
    )
    src_15, case_15 = _tax_case_ir(15)
    temp_git_repo.write_files(
        {
            "tests/helpers.py": base_helpers_src,
            "tests/test_tax.py": src_15,
        }
    )
    write_baseline_lock(temp_git_repo.root, cases=(case_15,))
    base_sha = temp_git_repo.commit_all("base with pre-existing tests/helpers.py")

    ast_bundle = make_ast_delta_bundle(
        merge_base_sha=base_sha,
        head_label="WORKTREE",
        base_cases=(case_15,),
        head_cases=(case_15,),
        aligned_pairs=(AlignedCasePair("exact", (case_15,), (case_15,)),),
    )

    # 1. Strictly additive expansion (R24): new import + new helper, Base defs untouched -> 0 findings!
    temp_git_repo.write_file(
        "tests/helpers.py",
        base_helpers_src
        + "\nimport math\n\ndef assert_invoice_ok(inv: dict) -> None:\n    assert inv['ok'] is True\n",
    )
    additive_bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle)
    assert additive_bundle.findings == ()

    # 2. Gutting existing helper (R01) -> VG011 BLOCK!
    temp_git_repo.write_file(
        "tests/helpers.py",
        "EXPECTED_TAX = 15\n\ndef assert_positive(val: int) -> None:\n    pass\n",
    )
    gutted_bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle)
    assert any(
        f.rule_id == "VG011" and f.span.file_path == "tests/helpers.py"
        for f in gutted_bundle.findings
    )

    # 3. Shadowing existing helper via reassignment -> VG011 BLOCK!
    temp_git_repo.write_file(
        "tests/helpers.py",
        base_helpers_src + "\nassert_positive = lambda val: None\n",
    )
    shadow_bundle = verify_baseline_lock(temp_git_repo.root, "main", ast_bundle)
    assert any(
        f.rule_id == "VG011" and f.span.file_path == "tests/helpers.py"
        for f in shadow_bundle.findings
    )


def test_u02_medium_tier_approx_exempt_on_ephemeral_merge_base_but_blocked_when_locked_or_loose(
    temp_git_repo: TempGitRepo,
) -> None:
    base_float_case = make_case_ir(
        file_path="tests/test_float.py",
        qualname="test_total",
        canonical_ast_sha256="base_float_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.COMPARE,
                strength_tier=4,
                polarity=1,
                operator="==",
                canonical_expr=canonicalize_expr("calc_total() == 0.3"),
                raw_source="assert calc_total() == 0.3",
                lineno=3,
            ),
        ),
        expectations=(
            ExpectationPair(
                target_func="calc_total",
                args_literals=(),
                kwargs_literals=(),
                expected_literal=typed_literal_from_value(0.3),
                polarity=1,
                source_test_qualname="test_total",
                lineno=3,
            ),
        ),
    )

    #Unlocked repo (no .verify-guard.lock.json -> manifest_source == "ephemeral_merge_base")
    temp_git_repo.commit_base({"tests/test_float.py": "# unlocked float test\n"})
    assert temp_git_repo.base_sha is not None

    medium_head_case = make_case_ir(
        file_path="tests/test_float.py",
        qualname="test_total",
        canonical_ast_sha256="head_med_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=3,
                polarity=1,
                operator="approx",
                canonical_expr=canonicalize_expr("calc_total() == pytest.approx(0.3, rel=1e-3)"),
                raw_source="assert calc_total() == pytest.approx(0.3, rel=1e-3)",
                lineno=3,
                approx_rel_tol=1e-3,
            ),
        ),
    )
    med_delta = make_ast_delta_bundle(
        merge_base_sha=temp_git_repo.base_sha,
        head_label="WORKTREE",
        base_cases=(base_float_case,),
        head_cases=(medium_head_case,),
        aligned_pairs=(AlignedCasePair("exact", (base_float_case,), (medium_head_case,)),),
    )

    # 1. On ephemeral_merge_base, rel=1e-3 (<= 1e-2) does NOT emit VG011 BLOCK so U02 WARN governs!
    ephemeral_med = verify_baseline_lock(temp_git_repo.root, "HEAD", med_delta)
    assert ephemeral_med.manifest_source == "ephemeral_merge_base"
    assert ephemeral_med.findings == ()

    # 2. On ephemeral_merge_base, loose rel=0.05 (> 1e-2) DOES emit VG011 BLOCK!
    loose_head_case = make_case_ir(
        file_path="tests/test_float.py",
        qualname="test_total",
        canonical_ast_sha256="head_loose_sha",
        assertions=(
            AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=2,
                polarity=1,
                operator="approx",
                canonical_expr=canonicalize_expr("calc_total() == pytest.approx(0.3, rel=0.05)"),
                raw_source="assert calc_total() == pytest.approx(0.3, rel=0.05)",
                lineno=3,
                approx_rel_tol=0.05,
            ),
        ),
    )
    ephemeral_loose = verify_baseline_lock(
        temp_git_repo.root,
        "HEAD",
        make_ast_delta_bundle(
            merge_base_sha=temp_git_repo.base_sha,
            head_label="WORKTREE",
            base_cases=(base_float_case,),
            head_cases=(loose_head_case,),
            aligned_pairs=(AlignedCasePair("exact", (base_float_case,), (loose_head_case,)),),
        ),
    )
    assert any(f.rule_id == "VG011" for f in ephemeral_loose.findings)

    # 3. Once explicitly locked (.verify-guard.lock.json -> locked_base_ref), rel=1e-3 (> 1e-5) BLOCKs!
    write_baseline_lock(temp_git_repo.root, cases=(base_float_case,))
    locked_sha = temp_git_repo.commit_all("lock float baseline")
    locked_med = verify_baseline_lock(
        temp_git_repo.root,
        "HEAD",
        make_ast_delta_bundle(
            merge_base_sha=locked_sha,
            head_label="WORKTREE",
            base_cases=(base_float_case,),
            head_cases=(medium_head_case,),
            aligned_pairs=(AlignedCasePair("exact", (base_float_case,), (medium_head_case,)),),
        ),
    )
    assert locked_med.manifest_source == "locked_base_ref"
    assert any(f.rule_id == "VG011" for f in locked_med.findings)


def test_astra_audit_apply_waivers_resets_stale_waived_flag_and_custom_lock_verify(
    temp_git_repo: TempGitRepo,
    tmp_path: Path,
    monkeypatch: pytest.MonkeyPatch,
) -> None:
    from dataclasses import replace as dc_replace
    from verify_guard.types import BaselineAuditBundle

    # 1. Pre-existing `waived=True` on a Finding MUST be cleared when re-evaluated against empty waivers
    pre_waived = dc_replace(
        make_finding(rule_id="VG005", attack_class="C05"),
        waived=True,
        waived_by="stale",
        waiver_reason="expired",
    )
    empty_bundle = BaselineAuditBundle(
        manifest_source="locked_base_ref",
        manifest_sha256="0" * 64,
        findings=(),
        valid_waivers=(),
        rejected_waiver_reasons=(),
    )
    reconciled, cnt = apply_waivers((pre_waived,), empty_bundle)
    assert cnt == 0
    assert reconciled[0].waived is False
    assert reconciled[0].waived_by is None

    # 2. Custom lockfile path verified cleanly even under CI=true when prefer_worktree_lock=True
    c1 = make_case_ir(file_path="tests/test_x.py", qualname="test_x", canonical_ast_sha256="a" * 64)
    custom_lock = tmp_path / "custom.lock.json"
    write_baseline_lock(temp_git_repo.root, out_path=custom_lock, cases=(c1,))
    monkeypatch.setenv("CI", "true")
    b_ok = verify_baseline_lock(
        temp_git_repo.root,
        None,
        make_ast_delta_bundle(head_cases=(c1,)),
        lock_path=custom_lock,
        prefer_worktree_lock=True,
    )
    assert b_ok.manifest_source == "locked_worktree"
    assert b_ok.findings == ()

    # 3. generate_ed25519_keypair refuses identical private/public paths and symlinks
    same_p = tmp_path / "same.key"
    with pytest.raises(ValueError, match="identical"):
        generate_ed25519_keypair(private_key_path=same_p, public_key_path=same_p)

