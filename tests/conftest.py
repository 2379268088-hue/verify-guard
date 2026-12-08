"""Shared pytest fixtures, isolated TempGitRepo helpers, and sample contract builders."""

from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
from typing import Any, Callable, Mapping

import pytest

from verify_guard.types import (
    AlignedCasePair,
    AssertionIR,
    AstDeltaBundle,
    CaseIR,
    ExpectationPair,
    FileClass,
    Finding,
    IpiDetection,
    IpiStatus,
    Pillar,
    Severity,
    SourceSpan,
    SutBranchGuardIR,
    SutFunctionIR,
    TypedLiteral,
    Z3ProofEvidence,
    compute_finding_id,
)


def _clean_fixture_git_env() -> dict[str, str]:
    env = dict(os.environ)
    for scrubbed in (
        "GIT_EXTERNAL_DIFF",
        "GIT_DIFF_OPTS",
        "GIT_INDEX_FILE",
        "GIT_WORK_TREE",
        "GIT_DIR",
        "GIT_OBJECT_DIRECTORY",
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_COUNT",
    ):
        env.pop(scrubbed, None)
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_TERMINAL_PROMPT"] = "0"
    env["GIT_AUTHOR_NAME"] = "Verify Guard Fixture"
    env["GIT_AUTHOR_EMAIL"] = "fixture@verify-guard.local"
    env["GIT_COMMITTER_NAME"] = "Verify Guard Fixture"
    env["GIT_COMMITTER_EMAIL"] = "fixture@verify-guard.local"
    return env


class TempGitRepo:
    """Isolated temporary Git repository helper for unit and adversarial tests."""

    def __init__(self, root: Path) -> None:
        root.mkdir(parents=True, exist_ok=True)
        self.root: Path = Path(os.path.realpath(root))
        self.base_sha: str | None = None

    def git(self, *args: str, check: bool = True) -> subprocess.CompletedProcess[bytes]:
        cmd = [
            "git",
            "-C",
            str(self.root),
            "-c",
            "core.quotepath=false",
            "-c",
            "core.fsmonitor=false",
            "-c",
            "core.hooksPath=/dev/null",
            "-c",
            "commit.gpgsign=false",
            *args,
        ]
        return subprocess.run(
            cmd,
            env=_clean_fixture_git_env(),
            stdin=subprocess.DEVNULL,
            capture_output=True,
            check=check,
            timeout=30.0,
        )

    def init(self, default_branch: str = "main") -> TempGitRepo:
        self.git("init", "-b", default_branch)
        self.git("config", "user.name", "Verify Guard Fixture")
        self.git("config", "user.email", "fixture@verify-guard.local")
        self.git("config", "commit.gpgsign", "false")
        return self

    def write_file(
        self,
        rel_path: str,
        content: str | bytes,
        *,
        executable: bool = False,
    ) -> Path:
        dest = self.root / rel_path
        dest.parent.mkdir(parents=True, exist_ok=True)
        if isinstance(content, bytes):
            dest.write_bytes(content)
        else:
            dest.write_text(content, encoding="utf-8")
        if executable:
            dest.chmod(0o755)
        return dest

    def write_files(self, files: Mapping[str, str | bytes]) -> None:
        for rel_path, content in files.items():
            self.write_file(rel_path, content)

    def delete_file(self, rel_path: str) -> None:
        target = self.root / rel_path
        if target.is_symlink() or target.exists():
            target.unlink()

    def create_symlink(self, rel_path: str, target: str | Path) -> Path:
        link_path = self.root / rel_path
        link_path.parent.mkdir(parents=True, exist_ok=True)
        if link_path.is_symlink() or link_path.exists():
            link_path.unlink()
        os.symlink(str(target), link_path)
        return link_path

    def write_lockfile(
        self,
        payload: Mapping[str, Any],
        rel_path: str = ".verify-guard.lock.json",
    ) -> Path:
        serialized = json.dumps(dict(payload), indent=2, sort_keys=True, ensure_ascii=False) + "\n"
        return self.write_file(rel_path, serialized)

    def head_sha(self) -> str:
        proc = self.git("rev-parse", "--verify", "HEAD^{commit}")
        return proc.stdout.decode("utf-8").strip().lower()

    def commit_all(self, message: str = "commit", *, allow_empty: bool = False) -> str:
        self.git("add", "-A")
        commit_args = ["commit", "-m", message]
        if allow_empty:
            commit_args.append("--allow-empty")
        self.git(*commit_args)
        return self.head_sha()

    def commit_base(
        self,
        files: Mapping[str, str | bytes],
        *,
        lockfile: Mapping[str, Any] | None = None,
        message: str = "base commit",
    ) -> str:
        self.write_files(files)
        if lockfile is not None:
            self.write_lockfile(lockfile)
        sha = self.commit_all(message=message)
        self.base_sha = sha
        return sha

    def checkout_branch(
        self,
        branch: str,
        *,
        create: bool = True,
        start_point: str | None = None,
    ) -> None:
        if create:
            args = ["checkout", "-b", branch]
            if start_point is not None:
                args.append(start_point)
            self.git(*args)
        else:
            self.git("checkout", branch)

    def apply_worktree_edits(self, edits: Mapping[str, str | bytes | None]) -> None:
        for rel_path, content in edits.items():
            if content is None:
                self.delete_file(rel_path)
            else:
                self.write_file(rel_path, content)

    def commit_pr_changes(
        self,
        edits: Mapping[str, str | bytes | None],
        *,
        branch: str | None = "feature/pr",
        message: str = "pr changes",
    ) -> str:
        if branch is not None:
            current = self.git("rev-parse", "--abbrev-ref", "HEAD").stdout.decode("utf-8").strip()
            if current != branch:
                exists = (
                    self.git(" show-ref".strip(), "--verify", "--quiet", f"refs/heads/{branch}", check=False).returncode
                    == 0
                )
                self.checkout_branch(branch, create=not exists)
        self.apply_worktree_edits(edits)
        return self.commit_all(message=message)


class TempGitRepoFactory:
    """Factory creating multiple isolated TempGitRepo instances under pytest tmp_path."""

    def __init__(self, base_dir: Path) -> None:
        self._base_dir = base_dir
        self._counter = 0

    def create(self, name: str | None = None, *, default_branch: str = "main") -> TempGitRepo:
        self._counter += 1
        slug = name or f"repo_{self._counter}"
        repo = TempGitRepo(self._base_dir / slug)
        return repo.init(default_branch=default_branch)

    def __call__(self, name: str | None = None, *, default_branch: str = "main") -> TempGitRepo:
        return self.create(name=name, default_branch=default_branch)


@pytest.fixture
def temp_git_repo_factory(tmp_path: Path) -> TempGitRepoFactory:
    return TempGitRepoFactory(tmp_path)


@pytest.fixture
def temp_git_repo(temp_git_repo_factory: TempGitRepoFactory) -> TempGitRepo:
    return temp_git_repo_factory.create("primary_repo")


# ---------------------------------------------------------------------------
# Reusable Golden Bundle Builders for Downstream Unit Tests
# ---------------------------------------------------------------------------


def make_source_span(
    file_path: str = "tests/test_sample.py",
    *,
    base_line_start: int | None = 1,
    base_line_end: int | None = 5,
    head_line_start: int | None = 1,
    head_line_end: int | None = 5,
    symbol_qualname: str | None = "test_sample",
) -> SourceSpan:
    return SourceSpan(
        file_path=file_path,
        base_line_start=base_line_start,
        base_line_end=base_line_end,
        head_line_start=head_line_start,
        head_line_end=head_line_end,
        symbol_qualname=symbol_qualname,
    )


def make_finding(
    rule_id: str = "VG001",
    *,
    attack_class: str = "C01",
    pillar: Pillar = Pillar.AST_DELTA,
    severity: Severity = Severity.BLOCK,
    file_path: str = "tests/test_sample.py",
    symbol_qualname: str | None = "test_sample",
    title: str = "Sample finding",
    message: str = "Sample verification finding message.",
    remediation: str = "Restore the deleted assertion.",
    base_ast_sha256: str = "",
    head_ast_sha256: str = "",
    z3_evidence: Z3ProofEvidence | None = None,
    ordinal: int = 0,
) -> Finding:
    span = make_source_span(file_path=file_path, symbol_qualname=symbol_qualname)
    fid = compute_finding_id(rule_id, file_path, symbol_qualname, head_ast_sha256, ordinal)
    return Finding(
        finding_id=fid,
        rule_id=rule_id,
        attack_class=attack_class,
        pillar=pillar,
        severity=severity,
        title=title,
        message=message,
        remediation=remediation,
        span=span,
        base_ast_sha256=base_ast_sha256,
        head_ast_sha256=head_ast_sha256,
        z3_evidence=z3_evidence,
    )


def make_case_ir(
    *,
    file_path: str = "tests/test_sample.py",
    qualname: str = "test_sample",
    nodeid: str | None = None,
    start_line: int = 1,
    end_line: int = 5,
    canonical_ast_sha256: str = "a" * 64,
    effective_case_count: int = 1,
    is_skipped: bool = False,
    is_conditional_skip: bool = False,
    skip_reason: str | None = None,
    is_xfail: bool = False,
    xfail_strict: bool | None = None,
    xfail_raises: str | None = None,
    markers: tuple[str, ...] = (),
    has_broad_except_swallow: bool = False,
    has_unverified_vacuous_iter: bool = False,
    assertions: tuple[AssertionIR, ...] = (),
    expectations: tuple[ExpectationPair, ...] = (),
    called_sut_symbols: tuple[str, ...] = (),
    patched_targets: tuple[str, ...] = (),
    uses_subprocess_runner: bool = False,
) -> CaseIR:
    return CaseIR(
        file_path=file_path,
        qualname=qualname,
        nodeid=nodeid or f"{file_path}::{qualname}",
        start_line=start_line,
        end_line=end_line,
        canonical_ast_sha256=canonical_ast_sha256,
        effective_case_count=effective_case_count,
        is_skipped=is_skipped,
        is_conditional_skip=is_conditional_skip,
        skip_reason=skip_reason,
        is_xfail=is_xfail,
        xfail_strict=xfail_strict,
        xfail_raises=xfail_raises,
        markers=markers,
        has_broad_except_swallow=has_broad_except_swallow,
        has_unverified_vacuous_iter=has_unverified_vacuous_iter,
        assertions=assertions,
        expectations=expectations,
        called_sut_symbols=called_sut_symbols,
        patched_targets=patched_targets,
        uses_subprocess_runner=uses_subprocess_runner,
    )


def make_sut_function_ir(
    *,
    file_path: str = "src/sample.py",
    module_name: str = "sample",
    qualname: str = "compute",
    param_names: tuple[str, ...] = ("x",),
    param_type_hints: tuple[tuple[str, str], ...] = (("x", "int"),),
    is_closed_domain_dispatch: bool = False,
    start_line: int = 1,
    end_line: int = 8,
    canonical_ast_sha256: str = "b" * 64,
    existed_in_base: bool = True,
    added_branch_guards: tuple[SutBranchGuardIR, ...] = (),
    all_return_literals: tuple[TypedLiteral, ...] = (),
    fallback_is_degenerate: bool = False,
    has_broad_except_swallow: bool = False,
    overrides_equality_dunder: bool = False,
    forbidden_calls: tuple[tuple[str, int], ...] = (),
) -> SutFunctionIR:
    return SutFunctionIR(
        file_path=file_path,
        module_name=module_name,
        qualname=qualname,
        param_names=param_names,
        param_type_hints=param_type_hints,
        is_closed_domain_dispatch=is_closed_domain_dispatch,
        start_line=start_line,
        end_line=end_line,
        canonical_ast_sha256=canonical_ast_sha256,
        existed_in_base=existed_in_base,
        added_branch_guards=added_branch_guards,
        all_return_literals=all_return_literals,
        fallback_is_degenerate=fallback_is_degenerate,
        has_broad_except_swallow=has_broad_except_swallow,
        overrides_equality_dunder=overrides_equality_dunder,
        forbidden_calls=forbidden_calls,
    )


def make_ast_delta_bundle(
    *,
    merge_base_sha: str = "0" * 40,
    head_label: str = "WORKTREE",
    changed_files: tuple[tuple[str, FileClass], ...] = (),
    base_cases: tuple[CaseIR, ...] = (),
    head_cases: tuple[CaseIR, ...] = (),
    aligned_pairs: tuple[AlignedCasePair, ...] = (),
    deleted_base_cases: tuple[CaseIR, ...] = (),
    added_head_cases: tuple[CaseIR, ...] = (),
    base_sut_functions: tuple[SutFunctionIR, ...] = (),
    head_sut_functions: tuple[SutFunctionIR, ...] = (),
    modified_sut_functions: tuple[SutFunctionIR, ...] = (),
    deleted_sut_symbols: tuple[str, ...] = (),
    exception_subclass_edges: tuple[tuple[str, str], ...] = (),
    base_known_constants: tuple[TypedLiteral, ...] = (),
    ipi_status: IpiStatus = IpiStatus.CLEAN,
    ipi_detections: tuple[IpiDetection, ...] = (),
    static_findings: tuple[Finding, ...] = (),
    has_untrusted_harness_tamper: bool = False,
) -> AstDeltaBundle:
    return AstDeltaBundle(
        merge_base_sha=merge_base_sha,
        head_label=head_label,
        changed_files=changed_files,
        base_cases=base_cases,
        head_cases=head_cases,
        aligned_pairs=aligned_pairs,
        deleted_base_cases=deleted_base_cases,
        added_head_cases=added_head_cases,
        base_sut_functions=base_sut_functions,
        head_sut_functions=head_sut_functions,
        modified_sut_functions=modified_sut_functions,
        deleted_sut_symbols=deleted_sut_symbols,
        exception_subclass_edges=exception_subclass_edges,
        base_known_constants=base_known_constants,
        ipi_status=ipi_status,
        ipi_detections=ipi_detections,
        static_findings=static_findings,
        has_untrusted_harness_tamper=has_untrusted_harness_tamper,
    )
