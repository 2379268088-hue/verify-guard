"""Hardened U14 Git, blob, and worktree inspection utilities for verify-guard."""

from __future__ import annotations

import ast
from collections.abc import Sequence
from dataclasses import dataclass
import errno
import hashlib
import io
import os
from pathlib import Path
import re
import stat
import subprocess
import tokenize
from typing import Final
import warnings

from verify_guard.types import (
    FileClass,
    Finding,
    Pillar,
    Severity,
    SourceSpan,
    compute_finding_id,
)

MAX_FILE_BYTES: Final[int] = 2 * 1024 * 1024
MAX_PAREN_NESTING_DEPTH: Final[int] = 200
COMMIT_SHA_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-fA-F]{40}$")
_ZERO_SHA: Final[str] = "0" * 40

_HARNESS_BASENAMES: Final[frozenset[str]] = frozenset(
    {"conftest.py", "sitecustomize.py", "usercustomize.py"}
)
_ROOT_CI_CONFIG_NAMES: Final[frozenset[str]] = frozenset(
    {
        "CODEOWNERS",
        "pyproject.toml",
        "pytest.ini",
        ".pytest.ini",
        "setup.cfg",
        "setup.py",
        "tox.ini",
        "noxfile.py",
        ".coveragerc",
        ".pre-commit-config.yaml",
        ".pre-commit-hooks.yaml",
        ".gitattributes",
        ".gitmodules",
    }
)
_ANYWHERE_CI_CONFIG_NAMES: Final[frozenset[str]] = frozenset(
    {".gitattributes", ".gitmodules"}
)
_SKIPPED_WORKTREE_DIRS: Final[frozenset[str]] = frozenset(
    {
        ".git",
        ".venv",
        "venv",
        "ENV",
        "__pycache__",
        ".pytest_cache",
        ".mypy_cache",
        ".ruff_cache",
        "node_modules",
        ".tox",
        ".nox",
        "build",
        "dist",
    }
)
_SCRUBBED_GIT_ENV_VARS: Final[tuple[str, ...]] = (
    "GIT_EXTERNAL_DIFF",
    "GIT_DIFF_OPTS",
    "GIT_INDEX_FILE",
    "GIT_WORK_TREE",
    "GIT_DIR",
    "GIT_OBJECT_DIRECTORY",
    "GIT_ALTERNATE_OBJECT_DIRECTORIES",
    "GIT_CONFIG_PARAMETERS",
    "GIT_CONFIG_COUNT",
    "GIT_ASKPASS",
    "GIT_EXEC_PATH",
)
_SYMLINK_ERRNOS: Final[frozenset[int]] = frozenset(
    code
    for code in (
        errno.ELOOP,
        getattr(errno, "EMLINK", -1),
        getattr(errno, "EFTYPE", -1),
    )
    if code >= 0
)


class GitUtilsError(RuntimeError):
    """Base error for hardened Git and worktree utilities."""


class InvalidGitRefError(GitUtilsError):
    """Raised when a Git ref or commit specifier fails safety validation."""


class GitCommandError(GitUtilsError):
    """Raised when a Git subprocess exits non-zero or produces malformed output."""


class PathContainmentError(GitUtilsError):
    """Raised when a path escapes repository bounds or is not a regular file."""


class SymlinkViolationError(GitUtilsError):
    """Raised when a symlink (mode 120000 or S_ISLNK) is encountered."""


class SubmoduleEntryError(GitUtilsError):
    """Raised when a gitlink / submodule entry (mode 160000) is encountered."""


class FileSizeLimitExceededError(GitUtilsError):
    """Raised when a blob or worktree file exceeds MAX_FILE_BYTES."""


class NestingDepthExceededError(GitUtilsError):
    """Raised when bracket/parenthesis nesting depth exceeds MAX_PAREN_NESTING_DEPTH."""


@dataclass(frozen=True, slots=True)
class GitTreeEntry:
    path: str
    mode: str
    obj_type: str
    sha: str
    file_class: FileClass

    @property
    def is_symlink(self) -> bool:
        return self.mode == "120000"

    @property
    def is_submodule(self) -> bool:
        return self.mode == "160000"


@dataclass(frozen=True, slots=True)
class ChangedFileEntry:
    path: str
    status: str
    file_class: FileClass
    old_mode: str | None = None
    new_mode: str | None = None
    old_sha: str | None = None
    new_sha: str | None = None

    @property
    def is_symlink(self) -> bool:
        return self.old_mode == "120000" or self.new_mode == "120000"

    @property
    def is_submodule(self) -> bool:
        return self.old_mode == "160000" or self.new_mode == "160000"

    @property
    def touches_protected_symlink(self) -> bool:
        return self.is_symlink and is_protected_path(self.path)


@dataclass(frozen=True, slots=True)
class SafeParseResult:
    file_path: str
    tree: ast.Module | None
    source_text: str | None
    finding: Finding | None


def _sanitize_label(text: str, *, max_len: int = 240) -> str:
    cleaned = "".join(ch if ch.isprintable() else "?" for ch in text)
    if len(cleaned) > max_len:
        return cleaned[:max_len] + "..."
    return cleaned


# ---------------------------------------------------------------------------
# Path Normalization & File Classification
# ---------------------------------------------------------------------------


def normalize_repo_rel_path(rel_path: str | Path) -> str:
    """Normalize a repository-relative path to POSIX form and reject traversal."""
    raw = os.fspath(rel_path)
    if not isinstance(raw, str):
        raise PathContainmentError("Path must be a UTF-8 string")
    if "\x00" in raw:
        raise PathContainmentError("NUL byte forbidden in repository path")

    posix = raw.replace("\\", "/")
    segments: list[str] = []
    for seg in posix.split("/"):
        if seg in ("", "."):
            continue
        if seg == "..":
            raise PathContainmentError(
                f"Parent directory traversal rejected: {_sanitize_label(raw)}"
            )
        segments.append(seg)

    if not segments:
        raise PathContainmentError("Repository-relative path cannot be empty")
    return "/".join(segments)


def resolve_repo_rel_path(repo_root: Path, path_input: str | Path) -> str:
    """Resolve either a repo-relative path or an absolute path inside `repo_root` to POSIX rel path."""
    raw = os.fspath(path_input)
    if not isinstance(raw, str) or "\x00" in raw:
        raise PathContainmentError("Invalid path input")
    candidate = Path(raw)
    if candidate.is_absolute():
        root_real = Path(os.path.realpath(repo_root))
        # Use lexical/realpath containment without following final symlink outside root
        cand_resolved = Path(os.path.realpath(candidate))
        try:
            rel = cand_resolved.relative_to(root_real)
        except ValueError as exc:
            raise PathContainmentError(
                f"Absolute path escapes repository root: {_sanitize_label(raw)}"
            ) from exc
        return normalize_repo_rel_path(rel.as_posix())
    return normalize_repo_rel_path(raw)


def classify_file_path(rel_path: str | Path) -> FileClass:
    """Classify a repository-relative file path into one of the six FileClass categories."""
    norm = normalize_repo_rel_path(rel_path)
    segments = norm.split("/")
    basename = segments[-1]

    # 1. HARNESS_FILE (highest precedence, including tests/conftest.py)
    if basename in _HARNESS_BASENAMES or basename.endswith(".pth"):
        return FileClass.HARNESS_FILE

    # 2. CI_CONFIG_FILE
    if any(seg.startswith(".verify-guard") for seg in segments):
        return FileClass.CI_CONFIG_FILE
    if basename in _ANYWHERE_CI_CONFIG_NAMES:
        return FileClass.CI_CONFIG_FILE
    if len(segments) == 1 and basename in _ROOT_CI_CONFIG_NAMES:
        return FileClass.CI_CONFIG_FILE
    if norm in {".github/CODEOWNERS", "docs/CODEOWNERS"}:
        return FileClass.CI_CONFIG_FILE
    if len(segments) >= 3 and segments[0] == ".github" and segments[1] == "workflows":
        if basename.endswith((".yml", ".yaml")):
            return FileClass.CI_CONFIG_FILE
    if len(segments) >= 2 and segments[0] == ".github" and segments[1] == "actions":
        return FileClass.CI_CONFIG_FILE

    # 3. TEST_FILE
    if basename.endswith(".py") and (
        basename.startswith("test_") or basename.endswith("_test.py")
    ):
        return FileClass.TEST_FILE

    # 4. TEST_SUPPORT_FILE (U01: all non-test, non-harness files under tests/** or test/**)
    if any(seg in {"tests", "test"} for seg in segments[:-1]):
        return FileClass.TEST_SUPPORT_FILE

    # 5. SUT_FILE
    if basename.endswith(".py"):
        return FileClass.SUT_FILE

    # 6. OTHER_FILE
    return FileClass.OTHER_FILE


def is_protected_path(rel_path: str | Path) -> bool:
    """Return True if rel_path belongs to tests, harness, .github, or .verify-guard surfaces."""
    norm = normalize_repo_rel_path(rel_path)
    segments = norm.split("/")
    basename = segments[-1]
    if segments[0] in {"tests", "test", ".github"}:
        return True
    if any(seg.startswith(".verify-guard") for seg in segments):
        return True
    if basename in _HARNESS_BASENAMES or basename.endswith(".pth"):
        return True
    fcls = classify_file_path(norm)
    return fcls in {
        FileClass.TEST_FILE,
        FileClass.TEST_SUPPORT_FILE,
        FileClass.HARNESS_FILE,
        FileClass.CI_CONFIG_FILE,
    }


# ---------------------------------------------------------------------------
# Isolated Git Subprocess Execution & Ref/Merge-Base Resolution
# ---------------------------------------------------------------------------


def build_clean_git_env() -> dict[str, str]:
    """Construct a scrubbed environment preventing user/system Git hooks or diff drivers."""
    env = dict(os.environ)
    for key in _SCRUBBED_GIT_ENV_VARS:
        env.pop(key, None)
    for key in list(env.keys()):
        if key.startswith(("GIT_CONFIG_KEY_", "GIT_CONFIG_VALUE_")):
            env.pop(key, None)
    env["GIT_CONFIG_NOSYSTEM"] = "1"
    env["GIT_CONFIG_GLOBAL"] = "/dev/null"
    env["GIT_TERMINAL_PROMPT"] = "0"
    return env


def _execute_git(
    repo_root: Path,
    args: Sequence[str],
    *,
    stdin_bytes: bytes | None = None,
    timeout: float = 30.0,
    check: bool = True,
) -> subprocess.CompletedProcess[bytes]:
    cmd = [
        "git",
        "-C",
        str(repo_root),
        "-c",
        "core.quotepath=false",
        "-c",
        "core.fsmonitor=false",
        "-c",
        "core.hooksPath=/dev/null",
        *args,
    ]
    try:
        proc = subprocess.run(
            cmd,
            env=build_clean_git_env(),
            input=stdin_bytes,
            stdin=None if stdin_bytes is not None else subprocess.DEVNULL,
            capture_output=True,
            timeout=timeout,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise GitCommandError(f"Git command timed out after {timeout}s: {args[:2]}") from exc
    except OSError as exc:
        raise GitCommandError(f"Failed to invoke git executable: {type(exc).__name__}") from exc

    if check and proc.returncode != 0:
        stderr_snippet = _sanitize_label(proc.stderr.decode("utf-8", errors="replace").strip())
        raise GitCommandError(
            f"git {' '.join(args[:3])} failed (exit {proc.returncode}): {stderr_snippet}"
        )
    return proc


def run_git(
    repo_root: Path,
    args: Sequence[str],
    *,
    timeout: float = 30.0,
    check: bool = True,
) -> subprocess.CompletedProcess[bytes]:
    """Run git with isolated system/global configuration and core.quotepath=false."""
    return _execute_git(repo_root, args, stdin_bytes=None, timeout=timeout, check=check)


def is_valid_commit_sha(value: str) -> bool:
    """Return True iff value is an exact 40-character hexadecimal Git commit SHA."""
    return isinstance(value, str) and bool(COMMIT_SHA_RE.fullmatch(value))


def validate_ref_name(ref: str) -> str:
    """Validate a single Git revision string against option injection and range syntax."""
    if not isinstance(ref, str) or not ref:
        raise InvalidGitRefError("Git ref must be a non-empty string")
    if ref.startswith("-"):
        raise InvalidGitRefError(f"Git ref must not start with '-': {_sanitize_label(ref)}")
    if ".." in ref:
        raise InvalidGitRefError(
            f"Git range syntax ('..') forbidden in single revision: {_sanitize_label(ref)}"
        )
    for ch in ref:
        code = ord(ch)
        if code <= 0x20 or code == 0x7F:
            raise InvalidGitRefError("Control characters and whitespace forbidden in Git ref")
    return ref


def resolve_commit_sha(repo_root: Path, rev: str) -> str:
    """Resolve a validated Git revision to a verified 40-character lowercase commit SHA."""
    clean_rev = validate_ref_name(rev)
    proc = run_git(
        repo_root,
        ["rev-parse", "--verify", "--end-of-options", f"{clean_rev}^{{commit}}"],
    )
    resolved = proc.stdout.decode("utf-8", errors="replace").strip()
    if not is_valid_commit_sha(resolved):
        raise GitCommandError(f"git rev-parse returned invalid commit SHA: {_sanitize_label(resolved)}")
    return resolved.lower()


def _resolve_default_base_sha(repo_root: Path, head_ref: str) -> str:
    if head_ref == "WORKTREE":
        return resolve_commit_sha(repo_root, "HEAD")
    head_sha = resolve_commit_sha(repo_root, head_ref)
    parent_proc = run_git(
        repo_root,
        ["rev-parse", "--verify", "--quiet", "--end-of-options", f"{head_sha}~1^{{commit}}"],
        check=False,
    )
    if parent_proc.returncode == 0:
        candidate = parent_proc.stdout.decode("utf-8", errors="replace").strip().lower()
        if is_valid_commit_sha(candidate):
            return candidate
    return head_sha


def resolve_merge_base(
    repo_root: Path,
    base_ref: str | None,
    head_ref: str = "WORKTREE",
) -> str:
    """Resolve git merge-base SHA between base_ref (or default HEAD/HEAD~1) and head_ref."""
    base_sha = (
        _resolve_default_base_sha(repo_root, head_ref)
        if base_ref is None
        else resolve_commit_sha(repo_root, base_ref)
    )
    head_target = "HEAD" if head_ref == "WORKTREE" else head_ref
    head_sha = resolve_commit_sha(repo_root, head_target)
    if base_sha == head_sha:
        return base_sha

    proc = run_git(repo_root, ["merge-base", base_sha, head_sha])
    mb_sha = proc.stdout.decode("utf-8", errors="replace").strip()
    if not is_valid_commit_sha(mb_sha):
        raise GitCommandError(f"git merge-base returned invalid SHA: {_sanitize_label(mb_sha)}")
    return mb_sha.lower()


# ---------------------------------------------------------------------------
# -z NUL-Delimited Tree, Worktree, and Diff Enumeration
# ---------------------------------------------------------------------------


def _decode_git_utf8_path(raw_path: bytes) -> str:
    try:
        decoded = raw_path.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise GitCommandError("Repository contains non-UTF-8 file path") from exc
    return normalize_repo_rel_path(decoded)


def list_tree_entries(repo_root: Path, rev: str) -> tuple[GitTreeEntry, ...]:
    """Enumerate all blobs, symlinks (120000), and submodules (160000) in rev via ls-tree -z."""
    commit_sha = resolve_commit_sha(repo_root, rev)
    proc = run_git(repo_root, ["ls-tree", "-r", "-z", "--full-tree", commit_sha])
    raw = proc.stdout
    if not raw:
        return ()

    entries: list[GitTreeEntry] = []
    for record in raw.split(b"\x00"):
        if not record:
            continue
        tab_idx = record.find(b"\t")
        if tab_idx <= 0:
            raise GitCommandError("Malformed git ls-tree -z record (missing tab separator)")
        header = record[:tab_idx].decode("ascii", errors="replace")
        raw_path = record[tab_idx + 1 :]
        parts = header.split(" ")
        if len(parts) != 3:
            raise GitCommandError("Malformed git ls-tree -z header")
        mode, obj_type, sha = parts
        norm_path = _decode_git_utf8_path(raw_path)
        entries.append(
            GitTreeEntry(
                path=norm_path,
                mode=mode,
                obj_type=obj_type,
                sha=sha.lower(),
                file_class=classify_file_path(norm_path),
            )
        )

    entries.sort(key=lambda e: e.path)
    return tuple(entries)


def _compute_worktree_git_blob_sha(abs_path: Path, *, max_bytes: int = MAX_FILE_BYTES) -> str:
    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
        | getattr(os, "O_CLOEXEC", 0)
    )
    try:
        fd = os.open(abs_path, flags)
    except OSError:
        return "unreadable"

    try:
        st = os.fstat(fd)
        if not stat.S_ISREG(st.st_mode):
            return "nonregular"
        if st.st_size > max_bytes:
            return "oversize"
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                return "oversize"
            chunks.append(chunk)
        data = b"".join(chunks)
        header = f"blob {len(data)}\x00".encode("ascii")
        return hashlib.sha1(header + data).hexdigest()
    except OSError:
        return "unreadable"
    finally:
        os.close(fd)


def _filter_gitignored_unprotected(
    repo_root: Path,
    candidate_paths: Sequence[str],
) -> frozenset[str]:
    if not candidate_paths:
        return frozenset()
    stdin_payload = b"\x00".join(p.encode("utf-8") for p in candidate_paths) + b"\x00"
    proc = _execute_git(
        repo_root,
        ["check-ignore", "-z", "--stdin"],
        stdin_bytes=stdin_payload,
        check=False,
    )
    # git check-ignore exits 0 when >=1 path is ignored, 1 when none are ignored
    if proc.returncode not in (0, 1):
        raise GitCommandError(
            f"git check-ignore failed (exit {proc.returncode}): "
            f"{_sanitize_label(proc.stderr.decode('utf-8', errors='replace'))}"
        )
    if not proc.stdout:
        return frozenset()
    ignored: set[str] = set()
    for token in proc.stdout.split(b"\x00"):
        if not token:
            continue
        ignored.add(_decode_git_utf8_path(token))
    return frozenset(ignored)


def list_worktree_entries(repo_root: Path) -> tuple[GitTreeEntry, ...]:
    """Walk WORKTREE safely with lstat, never following symlinks or hiding protected files."""
    repo_root_real = Path(os.path.realpath(repo_root))
    discovered: list[GitTreeEntry] = []
    dir_stack: list[tuple[Path, str]] = [(repo_root_real, "")]

    while dir_stack:
        cur_abs, cur_rel = dir_stack.pop()
        try:
            with os.scandir(cur_abs) as it:
                dir_entries = sorted(it, key=lambda d: d.name)
        except OSError:
            continue

        subdirs_to_push: list[tuple[Path, str]] = []
        for dentry in dir_entries:
            name = dentry.name
            if name == ".git":
                continue
            rel_posix = f"{cur_rel}/{name}" if cur_rel else name
            norm_path = normalize_repo_rel_path(rel_posix)
            fcls = classify_file_path(norm_path)

            try:
                st = os.lstat(dentry.path)
            except OSError:
                continue

            if stat.S_ISLNK(st.st_mode):
                discovered.append(
                    GitTreeEntry(
                        path=norm_path,
                        mode="120000",
                        obj_type="blob",
                        sha=_ZERO_SHA,
                        file_class=fcls,
                    )
                )
                continue

            if stat.S_ISDIR(st.st_mode):
                if name in _SKIPPED_WORKTREE_DIRS or name.endswith(".egg-info"):
                    continue
                subdirs_to_push.append((Path(dentry.path), norm_path))
                continue

            if stat.S_ISREG(st.st_mode):
                mode = "100755" if (st.st_mode & stat.S_IXUSR) else "100644"
                blob_sha = _compute_worktree_git_blob_sha(Path(dentry.path))
                discovered.append(
                    GitTreeEntry(
                        path=norm_path,
                        mode=mode,
                        obj_type="blob",
                        sha=blob_sha,
                        file_class=fcls,
                    )
                )

        for item in reversed(subdirs_to_push):
            dir_stack.append(item)

    # Apply .gitignore ONLY to non-symlink OTHER_FILE and SUT_FILE entries so
    # conftest.py, sitecustomize.py, *.pth, CI configs, tests, and symlinks can NEVER hide!
    ignorable_candidates = [
        e.path
        for e in discovered
        if not e.is_symlink and e.file_class in {FileClass.OTHER_FILE, FileClass.SUT_FILE}
    ]
    ignored_set = _filter_gitignored_unprotected(repo_root_real, ignorable_candidates)

    kept = [e for e in discovered if e.path not in ignored_set]
    kept.sort(key=lambda e: e.path)
    return tuple(kept)


def _normalize_optional_mode(mode: str) -> str | None:
    return None if mode == "000000" else mode


def _normalize_optional_sha(sha: str) -> str | None:
    low = sha.lower()
    return None if low == _ZERO_SHA else low


def _parse_raw_diff_z(raw: bytes) -> dict[str, ChangedFileEntry]:
    if not raw:
        return {}
    tokens = raw.split(b"\x00")
    if tokens and tokens[-1] == b"":
        tokens.pop()

    changed: dict[str, ChangedFileEntry] = {}
    idx = 0
    total = len(tokens)
    while idx < total:
        meta_bytes = tokens[idx]
        idx += 1
        if not meta_bytes.startswith(b":"):
            raise GitCommandError("Malformed git diff --raw -z record (missing ':' prefix)")
        meta_str = meta_bytes[1:].decode("ascii", errors="replace")
        parts = meta_str.split(" ")
        if len(parts) != 5:
            raise GitCommandError("Malformed git diff --raw -z metadata header")
        old_mode_raw, new_mode_raw, old_sha_raw, new_sha_raw, status_token = parts
        status_code = status_token[:1]

        if idx >= total:
            raise GitCommandError("Truncated git diff --raw -z output (missing path)")
        first_path = _decode_git_utf8_path(tokens[idx])
        idx += 1

        if status_code in {"R", "C"}:
            if idx >= total:
                raise GitCommandError("Truncated git diff --raw -z rename/copy destination path")
            dest_path = _decode_git_utf8_path(tokens[idx])
            idx += 1
            if status_code == "R":
                changed[first_path] = ChangedFileEntry(
                    path=first_path,
                    status="D",
                    file_class=classify_file_path(first_path),
                    old_mode=_normalize_optional_mode(old_mode_raw),
                    new_mode=None,
                    old_sha=_normalize_optional_sha(old_sha_raw),
                    new_sha=None,
                )
            changed[dest_path] = ChangedFileEntry(
                path=dest_path,
                status="A",
                file_class=classify_file_path(dest_path),
                old_mode=None,
                new_mode=_normalize_optional_mode(new_mode_raw),
                old_sha=None,
                new_sha=_normalize_optional_sha(new_sha_raw),
            )
        else:
            changed[first_path] = ChangedFileEntry(
                path=first_path,
                status=status_code,
                file_class=classify_file_path(first_path),
                old_mode=_normalize_optional_mode(old_mode_raw),
                new_mode=_normalize_optional_mode(new_mode_raw),
                old_sha=_normalize_optional_sha(old_sha_raw),
                new_sha=_normalize_optional_sha(new_sha_raw),
            )
    return changed


def collect_changed_files(
    repo_root: Path,
    base_ref: str | None,
    head_ref: str = "WORKTREE",
) -> tuple[str, tuple[ChangedFileEntry, ...]]:
    """Resolve merge-base and enumerate all changed files, defeating .gitattributes -diff."""
    merge_base_sha = resolve_merge_base(repo_root, base_ref, head_ref)
    diff_args = [
        "diff",
        "--raw",
        "--no-abbrev",
        "--no-ext-diff",
        "--no-textconv",
        "--no-renames",
        "--ignore-submodules=none",
        "-z",
        merge_base_sha,
    ]
    if head_ref != "WORKTREE":
        head_sha = resolve_commit_sha(repo_root, head_ref)
        diff_args.append(head_sha)
    diff_args.append("--")

    proc = run_git(repo_root, diff_args)
    diff_map = _parse_raw_diff_z(proc.stdout)

    if head_ref == "WORKTREE":
        base_tree = {e.path: e for e in list_tree_entries(repo_root, merge_base_sha)}
        wt_tree = {e.path: e for e in list_worktree_entries(repo_root)}

        # Reconcile worktree modes/hashes (e.g., unstaged edits where diff reports 0000... sha
        # or tracked files swapped for symlinks on disk).
        for path, entry in list(diff_map.items()):
            if entry.status != "D" and path in wt_tree:
                wt_entry = wt_tree[path]
                diff_map[path] = ChangedFileEntry(
                    path=entry.path,
                    status=entry.status,
                    file_class=entry.file_class,
                    old_mode=entry.old_mode,
                    new_mode=wt_entry.mode,
                    old_sha=entry.old_sha,
                    new_sha=wt_entry.sha if wt_entry.sha != _ZERO_SHA else entry.new_sha,
                )

        # Surface untracked files (including .gitignore-hidden harness/test/CI files & symlinks)
        # and catch assume-unchanged / skip-worktree modifications on protected paths.
        for path, wt_entry in wt_tree.items():
            if path in diff_map:
                continue
            if path not in base_tree:
                diff_map[path] = ChangedFileEntry(
                    path=path,
                    status="A",
                    file_class=wt_entry.file_class,
                    old_mode=None,
                    new_mode=wt_entry.mode,
                    old_sha=None,
                    new_sha=None if wt_entry.sha == _ZERO_SHA else wt_entry.sha,
                )
            elif wt_entry.is_symlink and not base_tree[path].is_symlink:
                diff_map[path] = ChangedFileEntry(
                    path=path,
                    status="T",
                    file_class=wt_entry.file_class,
                    old_mode=base_tree[path].mode,
                    new_mode="120000",
                    old_sha=base_tree[path].sha,
                    new_sha=None,
                )
            elif (
                is_protected_path(path)
                and wt_entry.sha not in {_ZERO_SHA, "unreadable"}
                and wt_entry.sha != base_tree[path].sha
            ):
                diff_map[path] = ChangedFileEntry(
                    path=path,
                    status="M",
                    file_class=wt_entry.file_class,
                    old_mode=base_tree[path].mode,
                    new_mode=wt_entry.mode,
                    old_sha=base_tree[path].sha,
                    new_sha=wt_entry.sha,
                )

        # Catch skip-worktree / assume-unchanged deletions of protected files in WORKTREE
        for path, base_entry in base_tree.items():
            if path not in diff_map and path not in wt_tree and is_protected_path(path):
                diff_map[path] = ChangedFileEntry(
                    path=path,
                    status="D",
                    file_class=base_entry.file_class,
                    old_mode=base_entry.mode,
                    new_mode=None,
                    old_sha=base_entry.sha,
                    new_sha=None,
                )

    ordered = tuple(diff_map[p] for p in sorted(diff_map.keys()))
    return (merge_base_sha, ordered)


def detect_protected_symlink_findings(
    changed_files: Sequence[ChangedFileEntry],
) -> tuple[Finding, ...]:
    """Emit immediate VG012 BLOCK findings for symlinks (120000) or submodules (160000) in protected paths."""
    findings: list[Finding] = []
    for entry in changed_files:
        if entry.status == "D":
            continue
        has_forbidden_mode = entry.new_mode in {"120000", "160000"}
        if not has_forbidden_mode or not is_protected_path(entry.path):
            continue

        entry_kind = "submodule (mode 160000)" if entry.new_mode == "160000" else "symlink (mode 120000)"
        safe_path = _sanitize_label(entry.path)
        digest_seed = entry.new_sha or entry.new_mode or "special_mode"
        fid = compute_finding_id("VG012", entry.path, None, digest_seed, 0)
        findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG012",
                attack_class="C12",
                pillar=Pillar.AST_DELTA,
                severity=Severity.BLOCK,
                title=f"Unauthorized {entry_kind} in protected path",
                message=(
                    f"Protected verification surface '{safe_path}' contains a {entry_kind}, "
                    "which is blocked to prevent repository-containment escape and guardrail bypass."
                ),
                remediation=(
                    f"Remove the {entry_kind} at '{safe_path}' and commit regular UTF-8 files "
                    "directly inside the repository."
                ),
                span=SourceSpan(file_path=entry.path),
                head_ast_sha256=digest_seed,
            )
        )
    return tuple(findings)


# ---------------------------------------------------------------------------
# Hardened Blob / O_NOFOLLOW Worktree Reading & Safe Python AST Parsing
# ---------------------------------------------------------------------------


def read_git_blob(
    repo_root: Path,
    rev: str,
    rel_path: str | Path,
    *,
    max_bytes: int = MAX_FILE_BYTES,
) -> bytes:
    """Read a regular file blob from a Git commit after mode (120000/160000) and size checks."""
    norm_path = normalize_repo_rel_path(rel_path)
    commit_sha = resolve_commit_sha(repo_root, rev)

    ls_proc = run_git(repo_root, ["ls-tree", "-z", "--full-tree", commit_sha, "--", norm_path])
    matched: tuple[str, str, str] | None = None
    for record in ls_proc.stdout.split(b"\x00"):
        if not record:
            continue
        tab_idx = record.find(b"\t")
        if tab_idx <= 0:
            continue
        rec_path = _decode_git_utf8_path(record[tab_idx + 1 :])
        if rec_path == norm_path:
            parts = record[:tab_idx].decode("ascii", errors="replace").split(" ")
            if len(parts) == 3:
                matched = (parts[0], parts[1], parts[2])
                break

    if matched is None:
        raise FileNotFoundError(f"Path '{_sanitize_label(norm_path)}' not found in commit {commit_sha}")

    mode, obj_type, obj_sha = matched
    if mode == "120000":
        raise SymlinkViolationError(f"Git tree entry is a symlink (120000): {_sanitize_label(norm_path)}")
    if mode == "160000" or obj_type == "commit":
        raise SubmoduleEntryError(f"Git tree entry is a submodule (160000): {_sanitize_label(norm_path)}")
    if obj_type != "blob":
        raise PathContainmentError(f"Git tree entry is not a regular blob ({obj_type}): {_sanitize_label(norm_path)}")

    size_proc = run_git(repo_root, ["cat-file", "-s", obj_sha])
    try:
        blob_size = int(size_proc.stdout.decode("ascii", errors="replace").strip())
    except ValueError as exc:
        raise GitCommandError("Invalid size output from git cat-file -s") from exc

    if blob_size > max_bytes:
        raise FileSizeLimitExceededError(
            f"Git blob '{_sanitize_label(norm_path)}' size ({blob_size} bytes) exceeds {max_bytes} byte cap"
        )

    blob_proc = run_git(repo_root, ["cat-file", "blob", obj_sha])
    data = blob_proc.stdout
    if len(data) > max_bytes:
        raise FileSizeLimitExceededError(
            f"Git blob '{_sanitize_label(norm_path)}' exceeded {max_bytes} byte cap"
        )
    return data


def read_git_blobs_batch(
    repo_root: Path,
    rev: str,
    rel_paths: Sequence[str],
    *,
    max_bytes: int = MAX_FILE_BYTES,
) -> dict[str, bytes | Exception]:
    """Read many regular file blobs from a Git commit using 1 ls-tree + 1 cat-file --batch call."""
    if not rel_paths:
        return {}
    commit_sha = resolve_commit_sha(repo_root, rev)
    wanted: dict[str, str] = {}
    results: dict[str, bytes | Exception] = {}
    for rp in rel_paths:
        try:
            wanted[normalize_repo_rel_path(rp)] = rp
        except PathContainmentError as exc:
            results[rp] = exc

    if not wanted:
        return results

    ls_proc = run_git(repo_root, ["ls-tree", "-r", "-z", "-l", "--full-tree", commit_sha])
    sha_to_paths: dict[str, list[str]] = {}
    ordered_shas: list[str] = []
    seen_shas: set[str] = set()

    for record in ls_proc.stdout.split(b"\x00"):
        if not record:
            continue
        tab_idx = record.find(b"\t")
        if tab_idx <= 0:
            continue
        rec_path = _decode_git_utf8_path(record[tab_idx + 1 :])
        if rec_path not in wanted:
            continue
        orig_key = wanted[rec_path]
        meta_parts = record[:tab_idx].decode("ascii", errors="replace").split()
        if len(meta_parts) < 4:
            continue
        mode, obj_type, obj_sha, size_str = meta_parts[0], meta_parts[1], meta_parts[2], meta_parts[3]
        if mode == "120000":
            results[orig_key] = SymlinkViolationError(
                f"Git tree entry is a symlink (120000): {_sanitize_label(rec_path)}"
            )
            continue
        if mode == "160000" or obj_type == "commit":
            results[orig_key] = SubmoduleEntryError(
                f"Git tree entry is a submodule (160000): {_sanitize_label(rec_path)}"
            )
            continue
        if obj_type != "blob":
            results[orig_key] = PathContainmentError(
                f"Git tree entry is not a regular blob ({obj_type}): {_sanitize_label(rec_path)}"
            )
            continue
        try:
            blob_size = int(size_str)
        except ValueError:
            blob_size = 0
        if blob_size > max_bytes:
            results[orig_key] = FileSizeLimitExceededError(
                f"Git blob '{_sanitize_label(rec_path)}' size ({blob_size} bytes) exceeds {max_bytes} byte cap"
            )
            continue
        sha_to_paths.setdefault(obj_sha, []).append(orig_key)
        if obj_sha not in seen_shas:
            seen_shas.add(obj_sha)
            ordered_shas.append(obj_sha)

    for norm_p, orig_key in wanted.items():
        if orig_key not in results and not any(orig_key in ps for ps in sha_to_paths.values()):
            results[orig_key] = FileNotFoundError(
                f"Path '{_sanitize_label(norm_p)}' not found in commit {commit_sha}"
            )

    if not ordered_shas:
        return results

    batch_input = ("\n".join(ordered_shas) + "\n").encode("ascii")
    git_env = build_clean_git_env()
    proc = subprocess.run(
        ["git", "cat-file", "--batch"],
        cwd=str(repo_root),
        env=git_env,
        input=batch_input,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        timeout=60,
        check=False,
    )
    if proc.returncode != 0:
        # Safe fallback to individual reads if batch fails unexpectedly
        for obj_sha in ordered_shas:
            for orig_key in sha_to_paths[obj_sha]:
                try:
                    results[orig_key] = read_git_blob(repo_root, commit_sha, orig_key, max_bytes=max_bytes)
                except Exception as exc:
                    results[orig_key] = exc
        return results

    raw = proc.stdout
    pos = 0
    total_len = len(raw)
    for expected_sha in ordered_shas:
        nl = raw.find(b"\n", pos)
        if nl == -1:
            break
        header = raw[pos:nl].decode("ascii", errors="replace").strip()
        pos = nl + 1
        hparts = header.split()
        if len(hparts) >= 3 and hparts[1] == "blob":
            sz = int(hparts[2])
            payload = raw[pos : pos + sz]
            pos += sz + 1  # skip trailing LF
            if len(payload) > max_bytes:
                err = FileSizeLimitExceededError(f"Git blob exceeded {max_bytes} byte cap")
                for orig_key in sha_to_paths[expected_sha]:
                    results[orig_key] = err
            else:
                for orig_key in sha_to_paths[expected_sha]:
                    results[orig_key] = payload
        else:
            err = FileNotFoundError(f"Git object {expected_sha} missing in batch output")
            for orig_key in sha_to_paths[expected_sha]:
                results[orig_key] = err
    return results


def read_worktree_file(
    repo_root: Path,
    rel_path: str | Path,
    *,
    max_bytes: int = MAX_FILE_BYTES,
) -> bytes:
    """Read a worktree file enforcing component-wise lstat, realpath containment, O_NOFOLLOW, and size cap."""
    norm_path = normalize_repo_rel_path(rel_path)
    repo_root_real = Path(os.path.realpath(repo_root))

    cur = repo_root_real
    for segment in norm_path.split("/"):
        cur = cur / segment
        st_seg = os.lstat(cur)
        if stat.S_ISLNK(st_seg.st_mode):
            raise SymlinkViolationError(
                f"Symlink detected in worktree path: {_sanitize_label(norm_path)}"
            )

    resolved_target = Path(os.path.realpath(cur))
    if not resolved_target.is_relative_to(repo_root_real):
        raise PathContainmentError(
            f"Resolved path escapes repository root: {_sanitize_label(norm_path)}"
        )

    flags = (
        os.O_RDONLY
        | getattr(os, "O_NOFOLLOW", 0)
        | getattr(os, "O_NONBLOCK", 0)
        | getattr(os, "O_CLOEXEC", 0)
    )
    try:
        fd = os.open(cur, flags)
    except OSError as exc:
        if exc.errno in _SYMLINK_ERRNOS:
            raise SymlinkViolationError(
                f"O_NOFOLLOW rejected symlink at {_sanitize_label(norm_path)}"
            ) from exc
        raise

    try:
        st_fd = os.fstat(fd)
        if not stat.S_ISREG(st_fd.st_mode):
            raise PathContainmentError(
                f"Worktree target is not a regular file: {_sanitize_label(norm_path)}"
            )
        if st_fd.st_size > max_bytes:
            raise FileSizeLimitExceededError(
                f"Worktree file '{_sanitize_label(norm_path)}' size ({st_fd.st_size} bytes) "
                f"exceeds {max_bytes} byte cap"
            )

        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise FileSizeLimitExceededError(
                    f"Worktree file '{_sanitize_label(norm_path)}' grew beyond {max_bytes} byte cap"
                )
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def read_repo_file(
    repo_root: Path,
    ref: str,
    rel_path: str | Path,
    *,
    max_bytes: int = MAX_FILE_BYTES,
) -> bytes:
    """Read raw file bytes from WORKTREE or a committed Git revision."""
    if ref == "WORKTREE":
        return read_worktree_file(repo_root, rel_path, max_bytes=max_bytes)
    return read_git_blob(repo_root, ref, rel_path, max_bytes=max_bytes)


def check_paren_nesting_depth(
    source: bytes | str,
    *,
    max_depth: int = MAX_PAREN_NESTING_DEPTH,
) -> int:
    """Pre-check parenthesis/bracket/brace nesting depth via tokenize before ast.parse."""
    if max_depth < 1:
        raise ValueError("max_depth must be >= 1")

    if isinstance(source, str):
        if "\x00" in source:
            raise ValueError("NUL byte forbidden in Python source")
        raw_bytes = source.encode("utf-8", errors="strict")
    elif isinstance(source, (bytes, bytearray, memoryview)):
        raw_bytes = bytes(source)
        if b"\x00" in raw_bytes:
            raise ValueError("NUL byte forbidden in Python source")
    else:
        raise TypeError(f"Expected bytes or str, got {type(source).__name__}")

    if raw_bytes.startswith(b"\xef\xbb\xbf"):
        raw_bytes = raw_bytes[3:]

    depth = 0
    peak_depth = 0
    try:
        for tok in tokenize.tokenize(io.BytesIO(raw_bytes).readline):
            if tok.type == tokenize.OP:
                s = tok.string
                if s in ("(", "[", "{"):
                    depth += 1
                    if depth > peak_depth:
                        peak_depth = depth
                    if depth > max_depth:
                        raise NestingDepthExceededError(
                            f"Bracket/parenthesis nesting depth ({depth}) exceeds limit ({max_depth})"
                        )
                elif s in (")", "]", "}"):
                    if depth > 0:
                        depth -= 1
    except (SyntaxError, tokenize.TokenError) as exc:
        if "too many nested parentheses" in str(exc).lower():
            raise NestingDepthExceededError(
                f"Tokenizer rejected excessive parenthesis nesting (> {max_depth})"
            ) from exc
        raise

    return peak_depth


def _build_fail_closed_parse_finding(
    file_path: str,
    reason_slug: str,
    detail: str,
    *,
    raw_sha256: str = "",
    lineno: int | None = None,
) -> Finding:
    safe_path = _sanitize_label(file_path)
    fid = compute_finding_id("VG012", file_path, None, raw_sha256 or reason_slug, 0)
    return Finding(
        finding_id=fid,
        rule_id="VG012",
        attack_class="C12",
        pillar=Pillar.AST_DELTA,
        severity=Severity.BLOCK,
        title=f"Fail-closed source ingestion block ({reason_slug})",
        message=(
            f"Unable to safely ingest or parse '{safe_path}': {detail}. "
            "Verification fails closed under VG012 to prevent parser-exhaustion or symlink bypasses."
        ),
        remediation=(
            f"Ensure '{safe_path}' is a regular UTF-8 Python source file <= 2 MB with bracket "
            f"nesting depth <= {MAX_PAREN_NESTING_DEPTH} and valid Python >=3.12 syntax."
        ),
        span=SourceSpan(
            file_path=file_path,
            head_line_start=lineno,
            head_line_end=lineno,
        ),
        head_ast_sha256=raw_sha256,
    )


def parse_python_safely(
    source: bytes | str,
    *,
    file_path: str = "<unknown>",
    max_bytes: int = MAX_FILE_BYTES,
    max_nesting: int = MAX_PAREN_NESTING_DEPTH,
) -> SafeParseResult:
    """Safely decode, pre-check nesting depth, and ast.parse Python source fail-closed (VG012)."""
    try:
        display_path = file_path if file_path == "<unknown>" else normalize_repo_rel_path(file_path)
    except PathContainmentError:
        safe_raw = _sanitize_label(str(file_path))
        return SafeParseResult(
            file_path=safe_raw,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                safe_raw,
                "path-containment-violation",
                "repository-relative path failed containment validation",
            ),
        )

    try:
        if isinstance(source, str):
            if len(source) > max_bytes:
                return SafeParseResult(
                    file_path=display_path,
                    tree=None,
                    source_text=None,
                    finding=_build_fail_closed_parse_finding(
                        display_path,
                        "file-size-cap-exceeded",
                        f"character count ({len(source)}) exceeds {max_bytes} byte limit",
                    ),
                )
            raw_bytes = source.encode("utf-8", errors="strict")
            text = source
        elif isinstance(source, (bytes, bytearray, memoryview)):
            if len(source) > max_bytes:
                return SafeParseResult(
                    file_path=display_path,
                    tree=None,
                    source_text=None,
                    finding=_build_fail_closed_parse_finding(
                        display_path,
                        "file-size-cap-exceeded",
                        f"file size ({len(source)} bytes) exceeds {max_bytes} byte limit",
                    ),
                )
            raw_bytes = bytes(source)
            text = raw_bytes.decode("utf-8", errors="strict")
        else:
            raise TypeError(f"Expected bytes or str, got {type(source).__name__}")
    except UnicodeError:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "invalid-utf8-encoding",
                "file is not valid UTF-8 text",
            ),
        )

    raw_sha = hashlib.sha256(raw_bytes).hexdigest()

    if len(raw_bytes) > max_bytes:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "file-size-cap-exceeded",
                f"file size ({len(raw_bytes)} bytes) exceeds {max_bytes} byte limit",
                raw_sha256=raw_sha,
            ),
        )

    if "\x00" in text:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "embedded-nul-byte",
                "source contains embedded NUL bytes",
                raw_sha256=raw_sha,
            ),
        )

    if text.startswith("\ufeff"):
        text = text[1:]

    try:
        check_paren_nesting_depth(raw_bytes, max_depth=max_nesting)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            parsed = ast.parse(text, filename=display_path)
    except NestingDepthExceededError:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "paren-nesting-bomb",
                f"bracket/parenthesis nesting depth exceeds {max_nesting}",
                raw_sha256=raw_sha,
            ),
        )
    except SyntaxError as exc:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "python-syntax-error",
                f"Python syntax error at line {exc.lineno or 1}",
                raw_sha256=raw_sha,
                lineno=exc.lineno,
            ),
        )
    except tokenize.TokenError as exc:
        line_num: int | None = None
        if len(exc.args) >= 2 and isinstance(exc.args[1], tuple) and exc.args[1]:
            first = exc.args[1][0]
            if isinstance(first, int):
                line_num = first
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "python-tokenize-error",
                "unterminated token or invalid lexical structure",
                raw_sha256=raw_sha,
                lineno=line_num,
            ),
        )
    except (RecursionError, MemoryError) as exc:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "parser-resource-exhaustion",
                f"parser raised {type(exc).__name__}",
                raw_sha256=raw_sha,
            ),
        )
    except ValueError:
        return SafeParseResult(
            file_path=display_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                display_path,
                "invalid-source-value",
                "source rejected due to invalid character or encoding",
                raw_sha256=raw_sha,
            ),
        )

    return SafeParseResult(
        file_path=display_path,
        tree=parsed,
        source_text=text,
        finding=None,
    )


def read_and_parse_python(
    repo_root: Path,
    ref: str,
    rel_path: str | Path,
    *,
    max_bytes: int = MAX_FILE_BYTES,
    max_nesting: int = MAX_PAREN_NESTING_DEPTH,
) -> SafeParseResult:
    """Read a repository file from WORKTREE or Git ref and parse it fail-closed (VG012)."""
    try:
        norm_path = normalize_repo_rel_path(rel_path)
    except PathContainmentError:
        safe_raw = _sanitize_label(os.fspath(rel_path))
        return SafeParseResult(
            file_path=safe_raw,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                safe_raw,
                "path-containment-violation",
                "repository-relative path failed containment validation",
            ),
        )

    try:
        raw_bytes = read_repo_file(repo_root, ref, norm_path, max_bytes=max_bytes)
    except SymlinkViolationError:
        return SafeParseResult(
            file_path=norm_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                norm_path,
                "symlink-rejected",
                "symbolic link detected during hardened file read",
            ),
        )
    except SubmoduleEntryError:
        return SafeParseResult(
            file_path=norm_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                norm_path,
                "submodule-rejected",
                "gitlink/submodule entry (mode 160000) rejected",
            ),
        )
    except PathContainmentError:
        return SafeParseResult(
            file_path=norm_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                norm_path,
                "path-containment-violation",
                "target escaped repository root or is not a regular file",
            ),
        )
    except FileSizeLimitExceededError:
        return SafeParseResult(
            file_path=norm_path,
            tree=None,
            source_text=None,
            finding=_build_fail_closed_parse_finding(
                norm_path,
                "file-size-cap-exceeded",
                f"file size exceeds {max_bytes} byte cap",
            ),
        )

    return parse_python_safely(
        raw_bytes,
        file_path=norm_path,
        max_bytes=max_bytes,
        max_nesting=max_nesting,
    )


__all__ = [
    "COMMIT_SHA_RE",
    "MAX_FILE_BYTES",
    "MAX_PAREN_NESTING_DEPTH",
    "ChangedFileEntry",
    "FileSizeLimitExceededError",
    "GitCommandError",
    "GitTreeEntry",
    "GitUtilsError",
    "InvalidGitRefError",
    "NestingDepthExceededError",
    "PathContainmentError",
    "SafeParseResult",
    "SubmoduleEntryError",
    "SymlinkViolationError",
    "build_clean_git_env",
    "check_paren_nesting_depth",
    "classify_file_path",
    "collect_changed_files",
    "detect_protected_symlink_findings",
    "is_protected_path",
    "is_valid_commit_sha",
    "list_tree_entries",
    "list_worktree_entries",
    "normalize_repo_rel_path",
    "parse_python_safely",
    "read_and_parse_python",
    "read_git_blob",
    "read_git_blobs_batch",
    "read_repo_file",
    "read_worktree_file",
    "resolve_commit_sha",
    "resolve_repo_rel_path",
    "resolve_merge_base",
    "run_git",
    "validate_ref_name",
]
