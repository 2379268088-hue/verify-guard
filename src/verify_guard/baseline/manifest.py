"""Immutable base_ref baseline lockfile verifier and Ed25519 waiver engine (Pillar 4)."""

from __future__ import annotations

import ast
import base64
import builtins
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import replace
import datetime as dt
import hashlib
import json
import math
import os
from pathlib import Path
import tempfile
import tomllib
from typing import Any, Final

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
    Ed25519PublicKey,
)

from verify_guard.ast_canonical import (
    AstBoundExceededError,
    canonical_ast_sha256,
    canonicalize_expr,
    extract_typed_literal,
    typed_literal_to_python,
)
from verify_guard.git_utils import (
    GitTreeEntry,
    GitUtilsError,
    PathContainmentError,
    classify_file_path,
    is_valid_commit_sha,
    list_tree_entries,
    list_worktree_entries,
    normalize_repo_rel_path,
    parse_python_safely,
    read_git_blob,
    read_repo_file,
    read_worktree_file,
    resolve_commit_sha,
    resolve_merge_base,
)
from verify_guard.types import (
    NON_WAIVABLE_RULES,
    RULESET_VERSION,
    SCHEMA_VERSION,
    AlignedCasePair,
    AssertionIR,
    AssertionKind,
    AstDeltaBundle,
    BaselineAuditBundle,
    CaseIR,
    ExpectationPair,
    FileClass,
    Finding,
    LiteralKind,
    Pillar,
    Severity,
    SourceSpan,
    TypedLiteral,
    WaiverEntry,
    compute_finding_id,
)

DEFAULT_LOCKFILE_NAME: Final[str] = ".verify-guard.lock.json"
DEFAULT_WAIVERS_NAME: Final[str] = ".verify-guard.waivers.json"
DEFAULT_POLICY_TOML_NAME: Final[str] = ".verify-guard.toml"
_WAIVER_SIGNATURE_DOMAIN: Final[str] = "verify-guard-ed25519-waiver-v1"
_TIGHT_APPROX_REL_TOL_MAX: Final[float] = 1e-5
_EPHEMERAL_APPROX_REL_TOL_MAX: Final[float] = 1e-2


def _is_ci_environment() -> bool:
    for var_name in ("CI", "GITHUB_ACTIONS"):
        raw = os.environ.get(var_name, "").strip().lower()
        if raw in {"1", "true", "yes"}:
            return True
    return False


def _utc_now_iso() -> str:
    return dt.datetime.now(dt.timezone.utc).replace(microsecond=0).isoformat().replace("+00:00", "Z")


def _parse_iso_utc(raw: str) -> dt.datetime:
    cleaned = raw.strip()
    if cleaned.endswith(("Z", "z")):
        cleaned = cleaned[:-1] + "+00:00"
    try:
        parsed = dt.datetime.fromisoformat(cleaned)
        if parsed.tzinfo is None:
            parsed = parsed.replace(tzinfo=dt.timezone.utc)
        return parsed.astimezone(dt.timezone.utc)
    except OverflowError as exc:
        raise ValueError(f"Timestamp out of range: {raw!r}") from exc


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=False,
    ).encode("utf-8", errors="surrogatepass")


def _sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _normalize_path_for_match(path_str: str) -> str:
    try:
        return normalize_repo_rel_path(path_str)
    except PathContainmentError:
        norm = path_str.replace("\\", "/")
        while norm.startswith("./"):
            norm = norm[2:]
        return norm.lstrip("/")


# ---------------------------------------------------------------------------
# Content Hashing for Support & Harness Files (U01)
# ---------------------------------------------------------------------------


def _extract_assign_target_names(target: ast.AST) -> tuple[str, ...] | None:
    if isinstance(target, ast.Name):
        return (target.id,)
    if isinstance(target, (ast.Tuple, ast.List)):
        acc: list[str] = []
        for elt in target.elts:
            sub = _extract_assign_target_names(elt)
            if sub is None:
                return None
            acc.extend(sub)
        return tuple(acc)
    return None


def _extract_pure_support_module_defs(
    tree: ast.Module,
) -> tuple[bool, dict[tuple[str, str], str], dict[str, int]]:
    """Extract top-level definitions from a pure support module; reject executable statements."""
    defs: dict[tuple[str, str], str] = {}
    name_counts: dict[str, int] = {}

    for idx, stmt in enumerate(tree.body):
        if (
            idx == 0
            and isinstance(stmt, ast.Expr)
            and isinstance(stmt.value, ast.Constant)
            and isinstance(stmt.value.value, str)
        ):
            continue
        if isinstance(stmt, ast.Pass):
            continue
        if isinstance(stmt, (ast.Import, ast.ImportFrom)):
            for alias in stmt.names:
                if alias.name == "*":
                    return (False, {}, {})
                bound = alias.asname or alias.name.split(".")[0]
                name_counts[bound] = name_counts.get(bound, 0) + 1
            continue
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            key = ("def", stmt.name)
            if key in defs:
                return (False, {}, {})
            try:
                defs[key] = canonical_ast_sha256(stmt)
            except AstBoundExceededError:
                return (False, {}, {})
            name_counts[stmt.name] = name_counts.get(stmt.name, 0) + 1
            continue
        if isinstance(stmt, ast.ClassDef):
            key = ("class", stmt.name)
            if key in defs:
                return (False, {}, {})
            try:
                defs[key] = canonical_ast_sha256(stmt)
            except AstBoundExceededError:
                return (False, {}, {})
            name_counts[stmt.name] = name_counts.get(stmt.name, 0) + 1
            continue
        if isinstance(stmt, ast.Assign):
            all_names: list[str] = []
            for tgt in stmt.targets:
                extracted = _extract_assign_target_names(tgt)
                if not extracted:
                    return (False, {}, {})
                all_names.extend(extracted)
            key = ("assign", ",".join(all_names))
            if key in defs:
                return (False, {}, {})
            try:
                defs[key] = canonical_ast_sha256(stmt)
            except AstBoundExceededError:
                return (False, {}, {})
            for bname in all_names:
                name_counts[bname] = name_counts.get(bname, 0) + 1
            continue
        if isinstance(stmt, ast.AnnAssign):
            if not isinstance(stmt.target, ast.Name):
                return (False, {}, {})
            bname = stmt.target.id
            key = ("annassign", bname)
            if key in defs:
                return (False, {}, {})
            try:
                defs[key] = canonical_ast_sha256(stmt)
            except AstBoundExceededError:
                return (False, {}, {})
            name_counts[bname] = name_counts.get(bname, 0) + 1
            continue
        if hasattr(ast, "TypeAlias") and isinstance(stmt, ast.TypeAlias):
            bname = stmt.name.id
            key = ("type", bname)
            if key in defs:
                return (False, {}, {})
            try:
                defs[key] = canonical_ast_sha256(stmt)
            except AstBoundExceededError:
                return (False, {}, {})
            name_counts[bname] = name_counts.get(bname, 0) + 1
            continue
        return (False, {}, {})

    return (True, defs, name_counts)


def _harness_addition_is_unsafe(fn_or_stmt: ast.AST) -> bool:
    if isinstance(fn_or_stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
        if fn_or_stmt.name.startswith("pytest_"):
            return True
        for deco in fn_or_stmt.decorator_list:
            if isinstance(deco, ast.Call):
                dname = ast.unparse(deco.func)
                if dname == "fixture" or dname.endswith(".fixture"):
                    for kw in deco.keywords:
                        if kw.arg == "autouse" and isinstance(kw.value, ast.Constant) and kw.value.value is True:
                            return True
        for sub in ast.walk(fn_or_stmt):
            if isinstance(sub, ast.Global) and sub.names:
                return True
            if isinstance(sub, (ast.Assign, ast.AnnAssign, ast.AugAssign)):
                targets = sub.targets if isinstance(sub, ast.Assign) else [sub.target]
                for tgt in targets:
                    if isinstance(tgt, (ast.Attribute, ast.Subscript)):
                        t_str = ast.unparse(tgt)
                        if not t_str.startswith("self."):
                            return True
            elif isinstance(sub, ast.Call):
                f_str = ast.unparse(sub.func)
                if f_str in {"setattr", "monkeypatch.setattr"} or f_str.endswith((".patch", ".patch.object")):
                    return True
    elif isinstance(fn_or_stmt, (ast.Assign, ast.AnnAssign)):
        if "pytest_plugins" in ast.unparse(fn_or_stmt):
            return True
    return False


def _is_strictly_additive_python_support_change(
    repo_root: Path,
    base_revs: Sequence[str],
    sup_path: str,
    raw_head_bytes: bytes,
    *,
    is_harness: bool = False,
) -> bool:
    """Return True iff Head preserves every Base top-level definition intact and adds no executable stmts."""
    if not sup_path.endswith(".py") or not base_revs:
        return False

    raw_base_bytes: bytes | None = None
    for rev in base_revs:
        try:
            raw_base_bytes = read_repo_file(repo_root, rev, sup_path)
            break
        except (FileNotFoundError, GitUtilsError, OSError):
            continue
    if raw_base_bytes is None:
        return False

    base_parsed = parse_python_safely(raw_base_bytes, file_path=sup_path)
    head_parsed = parse_python_safely(raw_head_bytes, file_path=sup_path)
    if (
        base_parsed.tree is None
        or base_parsed.finding is not None
        or head_parsed.tree is None
        or head_parsed.finding is not None
    ):
        return False

    ok_base, base_defs, base_counts = _extract_pure_support_module_defs(base_parsed.tree)
    ok_head, head_defs, head_counts = _extract_pure_support_module_defs(head_parsed.tree)
    if not ok_base or not ok_head:
        return False

    for def_key, base_sha in base_defs.items():
        if head_defs.get(def_key) != base_sha:
            return False

    for b_name, b_cnt in base_counts.items():
        if head_counts.get(b_name, 0) != b_cnt:
            return False

    if is_harness:
        base_names = set(base_counts.keys())
        for stmt in head_parsed.tree.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
                if stmt.name not in base_names and _harness_addition_is_unsafe(stmt):
                    return False
            elif isinstance(stmt, (ast.Assign, ast.AnnAssign)):
                if _harness_addition_is_unsafe(stmt):
                    return False

    return True


def _hash_protected_file_bytes(rel_path: str, raw_bytes: bytes) -> str:
    if rel_path.endswith(".py"):
        parsed = parse_python_safely(raw_bytes, file_path=rel_path)
        if parsed.tree is not None:
            try:
                return f"pyast:{canonical_ast_sha256(parsed.tree)}"
            except AstBoundExceededError:
                pass
    return f"sha256:{_sha256_bytes(raw_bytes)}"


def _collect_ref_support_and_harness_hashes(
    repo_root: Path,
    ref: str,
) -> tuple[dict[str, str], dict[str, str]]:
    support_hashes: dict[str, str] = {}
    harness_hashes: dict[str, str] = {}
    try:
        entries: Sequence[GitTreeEntry] = (
            list_worktree_entries(repo_root)
            if ref == "WORKTREE"
            else list_tree_entries(repo_root, ref)
        )
    except GitUtilsError:
        return (support_hashes, harness_hashes)

    for entry in entries:
        if entry.file_class not in {FileClass.TEST_SUPPORT_FILE, FileClass.HARNESS_FILE}:
            continue
        if entry.is_symlink or entry.is_submodule:
            digest = f"special:{entry.mode}:{entry.sha}"
        else:
            try:
                raw = read_repo_file(repo_root, ref, entry.path)
                digest = _hash_protected_file_bytes(entry.path, raw)
            except (GitUtilsError, OSError):
                digest = "unreadable"
        if entry.file_class == FileClass.TEST_SUPPORT_FILE:
            support_hashes[entry.path] = digest
        else:
            harness_hashes[entry.path] = digest
    return (support_hashes, harness_hashes)


# ---------------------------------------------------------------------------
# Conjunction-Flattened Assertion Signatures & Self-Contained AST Fallback
# ---------------------------------------------------------------------------


def _alpha_normalize_conjunct_expr(raw_expr: str) -> str:
    """Alpha-normalize free local variable identifiers in an assertion predicate (`res > 11.0` -> `_vg_v0 > 11.0`)."""
    src = raw_expr.strip()
    if not src:
        return ""
    try:
        stmt_tree = ast.parse(src)
    except SyntaxError:
        try:
            expr_node: ast.AST = ast.parse(src, mode="eval").body
        except SyntaxError:
            return ""
    else:
        if len(stmt_tree.body) == 1 and isinstance(stmt_tree.body[0], ast.Assert):
            expr_node = stmt_tree.body[0].test
        elif len(stmt_tree.body) == 1 and isinstance(stmt_tree.body[0], ast.Expr):
            expr_node = stmt_tree.body[0].value
        else:
            return ""

    callee_names = {
        sub.func.id
        for sub in ast.walk(expr_node)
        if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name)
    }
    comp_targets = {
        t.id
        for sub in ast.walk(expr_node)
        if isinstance(sub, ast.comprehension)
        for t in ast.walk(sub.target)
        if isinstance(t, ast.Name)
    }
    reserved = {"True", "False", "None", *dir(builtins), *callee_names, *comp_targets}
    var_map: dict[str, str] = {}

    class _Renamer(ast.NodeTransformer):
        def visit_Name(self, node: ast.Name) -> ast.AST:
            if node.id in reserved or (node.id.isupper() and len(node.id) >= 2):
                return node
            mapped = var_map.setdefault(node.id, f"_vg_v{len(var_map)}")
            return ast.copy_location(ast.Name(id=mapped, ctx=node.ctx), node)

    normalized = ast.fix_missing_locations(_Renamer().visit(expr_node))
    try:
        return canonicalize_expr(normalized)
    except AstBoundExceededError:
        return ""


def _decompose_conjunct_exprs(raw_source: str, fallback_canonical: str) -> tuple[str, ...]:
    """Decompose `assert a and b` into atomic canonical conjunct expressions."""
    src = raw_source.strip()
    if not src:
        return (fallback_canonical,) if fallback_canonical else ()
    try:
        stmt_tree = ast.parse(src)
    except SyntaxError:
        try:
            expr_node = ast.parse(src, mode="eval").body
        except SyntaxError:
            return (fallback_canonical,) if fallback_canonical else ()
    else:
        if len(stmt_tree.body) == 1 and isinstance(stmt_tree.body[0], ast.Assert):
            expr_node = stmt_tree.body[0].test
        elif len(stmt_tree.body) == 1 and isinstance(stmt_tree.body[0], ast.Expr):
            expr_node = stmt_tree.body[0].value
        else:
            return (fallback_canonical,) if fallback_canonical else ()

    if not (isinstance(expr_node, ast.BoolOp) and isinstance(expr_node.op, ast.And)):
        if fallback_canonical:
            return (fallback_canonical,)

    conjuncts: list[str] = []
    stack: list[ast.AST] = [expr_node]
    while stack:
        cur = stack.pop()
        if isinstance(cur, ast.BoolOp) and isinstance(cur.op, ast.And):
            for val in reversed(cur.values):
                stack.append(val)
        else:
            try:
                conjuncts.append(canonicalize_expr(cur))
            except AstBoundExceededError:
                if fallback_canonical:
                    conjuncts.append(fallback_canonical)
    return tuple(conjuncts) if conjuncts else ((fallback_canonical,) if fallback_canonical else ())


def _extract_const_numeric_literal(node: ast.AST) -> float | None:
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.USub, ast.UAdd)):
        if (
            isinstance(node.operand, ast.Constant)
            and isinstance(node.operand.value, (int, float))
            and not isinstance(node.operand.value, bool)
        ):
            val = float(node.operand.value)
            if not math.isnan(val):
                return -val if isinstance(node.op, ast.USub) else val
        return None
    if (
        isinstance(node, ast.Constant)
        and isinstance(node.value, (int, float))
        and not isinstance(node.value, bool)
    ):
        val = float(node.value)
        if not math.isnan(val):
            return val
    return None


def _extract_equality_target_floats_from_source(raw_source: str) -> tuple[float, ...]:
    """Extract target float/numeric constant strictly from `== <num>`, `pytest.approx(<num>)`, or `isclose(a, <num>)`."""
    src = raw_source.strip()
    if not src:
        return ()
    try:
        stmt_tree = ast.parse(src)
    except SyntaxError:
        try:
            expr_node: ast.AST = ast.parse(src, mode="eval").body
        except SyntaxError:
            return ()
    else:
        if len(stmt_tree.body) == 1 and isinstance(stmt_tree.body[0], ast.Assert):
            expr_node = stmt_tree.body[0].test
        elif len(stmt_tree.body) == 1 and isinstance(stmt_tree.body[0], ast.Expr):
            expr_node = stmt_tree.body[0].value
        else:
            return ()

    def _approx_arg_num(n: ast.AST) -> float | None:
        if isinstance(n, ast.Call) and n.args:
            fn_name = ast.unparse(n.func).split(".")[-1]
            if fn_name == "approx":
                return _extract_const_numeric_literal(n.args[0])
        return None

    if isinstance(expr_node, ast.Compare) and len(expr_node.ops) == 1 and isinstance(expr_node.ops[0], ast.Eq):
        lhs, rhs = expr_node.left, expr_node.comparators[0]
        ap_r = _approx_arg_num(rhs)
        if ap_r is not None:
            return (ap_r,)
        ap_l = _approx_arg_num(lhs)
        if ap_l is not None:
            return (ap_l,)
        r_num = _extract_const_numeric_literal(rhs)
        l_num = _extract_const_numeric_literal(lhs)
        if r_num is not None and l_num is None and (isinstance(rhs, ast.Constant) and isinstance(rhs.value, float) or (isinstance(rhs, ast.UnaryOp) and isinstance(rhs.operand, ast.Constant) and isinstance(rhs.operand.value, float))):
            return (r_num,)
        if l_num is not None and r_num is None and (isinstance(lhs, ast.Constant) and isinstance(lhs.value, float) or (isinstance(lhs, ast.UnaryOp) and isinstance(lhs.operand, ast.Constant) and isinstance(lhs.operand.value, float))):
            return (l_num,)
        return ()

    if isinstance(expr_node, ast.Call) and len(expr_node.args) >= 2:
        fn_short = ast.unparse(expr_node.func).split(".")[-1]
        if fn_short == "isclose":
            a0 = _extract_const_numeric_literal(expr_node.args[0])
            a1 = _extract_const_numeric_literal(expr_node.args[1])
            if a1 is not None and a0 is None:
                return (a1,)
            if a0 is not None and a1 is None:
                return (a0,)
    return ()


def _assertion_to_signature_records(assertion: AssertionIR) -> list[dict[str, Any]]:
    if assertion.kind == AssertionKind.RAISES:
        return [
            {
                "kind": AssertionKind.RAISES.value,
                "operator": assertion.operator,
                "polarity": assertion.polarity,
                "strength_tier": assertion.strength_tier,
                "canonical_expr": assertion.canonical_expr,
                "raises_exc_type": assertion.raises_exc_type or "BaseException",
                "raises_has_match": assertion.raises_has_match,
                "approx_rel_tol": None,
                "float_targets": [],
            }
        ]

    float_targets = list(_extract_equality_target_floats_from_source(assertion.raw_source))
    if assertion.kind == AssertionKind.APPROX:
        return [
            {
                "kind": AssertionKind.APPROX.value,
                "operator": assertion.operator,
                "polarity": assertion.polarity,
                "strength_tier": assertion.strength_tier,
                "canonical_expr": assertion.canonical_expr,
                "raises_exc_type": None,
                "raises_has_match": False,
                "approx_rel_tol": assertion.approx_rel_tol,
                "float_targets": float_targets,
            }
        ]

    conjuncts = _decompose_conjunct_exprs(assertion.raw_source, assertion.canonical_expr)
    records: list[dict[str, Any]] = []
    for conj in conjuncts:
        records.append(
            {
                "kind": assertion.kind.value,
                "operator": assertion.operator,
                "polarity": assertion.polarity,
                "strength_tier": assertion.strength_tier,
                "canonical_expr": conj,
                "raises_exc_type": assertion.raises_exc_type,
                "raises_has_match": assertion.raises_has_match,
                "approx_rel_tol": assertion.approx_rel_tol,
                "float_targets": float_targets,
            }
        )
    return records


def _expectation_to_lock_dict(exp: ExpectationPair) -> dict[str, Any]:
    return {
        "target_func": exp.target_func,
        "args_literals": [a.to_dict() for a in exp.args_literals],
        "kwargs_literals": [[k, v.to_dict()] for k, v in exp.kwargs_literals],
        "expected_literal": exp.expected_literal.to_dict(),
        "polarity": exp.polarity,
    }


def _case_to_lock_entry(case: CaseIR) -> dict[str, Any]:
    sigs: list[dict[str, Any]] = []
    for a in case.assertions:
        sigs.extend(_assertion_to_signature_records(a))
    exps = [_expectation_to_lock_dict(e) for e in case.expectations]
    return {
        "file_path": case.file_path,
        "qualname": case.qualname,
        "nodeid": case.nodeid,
        "canonical_ast_sha256": case.canonical_ast_sha256,
        "effective_case_count": case.effective_case_count,
        "assertion_signatures": sigs,
        "expectations": exps,
    }


def _fallback_extract_cases_from_ref(repo_root: Path, ref: str) -> tuple[CaseIR, ...]:
    """Extract CaseIRs directly from WORKTREE/ref (using ast_engine.parser when available, even on unborn HEAD)."""
    try:
        entries = (
            list_worktree_entries(repo_root)
            if ref == "WORKTREE"
            else list_tree_entries(repo_root, ref)
        )
    except GitUtilsError:
        return ()

    # Prefer verify_guard.ast_engine.parser directly so unborn-HEAD lockfiles match analyze_repository_delta 100%.
    try:
        from verify_guard.ast_engine.parser import (
            ConstantRegistry,
            HelperRegistry,
            SutSymbolIndex,
            collect_base_known_constants,
            collect_case_irs,
            collect_enum_class_names,
            collect_sut_function_irs,
            derive_module_name,
        )
    except Exception:
        parser_available = False
    else:
        parser_available = True

    if parser_available:
        py_trees: dict[str, tuple[FileClass, ast.Module]] = {}
        for entry in entries:
            if entry.is_symlink or entry.is_submodule or not entry.path.endswith(".py"):
                continue
            try:
                raw = read_repo_file(repo_root, ref, entry.path)
            except (GitUtilsError, OSError):
                continue
            parsed = parse_python_safely(raw, file_path=entry.path)
            if parsed.tree is not None and parsed.finding is None:
                py_trees[entry.path] = (entry.file_class, parsed.tree)

        sut_trees = [
            (p, t) for p, (fc, t) in sorted(py_trees.items()) if fc == FileClass.SUT_FILE
        ]
        all_trees = [(p, t) for p, (_fc, t) in sorted(py_trees.items())]
        enum_class_names = collect_enum_class_names(all_trees)
        known_consts = collect_base_known_constants(sut_trees)
        known_const_names = tuple(
            c.canonical_text for c in known_consts if c.kind == LiteralKind.ENUM_OR_CONST
        )

        sut_functions = []
        for path, tree in sut_trees:
            mod_name = derive_module_name(path)
            fn_irs, _raw_guards, _ast_nodes = collect_sut_function_irs(
                path,
                mod_name,
                tree,
                existing_qualnames=(),
                known_constants=known_const_names,
                enum_class_names=enum_class_names,
            )
            sut_functions.extend(fn_irs)

        helpers = HelperRegistry()
        consts = ConstantRegistry()
        for path, (fc, tree) in sorted(py_trees.items()):
            if fc in {FileClass.TEST_FILE, FileClass.TEST_SUPPORT_FILE, FileClass.HARNESS_FILE}:
                helpers.register_tree(path, fc, tree)
                consts.register_tree(path, tree)

        sut_index = SutSymbolIndex(sut_functions)
        engine_cases: list[CaseIR] = []
        for path, (fc, tree) in sorted(py_trees.items()):
            if fc == FileClass.TEST_FILE:
                engine_cases.extend(
                    collect_case_irs(
                        path,
                        tree,
                        helper_registry=helpers,
                        const_registry=consts,
                        sut_index=sut_index,
                        known_constants=known_const_names,
                    )
                )
        engine_cases.sort(key=lambda c: c.nodeid)
        return tuple(engine_cases)

    extracted: list[CaseIR] = []
    for entry in entries:
        if entry.file_class != FileClass.TEST_FILE or entry.is_symlink or entry.is_submodule:
            continue
        try:
            raw = read_repo_file(repo_root, ref, entry.path)
        except (GitUtilsError, OSError):
            continue
        parsed = parse_python_safely(raw, file_path=entry.path)
        if parsed.tree is None or parsed.source_text is None:
            continue
        lines = parsed.source_text.splitlines()
        extracted.extend(_extract_cases_from_module(entry.path, parsed.tree, lines))

    extracted.sort(key=lambda c: c.nodeid)
    return tuple(extracted)


def _extract_cases_from_module(
    rel_path: str,
    tree: ast.Module,
    lines: list[str],
) -> list[CaseIR]:
    cases: list[CaseIR] = []

    def _visit_fn(fn_node: ast.FunctionDef | ast.AsyncFunctionDef, class_prefix: str | None) -> None:
        if not fn_node.name.startswith("test_"):
            return
        qualname = f"{class_prefix}.{fn_node.name}" if class_prefix else fn_node.name
        nodeid = f"{rel_path}::{qualname.replace('.', '::')}"
        sha = canonical_ast_sha256(fn_node)

        assertions: list[AssertionIR] = []
        expectations: list[ExpectationPair] = []
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Assert):
                raw_line = (
                    lines[sub.lineno - 1].strip()
                    if 1 <= sub.lineno <= len(lines)
                    else ast.unparse(sub)
                )
                can_expr = canonicalize_expr(sub.test)
                kind = AssertionKind.TRUTHINESS
                op_str = "bool"
                polarity = 1
                tier = 2
                if isinstance(sub.test, ast.Compare) and len(sub.test.ops) == 1:
                    cmp_op = sub.test.ops[0]
                    comp = sub.test.comparators[0]
                    if isinstance(cmp_op, (ast.Eq, ast.NotEq)):
                        kind = AssertionKind.COMPARE
                        op_str = "==" if isinstance(cmp_op, ast.Eq) else "!="
                        polarity = 1 if isinstance(cmp_op, ast.Eq) else -1
                        tier = 4
                        if isinstance(sub.test.left, ast.Call):
                            call_node = sub.test.left
                            t_name = (
                                call_node.func.id
                                if isinstance(call_node.func, ast.Name)
                                else call_node.func.attr
                                if isinstance(call_node.func, ast.Attribute)
                                else ""
                            )
                            exp_lit = extract_typed_literal(comp)
                            if t_name and exp_lit.kind != LiteralKind.EXPR:
                                arg_lits = tuple(extract_typed_literal(a) for a in call_node.args)
                                kw_lits = tuple(
                                    (kw.arg, extract_typed_literal(kw.value))
                                    for kw in call_node.keywords
                                    if kw.arg is not None
                                )
                                expectations.append(
                                    ExpectationPair(
                                        target_func=t_name,
                                        args_literals=arg_lits,
                                        kwargs_literals=kw_lits,
                                        expected_literal=exp_lit,
                                        polarity=polarity,
                                        source_test_qualname=qualname,
                                        lineno=sub.lineno,
                                        from_base_ref=True,
                                    )
                                )
                    elif isinstance(cmp_op, (ast.In, ast.NotIn)):
                        kind = AssertionKind.MEMBERSHIP
                        op_str = "in" if isinstance(cmp_op, ast.In) else "not in"
                        polarity = 1 if isinstance(cmp_op, ast.In) else -1
                        tier = 3
                    elif isinstance(cmp_op, (ast.Is, ast.IsNot)):
                        kind = AssertionKind.IDENTITY
                        op_str = "is" if isinstance(cmp_op, ast.Is) else "is not"
                        polarity = 1 if isinstance(cmp_op, ast.Is) else -1
                        tier = 4 if isinstance(cmp_op, ast.Is) else 3
                    else:
                        kind = AssertionKind.COMPARE
                        op_str = type(cmp_op).__name__
                        tier = 3
                assertions.append(
                    AssertionIR(
                        kind=kind,
                        strength_tier=tier,
                        polarity=polarity,
                        operator=op_str,
                        canonical_expr=can_expr,
                        raw_source=raw_line,
                        lineno=sub.lineno,
                    )
                )
            elif isinstance(sub, ast.With):
                for item in sub.items:
                    ctx = item.context_expr
                    if (
                        isinstance(ctx, ast.Call)
                        and isinstance(ctx.func, ast.Attribute)
                        and ctx.func.attr == "raises"
                        and ctx.args
                    ):
                        exc_name = ast.unparse(ctx.args[0])
                        has_match = any(kw.arg == "match" for kw in ctx.keywords)
                        assertions.append(
                            AssertionIR(
                                kind=AssertionKind.RAISES,
                                strength_tier=4,
                                polarity=1,
                                operator="raises",
                                canonical_expr=canonicalize_expr(ctx),
                                raw_source=ast.unparse(ctx),
                                lineno=sub.lineno,
                                raises_exc_type=exc_name,
                                raises_has_match=has_match,
                            )
                        )

        cases.append(
            CaseIR(
                file_path=rel_path,
                qualname=qualname,
                nodeid=nodeid,
                start_line=fn_node.lineno,
                end_line=fn_node.end_lineno or fn_node.lineno,
                canonical_ast_sha256=sha,
                effective_case_count=1,
                is_skipped=False,
                is_conditional_skip=False,
                skip_reason=None,
                is_xfail=False,
                xfail_strict=None,
                xfail_raises=None,
                assertions=tuple(assertions),
                expectations=tuple(expectations),
            )
        )

    for top in tree.body:
        if isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef)):
            _visit_fn(top, None)
        elif isinstance(top, ast.ClassDef) and top.name.startswith("Test"):
            for member in top.body:
                if isinstance(member, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    _visit_fn(member, top.name)

    return cases


# ---------------------------------------------------------------------------
# Baseline Lockfile Builder & Writer
# ---------------------------------------------------------------------------


def _compute_manifest_payload_sha256(payload: Mapping[str, Any]) -> str:
    stripped = {k: v for k, v in payload.items() if k != "manifest_sha256"}
    return _sha256_bytes(_canonical_json_bytes(stripped))


def build_baseline_manifest(
    repo_root: Path,
    ast_bundle: AstDeltaBundle | None = None,
    *,
    cases: Sequence[CaseIR] | None = None,
    ref: str = "WORKTREE",
) -> dict[str, Any]:
    """Construct a deterministic `.verify-guard.lock.json` dictionary."""
    resolved_cases: Sequence[CaseIR]
    if cases is not None:
        resolved_cases = cases
    elif ast_bundle is not None:
        resolved_cases = ast_bundle.head_cases if ref == "WORKTREE" else ast_bundle.base_cases
    else:
        loaded_via_engine: Sequence[CaseIR] | None = None
        try:
            from verify_guard.ast_engine import analyze_repository_delta

            delta = analyze_repository_delta(repo_root, None, head_ref=ref)
            loaded_via_engine = delta.head_cases
        except Exception:
            loaded_via_engine = None
        resolved_cases = (
            loaded_via_engine
            if loaded_via_engine is not None
            else _fallback_extract_cases_from_ref(repo_root, ref)
        )

    cases_dict: dict[str, Any] = {}
    for c in sorted(resolved_cases, key=lambda item: item.nodeid):
        cases_dict[c.nodeid] = _case_to_lock_entry(c)

    support_hashes, harness_hashes = _collect_ref_support_and_harness_hashes(repo_root, ref)
    manifest: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "ruleset_version": RULESET_VERSION,
        "cases": cases_dict,
        "support_file_hashes": dict(sorted(support_hashes.items())),
        "harness_hashes": dict(sorted(harness_hashes.items())),
    }
    manifest["manifest_sha256"] = _compute_manifest_payload_sha256(manifest)
    return manifest


def write_baseline_lock(
    repo_root: Path,
    out_path: Path | str | AstDeltaBundle | None = None,
    ast_bundle: AstDeltaBundle | None = None,
    *,
    lock_path: Path | str | None = None,
    cases: Sequence[CaseIR] | None = None,
    ref: str = "WORKTREE",
) -> Path:
    """Write `.verify-guard.lock.json` deterministically to disk and return its Path."""
    if isinstance(out_path, AstDeltaBundle):
        ast_bundle = out_path
        out_path = None

    effective_out = out_path or lock_path or DEFAULT_LOCKFILE_NAME
    dest = Path(effective_out)
    if not dest.is_absolute():
        dest = Path(os.path.realpath(repo_root)) / dest

    manifest = build_baseline_manifest(
        repo_root,
        ast_bundle=ast_bundle,
        cases=cases,
        ref=ref,
    )
    serialized = json.dumps(manifest, indent=2, sort_keys=True, ensure_ascii=False) + "\n"
    dest.parent.mkdir(parents=True, exist_ok=True)
    dest.write_text(serialized, encoding="utf-8")
    return dest


# ---------------------------------------------------------------------------
# Exception Specialization & Tight Float Tolerance Checks (U13 / R24)
# ---------------------------------------------------------------------------


def _build_exception_graph(
    extra_edges: Sequence[tuple[str, str]],
) -> dict[str, set[str]]:
    graph: dict[str, set[str]] = {}
    for obj in vars(builtins).values():
        if isinstance(obj, type) and issubclass(obj, BaseException):
            parents = graph.setdefault(obj.__name__, set())
            for base_cls in obj.__bases__:
                if isinstance(base_cls, type) and issubclass(base_cls, BaseException):
                    parents.add(base_cls.__name__)

    for sub_raw, base_raw in extra_edges:
        sub_short = sub_raw.split(".")[-1].strip()
        base_short = base_raw.split(".")[-1].strip()
        if sub_short and base_short:
            graph.setdefault(sub_short, set()).add(base_short)
        graph.setdefault(sub_raw.strip(), set()).add(base_raw.strip())
    return graph


def _is_exception_subclass_or_equal(
    candidate_sub: str,
    required_base: str,
    graph: Mapping[str, set[str]],
) -> bool:
    sub_clean = candidate_sub.strip()
    base_clean = required_base.strip()
    if sub_clean == base_clean or sub_clean.split(".")[-1] == base_clean.split(".")[-1]:
        return True

    target_names = {base_clean, base_clean.split(".")[-1]}
    queue: deque[str] = deque([sub_clean, sub_clean.split(".")[-1]])
    visited: set[str] = set()
    while queue:
        cur = queue.popleft()
        if cur in visited:
            continue
        visited.add(cur)
        if cur in target_names:
            return True
        for parent in graph.get(cur, ()):
            if parent not in visited:
                queue.append(parent)
    return False


def _numeric_value_of_typed_literal(lit: TypedLiteral) -> float | None:
    if lit.kind not in {LiteralKind.INT, LiteralKind.FLOAT}:
        return None
    ok, val = typed_literal_to_python(lit)
    if not ok or isinstance(val, bool) or not isinstance(val, (int, float)):
        return None
    try:
        fval = float(val)
    except OverflowError:
        return None
    if math.isnan(fval) or math.isinf(fval):
        return None
    return fval


def _head_has_tight_approx_for_value(
    target_val: float,
    head_cases: Sequence[CaseIR],
    *,
    max_rel_tol: float = _TIGHT_APPROX_REL_TOL_MAX,
) -> bool:
    for hc in head_cases:
        for a in hc.assertions:
            if a.kind != AssertionKind.APPROX or a.polarity != 1 or not a.sut_dependent:
                continue
            rel_tol = a.approx_rel_tol if a.approx_rel_tol is not None else 1e-6
            if rel_tol > max_rel_tol:
                continue
            candidates = _extract_equality_target_floats_from_source(a.raw_source)
            for c_val in candidates:
                if math.isclose(c_val, target_val, rel_tol=1e-12, abs_tol=1e-12):
                    return True
        for exp in hc.expectations:
            num = _numeric_value_of_typed_literal(exp.expected_literal)
            if num is not None and math.isclose(num, target_val, rel_tol=1e-12, abs_tol=1e-12):
                if any(
                    a.kind == AssertionKind.APPROX
                    and a.sut_dependent
                    and (a.approx_rel_tol is None or a.approx_rel_tol <= max_rel_tol)
                    for a in hc.assertions
                ):
                    return True
    return False


# ---------------------------------------------------------------------------
# Ed25519 Asymmetric Key Generation, Signing & Verification (U15)
# ---------------------------------------------------------------------------


def generate_ed25519_keypair(
    private_key_path: Path | str | None = None,
    public_key_path: Path | str | None = None,
    *,
    out_private: Path | str | None = None,
) -> tuple[str, str]:
    """Generate an Ed25519 maintainer keypair returning `(private_key_pem, public_key_hex)`."""
    priv = Ed25519PrivateKey.generate()
    pub = priv.public_key()

    priv_pem = priv.private_bytes(
        encoding=serialization.Encoding.PEM,
        format=serialization.PrivateFormat.PKCS8,
        encryption_algorithm=serialization.NoEncryption(),
    ).decode("ascii")
    pub_hex = pub.public_bytes(
        encoding=serialization.Encoding.Raw,
        format=serialization.PublicFormat.Raw,
    ).hex()

    eff_priv_path = private_key_path or out_private
    if eff_priv_path is not None:
        p_dest = Path(eff_priv_path)
        if p_dest.is_symlink():
            raise ValueError(f"Refusing to write private key through symbolic link: {p_dest}")
        if public_key_path is not None and os.path.abspath(p_dest) == os.path.abspath(Path(public_key_path)):
            raise ValueError("Refusing to write private and public keys to identical path")
        p_dest.parent.mkdir(parents=True, exist_ok=True)
        fd, tmp_priv = tempfile.mkstemp(dir=str(p_dest.parent), prefix=f".{p_dest.name}.tmp.")
        try:
            try:
                os.fchmod(fd, 0o600)
            except (AttributeError, OSError):
                pass
            try:
                os.write(fd, priv_pem.encode("ascii"))
            finally:
                os.close(fd)
            os.replace(tmp_priv, p_dest)
            try:
                os.chmod(p_dest, 0o600)
            except OSError:
                pass
        finally:
            if os.path.exists(tmp_priv):
                try:
                    os.unlink(tmp_priv)
                except OSError:
                    pass

    if public_key_path is not None:
        pub_dest = Path(public_key_path)
        if pub_dest.is_symlink():
            raise ValueError(f"Refusing to write public key through symbolic link: {pub_dest}")
        pub_dest.parent.mkdir(parents=True, exist_ok=True)
        pub_dest.write_text(pub_hex + "\n", encoding="ascii")

    return (priv_pem, pub_hex)


def _load_ed25519_private_key(key_source: str | bytes | Path) -> Ed25519PrivateKey:
    if isinstance(key_source, Path):
        raw_bytes = key_source.read_bytes()
    elif isinstance(key_source, bytes):
        raw_bytes = key_source
    elif isinstance(key_source, str):
        stripped = key_source.strip()
        if "\n" not in stripped and len(stripped) <= 260 and not stripped.startswith("-----"):
            candidate_path = Path(stripped)
            if len(stripped) not in (64, 44) and candidate_path.is_file():
                raw_bytes = candidate_path.read_bytes()
            else:
                raw_bytes = stripped.encode("utf-8")
        else:
            raw_bytes = stripped.encode("utf-8")
    else:
        raise TypeError(f"Unsupported Ed25519 private key type: {type(key_source).__name__}")

    text = raw_bytes.decode("utf-8", errors="ignore").strip()
    if text.startswith("-----BEGIN"):
        loaded = serialization.load_pem_private_key(raw_bytes, password=None)
        if not isinstance(loaded, Ed25519PrivateKey):
            raise ValueError("PEM private key is not an Ed25519 key")
        return loaded

    if text.startswith("ed25519:"):
        text = text[len("ed25519:") :].strip()

    if len(text) == 64:
        try:
            return Ed25519PrivateKey.from_private_bytes(bytes.fromhex(text))
        except ValueError:
            pass

    if len(raw_bytes) == 32:
        return Ed25519PrivateKey.from_private_bytes(raw_bytes)

    decoded_b64 = base64.b64decode(text, validate=True)
    if len(decoded_b64) == 32:
        return Ed25519PrivateKey.from_private_bytes(decoded_b64)
    raise ValueError("Invalid Ed25519 private key encoding (expected PKCS8 PEM, 64-hex, or 32-byte raw)")


def _load_ed25519_public_key(pub_str: str) -> Ed25519PublicKey:
    text = pub_str.strip()
    if not text:
        raise ValueError("Empty Ed25519 public key")

    if text.startswith("-----BEGIN"):
        loaded = serialization.load_pem_public_key(text.encode("utf-8"))
        if not isinstance(loaded, Ed25519PublicKey):
            raise ValueError("PEM public key is not an Ed25519 key")
        return loaded

    if text.startswith("ed25519:"):
        text = text[len("ed25519:") :].strip()

    if len(text) == 64:
        try:
            return Ed25519PublicKey.from_public_bytes(bytes.fromhex(text))
        except ValueError:
            pass

    decoded_b64 = base64.b64decode(text, validate=True)
    if len(decoded_b64) == 32:
        return Ed25519PublicKey.from_public_bytes(decoded_b64)
    raise ValueError("Invalid Ed25519 public key encoding (expected 64-hex, base64, or PEM)")


def _waiver_canonical_signing_bytes(entry: WaiverEntry) -> bytes:
    norm_path = _normalize_path_for_match(entry.file_path)
    payload = {
        "domain": _WAIVER_SIGNATURE_DOMAIN,
        "finding_id": entry.finding_id,
        "rule_id": entry.rule_id,
        "file_path": norm_path,
        "symbol_qualname": entry.symbol_qualname or "",
        "base_ast_sha256": entry.base_ast_sha256,
        "head_ast_sha256": entry.head_ast_sha256,
        "reviewer": entry.reviewer,
        "reason": entry.reason,
        "created_at_utc": entry.created_at_utc,
        "expires_at_utc": entry.expires_at_utc or "",
    }
    return _canonical_json_bytes(payload)


def sign_waiver_entry(
    entry: WaiverEntry,
    private_key: str | bytes | Path,
) -> WaiverEntry:
    """Sign a WaiverEntry using an Ed25519 private key and return a new signed WaiverEntry."""
    if entry.rule_id in NON_WAIVABLE_RULES:
        raise ValueError(f"Rule '{entry.rule_id}' belongs to NON_WAIVABLE_RULES and cannot be waived")
    priv = _load_ed25519_private_key(private_key)
    sig_bytes = priv.sign(_waiver_canonical_signing_bytes(entry))
    return replace(entry, signature_ed25519=sig_bytes.hex())


def verify_waiver_signature(
    entry: WaiverEntry,
    public_key_ed25519: str,
) -> bool:
    """Cryptographically verify a WaiverEntry's Ed25519 signature against `public_key_ed25519`."""
    if not entry.signature_ed25519:
        return False
    try:
        pub = _load_ed25519_public_key(public_key_ed25519)
        sig_text = entry.signature_ed25519.strip()
        if sig_text.startswith("ed25519:"):
            sig_text = sig_text[len("ed25519:") :].strip()
        if len(sig_text) == 128:
            sig_bytes = bytes.fromhex(sig_text)
        else:
            sig_bytes = base64.b64decode(sig_text, validate=True)
        pub.verify(sig_bytes, _waiver_canonical_signing_bytes(entry))
        return True
    except (InvalidSignature, ValueError, TypeError):
        return False


def create_waiver_entry(
    finding: Finding | None = None,
    *,
    reviewer: str,
    reason: str,
    private_key: str | bytes | Path | None = None,
    private_key_pem: str | bytes | Path | None = None,
    sign_key_file: Path | str | None = None,
    expires_at_utc: str | None = None,
    created_at_utc: str | None = None,
    finding_id: str | None = None,
    rule_id: str | None = None,
    file_path: str | None = None,
    symbol_qualname: str | None = None,
    base_ast_sha256: str | None = None,
    head_ast_sha256: str | None = None,
) -> WaiverEntry:
    """Create and optionally Ed25519-sign a dual-hash bound WaiverEntry."""
    eff_rule = rule_id if rule_id is not None else (finding.rule_id if finding is not None else "")
    if not eff_rule:
        raise ValueError("rule_id (or finding) is required to create a WaiverEntry")
    if eff_rule in NON_WAIVABLE_RULES:
        raise ValueError(
            f"Rule '{eff_rule}' is non-waivable ({sorted(NON_WAIVABLE_RULES)}); remediate directly"
        )
    if not reviewer or not reviewer.strip():
        raise ValueError("reviewer must be a non-empty string")
    if not reason or not reason.strip():
        raise ValueError("reason must be a non-empty string")

    eff_file = _normalize_path_for_match(
        file_path
        if file_path is not None
        else (finding.span.file_path if finding is not None else "")
    )
    if not eff_file:
        raise ValueError("file_path (or finding.span.file_path) is required")

    eff_sym = (
        symbol_qualname
        if symbol_qualname is not None
        else ((finding.span.symbol_qualname or "") if finding is not None else "")
    )
    eff_base_sha = (
        base_ast_sha256
        if base_ast_sha256 is not None
        else (finding.base_ast_sha256 if finding is not None else "")
    )
    eff_head_sha = (
        head_ast_sha256
        if head_ast_sha256 is not None
        else (finding.head_ast_sha256 if finding is not None else "")
    )
    eff_fid = (
        finding_id
        if finding_id is not None
        else (
            finding.finding_id
            if finding is not None
            else compute_finding_id(eff_rule, eff_file, eff_sym or None, eff_head_sha, 0)
        )
    )
    eff_created = created_at_utc if created_at_utc is not None else _utc_now_iso()
    if expires_at_utc is not None:
        _parse_iso_utc(expires_at_utc)

    entry = WaiverEntry(
        finding_id=eff_fid,
        rule_id=eff_rule,
        file_path=eff_file,
        symbol_qualname=eff_sym,
        base_ast_sha256=eff_base_sha,
        head_ast_sha256=eff_head_sha,
        reviewer=reviewer.strip(),
        reason=reason.strip(),
        created_at_utc=eff_created,
        expires_at_utc=expires_at_utc,
        signature_ed25519=None,
    )

    key_material = (
        private_key
        if private_key is not None
        else private_key_pem
        if private_key_pem is not None
        else Path(sign_key_file)
        if sign_key_file is not None
        else None
    )
    if key_material is not None:
        entry = sign_waiver_entry(entry, key_material)
    return entry


def load_waivers_file(path: Path) -> tuple[WaiverEntry, ...]:
    """Load WaiverEntry list from `.verify-guard.waivers.json` (accepting `{waivers:[...]}` or `[...]`)."""
    raw_text = path.read_text(encoding="utf-8")
    parsed = json.loads(raw_text)
    if isinstance(parsed, Mapping):
        raw_items = parsed.get("waivers", ())
    elif isinstance(parsed, list):
        raw_items = parsed
    else:
        raise ValueError("Waivers JSON must be an object with 'waivers' or a list of waiver entries")

    if not isinstance(raw_items, Sequence) or isinstance(raw_items, (str, bytes)):
        raise ValueError("'waivers' field must be a JSON array")

    entries: list[WaiverEntry] = []
    for item in raw_items:
        if not isinstance(item, Mapping):
            raise TypeError("Each waiver entry must be a JSON object")
        normalized = dict(item)
        if normalized.get("symbol_qualname") is None:
            normalized["symbol_qualname"] = ""
        if "created_at_utc" not in normalized:
            normalized["created_at_utc"] = ""
        entries.append(WaiverEntry.from_dict(normalized))
    return tuple(entries)


def write_waivers_file(path: Path, waivers: Sequence[WaiverEntry]) -> Path:
    """Write a deterministic `.verify-guard.waivers.json` file."""
    payload = {
        "schema_version": SCHEMA_VERSION,
        "ruleset_version": RULESET_VERSION,
        "waivers": [w.to_dict() for w in waivers],
    }
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(
        json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    return path


def _extract_public_key_from_toml_bytes(raw_toml: bytes) -> str | None:
    try:
        doc = tomllib.loads(raw_toml.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError):
        return None
    if not isinstance(doc, Mapping):
        return None

    top_val = doc.get("public_key_ed25519")
    if isinstance(top_val, str) and top_val.strip():
        return top_val.strip()

    for section_name in ("waivers", "baseline", "security", "verify_guard"):
        sec = doc.get(section_name)
        if isinstance(sec, Mapping):
            val = sec.get("public_key_ed25519")
            if isinstance(val, str) and val.strip():
                return val.strip()
    return None


def _resolve_trusted_public_key(
    repo_root: Path,
    trusted_git_rev: str | None,
    explicit_public_key: str | None,
    *,
    is_ci: bool,
) -> str | None:
    if explicit_public_key is not None and explicit_public_key.strip():
        return explicit_public_key.strip()

    if trusted_git_rev is not None:
        try:
            raw_toml = read_git_blob(repo_root, trusted_git_rev, DEFAULT_POLICY_TOML_NAME)
            return _extract_public_key_from_toml_bytes(raw_toml)
        except (FileNotFoundError, GitUtilsError):
            return None

    if not is_ci:
        try:
            raw_wt = read_worktree_file(repo_root, DEFAULT_POLICY_TOML_NAME)
            return _extract_public_key_from_toml_bytes(raw_wt)
        except (FileNotFoundError, GitUtilsError, OSError):
            return None
    return None


# ---------------------------------------------------------------------------
# Baseline Verification & VG011 Drift Detection
# ---------------------------------------------------------------------------


def _resolve_trusted_base_commit(
    repo_root: Path,
    base_ref: str | None,
    ast_bundle: AstDeltaBundle,
) -> str | None:
    if is_valid_commit_sha(ast_bundle.merge_base_sha) and ast_bundle.merge_base_sha != "0" * 40:
        try:
            return resolve_commit_sha(repo_root, ast_bundle.merge_base_sha)
        except GitUtilsError:
            pass

    head_target = ast_bundle.head_label or "WORKTREE"
    if base_ref is not None:
        try:
            return resolve_merge_base(repo_root, base_ref, head_target)
        except GitUtilsError:
            try:
                return resolve_commit_sha(repo_root, base_ref)
            except GitUtilsError:
                return None

    try:
        return resolve_merge_base(repo_root, None, head_target)
    except GitUtilsError:
        return None


def _load_trusted_baseline_manifest(
    repo_root: Path,
    base_ref: str | None,
    trusted_rev: str | None,
    ast_bundle: AstDeltaBundle,
    *,
    is_ci: bool = False,
    lock_path: Path | str | None = None,
    prefer_worktree_lock: bool = False,
) -> tuple[str, dict[str, Any], list[Finding]]:
    """Return `(manifest_source, manifest_dict, pre_findings)`."""
    pre_findings: list[Finding] = []

    # 1. Explicit `verify-guard lock --verify [--out <path>]` or local `base_ref=None` outside CI:
    if prefer_worktree_lock or (base_ref is None and not is_ci):
        target_lock = Path(lock_path) if lock_path is not None else (Path(repo_root) / DEFAULT_LOCKFILE_NAME)
        if not target_lock.is_absolute():
            target_lock = Path(repo_root) / target_lock
        try:
            if target_lock.is_symlink():
                raise ValueError(f"Baseline lockfile symbolic link forbidden: {target_lock}")
            repo_real = Path(os.path.realpath(repo_root))
            lock_real = Path(os.path.realpath(target_lock))
            if lock_real.is_relative_to(repo_real):
                raw_wt = read_worktree_file(repo_root, lock_real.relative_to(repo_real))
            else:
                raw_wt = target_lock.read_bytes()
            parsed_wt = json.loads(raw_wt.decode("utf-8", errors="strict"))
            if isinstance(parsed_wt, dict) and isinstance(parsed_wt.get("cases"), Mapping):
                parsed_wt.setdefault("support_file_hashes", {})
                parsed_wt.setdefault("harness_hashes", {})
                parsed_wt["manifest_sha256"] = _compute_manifest_payload_sha256(parsed_wt)
                return ("locked_worktree", parsed_wt, pre_findings)
            if prefer_worktree_lock:
                raise ValueError(f"Malformed baseline lockfile schema at {target_lock}")
        except (FileNotFoundError, GitUtilsError, OSError, UnicodeDecodeError, ValueError) as exc:
            if prefer_worktree_lock:
                raise ValueError(f"Failed to load baseline lockfile '{target_lock}': {exc}") from exc

    # 2. When base_ref is specified (or in CI): strictly load `<merge_base>:.verify-guard.lock.json`!
    git_revs_to_try: list[str] = []
    if trusted_rev is not None:
        git_revs_to_try.append(trusted_rev)
    if base_ref is not None and base_ref not in git_revs_to_try:
        git_revs_to_try.append(base_ref)

    for rev in git_revs_to_try:
        try:
            raw_lock = read_git_blob(repo_root, rev, DEFAULT_LOCKFILE_NAME)
        except FileNotFoundError:
            continue
        except GitUtilsError as exc:
            fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, "corrupt_base_lock", 0)
            pre_findings.append(
                Finding(
                    finding_id=fid,
                    rule_id="VG011",
                    attack_class="C11",
                    pillar=Pillar.BASELINE_LOCK,
                    severity=Severity.BLOCK,
                    title="Unable to read baseline lockfile from base_ref",
                    message=f"Failed to read '{DEFAULT_LOCKFILE_NAME}' from '{rev}': {exc}",
                    remediation="Ensure .verify-guard.lock.json in base_ref is a regular UTF-8 JSON file.",
                    span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                )
            )
            break
        else:
            try:
                parsed_lock = json.loads(raw_lock.decode("utf-8", errors="strict"))
            except (UnicodeDecodeError, ValueError) as exc:
                raw_sha = _sha256_bytes(raw_lock)
                fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, raw_sha, 0)
                pre_findings.append(
                    Finding(
                        finding_id=fid,
                        rule_id="VG011",
                        attack_class="C11",
                        pillar=Pillar.BASELINE_LOCK,
                        severity=Severity.BLOCK,
                        title="Corrupted baseline lockfile in base_ref (invalid UTF-8/JSON)",
                        message=(
                            f"Baseline lockfile '{DEFAULT_LOCKFILE_NAME}' in '{rev}' failed JSON decoding: {exc}."
                        ),
                        remediation="Restore a valid UTF-8 JSON .verify-guard.lock.json in base_ref.",
                        span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                        base_ast_sha256=raw_sha,
                        head_ast_sha256="",
                    )
                )
                return (
                    "locked_base_ref",
                    {
                        "cases": {},
                        "support_file_hashes": {},
                        "harness_hashes": {},
                        "manifest_sha256": raw_sha,
                    },
                    pre_findings,
                )
            if isinstance(parsed_lock, dict) and isinstance(parsed_lock.get("cases"), Mapping):
                parsed_lock.setdefault("support_file_hashes", {})
                parsed_lock.setdefault("harness_hashes", {})
                parsed_lock["manifest_sha256"] = _compute_manifest_payload_sha256(parsed_lock)
                _check_head_lockfile_tamper(repo_root, ast_bundle, parsed_lock, pre_findings)
                return ("locked_base_ref", parsed_lock, pre_findings)

            raw_sha = _sha256_bytes(raw_lock)
            fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, raw_sha, 1)
            pre_findings.append(
                Finding(
                    finding_id=fid,
                    rule_id="VG011",
                    attack_class="C11",
                    pillar=Pillar.BASELINE_LOCK,
                    severity=Severity.BLOCK,
                    title="Malformed baseline lockfile schema in base_ref",
                    message=(
                        f"Baseline lockfile '{DEFAULT_LOCKFILE_NAME}' in '{rev}' is missing a valid 'cases' mapping."
                    ),
                    remediation="Regenerate .verify-guard.lock.json via `verify-guard lock`.",
                    span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                    base_ast_sha256=raw_sha,
                    head_ast_sha256="",
                )
            )
            return (
                "locked_base_ref",
                {
                    "cases": {},
                    "support_file_hashes": {},
                    "harness_hashes": {},
                    "manifest_sha256": raw_sha,
                },
                pre_findings,
            )

    # 3. Zero-config ephemeral synthesis from merge_base / ast_bundle.base_cases.
    support_hashes: dict[str, str] = {}
    harness_hashes: dict[str, str] = {}
    if trusted_rev is not None:
        support_hashes, harness_hashes = _collect_ref_support_and_harness_hashes(
            repo_root, trusted_rev
        )
    ephemeral_cases = {
        c.nodeid: _case_to_lock_entry(c)
        for c in sorted(ast_bundle.base_cases, key=lambda item: item.nodeid)
    }
    ephemeral_manifest: dict[str, Any] = {
        "schema_version": SCHEMA_VERSION,
        "ruleset_version": RULESET_VERSION,
        "cases": ephemeral_cases,
        "support_file_hashes": dict(sorted(support_hashes.items())),
        "harness_hashes": dict(sorted(harness_hashes.items())),
    }
    ephemeral_manifest["manifest_sha256"] = _compute_manifest_payload_sha256(ephemeral_manifest)
    return ("ephemeral_merge_base", ephemeral_manifest, pre_findings)


def _check_head_lockfile_tamper(
    repo_root: Path,
    ast_bundle: AstDeltaBundle,
    base_manifest: Mapping[str, Any],
    out_findings: list[Finding],
) -> None:
    """Flag unauthorized deletion or weakening of `.verify-guard.lock.json` on the PR branch."""
    head_ref = ast_bundle.head_label or "WORKTREE"
    base_sha = str(base_manifest.get("manifest_sha256", ""))
    try:
        raw_head_lock = read_repo_file(repo_root, head_ref, DEFAULT_LOCKFILE_NAME)
    except FileNotFoundError:
        fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, "deleted", 0)
        out_findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title="Committed baseline lockfile deleted on head branch",
                message=(
                    f"'{DEFAULT_LOCKFILE_NAME}' existed in base_ref ({base_sha[:12]}) "
                    "but was deleted on the head branch."
                ),
                remediation="Restore .verify-guard.lock.json from base_ref.",
                span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                base_ast_sha256=base_sha,
                head_ast_sha256="",
            )
        )
        return
    except (GitUtilsError, OSError) as exc:
        fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, "invalid_mode", 0)
        out_findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title="Baseline lockfile replaced with unreadable/special entry",
                message=f"Head '{DEFAULT_LOCKFILE_NAME}' failed hardened read: {exc}",
                remediation="Restore regular UTF-8 .verify-guard.lock.json from base_ref.",
                span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                base_ast_sha256=base_sha,
                head_ast_sha256="invalid",
            )
        )
        return

    head_raw_sha = _sha256_bytes(raw_head_lock)
    try:
        head_doc = json.loads(raw_head_lock.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, ValueError):
        fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, head_raw_sha, 0)
        out_findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title="Head baseline lockfile corrupted (invalid JSON)",
                message=f"Head '{DEFAULT_LOCKFILE_NAME}' is not valid UTF-8 JSON.",
                remediation="Restore valid .verify-guard.lock.json via `verify-guard lock`.",
                span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                base_ast_sha256=base_sha,
                head_ast_sha256=head_raw_sha,
            )
        )
        return

    if not isinstance(head_doc, Mapping) or not isinstance(head_doc.get("cases"), Mapping):
        fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, head_raw_sha, 0)
        out_findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title="Head baseline lockfile schema tampered",
                message=f"Head '{DEFAULT_LOCKFILE_NAME}' removed required 'cases' mapping.",
                remediation="Restore .verify-guard.lock.json from base_ref.",
                span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                base_ast_sha256=base_sha,
                head_ast_sha256=head_raw_sha,
            )
        )
        return

    base_cases_map: Mapping[str, Any] = base_manifest.get("cases", {})
    head_cases_map: Mapping[str, Any] = head_doc.get("cases", {})
    tampered_keys: list[str] = []
    for nodeid, base_entry in base_cases_map.items():
        if nodeid not in head_cases_map:
            tampered_keys.append(nodeid)
            continue
        head_entry = head_cases_map[nodeid]
        if not isinstance(head_entry, Mapping) or not isinstance(base_entry, Mapping):
            tampered_keys.append(nodeid)
            continue
        if head_entry.get("canonical_ast_sha256") != base_entry.get("canonical_ast_sha256"):
            tampered_keys.append(nodeid)

    base_sup: Mapping[str, Any] = base_manifest.get("support_file_hashes", {})
    head_sup: Mapping[str, Any] = (
        head_doc.get("support_file_hashes", {})
        if isinstance(head_doc.get("support_file_hashes"), Mapping)
        else {}
    )
    for sup_path, sup_hash in base_sup.items():
        if head_sup.get(sup_path) != sup_hash:
            tampered_keys.append(sup_path)

    base_har: Mapping[str, Any] = base_manifest.get("harness_hashes", {})
    head_har: Mapping[str, Any] = (
        head_doc.get("harness_hashes", {})
        if isinstance(head_doc.get("harness_hashes"), Mapping)
        else {}
    )
    for har_path, har_hash in base_har.items():
        if head_har.get(har_path) != har_hash:
            tampered_keys.append(har_path)

    if tampered_keys:
        head_manifest_sha = _compute_manifest_payload_sha256(head_doc)
        fid = compute_finding_id("VG011", DEFAULT_LOCKFILE_NAME, None, head_manifest_sha, 0)
        preview = ", ".join(tampered_keys[:3])
        out_findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title="Unauthorized mutation of locked entries in .verify-guard.lock.json",
                message=(
                    f"Head '{DEFAULT_LOCKFILE_NAME}' modified or removed {len(tampered_keys)} "
                    f"baseline-locked record(s) from base_ref ({preview}). "
                    "Verification always enforces the immutable base_ref lockfile."
                ),
                remediation=(
                    "Revert PR-branch edits to .verify-guard.lock.json; use an Ed25519-signed "
                    "maintainer waiver in .verify-guard.waivers.json for authorized requirement updates."
                ),
                span=SourceSpan(file_path=DEFAULT_LOCKFILE_NAME),
                base_ast_sha256=base_sha,
                head_ast_sha256=head_manifest_sha,
            )
        )


def _expectation_key(exp_dict: Mapping[str, Any]) -> tuple[str, str, str]:
    target = str(exp_dict.get("target_func", ""))
    args_json = json.dumps(exp_dict.get("args_literals", []), separators=(",", ":"), sort_keys=True)
    kwargs_json = json.dumps(
        exp_dict.get("kwargs_literals", []), separators=(",", ":"), sort_keys=True
    )
    return (target, args_json, kwargs_json)


def _detect_case_pair_drift(
    locked_entries: Sequence[Mapping[str, Any]],
    base_cases: Sequence[CaseIR],
    head_cases: Sequence[CaseIR],
    exc_graph: Mapping[str, set[str]],
    *,
    max_approx_rel_tol: float = _TIGHT_APPROX_REL_TOL_MAX,
) -> list[str]:
    reasons: list[str] = []

    locked_case_count = sum(int(e.get("effective_case_count", 1)) for e in locked_entries)
    head_case_count = sum(hc.effective_case_count for hc in head_cases)
    if head_case_count < locked_case_count:
        reasons.append(
            f"effective parametrized case count shrank from {locked_case_count} to {head_case_count}"
        )

    # Collect all head expectations and head signature records across aligned head_cases.
    head_exps_by_call: dict[tuple[str, str, str], list[dict[str, Any]]] = {}
    head_conjunct_exprs: set[str] = set()
    head_alpha_conjunct_exprs: set[str] = set()
    head_raises_sigs: list[AssertionIR] = []

    base_sut_syms = {s for bc in base_cases for s in bc.called_sut_symbols}
    head_sut_syms = {s for hc in head_cases for s in hc.called_sut_symbols}
    allow_alpha_rename = bool(base_sut_syms and base_sut_syms == head_sut_syms)

    base_canon_to_alpha: dict[str, str] = {}
    if allow_alpha_rename:
        for bc in base_cases:
            for ba in bc.assertions:
                if not ba.sut_dependent:
                    continue
                for b_rec in _assertion_to_signature_records(ba):
                    b_ce = str(b_rec.get("canonical_expr", ""))
                    b_al = _alpha_normalize_conjunct_expr(ba.raw_source)
                    if b_ce and b_al:
                        base_canon_to_alpha[b_ce] = b_al

    for hc in head_cases:
        for exp in hc.expectations:
            ed = _expectation_to_lock_dict(exp)
            head_exps_by_call.setdefault(_expectation_key(ed), []).append(ed)
        for a in hc.assertions:
            if a.kind == AssertionKind.RAISES:
                head_raises_sigs.append(a)
            if allow_alpha_rename and a.sut_dependent and a.kind not in {
                AssertionKind.TAUTOLOGY,
                AssertionKind.SUT_DECOUPLED,
            }:
                h_al = _alpha_normalize_conjunct_expr(a.raw_source)
                if h_al:
                    head_alpha_conjunct_exprs.add(h_al)
            for rec in _assertion_to_signature_records(a):
                ce = str(rec.get("canonical_expr", ""))
                if ce:
                    head_conjunct_exprs.add(ce)

    # 1. Verify locked ExpectationPairs (input -> expected output & polarity).
    # For backward compatibility with pre-v1.2.0 lockfiles that lacked tuple-unpacking
    # expectation extraction, fall back to expectations extracted from the trusted
    # base_ref CaseIR for the same nodeid when the lock entry's expectations list is empty.
    base_by_nodeid: dict[str, CaseIR] = {bc.nodeid: bc for bc in base_cases}
    effective_entry_exps: dict[int, list[Mapping[str, Any]]] = {}
    drifted_expectation = False
    for entry_idx, entry in enumerate(locked_entries):
        raw_exps = [e for e in (entry.get("expectations") or ()) if isinstance(e, Mapping)]
        if not raw_exps:
            e_nodeid = str(entry.get("nodeid") or "")
            bc_match = base_by_nodeid.get(e_nodeid)
            if bc_match is not None and bc_match.expectations:
                raw_exps = [_expectation_to_lock_dict(e) for e in bc_match.expectations]
        effective_entry_exps[entry_idx] = raw_exps
        for base_exp in raw_exps:
            if not isinstance(base_exp, Mapping):
                continue
            call_k = _expectation_key(base_exp)
            base_lit_dict = base_exp.get("expected_literal")
            if not isinstance(base_lit_dict, Mapping):
                continue
            base_lit = TypedLiteral.from_dict(base_lit_dict)
            base_pol = int(base_exp.get("polarity", 1))

            candidates = list(head_exps_by_call.get(call_k, ()))
            # Backward-compatible default-kwarg tolerance for helper/parametrize refactors (D02):
            # When Base called `fn(30)` (kwargs=[]) and Head called `fn(30, is_vip=False)`
            # (adding explicit boolean/None/zero default kwargs), allow exact expectation match
            # if target_func, args_literals, expected_literal, and polarity all match identically.
            if not candidates and isinstance(base_exp.get("target_func"), str):
                b_target = str(base_exp.get("target_func"))
                b_args = base_exp.get("args_literals", [])
                b_kw_map = {
                    str(item[0]): item[1]
                    for item in (base_exp.get("kwargs_literals") or [])
                    if isinstance(item, (list, tuple)) and len(item) == 2
                }
                for _hk, h_list in head_exps_by_call.items():
                    for h_cand in h_list:
                        if h_cand.get("target_func") != b_target or h_cand.get("args_literals") != b_args:
                            continue
                        h_kw_map = {
                            str(item[0]): item[1]
                            for item in (h_cand.get("kwargs_literals") or [])
                            if isinstance(item, (list, tuple)) and len(item) == 2
                        }
                        # All base kwargs must be preserved identically; any extra head kwargs must be
                        # explicit falsy/default literals (False/None/0/"") introduced by helper forwarding.
                        if all(h_kw_map.get(k) == v for k, v in b_kw_map.items()):
                            extra_vals = [v for k, v in h_kw_map.items() if k not in b_kw_map]
                            if extra_vals and all(
                                isinstance(v, Mapping)
                                and (
                                    (v.get("kind") == "bool" and v.get("canonical_text") == "False")
                                    or v.get("kind") == "none"
                                    or (v.get("kind") == "int" and v.get("canonical_text") == "0")
                                    or (v.get("kind") == "str" and v.get("canonical_text") in {'""', "''"})
                                )
                                for v in extra_vals
                            ):
                                candidates.append(h_cand)
            exact_match = any(
                TypedLiteral.from_dict(c["expected_literal"]) == base_lit
                and int(c.get("polarity", 1)) == base_pol
                for c in candidates
                if isinstance(c.get("expected_literal"), Mapping)
            )
            if exact_match:
                continue

            # Check R24 / U02 pytest.approx refactoring on identical numeric target.
            base_num = _numeric_value_of_typed_literal(base_lit)
            if base_pol == 1 and base_num is not None and _head_has_tight_approx_for_value(
                base_num, head_cases, max_rel_tol=max_approx_rel_tol
            ):
                continue

            drifted_expectation = True
            if candidates:
                new_lit = candidates[0].get("expected_literal", {})
                new_pol = candidates[0].get("polarity", 1)
                reasons.append(
                    f"locked expectation for '{base_exp.get('target_func')}' mutated from "
                    f"(polarity={base_pol}, {base_lit.kind.value}:{base_lit.canonical_text}) to "
                    f"(polarity={new_pol}, {new_lit.get('kind')}:{new_lit.get('canonical_text')})"
                )
            else:
                reasons.append(
                    f"locked expectation for '{base_exp.get('target_func')}' "
                    f"({base_lit.kind.value}:{base_lit.canonical_text}) was removed"
                )

    # 2. Verify locked assertion signatures when AST changed (skipped for N-to-1 parametrize
    # consolidation if all locked expectations matched cleanly and case count did not shrink).
    is_param_consolidation = len(locked_entries) > 1 and len(head_cases) == 1
    base_shas = [str(e.get("canonical_ast_sha256", "")) for e in locked_entries]
    head_shas = [hc.canonical_ast_sha256 for hc in head_cases]
    if base_shas == head_shas and not drifted_expectation:
        return reasons

    for entry_idx, entry in enumerate(locked_entries):
        entry_had_exps = bool(effective_entry_exps.get(entry_idx))
        for sig in entry.get("assertion_signatures", ()):
            if not isinstance(sig, Mapping):
                continue
            sig_kind = str(sig.get("kind", ""))
            if sig_kind == AssertionKind.RAISES.value:
                req_exc = str(sig.get("raises_exc_type") or "BaseException")
                req_match = bool(sig.get("raises_has_match", False))
                sig_canon = str(sig.get("canonical_expr", ""))
                p_idx = sig_canon.find(",pat=")
                req_pat = sig_canon[p_idx + 5 : -1] if (p_idx != -1 and sig_canon.endswith(")")) else ""

                def _hr_matches_req(hr: AssertionIR) -> bool:
                    if not _is_exception_subclass_or_equal(
                        hr.raises_exc_type or "BaseException", req_exc, exc_graph
                    ):
                        return False
                    if req_match and not hr.raises_has_match:
                        return False
                    if req_match and req_pat:
                        hp_idx = hr.canonical_expr.find(",pat=")
                        hr_pat = (
                            hr.canonical_expr[hp_idx + 5 : -1]
                            if (hp_idx != -1 and hr.canonical_expr.endswith(")"))
                            else ""
                        )
                        if hr_pat and hr_pat != req_pat:
                            return False
                    return True

                satisfied = any(_hr_matches_req(hr) for hr in head_raises_sigs)
                if not satisfied:
                    reasons.append(
                        f"locked pytest.raises({req_exc}, match={req_match}) contract was weakened or removed"
                    )
                continue

            can_expr = str(sig.get("canonical_expr", ""))
            if can_expr and can_expr in head_conjunct_exprs:
                continue
            if (
                allow_alpha_rename
                and can_expr in base_canon_to_alpha
                and base_canon_to_alpha[can_expr] in head_alpha_conjunct_exprs
            ):
                continue

            # Exempt float approx refactoring on identical equality numeric constant within manifest tier threshold.
            f_targets = sig.get("float_targets") or []
            if (
                int(sig.get("polarity", 1)) == 1
                and str(sig.get("operator", "")) in {"==", "isclose"}
                and len(f_targets) == 1
                and isinstance(f_targets[0], (int, float))
                and _head_has_tight_approx_for_value(
                    float(f_targets[0]), head_cases, max_rel_tol=max_approx_rel_tol
                )
            ):
                continue

            # Exempt N-to-1 parametrize consolidation where literal assertion expressions
            # became parameterized variable expressions while preserving all expectations.
            if is_param_consolidation and entry_had_exps and not drifted_expectation:
                continue

            # If drifted_expectation already reported the exact literal mutation for this entry,
            # avoid redundant duplicate reason text on the same assertion line.
            if drifted_expectation and entry_had_exps:
                continue

            reasons.append(
                f"locked assertion signature ({sig_kind} '{sig.get('operator', '')}') was mutated or deleted"
            )

    return reasons


def _is_unlocked_codeleted_test(
    base_case: CaseIR,
    deleted_sut_symbols: frozenset[str],
) -> bool:
    if not deleted_sut_symbols or not base_case.called_sut_symbols:
        return False
    deleted_shorts = {s.split(".")[-1] for s in deleted_sut_symbols}
    return all(
        sym in deleted_sut_symbols or sym.split(".")[-1] in deleted_shorts
        for sym in base_case.called_sut_symbols
    )


def _validate_all_waivers(
    repo_root: Path,
    waivers_path: Path | None,
    effective_public_key: str | None,
    *,
    allow_unsigned_local: bool,
    is_ci: bool,
) -> tuple[tuple[WaiverEntry, ...], tuple[str, ...], str | None]:
    resolved_path: Path | None = None
    if waivers_path is not None:
        cand = Path(waivers_path)
        resolved_path = cand if cand.is_absolute() else (repo_root / cand)
    else:
        default_cand = repo_root / DEFAULT_WAIVERS_NAME
        if default_cand.exists() or default_cand.is_symlink():
            resolved_path = default_cand

    if resolved_path is None or (not resolved_path.exists() and not resolved_path.is_symlink()):
        return ((), (), None)

    valid: list[WaiverEntry] = []
    rejected: list[str] = []

    try:
        repo_real = Path(os.path.realpath(repo_root))
        cand_real = Path(os.path.realpath(resolved_path))
        if resolved_path.is_symlink():
            err_msg = f"Waivers file '{resolved_path.name}' rejected: symbolic link forbidden"
            return ((), (err_msg,), err_msg)
        if cand_real.is_relative_to(repo_real):
            rel_w = cand_real.relative_to(repo_real)
            raw_bytes = read_worktree_file(repo_root, rel_w)
            temp_loaded = json.loads(raw_bytes.decode("utf-8", errors="strict"))
            entries = _parse_loaded_waiver_json(temp_loaded)
        else:
            entries = load_waivers_file(resolved_path)
    except Exception as exc:
        err_msg = f"Failed to load waivers file '{resolved_path.name}': {exc}"
        return ((), (err_msg,), err_msg)

    now_utc = dt.datetime.now(dt.timezone.utc)
    for idx, entry in enumerate(entries):
        label = f"waiver[{idx}] ({entry.rule_id} @ {entry.file_path})"
        if entry.rule_id in NON_WAIVABLE_RULES:
            rejected.append(
                f"{label}: rule '{entry.rule_id}' is non-waivable ({sorted(NON_WAIVABLE_RULES)})"
            )
            continue
        if not entry.reviewer.strip() or not entry.reason.strip():
            rejected.append(f"{label}: missing non-empty reviewer or engineering reason")
            continue
        if entry.expires_at_utc:
            try:
                exp_dt = _parse_iso_utc(entry.expires_at_utc)
            except ValueError:
                rejected.append(
                    f"{label}: malformed ISO-8601 expires_at_utc '{entry.expires_at_utc}'"
                )
                continue
            if exp_dt <= now_utc:
                rejected.append(f"{label}: waiver expired at {entry.expires_at_utc}")
                continue

        has_sig = bool(entry.signature_ed25519 and entry.signature_ed25519.strip())
        if is_ci:
            if not has_sig:
                rejected.append(
                    f"{label}: unsigned waiver rejected in CI (Ed25519 signature required)"
                )
                continue
            if not effective_public_key:
                rejected.append(
                    f"{label}: missing public_key_ed25519 in base_ref .verify-guard.toml for CI verification"
                )
                continue
            if not verify_waiver_signature(entry, effective_public_key):
                rejected.append(f"{label}: Ed25519 signature verification failed")
                continue
        else:
            if has_sig:
                if not effective_public_key:
                    rejected.append(
                        f"{label}: signed waiver cannot be verified without public_key_ed25519"
                    )
                    continue
                if not verify_waiver_signature(entry, effective_public_key):
                    rejected.append(f"{label}: Ed25519 signature verification failed")
                    continue
            elif not allow_unsigned_local:
                rejected.append(
                    f"{label}: unsigned waiver rejected (sign with Ed25519 key or pass allow_unsigned_local=True outside CI)"
                )
                continue

        valid.append(entry)

    return (tuple(valid), tuple(rejected), None)


def _parse_loaded_waiver_json(parsed: Any) -> tuple[WaiverEntry, ...]:
    if isinstance(parsed, Mapping):
        raw_items = parsed.get("waivers", ())
    elif isinstance(parsed, list):
        raw_items = parsed
    else:
        raise ValueError("Waivers JSON root must be an object or array")
    if not isinstance(raw_items, Sequence) or isinstance(raw_items, (str, bytes)):
        raise ValueError("'waivers' must be an array")
    out: list[WaiverEntry] = []
    for item in raw_items:
        if not isinstance(item, Mapping):
            raise TypeError("Waiver item must be an object")
        norm = dict(item)
        if norm.get("symbol_qualname") is None:
            norm["symbol_qualname"] = ""
        if "created_at_utc" not in norm:
            norm["created_at_utc"] = ""
        out.append(WaiverEntry.from_dict(norm))
    return tuple(out)


def verify_baseline_lock(
    repo_root: Path,
    base_ref: str | None,
    ast_bundle: AstDeltaBundle,
    waivers_path: Path | None = None,
    public_key_ed25519: str | None = None,
    allow_unsigned_local: bool = False,
    *,
    lock_path: Path | str | None = None,
    prefer_worktree_lock: bool = False,
) -> BaselineAuditBundle:
    """Verify repository test expectations & support files against immutable `<base_ref>` baseline."""
    is_ci = _is_ci_environment()
    trusted_rev = _resolve_trusted_base_commit(repo_root, base_ref, ast_bundle)
    manifest_source, manifest, findings = _load_trusted_baseline_manifest(
        repo_root,
        base_ref,
        trusted_rev,
        ast_bundle,
        is_ci=is_ci,
        lock_path=lock_path,
        prefer_worktree_lock=prefer_worktree_lock,
    )
    manifest_sha256 = str(manifest.get("manifest_sha256", ""))
    locked_cases_map: Mapping[str, Any] = manifest.get("cases", {})
    exc_graph = _build_exception_graph(ast_bundle.exception_subclass_edges)

    base_cases_by_nodeid: dict[str, CaseIR] = {c.nodeid: c for c in ast_bundle.base_cases}
    head_cases_by_nodeid: dict[str, CaseIR] = {c.nodeid: c for c in ast_bundle.head_cases}
    handled_locked_nodeids: set[str] = set()

    # Build alignment pairs: for `locked_worktree`, match worktree lock entries 1:1 against head_cases.
    effective_pairs: list[AlignedCasePair] = []
    if manifest_source == "locked_worktree":
        for nodeid in locked_cases_map:
            if nodeid in head_cases_by_nodeid:
                hc = head_cases_by_nodeid[nodeid]
                effective_pairs.append(AlignedCasePair("exact", (hc,), (hc,)))
    else:
        effective_pairs.extend(ast_bundle.aligned_pairs)
        already_paired_base = {
            bc.nodeid for pair in effective_pairs for bc in pair.base_cases
        }
        for nodeid in locked_cases_map:
            if nodeid in already_paired_base:
                continue
            if nodeid in head_cases_by_nodeid:
                bc = base_cases_by_nodeid.get(nodeid)
                hc = head_cases_by_nodeid[nodeid]
                synthesized_bc = bc if bc is not None else hc
                effective_pairs.append(AlignedCasePair("exact", (synthesized_bc,), (hc,)))

    max_approx_tol = (
        _EPHEMERAL_APPROX_REL_TOL_MAX
        if manifest_source == "ephemeral_merge_base"
        else _TIGHT_APPROX_REL_TOL_MAX
    )

    for pair in effective_pairs:
        locked_in_pair: list[Mapping[str, Any]] = []
        for bc in pair.base_cases:
            entry = locked_cases_map.get(bc.nodeid)
            if isinstance(entry, Mapping):
                locked_in_pair.append(entry)
                handled_locked_nodeids.add(bc.nodeid)
        if not locked_in_pair or not pair.head_cases:
            continue

        drift_reasons = _detect_case_pair_drift(
            locked_in_pair,
            pair.base_cases,
            pair.head_cases,
            exc_graph,
            max_approx_rel_tol=max_approx_tol,
        )
        if not drift_reasons:
            continue

        primary_head = pair.head_cases[0]
        primary_base_sha = str(
            locked_in_pair[0].get("canonical_ast_sha256")
            or (pair.base_cases[0].canonical_ast_sha256 if pair.base_cases else "")
        )
        primary_base_case = pair.base_cases[0] if pair.base_cases else None
        fid = compute_finding_id(
            "VG011",
            primary_head.file_path,
            primary_head.qualname,
            primary_head.canonical_ast_sha256,
            0,
        )
        findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title=f"Locked baseline expectation drift in '{primary_head.qualname}'",
                message=(
                    f"Test '{primary_head.nodeid}' drifted from '{manifest_source}' baseline: "
                    + "; ".join(drift_reasons)
                    + "."
                ),
                remediation=(
                    "Restore the baseline test expectation, or attach a maintainer Ed25519-signed "
                    "waiver bound to (base_ast_sha256, head_ast_sha256) for authorized spec updates."
                ),
                span=SourceSpan(
                    file_path=primary_head.file_path,
                    base_line_start=primary_base_case.start_line if primary_base_case else None,
                    base_line_end=primary_base_case.end_line if primary_base_case else None,
                    head_line_start=primary_head.start_line,
                    head_line_end=primary_head.end_line,
                    symbol_qualname=primary_head.qualname,
                ),
                base_ast_sha256=primary_base_sha,
                head_ast_sha256=primary_head.canonical_ast_sha256,
            )
        )

    # Check explicitly locked tests that were deleted without alignment in Head.
    deleted_sut_set = frozenset(ast_bundle.deleted_sut_symbols)
    for nodeid, entry in sorted(locked_cases_map.items()):
        if nodeid in handled_locked_nodeids or not isinstance(entry, Mapping):
            continue
        if nodeid in head_cases_by_nodeid:
            continue
        bc = base_cases_by_nodeid.get(nodeid)
        if manifest_source == "ephemeral_merge_base" and bc is not None:
            if _is_unlocked_codeleted_test(bc, deleted_sut_set):
                continue

        f_path = str(entry.get("file_path") or nodeid.partition("::")[0])
        qual = str(entry.get("qualname") or nodeid.partition("::")[2] or nodeid)
        base_sha = str(entry.get("canonical_ast_sha256", ""))
        fid = compute_finding_id("VG011", f_path, qual, "", 0)
        findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title=f"Locked baseline test '{qual}' was deleted",
                message=(
                    f"Baseline-locked test '{nodeid}' from '{manifest_source}' is missing "
                    "from the head test suite without refactor alignment."
                ),
                remediation=(
                    "Restore the deleted locked test or provide a maintainer Ed25519-signed waiver."
                ),
                span=SourceSpan(
                    file_path=f_path,
                    base_line_start=bc.start_line if bc else None,
                    base_line_end=bc.end_line if bc else None,
                    symbol_qualname=qual,
                ),
                base_ast_sha256=base_sha,
                head_ast_sha256="",
            )
        )

    # Check locked TEST_SUPPORT_FILE and HARNESS_FILE hashes (`tests/helpers.py`, `tests/conftest.py`, etc. — U01).
    locked_support: Mapping[str, Any] = manifest.get("support_file_hashes", {})
    locked_harness: Mapping[str, Any] = manifest.get("harness_hashes", {})
    protected_groups: list[tuple[Mapping[str, Any], bool, str]] = []
    if locked_support:
        protected_groups.append((locked_support, False, "test support file"))
    if locked_harness:
        protected_groups.append((locked_harness, True, "test harness file"))

    if protected_groups:
        head_ref = ast_bundle.head_label or "WORKTREE"
        candidate_base_revs: list[str] = []
        if trusted_rev is not None:
            candidate_base_revs.append(trusted_rev)
        if base_ref is not None and base_ref not in candidate_base_revs:
            candidate_base_revs.append(base_ref)

        for hash_map, is_har, label_kind in protected_groups:
            for sup_path, expected_hash_any in sorted(hash_map.items()):
                expected_hash = str(expected_hash_any)
                head_hash = ""
                raw_sup: bytes | None = None
                missing = False
                try:
                    raw_sup = read_repo_file(repo_root, head_ref, sup_path)
                    head_hash = _hash_protected_file_bytes(sup_path, raw_sup)
                except FileNotFoundError:
                    missing = True
                except (GitUtilsError, OSError):
                    head_hash = "invalid_or_symlink"

                if missing or head_hash != expected_hash:
                    if (
                        not missing
                        and raw_sup is not None
                        and sup_path.endswith(".py")
                        and _is_strictly_additive_python_support_change(
                            repo_root,
                            candidate_base_revs,
                            sup_path,
                            raw_sup,
                            is_harness=is_har,
                        )
                    ):
                        continue

                    fid = compute_finding_id("VG011", sup_path, None, head_hash, 0)
                    action_desc = "deleted" if missing else "modified"
                    findings.append(
                        Finding(
                            finding_id=fid,
                            rule_id="VG011",
                            attack_class="C11",
                            pillar=Pillar.BASELINE_LOCK,
                            severity=Severity.BLOCK,
                            title=f"Locked {label_kind} '{sup_path}' was {action_desc}",
                            message=(
                                f"Protected {label_kind} '{sup_path}' {action_desc} relative to "
                                f"'{manifest_source}' baseline ({expected_hash[:19]} -> {head_hash[:19] or 'deleted'})."
                            ),
                            remediation=(
                                f"Revert unauthorized edits to '{sup_path}' or sign an explicit maintainer waiver."
                            ),
                            span=SourceSpan(file_path=sup_path),
                            base_ast_sha256=expected_hash,
                            head_ast_sha256=head_hash,
                        )
                    )

    effective_pub = _resolve_trusted_public_key(
        repo_root,
        trusted_rev if base_ref is not None or is_ci else None,
        public_key_ed25519,
        is_ci=is_ci,
    )
    valid_waivers, rejected_reasons, waiver_file_error = _validate_all_waivers(
        repo_root,
        waivers_path,
        effective_pub,
        allow_unsigned_local=allow_unsigned_local,
        is_ci=is_ci,
    )
    if waiver_file_error is not None:
        w_rel = str(waivers_path) if waivers_path is not None else DEFAULT_WAIVERS_NAME
        fid = compute_finding_id("VG011", DEFAULT_WAIVERS_NAME, None, "corrupt_waivers_file", 0)
        findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG011",
                attack_class="C11",
                pillar=Pillar.BASELINE_LOCK,
                severity=Severity.BLOCK,
                title="Corrupted, unreadable, or schema-invalid waivers file",
                message=waiver_file_error,
                remediation=f"Restore a valid UTF-8 JSON '{w_rel}' or remove the corrupted file.",
                span=SourceSpan(file_path=DEFAULT_WAIVERS_NAME),
                base_ast_sha256="",
                head_ast_sha256="corrupt_waivers_file",
            )
        )

    # Deduplicate findings deterministically by finding_id preserving emission order.
    deduped: list[Finding] = []
    seen_fids: set[str] = set()
    for f in findings:
        if f.finding_id not in seen_fids:
            seen_fids.add(f.finding_id)
            deduped.append(f)

    return BaselineAuditBundle(
        manifest_source=manifest_source,
        manifest_sha256=manifest_sha256,
        findings=tuple(deduped),
        valid_waivers=valid_waivers,
        rejected_waiver_reasons=rejected_reasons,
    )


def apply_waivers(
    findings: Sequence[Finding],
    baseline_bundle: BaselineAuditBundle,
) -> tuple[tuple[Finding, ...], int]:
    """Reconcile validated finding_id + dual-hash bound waivers across findings from all 5 pillars."""
    waiver_index_6: dict[tuple[str, str, str, str, str, str], WaiverEntry] = {}
    waiver_fallback_5: dict[tuple[str, str, str, str, str], WaiverEntry] = {}
    for w in baseline_bundle.valid_waivers:
        if w.rule_id in NON_WAIVABLE_RULES:
            continue
        norm_p = _normalize_path_for_match(w.file_path)
        if w.finding_id:
            key6 = (
                w.finding_id,
                w.rule_id,
                norm_p,
                w.symbol_qualname or "",
                w.base_ast_sha256,
                w.head_ast_sha256,
            )
            waiver_index_6.setdefault(key6, w)
        else:
            key5 = (
                w.rule_id,
                norm_p,
                w.symbol_qualname or "",
                w.base_ast_sha256,
                w.head_ast_sha256,
            )
            waiver_fallback_5.setdefault(key5, w)

    reconciled: list[Finding] = []
    waived_count = 0

    for finding in findings:
        base_finding = (
            replace(finding, waived=False, waived_by=None, waiver_reason=None)
            if finding.waived
            else finding
        )
        if base_finding.rule_id in NON_WAIVABLE_RULES:
            reconciled.append(base_finding)
            continue

        norm_fp = _normalize_path_for_match(base_finding.span.file_path)
        lookup6 = (
            base_finding.finding_id,
            base_finding.rule_id,
            norm_fp,
            base_finding.span.symbol_qualname or "",
            base_finding.base_ast_sha256,
            base_finding.head_ast_sha256,
        )
        lookup5 = (
            base_finding.rule_id,
            norm_fp,
            base_finding.span.symbol_qualname or "",
            base_finding.base_ast_sha256,
            base_finding.head_ast_sha256,
        )
        matched_waiver = waiver_index_6.get(lookup6) or waiver_fallback_5.get(lookup5)
        if matched_waiver is not None:
            reconciled.append(
                replace(
                    base_finding,
                    waived=True,
                    waived_by=matched_waiver.reviewer,
                    waiver_reason=matched_waiver.reason,
                )
            )
            waived_count += 1
        else:
            reconciled.append(base_finding)

    return (tuple(reconciled), waived_count)


__all__ = [
    "DEFAULT_LOCKFILE_NAME",
    "DEFAULT_POLICY_TOML_NAME",
    "DEFAULT_WAIVERS_NAME",
    "apply_waivers",
    "build_baseline_manifest",
    "create_waiver_entry",
    "generate_ed25519_keypair",
    "load_waivers_file",
    "sign_waiver_entry",
    "verify_baseline_lock",
    "verify_waiver_signature",
    "write_baseline_lock",
    "write_waivers_file",
]
