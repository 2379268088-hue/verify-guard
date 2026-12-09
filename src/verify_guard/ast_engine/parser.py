"""AST semantic parser, depth-2 helper inliner, and straight-line SSA provenance engine."""

from __future__ import annotations

import ast
import builtins
from collections.abc import Collection, Mapping, Sequence
import dataclasses
from dataclasses import dataclass
import hashlib
import math
import re
from typing import Any, Final

from verify_guard.ast_canonical import (
    AstBoundExceededError,
    canonical_ast_sha256,
    canonicalize_expr,
    extract_typed_literal,
    typed_literal_from_value,
)
from verify_guard.types import (
    AssertionIR,
    AssertionKind,
    CaseIR,
    ExpectationPair,
    FileClass,
    LiteralKind,
    ProvenanceTag,
    SutBranchGuardIR,
    SutFunctionIR,
    TypedLiteral,
)

_HELPER_NAME_RE: Final[re.Pattern[str]] = re.compile(r"^(?:assert_|check_|verify_)")
_BUILTIN_NAMES: Final[frozenset[str]] = frozenset(dir(builtins))
_TEST_FUNC_RE: Final[re.Pattern[str]] = re.compile(r"^test_")
_UPPER_CONST_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Z][A-Z0-9_]+$")
_MAX_PARAMETRIZE_EXPANSION: Final[int] = 128

_PURE_STDLIB_CALLS: Final[frozenset[str]] = frozenset(
    {
        "abs",
        "all",
        "any",
        "ascii",
        "bin",
        "bool",
        "bytes",
        "callable",
        "chr",
        "complex",
        "dict",
        "divmod",
        "enumerate",
        "filter",
        "float",
        "format",
        "frozenset",
        "getattr",
        "hasattr",
        "hash",
        "hex",
        "id",
        "int",
        "isinstance",
        "issubclass",
        "iter",
        "len",
        "list",
        "map",
        "max",
        "min",
        "next",
        "oct",
        "ord",
        "pow",
        "range",
        "repr",
        "reversed",
        "round",
        "set",
        "slice",
        "sorted",
        "str",
        "sum",
        "tuple",
        "type",
        "zip",
    }
)

_ALLOWLISTED_TEST_DECORATOR_PREFIXES: Final[tuple[str, ...]] = (
    "pytest.mark.",
    "mark.",
    "pytest.fixture",
    "fixture",
    "pytest_asyncio.fixture",
    "unittest.mock.patch",
    "mock.patch",
    "patch",
    "unittest.skip",
    "unittest.expectedFailure",
    "staticmethod",
    "classmethod",
    "functools.lru_cache",
    "lru_cache",
)

_COMPARE_OP_INFO: Final[dict[type[ast.cmpop], tuple[AssertionKind, int, int, str]]] = {
    ast.Eq: (AssertionKind.COMPARE, 4, 1, "=="),
    ast.NotEq: (AssertionKind.COMPARE, 3, -1, "!="),
    ast.Lt: (AssertionKind.COMPARE, 3, 1, "<"),
    ast.LtE: (AssertionKind.COMPARE, 3, 1, "<="),
    ast.Gt: (AssertionKind.COMPARE, 3, 1, ">"),
    ast.GtE: (AssertionKind.COMPARE, 3, 1, ">="),
    ast.In: (AssertionKind.MEMBERSHIP, 3, 1, "in"),
    ast.NotIn: (AssertionKind.MEMBERSHIP, 3, -1, "not in"),
    ast.Is: (AssertionKind.IDENTITY, 4, 1, "is"),
    ast.IsNot: (AssertionKind.IDENTITY, 3, -1, "is not"),
}


def derive_module_name(file_path: str) -> str:
    """Derive an importable dotted Python module name from a repo-relative path."""
    rel = file_path.replace("\\", "/").lstrip("/")
    if rel.startswith("src/"):
        rel = rel[4:]
    if rel.endswith(".py"):
        rel = rel[:-3]
    parts = [seg for seg in rel.split("/") if seg]
    if parts and parts[-1] == "__init__":
        parts = parts[:-1]
    return ".".join(parts)


def _safe_unparse(node: ast.AST) -> str:
    try:
        return ast.unparse(node)
    except Exception:
        return ""


def _safe_canonical_expr(node: ast.AST) -> str:
    try:
        return canonicalize_expr(node)
    except (AstBoundExceededError, TypeError, ValueError):
        return _safe_unparse(node)


def _safe_canonical_sha(node: ast.AST) -> str:
    try:
        return canonical_ast_sha256(node)
    except (AstBoundExceededError, TypeError, ValueError):
        return ""


def _dotted_name(node: ast.AST) -> str | None:
    parts: list[str] = []
    cur = node
    steps = 0
    while isinstance(cur, ast.Attribute):
        steps += 1
        if steps > 64:
            return None
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
        parts.reverse()
        return ".".join(parts)
    return None


def _static_number(node: ast.AST) -> float | None:
    try:
        if isinstance(node, ast.Constant) and not isinstance(node.value, bool) and isinstance(
            node.value, (int, float)
        ):
            val = float(node.value)
            return val if math.isfinite(val) else None
        if (
            isinstance(node, ast.UnaryOp)
            and isinstance(node.op, (ast.UAdd, ast.USub))
            and isinstance(node.operand, ast.Constant)
            and not isinstance(node.operand.value, bool)
            and isinstance(node.operand.value, (int, float))
        ):
            val = float(node.operand.value)
            res = -val if isinstance(node.op, ast.USub) else val
            return res if math.isfinite(res) else None
    except OverflowError:
        return None
    return None


def _static_bool(node: ast.AST) -> bool | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, bool):
        return node.value
    return None


def _static_str(node: ast.AST) -> str | None:
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    return None


# ---------------------------------------------------------------------------
# Exception Hierarchy & Base Known Constants
# ---------------------------------------------------------------------------


def collect_exception_subclass_edges(
    trees: Sequence[tuple[str, ast.Module]],
) -> tuple[tuple[str, str], ...]:
    """Collect (SubclassName, BaseClassName) edges across parsed AST modules."""
    seen: set[tuple[str, str]] = set()
    for _file_path, tree in trees:
        for node in ast.walk(tree):
            if not isinstance(node, ast.ClassDef):
                continue
            for base in node.bases:
                base_str = _dotted_name(base) or _safe_unparse(base)
                if not base_str:
                    continue
                seen.add((node.name, base_str))
                short_base = base_str.split(".")[-1]
                if short_base and short_base != base_str:
                    seen.add((node.name, short_base))
    return tuple(sorted(seen))


def collect_enum_class_names(trees: Sequence[tuple[str, ast.Module]]) -> frozenset[str]:
    """Discover all repo-defined Enum / StrEnum / IntEnum / Flag subclasses."""
    enum_bases: set[str] = {"Enum", "IntEnum", "StrEnum", "Flag", "IntFlag", "ReprEnum"}
    changed = True
    class_bases: list[tuple[str, list[str]]] = []
    for _path, tree in trees:
        for node in ast.walk(tree):
            if isinstance(node, ast.ClassDef):
                bases = [
                    (_dotted_name(b) or _safe_unparse(b)).split(".")[-1]
                    for b in node.bases
                ]
                class_bases.append((node.name, [b for b in bases if b]))

    discovered: set[str] = set()
    while changed:
        changed = False
        for cls_name, bases in class_bases:
            if cls_name not in discovered and any(b in enum_bases or b in discovered for b in bases):
                discovered.add(cls_name)
                changed = True
    return frozenset(discovered)


def collect_base_known_constants(
    base_sut_trees: Sequence[tuple[str, ast.Module]],
) -> tuple[TypedLiteral, ...]:
    """Extract Enum members and UPPER_CASE constants strictly from Base SUT_FILEs."""
    enum_classes = collect_enum_class_names(base_sut_trees)
    out: list[TypedLiteral] = []
    seen: set[TypedLiteral] = set()

    def _record(lit: TypedLiteral) -> None:
        if lit.kind == LiteralKind.EXPR:
            return
        if lit not in seen:
            seen.add(lit)
            out.append(lit)

    for _file_path, tree in base_sut_trees:
        for stmt in tree.body:
            if isinstance(stmt, ast.Assign):
                for target in stmt.targets:
                    if isinstance(target, ast.Name) and _UPPER_CONST_RE.fullmatch(target.id):
                        _record(TypedLiteral(LiteralKind.ENUM_OR_CONST, target.id))
                        try:
                            _record(extract_typed_literal(stmt.value))
                        except AstBoundExceededError:
                            pass
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and _UPPER_CONST_RE.fullmatch(stmt.target.id)
            ):
                _record(TypedLiteral(LiteralKind.ENUM_OR_CONST, stmt.target.id))
                if stmt.value is not None:
                    try:
                        _record(extract_typed_literal(stmt.value))
                    except AstBoundExceededError:
                        pass
            elif isinstance(stmt, ast.ClassDef):
                is_enum = stmt.name in enum_classes or any(
                    (_dotted_name(b) or "").split(".")[-1].endswith(("Enum", "Flag"))
                    for b in stmt.bases
                )
                for cstmt in stmt.body:
                    targets: list[ast.AST] = []
                    val_node: ast.AST | None = None
                    if isinstance(cstmt, ast.Assign):
                        targets = list(cstmt.targets)
                        val_node = cstmt.value
                    elif isinstance(cstmt, ast.AnnAssign):
                        targets = [cstmt.target]
                        val_node = cstmt.value
                    for tgt in targets:
                        if isinstance(tgt, ast.Name) and (
                            is_enum or _UPPER_CONST_RE.fullmatch(tgt.id)
                        ):
                            _record(
                                TypedLiteral(
                                    LiteralKind.ENUM_OR_CONST,
                                    f"{stmt.name}.{tgt.id}",
                                )
                            )
                            if val_node is not None and not is_enum:
                                try:
                                    _record(extract_typed_literal(val_node))
                                except AstBoundExceededError:
                                    pass

    out.sort(key=lambda item: (item.kind.value, item.canonical_text))
    return tuple(out)


# ---------------------------------------------------------------------------
# Module-Level Constant & Helper Registry (U01 Depth-2 Helper Inlining)
# ---------------------------------------------------------------------------


class ConstantRegistry:
    """One-hop module-level constant lookup across test and test-support modules."""

    def __init__(self) -> None:
        self._by_module_and_name: dict[tuple[str, str], ast.expr] = {}
        self._by_name: dict[str, ast.expr] = {}

    def register_tree(self, file_path: str, tree: ast.Module) -> None:
        mod_name = derive_module_name(file_path)
        short_mod = mod_name.split(".")[-1] if mod_name else ""
        for stmt in tree.body:
            if isinstance(stmt, ast.Assign):
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        self._by_module_and_name[(file_path, tgt.id)] = stmt.value
                        if mod_name:
                            self._by_module_and_name[(mod_name, tgt.id)] = stmt.value
                        if short_mod:
                            self._by_module_and_name[(short_mod, tgt.id)] = stmt.value
                        self._by_name.setdefault(tgt.id, stmt.value)
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and stmt.value is not None
            ):
                name = stmt.target.id
                self._by_module_and_name[(file_path, name)] = stmt.value
                if mod_name:
                    self._by_module_and_name[(mod_name, name)] = stmt.value
                if short_mod:
                    self._by_module_and_name[(short_mod, name)] = stmt.value
                self._by_name.setdefault(name, stmt.value)

    def resolve(
        self,
        expr: ast.expr,
        *,
        file_path: str,
        imports_map: Mapping[str, str] = (),
    ) -> ast.expr | None:
        if isinstance(expr, ast.Name):
            local = self._by_module_and_name.get((file_path, expr.id))
            if local is not None:
                return local
            if isinstance(imports_map, Mapping) and expr.id in imports_map:
                imp_target = imports_map[expr.id]
                parts = imp_target.rsplit(".", 1)
                if len(parts) == 2:
                    hit = self._by_module_and_name.get((parts[0], parts[1]))
                    if hit is not None:
                        return hit
                    hit = self._by_module_and_name.get((parts[0].split(".")[-1], parts[1]))
                    if hit is not None:
                        return hit
            return self._by_name.get(expr.id)

        if isinstance(expr, ast.Attribute):
            dotted = _dotted_name(expr)
            if dotted:
                parts = dotted.rsplit(".", 1)
                if len(parts) == 2:
                    prefix, attr = parts
                    mapped_mod = (
                        imports_map.get(prefix, prefix)
                        if isinstance(imports_map, Mapping)
                        else prefix
                    )
                    for candidate_mod in (mapped_mod, mapped_mod.split(".")[-1], prefix):
                        hit = self._by_module_and_name.get((candidate_mod, attr))
                        if hit is not None:
                            return hit
                    return self._by_name.get(attr)
        return None


def _has_fixture_decorator(func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    for deco in func_node.decorator_list:
        target = deco.func if isinstance(deco, ast.Call) else deco
        dname = _dotted_name(target) or _safe_unparse(target)
        if dname == "fixture" or dname.endswith(".fixture"):
            return True
    return False


def _is_contextmanager_decorator(deco: ast.expr) -> bool:
    target = deco.func if isinstance(deco, ast.Call) else deco
    dname = _dotted_name(target) or _safe_unparse(target)
    return dname in {
        "contextmanager",
        "asynccontextmanager",
        "contextlib.contextmanager",
        "contextlib.asynccontextmanager",
    } or dname.endswith((".contextmanager", ".asynccontextmanager"))


def _exit_method_can_suppress_assertion(func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    """Return True if __exit__/__aexit__ can return a truthy value without propagating AssertionError."""
    for sub in ast.walk(func_node):
        if isinstance(sub, ast.Return) and sub.value is not None:
            if isinstance(sub.value, ast.Constant) and (
                sub.value.value is None or sub.value.value is False
            ):
                continue
            return True
    return False


def _contextmanager_func_swallows(func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    if not any(_is_contextmanager_decorator(d) for d in func_node.decorator_list):
        return False
    for sub in ast.walk(func_node):
        if isinstance(sub, (ast.Try, ast.TryStar)):
            has_yield = any(isinstance(n, (ast.Yield, ast.YieldFrom)) for s in sub.body for n in ast.walk(s))
            if has_yield:
                if _finally_discards_exception(sub.finalbody):
                    return True
                for handler in sub.handlers:
                    if not _handler_reraises_or_fails(handler.body):
                        return True
    return False


@dataclass(frozen=True, slots=True)
class HelperDef:
    name: str
    qualname: str
    file_path: str
    module_name: str
    func_node: ast.FunctionDef | ast.AsyncFunctionDef


@dataclass(frozen=True, slots=True)
class ContextManagerInfo:
    name: str
    file_path: str
    module_name: str
    swallows_exceptions: bool
    canonical_sha: str


class HelperRegistry:
    """Repo-local test helper, async coroutine, and context-manager symbol table."""

    def __init__(self) -> None:
        self._by_file_and_qual: dict[tuple[str, str], HelperDef] = {}
        self._by_mod_and_name: dict[tuple[str, str], HelperDef] = {}
        self._by_name: dict[str, HelperDef] = {}
        self._ctx_by_file_and_name: dict[tuple[str, str], ContextManagerInfo] = {}
        self._ctx_by_mod_and_name: dict[tuple[str, str], ContextManagerInfo] = {}
        self._ctx_by_name: dict[str, ContextManagerInfo] = {}

    @staticmethod
    def _is_eligible_helper_fn(
        func_node: ast.FunctionDef | ast.AsyncFunctionDef,
        *,
        in_test_class: bool = False,
    ) -> bool:
        name = func_node.name
        if _TEST_FUNC_RE.match(name) or name.startswith("pytest_"):
            return False
        if name.startswith("__") and name.endswith("__"):
            return False
        if in_test_class and name in {
            "setUp",
            "tearDown",
            "setUpClass",
            "tearDownClass",
            "asyncSetUp",
            "asyncTearDown",
        }:
            return False
        if _has_fixture_decorator(func_node):
            return False
        return True

    def register_tree(self, file_path: str, file_class: FileClass, tree: ast.Module) -> None:
        if file_class not in {
            FileClass.TEST_FILE,
            FileClass.TEST_SUPPORT_FILE,
            FileClass.HARNESS_FILE,
        }:
            return
        mod_name = derive_module_name(file_path)
        short_mod = mod_name.split(".")[-1] if mod_name else ""

        for stmt in tree.body:
            if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                if any(_is_contextmanager_decorator(d) for d in stmt.decorator_list):
                    cinfo = ContextManagerInfo(
                        name=stmt.name,
                        file_path=file_path,
                        module_name=mod_name,
                        swallows_exceptions=_contextmanager_func_swallows(stmt),
                        canonical_sha=_safe_canonical_sha(stmt),
                    )
                    self._store_ctx(cinfo, short_mod)
                elif self._is_eligible_helper_fn(stmt):
                    hdef = HelperDef(stmt.name, stmt.name, file_path, mod_name, stmt)
                    self._store(hdef, short_mod)
            elif isinstance(stmt, ast.ClassDef):
                is_tcls = _is_collectable_test_class(stmt)
                has_exit = False
                exit_swallows = False
                for cstmt in stmt.body:
                    if isinstance(cstmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        if cstmt.name in {"__exit__", "__aexit__"}:
                            has_exit = True
                            if _exit_method_can_suppress_assertion(cstmt):
                                exit_swallows = True
                        elif self._is_eligible_helper_fn(cstmt, in_test_class=is_tcls):
                            qual = f"{stmt.name}.{cstmt.name}"
                            hdef = HelperDef(cstmt.name, qual, file_path, mod_name, cstmt)
                            self._store(hdef, short_mod)
                if has_exit:
                    cinfo = ContextManagerInfo(
                        name=stmt.name,
                        file_path=file_path,
                        module_name=mod_name,
                        swallows_exceptions=exit_swallows,
                        canonical_sha=_safe_canonical_sha(stmt),
                    )
                    self._store_ctx(cinfo, short_mod)

    def _store(self, hdef: HelperDef, short_mod: str) -> None:
        self._by_file_and_qual[(hdef.file_path, hdef.qualname)] = hdef
        self._by_file_and_qual[(hdef.file_path, hdef.name)] = hdef
        if hdef.module_name:
            self._by_mod_and_name[(hdef.module_name, hdef.name)] = hdef
        if short_mod:
            self._by_mod_and_name[(short_mod, hdef.name)] = hdef
        self._by_name.setdefault(hdef.name, hdef)

    def _store_ctx(self, cinfo: ContextManagerInfo, short_mod: str) -> None:
        self._ctx_by_file_and_name[(cinfo.file_path, cinfo.name)] = cinfo
        if cinfo.module_name:
            self._ctx_by_mod_and_name[(cinfo.module_name, cinfo.name)] = cinfo
        if short_mod:
            self._ctx_by_mod_and_name[(short_mod, cinfo.name)] = cinfo
        self._ctx_by_name.setdefault(cinfo.name, cinfo)

    def resolve_context_manager(
        self,
        ctx_expr: ast.expr,
        *,
        caller_file: str,
        imports_map: Mapping[str, str] = (),
    ) -> ContextManagerInfo | None:
        target = ctx_expr.func if isinstance(ctx_expr, ast.Call) else ctx_expr
        dotted = _dotted_name(target)
        if not dotted:
            return None
        segments = dotted.split(".")
        short_name = segments[-1]
        if len(segments) == 1:
            local = self._ctx_by_file_and_name.get((caller_file, short_name))
            if local is not None:
                return local
            if short_name in imports_map:
                parts = imports_map[short_name].rsplit(".", 1)
                if len(parts) == 2:
                    for m in (parts[0], parts[0].split(".")[-1]):
                        hit = self._ctx_by_mod_and_name.get((m, parts[1]))
                        if hit is not None:
                            return hit
            return self._ctx_by_name.get(short_name)
        prefix = ".".join(segments[:-1])
        mapped = imports_map.get(prefix, prefix)
        for mod_cand in (mapped, mapped.split(".")[-1], prefix, prefix.split(".")[-1]):
            hit = self._ctx_by_mod_and_name.get((mod_cand, short_name))
            if hit is not None:
                return hit
        return self._ctx_by_name.get(short_name)

    def resolve_call(
        self,
        call_func: ast.expr,
        *,
        caller_file: str,
        enclosing_class: str | None = None,
        imports_map: Mapping[str, str] = (),
    ) -> HelperDef | None:
        dotted = _dotted_name(call_func)
        if not dotted:
            return None
        segments = dotted.split(".")
        short_name = segments[-1]
        if (
            short_name in _PURE_STDLIB_CALLS
            or _TEST_FUNC_RE.match(short_name)
            or short_name.startswith("pytest_")
        ):
            return None

        if len(segments) == 1:
            local = self._by_file_and_qual.get((caller_file, short_name))
            if local is not None:
                return local
            if short_name in imports_map:
                target = imports_map[short_name]
                parts = target.rsplit(".", 1)
                if len(parts) == 2:
                    for m in (parts[0], parts[0].split(".")[-1]):
                        hit = self._by_mod_and_name.get((m, parts[1]))
                        if hit is not None:
                            return hit
                elif len(parts) == 1 and parts[0] not in _BUILTIN_NAMES:
                    return self._by_name.get(parts[0])
                return None
            if short_name in _BUILTIN_NAMES:
                return None
            return self._by_name.get(short_name) if _HELPER_NAME_RE.match(short_name) else None

        if segments[0] in {"self", "cls"} and len(segments) == 2:
            if enclosing_class:
                hit = self._by_file_and_qual.get((caller_file, f"{enclosing_class}.{short_name}"))
                if hit is not None:
                    return hit
            return self._by_file_and_qual.get((caller_file, short_name)) or (
                self._by_name.get(short_name) if short_name not in _BUILTIN_NAMES else None
            )

        prefix = ".".join(segments[:-1])
        mapped = imports_map.get(prefix, prefix)
        for mod_candidate in (mapped, mapped.split(".")[-1], prefix, prefix.split(".")[-1]):
            hit = self._by_mod_and_name.get((mod_candidate, short_name))
            if hit is not None:
                return hit
        if prefix in imports_map:
            return None
        return self._by_name.get(short_name) if _HELPER_NAME_RE.match(short_name) else None


class SutSymbolIndex:
    """Index of repository SUT functions/methods/classes for resolving test calls and mock targets."""

    def __init__(
        self,
        sut_functions: Sequence[SutFunctionIR] = (),
        *,
        sut_class_names: Collection[str] = (),
        sut_param_defaults: Mapping[str, Mapping[str, TypedLiteral]] | None = None,
    ) -> None:
        self._all: tuple[SutFunctionIR, ...] = tuple(sut_functions)
        self._by_mod_qual: dict[tuple[str, str], SutFunctionIR] = {}
        self._by_qual_counts: dict[str, int] = {}
        self._by_qual: dict[str, SutFunctionIR] = {}
        self._by_short_name: dict[str, list[SutFunctionIR]] = {}
        self._sut_class_names: frozenset[str] = frozenset(sut_class_names)
        self._sut_class_shorts: frozenset[str] = frozenset(
            c.rsplit(".", 1)[-1] for c in sut_class_names
        )
        self._sut_param_defaults: dict[str, dict[str, TypedLiteral]] = {
            k: dict(v) for k, v in (sut_param_defaults or {}).items()
        }

        for fn in self._all:
            self._by_mod_qual[(fn.module_name, fn.qualname)] = fn
            short_mod = fn.module_name.split(".")[-1]
            if short_mod:
                self._by_mod_qual.setdefault((short_mod, fn.qualname), fn)
            self._by_qual_counts[fn.qualname] = self._by_qual_counts.get(fn.qualname, 0) + 1
            self._by_qual.setdefault(fn.qualname, fn)
            short_fn = fn.qualname.split(".")[-1]
            self._by_short_name.setdefault(short_fn, []).append(fn)

    def is_sut_class(self, raw_name: str, imports_map: Mapping[str, str] = ()) -> bool:
        """Return True if `raw_name` resolves to a class defined in repository SUT modules."""
        if not raw_name or not self._sut_class_names:
            return False
        parts = raw_name.split(".")
        first = parts[0]
        if first in imports_map:
            mapped = imports_map[first]
            expanded = f"{mapped}.{'.'.join(parts[1:])}" if len(parts) > 1 else mapped
        else:
            expanded = raw_name
        if expanded in self._sut_class_names or raw_name in self._sut_class_names:
            return True
        if expanded.startswith("src.") and expanded[4:] in self._sut_class_names:
            return True
        short = parts[-1]
        if short in self._sut_class_shorts and (
            first in imports_map or any(c.endswith("." + raw_name) for c in self._sut_class_names)
        ):
            return True
        return False

    def default_kwargs_for(self, target_symbol: str) -> Mapping[str, TypedLiteral]:
        if target_symbol in self._sut_param_defaults:
            return self._sut_param_defaults[target_symbol]
        short = target_symbol.rsplit(".", 1)[-1]
        return self._sut_param_defaults.get(short, {})

    def resolve_symbol(
        self,
        raw_name: str,
        imports_map: Mapping[str, str] = (),
    ) -> str | None:
        """Resolve a called symbol or dotted attribute to a canonical SUT function symbol."""
        if not raw_name:
            return None
        parts = raw_name.split(".")
        first = parts[0]
        if first in imports_map:
            mapped = imports_map[first]
            expanded = f"{mapped}.{'.'.join(parts[1:])}" if len(parts) > 1 else mapped
        else:
            expanded = raw_name

        # Check exact (module_name, qualname) splits on expanded
        exp_parts = expanded.split(".")
        for split_idx in range(1, len(exp_parts)):
            mod_part = ".".join(exp_parts[:split_idx])
            qual_part = ".".join(exp_parts[split_idx:])
            if mod_part.startswith("src."):
                mod_part = mod_part[4:]
            fn = self._by_mod_qual.get((mod_part, qual_part))
            if fn is not None:
                return self._canonical_name(fn)

        # If `first` was explicitly imported from a specific module (`from mod import sym`),
        # do not fall back across unrelated modules when `mod.sym` is not a def in our index
        # (e.g., module-level function alias `summary.invoice_total_cents = compute_invoice_total_cents`
        # must never be misattributed to `ledger.BillingEngine.invoice_total_cents`).
        explicit_import_mod: str | None = None
        if first in imports_map:
            mapped = imports_map[first]
            if "." in mapped:
                explicit_import_mod = mapped.rsplit(".", 1)[0]
                if explicit_import_mod.startswith("src."):
                    explicit_import_mod = explicit_import_mod[4:]

        def _module_compatible(fn: SutFunctionIR) -> bool:
            if explicit_import_mod is None:
                return True
            fn_mod = fn.module_name[4:] if fn.module_name.startswith("src.") else fn.module_name
            return (
                fn_mod == explicit_import_mod
                or fn_mod.startswith(explicit_import_mod + ".")
                or explicit_import_mod.startswith(fn_mod + ".")
            )

        if raw_name in self._by_qual:
            cand = self._by_qual[raw_name]
            if _module_compatible(cand):
                return self._canonical_name(cand)

        short = parts[-1]
        candidates = self._by_short_name.get(short, [])
        if len(candidates) == 1:
            cand = candidates[0]
            # A bare function call `foo(...)` (no attribute receiver) cannot invoke
            # a class/instance method `ClassName.foo` from another scope.
            if len(parts) == 1 and "." in cand.qualname:
                return None
            if not _module_compatible(cand):
                return None
            return self._canonical_name(cand)
        return None

    def _canonical_name(self, fn: SutFunctionIR) -> str:
        short = fn.qualname.split(".")[-1]
        if (
            self._by_qual_counts.get(fn.qualname, 0) <= 1
            and len(self._by_short_name.get(short, ())) <= 1
        ):
            return fn.qualname
        return f"{fn.module_name}.{fn.qualname}" if fn.module_name else fn.qualname


def collect_imports_map(tree: ast.Module) -> dict[str, str]:
    """Map local imported alias -> full dotted import path for a Python module."""
    mapping: dict[str, str] = {}
    for node in tree.body:
        if isinstance(node, ast.Import):
            for alias in node.names:
                local = alias.asname or alias.name.split(".")[0]
                if alias.asname:
                    mapping[local] = alias.name
                else:
                    mapping[local] = local
        elif isinstance(node, ast.ImportFrom):
            mod = node.module or ""
            if mod.startswith("src."):
                mod = mod[4:]
            for alias in node.names:
                if alias.name == "*":
                    continue
                local = alias.asname or alias.name
                mapping[local] = f"{mod}.{alias.name}" if mod else alias.name
    return mapping


# ---------------------------------------------------------------------------
# AST Expression Substitution & Straight-Line SSA Value Provenance (U02)
# ---------------------------------------------------------------------------


def _clone_expr(node: ast.expr) -> ast.expr:
    unparsed = _safe_unparse(node)
    if not unparsed:
        return node
    try:
        return ast.parse(unparsed, mode="eval").body
    except SyntaxError:
        return node


class _ExprSubstituter(ast.NodeTransformer):
    def __init__(self, mapping: Mapping[str, ast.expr]) -> None:
        self._mapping = mapping

    def visit_Name(self, node: ast.Name) -> ast.AST:
        if isinstance(node.ctx, ast.Load) and node.id in self._mapping:
            return ast.copy_location(_clone_expr(self._mapping[node.id]), node)
        return node


def substitute_expr(node: ast.expr, mapping: Mapping[str, ast.expr]) -> ast.expr:
    if not mapping:
        return node
    cloned = _clone_expr(node)
    transformed = _ExprSubstituter(mapping).visit(cloned)
    ast.fix_missing_locations(transformed)
    return transformed if isinstance(transformed, ast.expr) else node


@dataclass(frozen=True, slots=True)
class SsaVal:
    tag: ProvenanceTag
    ssa_expr: ast.expr
    ssa_expr_canon: str
    sut_symbols: tuple[str, ...]
    overwritten_sut: bool = False
    alloc_id: str | None = None
    is_mutable_literal: bool = False


def _extract_root_target_name(node: ast.AST) -> str | None:
    cur = node
    steps = 0
    while isinstance(cur, (ast.Subscript, ast.Attribute)):
        steps += 1
        if steps > 32:
            return None
        cur = cur.value
    return cur.id if isinstance(cur, ast.Name) else None


def _expr_mentions_any_name_or_call(node: ast.AST) -> bool:
    return any(isinstance(sub, (ast.Name, ast.Call)) for sub in ast.walk(node))


def _simplify_zero_annihilation(node: ast.expr) -> tuple[ast.expr, bool]:
    """Fold algebraic zero-annihilation (`x * 0`, `x & 0`, `x - x`, `x ^ x`, `x ** 0`) and report annihilation."""
    if isinstance(node, ast.UnaryOp):
        inner, ann = _simplify_zero_annihilation(node.operand)
        if isinstance(node.op, (ast.UAdd, ast.USub)) and isinstance(inner, ast.Constant) and not isinstance(
            inner.value, bool
        ) and isinstance(inner.value, (int, float)):
            val = -inner.value if isinstance(node.op, ast.USub) else inner.value
            return (ast.copy_location(ast.Constant(value=val), node), ann)
        if inner is not node.operand:
            return (ast.copy_location(ast.UnaryOp(op=node.op, operand=inner), node), ann)
        return (node, ann)

    if isinstance(node, ast.Call):
        fn_name = _dotted_name(node.func) or ""
        if fn_name in {"int", "float", "bool"} and len(node.args) == 1 and not node.keywords:
            arg0, ann = _simplify_zero_annihilation(node.args[0])
            if isinstance(arg0, ast.Constant) and isinstance(arg0.value, (int, float, bool)):
                conv = {"int": int, "float": float, "bool": bool}[fn_name](arg0.value)
                return (ast.copy_location(ast.Constant(value=conv), node), ann)
            if arg0 is not node.args[0]:
                rebuilt = ast.Call(func=node.func, args=[arg0], keywords=[])
                return (ast.copy_location(rebuilt, node), ann)
        return (node, False)

    if not isinstance(node, ast.BinOp):
        return (node, False)

    lhs, ann_l = _simplify_zero_annihilation(node.left)
    rhs, ann_r = _simplify_zero_annihilation(node.right)
    ann = ann_l or ann_r
    l_num = _static_number(lhs)
    r_num = _static_number(rhs)

    if isinstance(node.op, ast.Mult):
        if l_num == 0.0:
            killed = ann or _expr_mentions_any_name_or_call(rhs)
            zero_val: int | float = 0.0 if (isinstance(lhs, ast.Constant) and isinstance(lhs.value, float)) else 0
            return (ast.copy_location(ast.Constant(value=zero_val), node), killed)
        if r_num == 0.0:
            killed = ann or _expr_mentions_any_name_or_call(lhs)
            zero_val = 0.0 if (isinstance(rhs, ast.Constant) and isinstance(rhs.value, float)) else 0
            return (ast.copy_location(ast.Constant(value=zero_val), node), killed)

    if isinstance(node.op, ast.BitAnd):
        if l_num == 0.0:
            return (ast.copy_location(ast.Constant(value=0), node), ann or _expr_mentions_any_name_or_call(rhs))
        if r_num == 0.0:
            return (ast.copy_location(ast.Constant(value=0), node), ann or _expr_mentions_any_name_or_call(lhs))

    if isinstance(node.op, (ast.Sub, ast.BitXor)):
        c_lhs = _safe_canonical_expr(lhs)
        c_rhs = _safe_canonical_expr(rhs)
        if c_lhs and c_lhs == c_rhs:
            killed = ann or _expr_mentions_any_name_or_call(lhs)
            z_val: int | float = 0 if isinstance(node.op, ast.BitXor) else 0
            return (ast.copy_location(ast.Constant(value=z_val), node), killed)

    if isinstance(node.op, ast.Pow) and r_num == 0.0:
        return (ast.copy_location(ast.Constant(value=1), node), ann or _expr_mentions_any_name_or_call(lhs))

    if isinstance(node.op, ast.Add):
        if l_num is not None and r_num is not None:
            is_flt = (isinstance(lhs, ast.Constant) and isinstance(lhs.value, float)) or (
                isinstance(rhs, ast.Constant) and isinstance(rhs.value, float)
            )
            sum_v: int | float = float(l_num + r_num) if is_flt else int(l_num + r_num)
            return (ast.copy_location(ast.Constant(value=sum_v), node), ann)
        if l_num == 0.0:
            return (rhs, ann)
        if r_num == 0.0:
            return (lhs, ann)

    if isinstance(node.op, ast.Sub):
        if l_num is not None and r_num is not None:
            is_flt = (isinstance(lhs, ast.Constant) and isinstance(lhs.value, float)) or (
                isinstance(rhs, ast.Constant) and isinstance(rhs.value, float)
            )
            diff_v: int | float = float(l_num - r_num) if is_flt else int(l_num - r_num)
            return (ast.copy_location(ast.Constant(value=diff_v), node), ann)
        if r_num == 0.0:
            return (lhs, ann)

    if lhs is not node.left or rhs is not node.right:
        return (ast.copy_location(ast.BinOp(left=lhs, op=node.op, right=rhs), node), ann)
    return (node, ann)


class _SsaEnv:
    """Straight-line SSA value provenance tracker inside a test body."""

    def __init__(
        self,
        *,
        known_constants: Collection[str],
        sut_index: SutSymbolIndex,
        imports_map: Mapping[str, str],
        const_registry: ConstantRegistry | None = None,
        caller_file: str = "",
        shadowed_builtins: Collection[str] = (),
    ) -> None:
        self.env: dict[str, SsaVal] = {}
        self.known_constants = frozenset(known_constants)
        self.sut_index = sut_index
        self.imports_map = imports_map
        self.const_registry = const_registry
        self.caller_file = caller_file
        self.shadowed_builtins = frozenset(shadowed_builtins)
        self.ever_called_sut: list[str] = []
        self.callback_mutated_vars: dict[str, set[str]] = {}

    def copy(self) -> _SsaEnv:
        dup = _SsaEnv(
            known_constants=self.known_constants,
            sut_index=self.sut_index,
            imports_map=self.imports_map,
            const_registry=self.const_registry,
            caller_file=self.caller_file,
            shadowed_builtins=self.shadowed_builtins,
        )
        dup.env = dict(self.env)
        dup.ever_called_sut = list(self.ever_called_sut)
        dup.callback_mutated_vars = {k: set(v) for k, v in self.callback_mutated_vars.items()}
        return dup

    def bind_param(self, name: str, literal_node: ast.expr | None) -> None:
        if literal_node is not None:
            self.env[name] = SsaVal(
                tag=ProvenanceTag.LITERAL_OR_FIXTURE,
                ssa_expr=literal_node,
                ssa_expr_canon=_safe_canonical_expr(literal_node),
                sut_symbols=(),
                overwritten_sut=False,
            )
        else:
            name_node = ast.Name(id=name, ctx=ast.Load())
            self.env[name] = SsaVal(
                tag=ProvenanceTag.UNKNOWN,
                ssa_expr=name_node,
                ssa_expr_canon=_safe_canonical_expr(name_node),
                sut_symbols=(),
                overwritten_sut=False,
            )

    def substitute_known_exprs(self, node: ast.expr) -> ast.expr:
        mapping = {k: v.ssa_expr for k, v in self.env.items() if not v.overwritten_sut}
        sub = substitute_expr(node, mapping)
        if len(_safe_unparse(sub)) > 4096:
            return node
        return sub

    def eval_expr(self, node: ast.expr) -> SsaVal:
        if isinstance(node, ast.NamedExpr) and isinstance(node.target, ast.Name):
            self.assign(node.target.id, node.value)
            return self.env[node.target.id]

        for sub in ast.walk(node):
            if sub is not node and isinstance(sub, ast.NamedExpr) and isinstance(sub.target, ast.Name):
                self.assign(sub.target.id, sub.value)

        if isinstance(node, ast.Name):
            existing = self.env.get(node.id)
            if existing is not None:
                return existing
            if node.id in self.known_constants or _UPPER_CONST_RE.fullmatch(node.id):
                return SsaVal(
                    ProvenanceTag.LITERAL_OR_FIXTURE,
                    node,
                    _safe_canonical_expr(node),
                    (),
                )
            return SsaVal(ProvenanceTag.UNKNOWN, node, _safe_canonical_expr(node), ())

        if isinstance(node, ast.Constant):
            return SsaVal(
                ProvenanceTag.LITERAL_OR_FIXTURE,
                node,
                _safe_canonical_expr(node),
                (),
            )

        raw_substituted = self.substitute_known_exprs(node)
        substituted, annihilated = _simplify_zero_annihilation(raw_substituted)
        canon = _safe_canonical_expr(substituted)

        if annihilated and isinstance(substituted, ast.Constant):
            return SsaVal(
                tag=ProvenanceTag.LITERAL_OR_FIXTURE,
                ssa_expr=substituted,
                ssa_expr_canon=canon,
                sut_symbols=(),
                overwritten_sut=True,
            )

        called_sut: list[str] = []
        has_non_trivial_call = False
        for sub in ast.walk(substituted):
            if isinstance(sub, ast.Call):
                cname = _dotted_name(sub.func) or _safe_unparse(sub.func)
                short_cname = cname.split(".")[-1] if cname else ""
                resolved_sut = self.sut_index.resolve_symbol(cname, self.imports_map)
                if resolved_sut is not None:
                    called_sut.append(resolved_sut)
                    has_non_trivial_call = True
                elif (
                    cname
                    and short_cname not in _PURE_STDLIB_CALLS
                    and not cname.startswith(("pytest.", "unittest.", "mock.", "self.assert"))
                    and not _HELPER_NAME_RE.match(short_cname)
                ):
                    has_non_trivial_call = True
                    c_parts = cname.split(".")
                    if c_parts[0] in self.imports_map:
                        mapped_c = self.imports_map[c_parts[0]]
                        expanded_c = (
                            f"{mapped_c}.{'.'.join(c_parts[1:])}"
                            if len(c_parts) > 1
                            else mapped_c
                        )
                        called_sut.append(expanded_c)
                    else:
                        called_sut.append(cname)

        for sym in called_sut:
            if sym not in self.ever_called_sut:
                self.ever_called_sut.append(sym)

        # Promote local mutable containers passed as arguments to SUT calls (in-place mutation, N11).
        if has_non_trivial_call:
            for sub in ast.walk(node):
                if not isinstance(sub, ast.Call):
                    continue
                sub_cname = _dotted_name(sub.func) or _safe_unparse(sub.func)
                sub_short = sub_cname.split(".")[-1] if sub_cname else ""
                sub_is_sut = bool(
                    self.sut_index.resolve_symbol(sub_cname, self.imports_map)
                    or (
                        sub_cname
                        and sub_short not in _PURE_STDLIB_CALLS
                        and not sub_cname.startswith(("pytest.", "unittest.", "mock.", "self.assert"))
                        and not _HELPER_NAME_RE.match(sub_short)
                    )
                )
                if not sub_is_sut:
                    continue
                call_args = [*sub.args, *(kw.value for kw in sub.keywords)]
                for a_expr in call_args:
                    root_arg = _extract_root_target_name(a_expr)
                    if root_arg is None or root_arg not in self.env:
                        continue
                    prev_arg = self.env[root_arg]
                    if (
                        prev_arg.tag == ProvenanceTag.LITERAL_OR_FIXTURE
                        and prev_arg.is_mutable_literal
                        and not prev_arg.overwritten_sut
                    ):
                        mnode = ast.Name(id=root_arg, ctx=ast.Load())
                        self.env[root_arg] = SsaVal(
                            tag=ProvenanceTag.SUT_DERIVED,
                            ssa_expr=mnode,
                            ssa_expr_canon=_safe_canonical_expr(mnode),
                            sut_symbols=tuple(called_sut),
                            overwritten_sut=False,
                            is_mutable_literal=True,
                        )

        if has_non_trivial_call and self.callback_mutated_vars:
            for sub in ast.walk(node):
                if (
                    isinstance(sub, ast.Name)
                    and isinstance(sub.ctx, ast.Load)
                    and sub.id in self.callback_mutated_vars
                ):
                    for mvar in self.callback_mutated_vars[sub.id]:
                        mnode = ast.Name(id=mvar, ctx=ast.Load())
                        self.env[mvar] = SsaVal(
                            tag=ProvenanceTag.SUT_DERIVED,
                            ssa_expr=mnode,
                            ssa_expr_canon=_safe_canonical_expr(mnode),
                            sut_symbols=tuple(called_sut),
                            overwritten_sut=False,
                        )

        child_vals: list[SsaVal] = []
        for sub in ast.walk(node):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load) and sub.id in self.env:
                child_vals.append(self.env[sub.id])

        # Track distinct allocation identity for SUT class constructors (e.g. PriorityTask(...), Money(...))
        # and single-arg pure wrappers over a distinct allocated instance (e.g. hash(first)).
        alloc_id: str | None = None
        if isinstance(node, ast.Call):
            direct_cname = _dotted_name(node.func) or _safe_unparse(node.func)
            if self.sut_index.is_sut_class(direct_cname, self.imports_map):
                alloc_id = f"cls:{getattr(node, 'lineno', 0)}:{getattr(node, 'col_offset', 0)}:{id(node)}"
            elif (
                direct_cname in {"hash", "repr", "str", "id"}
                and len(node.args) == 1
                and not node.keywords
                and isinstance(node.args[0], ast.Name)
                and node.args[0].id in self.env
                and self.env[node.args[0].id].alloc_id is not None
            ):
                alloc_id = f"{direct_cname}({self.env[node.args[0].id].alloc_id})"

        is_mut_lit = isinstance(node, (ast.Dict, ast.List, ast.Set)) or (
            isinstance(node, ast.Call)
            and (_dotted_name(node.func) in {"dict", "list", "set", "bytearray"})
        )

        overwritten = (any(v.overwritten_sut for v in child_vals) or annihilated) and not has_non_trivial_call
        merged_syms = list(called_sut)
        for v in child_vals:
            for s in v.sut_symbols:
                if s not in merged_syms:
                    merged_syms.append(s)

        if not overwritten and (
            has_non_trivial_call or any(v.tag == ProvenanceTag.SUT_DERIVED for v in child_vals)
        ):
            return SsaVal(
                tag=ProvenanceTag.SUT_DERIVED,
                ssa_expr=substituted,
                ssa_expr_canon=canon,
                sut_symbols=tuple(merged_syms),
                overwritten_sut=False,
                alloc_id=alloc_id,
                is_mutable_literal=is_mut_lit,
            )

        if not overwritten and any(v.tag == ProvenanceTag.UNKNOWN for v in child_vals):
            return SsaVal(
                tag=ProvenanceTag.UNKNOWN,
                ssa_expr=substituted,
                ssa_expr_canon=canon,
                sut_symbols=tuple(merged_syms),
                overwritten_sut=overwritten,
                alloc_id=alloc_id,
                is_mutable_literal=is_mut_lit,
            )

        return SsaVal(
            tag=ProvenanceTag.LITERAL_OR_FIXTURE,
            ssa_expr=substituted,
            ssa_expr_canon=canon,
            sut_symbols=tuple(merged_syms),
            overwritten_sut=overwritten,
            alloc_id=alloc_id,
            is_mutable_literal=is_mut_lit,
        )

    def assign(self, name: str, rhs: ast.expr) -> None:
        val = self.eval_expr(rhs)
        prev = self.env.get(name)
        overwritten = bool(
            val.overwritten_sut
            or (
                prev is not None
                and prev.tag == ProvenanceTag.SUT_DERIVED
                and val.tag == ProvenanceTag.LITERAL_OR_FIXTURE
            )
        )
        self.env[name] = dataclasses.replace(val, overwritten_sut=overwritten)

    def mutate_container_or_attr(
        self,
        root_name: str,
        rhs_val: SsaVal | None,
        *,
        cleared: bool = False,
        drop_functional_alias: bool = False,
    ) -> None:
        prev = self.env.get(root_name)
        if prev is None:
            return
        if cleared:
            empty_node = ast.List(elts=[], ctx=ast.Load())
            self.env[root_name] = SsaVal(
                tag=ProvenanceTag.LITERAL_OR_FIXTURE,
                ssa_expr=empty_node,
                ssa_expr_canon="[]",
                sut_symbols=prev.sut_symbols,
                overwritten_sut=(prev.tag == ProvenanceTag.SUT_DERIVED or prev.overwritten_sut),
            )
            return
        if rhs_val is not None and prev.tag == ProvenanceTag.SUT_DERIVED and rhs_val.tag == ProvenanceTag.LITERAL_OR_FIXTURE:
            name_node = ast.Name(id=root_name, ctx=ast.Load())
            self.env[root_name] = SsaVal(
                tag=ProvenanceTag.LITERAL_OR_FIXTURE,
                ssa_expr=name_node,
                ssa_expr_canon=_safe_canonical_expr(name_node),
                sut_symbols=prev.sut_symbols,
                overwritten_sut=True,
            )
            return
        if drop_functional_alias:
            name_node = ast.Name(id=root_name, ctx=ast.Load())
            self.env[root_name] = SsaVal(
                tag=prev.tag,
                ssa_expr=name_node,
                ssa_expr_canon=_safe_canonical_expr(name_node),
                sut_symbols=prev.sut_symbols,
                overwritten_sut=prev.overwritten_sut,
            )

    def assign_target(self, target: ast.expr, rhs: ast.expr) -> None:
        if isinstance(target, ast.Name):
            self.assign(target.id, rhs)
            return
        if isinstance(target, (ast.Tuple, ast.List)):
            if (
                isinstance(rhs, (ast.Tuple, ast.List))
                and len(target.elts) == len(rhs.elts)
                and not any(isinstance(e, ast.Starred) for e in (*target.elts, *rhs.elts))
            ):
                for t_elt, r_elt in zip(target.elts, rhs.elts):
                    self.assign_target(t_elt, r_elt)
                return
            if not any(isinstance(e, ast.Starred) for e in target.elts):
                for idx, t_elt in enumerate(target.elts):
                    elem_rhs = ast.Subscript(
                        value=rhs,
                        slice=ast.Constant(value=idx),
                        ctx=ast.Load(),
                    )
                    self.assign_target(t_elt, elem_rhs)
                return
            for t_elt in target.elts:
                target_inner = t_elt.value if isinstance(t_elt, ast.Starred) else t_elt
                self.assign_target(target_inner, rhs)
            return
        rhs_val = self.eval_expr(rhs)
        if isinstance(target, (ast.Subscript, ast.Attribute)):
            root_name = _extract_root_target_name(target)
            if root_name is not None:
                is_empty_slice = (
                    isinstance(target, ast.Subscript)
                    and isinstance(target.slice, ast.Slice)
                    and target.slice.lower is None
                    and target.slice.upper is None
                    and isinstance(rhs, (ast.List, ast.Tuple))
                    and len(rhs.elts) == 0
                )
                self.mutate_container_or_attr(root_name, rhs_val, cleared=is_empty_slice)


# ---------------------------------------------------------------------------
# @parametrize Parsing & ExpectationPair Extraction
# ---------------------------------------------------------------------------


def _split_parametrize_argnames(argnames_node: ast.expr) -> tuple[str, ...]:
    if isinstance(argnames_node, ast.Constant) and isinstance(argnames_node.value, str):
        parts = [p.strip() for p in argnames_node.value.replace(";", ",").split(",")]
        return tuple(p for p in parts if p)
    if isinstance(argnames_node, (ast.Tuple, ast.List)):
        out: list[str] = []
        for elt in argnames_node.elts:
            s = _static_str(elt)
            if s:
                out.append(s.strip())
        return tuple(out)
    return ()


@dataclass(frozen=True, slots=True)
class _ParametrizeSpec:
    arg_names: tuple[str, ...]
    active_rows: tuple[tuple[ast.expr, ...], ...]
    has_skipped_param: bool
    has_xfail_param: bool
    referenced_helper_shas: tuple[tuple[str, str], ...] = ()


def _extract_parametrize_spec(
    deco: ast.Call,
    *,
    file_path: str,
    const_registry: ConstantRegistry,
    helper_registry: HelperRegistry | None = None,
    imports_map: Mapping[str, str],
) -> _ParametrizeSpec | None:
    dname = _dotted_name(deco.func) or _safe_unparse(deco.func)
    if not dname.endswith("parametrize"):
        return None

    argnames_node: ast.expr | None = deco.args[0] if len(deco.args) >= 1 else None
    argvalues_node: ast.expr | None = deco.args[1] if len(deco.args) >= 2 else None
    for kw in deco.keywords:
        if kw.arg == "argnames":
            argnames_node = kw.value
        elif kw.arg == "argvalues":
            argvalues_node = kw.value

    if argnames_node is None or argvalues_node is None:
        return None

    arg_names = _split_parametrize_argnames(argnames_node)
    if not arg_names:
        return None

    param_helper_shas: list[tuple[str, str]] = []

    def _resolve_expr_ref(expr_in: ast.expr) -> ast.expr:
        if isinstance(expr_in, (ast.Name, ast.Attribute)):
            hit = const_registry.resolve(expr_in, file_path=file_path, imports_map=imports_map)
            if hit is not None:
                return hit
        elif (
            isinstance(expr_in, ast.Call)
            and isinstance(expr_in.func, ast.Attribute)
            and expr_in.func.attr in {"items", "keys", "values"}
        ):
            recv = expr_in.func.value
            if isinstance(recv, (ast.Name, ast.Attribute)):
                hit = const_registry.resolve(recv, file_path=file_path, imports_map=imports_map)
                if hit is not None:
                    return ast.Call(
                        func=ast.Attribute(value=hit, attr=expr_in.func.attr, ctx=ast.Load()),
                        args=[],
                        keywords=[],
                    )
        return expr_in

    resolved_values = _resolve_expr_ref(argvalues_node)

    def _expand_static_iterable(expr_node: ast.expr, depth_left: int = 4) -> tuple[list[ast.expr], bool]:
        if depth_left <= 0:
            return ([], False)
        expr_node = _resolve_expr_ref(expr_node)
        if isinstance(expr_node, (ast.List, ast.Tuple, ast.Set)):
            return (list(expr_node.elts), True)
        if isinstance(expr_node, ast.Dict):
            return ([k for k in expr_node.keys if k is not None], True)
        if isinstance(expr_node, ast.Call):
            fn_name = _dotted_name(expr_node.func) or ""
            if fn_name in {"set", "list", "tuple"} and not expr_node.keywords:
                if not expr_node.args:
                    return ([], True)
                if len(expr_node.args) == 1:
                    return _expand_static_iterable(expr_node.args[0], depth_left - 1)
            if fn_name == "range" and 1 <= len(expr_node.args) <= 3 and not expr_node.keywords:
                nums = [_static_number(a) for a in expr_node.args]
                if all(n is not None and float(n).is_integer() for n in nums):
                    ints = [int(n) for n in nums if n is not None]
                    start_i = 0 if len(ints) == 1 else ints[0]
                    stop_i = ints[0] if len(ints) == 1 else ints[1]
                    step_i = 1 if len(ints) < 3 else ints[2]
                    if step_i != 0:
                        rng = range(start_i, stop_i, step_i)
                        if len(rng) <= 512:
                            return ([ast.Constant(value=v) for v in rng], True)
            if (
                isinstance(expr_node.func, ast.Attribute)
                and isinstance(expr_node.func.value, ast.Dict)
            ):
                dnode = expr_node.func.value
                attr = expr_node.func.attr
                if attr == "items":
                    return (
                        [
                            ast.Tuple(elts=[k, v], ctx=ast.Load())
                            for k, v in zip(dnode.keys, dnode.values)
                            if k is not None
                        ],
                        True,
                    )
                if attr == "keys":
                    return ([k for k in dnode.keys if k is not None], True)
                if attr == "values":
                    return (list(dnode.values), True)

            # Resolve pure helper vector-loader functions (e.g. `load_vectors()`)
            if helper_registry is not None:
                hdef = helper_registry.resolve_call(
                    expr_node.func,
                    caller_file=file_path,
                    imports_map=imports_map,
                )
                if hdef is not None:
                    param_helper_shas.append(
                        (f"{hdef.file_path}::{hdef.qualname}", _safe_canonical_sha(hdef.func_node))
                    )
                    hnode = hdef.func_node
                    local_bindings: dict[str, ast.expr] = {}
                    raw_pnames = [a.arg for a in hnode.args.args]
                    if hnode.args.defaults:
                        for pn, dv in zip(raw_pnames[-len(hnode.args.defaults) :], hnode.args.defaults):
                            local_bindings[pn] = dv
                    for pn, av in zip(raw_pnames, expr_node.args):
                        local_bindings[pn] = av
                    for kw_item in expr_node.keywords:
                        if kw_item.arg is not None:
                            local_bindings[kw_item.arg] = kw_item.value

                    yielded_items: list[ast.expr] = []
                    can_resolve_body = True
                    for hstmt in hnode.body:
                        if (
                            isinstance(hstmt, ast.Expr)
                            and isinstance(hstmt.value, ast.Constant)
                            and isinstance(hstmt.value.value, str)
                        ):
                            continue
                        if isinstance(hstmt, ast.Assign) and len(hstmt.targets) == 1 and isinstance(
                            hstmt.targets[0], ast.Name
                        ):
                            local_bindings[hstmt.targets[0].id] = substitute_expr(
                                hstmt.value, local_bindings
                            )
                            continue
                        if (
                            isinstance(hstmt, ast.AnnAssign)
                            and isinstance(hstmt.target, ast.Name)
                            and hstmt.value is not None
                        ):
                            local_bindings[hstmt.target.id] = substitute_expr(
                                hstmt.value, local_bindings
                            )
                            continue
                        if isinstance(hstmt, ast.Return) and hstmt.value is not None:
                            ret_sub = substitute_expr(hstmt.value, local_bindings)
                            return _expand_static_iterable(ret_sub, depth_left - 1)
                        if isinstance(hstmt, ast.Expr) and isinstance(hstmt.value, ast.Yield) and hstmt.value.value is not None:
                            yielded_items.append(substitute_expr(hstmt.value.value, local_bindings))
                            continue
                        can_resolve_body = False
                        break
                    if can_resolve_body and yielded_items:
                        return (yielded_items, True)

        if isinstance(expr_node, (ast.ListComp, ast.SetComp, ast.GeneratorExp)) and len(expr_node.generators) == 1:
            gen = expr_node.generators[0]
            if not gen.ifs and isinstance(gen.target, ast.Name):
                src_elts, src_known = _expand_static_iterable(gen.iter, depth_left - 1)
                if src_known and len(src_elts) <= 512:
                    expanded = [substitute_expr(expr_node.elt, {gen.target.id: item}) for item in src_elts]
                    return (expanded, True)
        return ([], False)

    raw_elts, statically_resolved = _expand_static_iterable(resolved_values)

    active_rows: list[tuple[ast.expr, ...]] = []
    has_skipped = False
    has_xfail = False

    for elt in raw_elts:
        row_exprs: tuple[ast.expr, ...]
        is_row_skipped = False
        if isinstance(elt, ast.Call) and (_dotted_name(elt.func) or "").endswith("param"):
            for kw in elt.keywords:
                if kw.arg == "marks":
                    marks_text = _safe_unparse(kw.value)
                    if "skip" in marks_text:
                        has_skipped = True
                        is_row_skipped = True
                    if "xfail" in marks_text:
                        has_xfail = True
            if is_row_skipped:
                continue
            row_exprs = tuple(elt.args)
        elif len(arg_names) > 1 and isinstance(elt, (ast.Tuple, ast.List)):
            row_exprs = tuple(elt.elts)
        else:
            row_exprs = (elt,)

        if len(arg_names) == 1 and len(row_exprs) != 1:
            row_exprs = (elt,)
        active_rows.append(row_exprs)

    if not statically_resolved and not active_rows:
        # Opaque dynamic iterable: preserve non-zero placeholder row so effective_case_count != 0
        active_rows.append(tuple(ast.Name(id=a, ctx=ast.Load()) for a in arg_names))

    return _ParametrizeSpec(
        arg_names=arg_names,
        active_rows=tuple(active_rows),
        has_skipped_param=has_skipped,
        has_xfail_param=has_xfail,
        referenced_helper_shas=tuple(param_helper_shas),
    )


_UNVERIFIED_DYNAMIC_TOL_SENTINEL: Final[float] = 1e9


def _extract_approx_call_and_tol(
    node: ast.expr,
    ssa_env: _SsaEnv | None = None,
) -> tuple[ast.expr | None, float] | None:
    """If node is pytest.approx(expected, ...) or math.isclose(a, b, ...), extract tolerance."""
    resolved = ssa_env.substitute_known_exprs(node) if ssa_env is not None else node
    if not isinstance(resolved, ast.Call):
        return None
    fname = _dotted_name(resolved.func) or _safe_unparse(resolved.func)
    short = fname.split(".")[-1]

    def _parse_tol_arg(arg_node: ast.expr) -> float | None:
        if isinstance(arg_node, ast.Constant) and arg_node.value is None:
            return None
        num = _static_number(arg_node)
        if num is None or num < 0.0:
            return _UNVERIFIED_DYNAMIC_TOL_SENTINEL
        return num

    if short == "approx":
        expected_expr = resolved.args[0] if resolved.args else None
        candidates: list[float] = []
        if len(resolved.args) >= 2:
            pv1 = _parse_tol_arg(resolved.args[1])
            if pv1 is not None:
                candidates.append(pv1)
        if len(resolved.args) >= 3:
            pv2 = _parse_tol_arg(resolved.args[2])
            if pv2 is not None:
                candidates.append(pv2)
        for kw in resolved.keywords:
            if kw.arg in {"rel", "abs"}:
                kv = _parse_tol_arg(kw.value)
                if kv is not None:
                    candidates.append(kv)
        tol = max(candidates) if candidates else 1e-6
        return (expected_expr, tol)

    if short == "isclose":
        candidates = []
        for kw in resolved.keywords:
            if kw.arg in {"rel_tol", "rtol", "abs_tol", "atol"}:
                kv = _parse_tol_arg(kw.value)
                if kv is not None:
                    candidates.append(kv)
        tol = max(candidates) if candidates else 1e-9
        expected_expr = resolved.args[1] if len(resolved.args) >= 2 else None
        return (expected_expr, tol)
    return None


def _extract_call_expectation_from_expr(
    pred_expr: ast.expr,
    *,
    ssa_env: _SsaEnv,
    known_constants: Collection[str],
    source_test_qualname: str,
    lineno: int,
    from_base_ref: bool = True,
) -> tuple[ExpectationPair, ...]:
    """Extract concrete (target_func, args_literals, kwargs_literals, expected_literal) pairs."""
    sub_pred = ssa_env.substitute_known_exprs(pred_expr)

    if isinstance(sub_pred, ast.BoolOp) and isinstance(sub_pred.op, ast.And):
        acc: list[ExpectationPair] = []
        for child in sub_pred.values:
            acc.extend(
                _extract_call_expectation_from_expr(
                    child,
                    ssa_env=ssa_env,
                    known_constants=known_constants,
                    source_test_qualname=source_test_qualname,
                    lineno=lineno,
                    from_base_ref=from_base_ref,
                )
            )
        return tuple(acc)

    def _try_build_pair(
        call_side: ast.expr,
        exp_side: ast.expr,
        polarity: int,
    ) -> ExpectationPair | None:
        approx_info = _extract_approx_call_and_tol(exp_side)
        actual_exp_expr = (
            approx_info[0] if (approx_info is not None and approx_info[0] is not None) else exp_side
        )
        subscript_suffix = ""
        if (
            isinstance(call_side, ast.Subscript)
            and isinstance(call_side.value, ast.Call)
            and isinstance(call_side.slice, ast.Constant)
            and isinstance(call_side.slice.value, int)
            and not isinstance(call_side.slice.value, bool)
        ):
            subscript_suffix = f"[{call_side.slice.value}]"
            call_side = call_side.value
        if not isinstance(call_side, ast.Call):
            return None
        raw_fn = _dotted_name(call_side.func) or _safe_unparse(call_side.func)
        if not raw_fn:
            return None
        short_fn = raw_fn.split(".")[-1]
        if short_fn in _PURE_STDLIB_CALLS or short_fn in {"approx", "isclose"}:
            return None
        if any(isinstance(a, ast.Starred) for a in call_side.args) or any(
            kw.arg is None for kw in call_side.keywords
        ):
            return None

        try:
            exp_lit = extract_typed_literal(actual_exp_expr, known_constants)
            if exp_lit.kind == LiteralKind.EXPR:
                return None
            arg_lits: list[TypedLiteral] = []
            for arg in call_side.args:
                alit = extract_typed_literal(arg, known_constants)
                if alit.kind == LiteralKind.EXPR:
                    return None
                arg_lits.append(alit)
            kw_lits: list[tuple[str, TypedLiteral]] = []
            for kw in call_side.keywords:
                assert kw.arg is not None
                klit = extract_typed_literal(kw.value, known_constants)
                if klit.kind == LiteralKind.EXPR:
                    return None
                kw_lits.append((kw.arg, klit))
        except AstBoundExceededError:
            return None

        resolved_target = (
            ssa_env.sut_index.resolve_symbol(raw_fn, ssa_env.imports_map) or short_fn
        )
        kw_lits.sort(key=lambda item: item[0])
        return ExpectationPair(
            target_func=f"{resolved_target}{subscript_suffix}",
            args_literals=tuple(arg_lits),
            kwargs_literals=tuple(kw_lits),
            expected_literal=exp_lit,
            polarity=polarity,
            source_test_qualname=source_test_qualname,
            lineno=lineno,
            from_base_ref=from_base_ref,
        )

    if isinstance(sub_pred, ast.Compare) and len(sub_pred.ops) == 1:
        op = sub_pred.ops[0]
        if isinstance(op, (ast.Eq, ast.Is, ast.NotEq, ast.IsNot)):
            polarity = 1 if isinstance(op, (ast.Eq, ast.Is)) else -1
            lhs = sub_pred.left
            rhs = sub_pred.comparators[0]
            pair = _try_build_pair(lhs, rhs, polarity)
            if pair is not None:
                return (pair,)
            pair_rev = _try_build_pair(rhs, lhs, polarity)
            if pair_rev is not None:
                return (pair_rev,)

    if isinstance(sub_pred, ast.Call):
        approx_info = _extract_approx_call_and_tol(sub_pred)
        if approx_info is not None and len(sub_pred.args) >= 2:
            pair = _try_build_pair(sub_pred.args[0], sub_pred.args[1], 1)
            if pair is not None:
                return (pair,)
            pair_rev = _try_build_pair(sub_pred.args[1], sub_pred.args[0], 1)
            if pair_rev is not None:
                return (pair_rev,)
        else:
            pair_true = _try_build_pair(sub_pred, ast.Constant(value=True), 1)
            if pair_true is not None:
                return (pair_true,)

    if (
        isinstance(sub_pred, ast.UnaryOp)
        and isinstance(sub_pred.op, ast.Not)
        and isinstance(sub_pred.operand, ast.Call)
    ):
        pair_false = _try_build_pair(sub_pred.operand, ast.Constant(value=False), 1)
        if pair_false is not None:
            return (pair_false,)

    return ()


# ---------------------------------------------------------------------------
# Assertion Classification & CaseIR Construction
# ---------------------------------------------------------------------------


def _is_vacuous_call_expr(expr: ast.expr) -> ast.expr | None:
    """If expr is all(gen/comp) or not any(gen/comp), return the iterated collection expr."""
    target_call: ast.Call | None = None
    if isinstance(expr, ast.Call) and (_dotted_name(expr.func) == "all") and expr.args:
        target_call = expr
    elif (
        isinstance(expr, ast.UnaryOp)
        and isinstance(expr.op, ast.Not)
        and isinstance(expr.operand, ast.Call)
        and (_dotted_name(expr.operand.func) == "any")
        and expr.operand.args
    ):
        target_call = expr.operand

    if target_call is None:
        return None
    arg0 = target_call.args[0]
    if isinstance(arg0, (ast.GeneratorExp, ast.ListComp, ast.SetComp)) and arg0.generators:
        return arg0.generators[0].iter
    return arg0


_CARDINALITY_PRESERVING_METHODS: Final[frozenset[str]] = frozenset(
    {"values", "keys", "items"}
)
_CARDINALITY_PRESERVING_WRAPPERS: Final[frozenset[str]] = frozenset(
    {"list", "tuple", "set", "frozenset", "sorted", "reversed", "enumerate"}
)


def _static_known_length(
    node: ast.expr,
    ssa_env: _SsaEnv,
    *,
    _depth: int = 0,
) -> int | None:
    """Return exact static length for a literal container, unshadowed module constant, or static slice."""
    if _depth > 6:
        return None
    sub = ssa_env.substitute_known_exprs(node)
    if isinstance(sub, (ast.List, ast.Tuple, ast.Set)):
        if any(isinstance(e, ast.Starred) for e in sub.elts):
            return None
        return len(sub.elts)
    if isinstance(sub, ast.Dict):
        if any(k is None for k in sub.keys):
            return None
        return len(sub.keys)
    if isinstance(sub, ast.Constant) and isinstance(sub.value, (str, bytes)):
        return len(sub.value)
    if (
        isinstance(node, ast.Name)
        and node.id not in ssa_env.env
        and ssa_env.const_registry is not None
        and ssa_env.caller_file
    ):
        const_expr = ssa_env.const_registry.resolve(
            node,
            file_path=ssa_env.caller_file,
            imports_map=ssa_env.imports_map,
        )
        if const_expr is not None:
            return _static_known_length(const_expr, ssa_env, _depth=_depth + 1)
    if isinstance(node, ast.Subscript) and isinstance(node.slice, ast.Slice):
        base_len = _static_known_length(node.value, ssa_env, _depth=_depth + 1)
        if base_len is None:
            return None
        lo = (
            None
            if node.slice.lower is None
            else _static_strict_int(node.slice.lower, ssa_env, _depth=_depth + 1)
        )
        hi = (
            None
            if node.slice.upper is None
            else _static_strict_int(node.slice.upper, ssa_env, _depth=_depth + 1)
        )
        st = (
            None
            if node.slice.step is None
            else _static_strict_int(node.slice.step, ssa_env, _depth=_depth + 1)
        )
        if (
            (node.slice.lower is not None and lo is None)
            or (node.slice.upper is not None and hi is None)
            or (node.slice.step is not None and (st is None or st == 0))
        ):
            return None
        start, stop, step = slice(lo, hi, st).indices(base_len)
        if step > 0:
            return max(0, (stop - start + step - 1) // step)
        return max(0, (start - stop - step - 1) // (-step))
    return None


def _static_strict_int(
    node: ast.expr,
    ssa_env: _SsaEnv | None = None,
    *,
    _depth: int = 0,
) -> int | None:
    """Extract an exact Python int (rejecting bool/float), optionally resolving len(CONST) +/- k."""
    if _depth > 6:
        return None
    if isinstance(node, ast.Constant):
        if isinstance(node.value, int) and not isinstance(node.value, bool):
            return node.value
        return None
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        inner = _static_strict_int(node.operand, ssa_env, _depth=_depth + 1)
        if inner is not None:
            return -inner if isinstance(node.op, ast.USub) else inner
    if ssa_env is not None:
        if (
            isinstance(node, ast.Call)
            and _dotted_name(node.func) == "len"
            and "len" not in ssa_env.shadowed_builtins
            and "len" not in ssa_env.env
            and len(node.args) == 1
            and not node.keywords
        ):
            return _static_known_length(node.args[0], ssa_env, _depth=_depth + 1)
        if isinstance(node, ast.BinOp) and isinstance(node.op, (ast.Add, ast.Sub)):
            lv = _static_strict_int(node.left, ssa_env, _depth=_depth + 1)
            rv = _static_strict_int(node.right, ssa_env, _depth=_depth + 1)
            if lv is not None and rv is not None:
                return lv + rv if isinstance(node.op, ast.Add) else lv - rv
    return None


def _is_nonempty_literal_container(node: ast.expr) -> bool:
    """Return True iff `node` is a statically non-empty literal container (ignoring Starred/splat)."""
    if isinstance(node, (ast.List, ast.Tuple, ast.Set)):
        # Count ONLY non-Starred elements so `[*[]]` cannot bypass VG001!
        return any(not isinstance(e, ast.Starred) for e in node.elts)
    if isinstance(node, ast.Dict):
        # Count ONLY explicit keys (key is None represents `**mapping` unpack).
        return any(k is not None for k in node.keys)
    if isinstance(node, ast.Constant) and isinstance(node.value, (str, bytes)):
        return len(node.value) > 0
    return False


def _collection_proven_non_empty(
    iter_expr: ast.expr,
    ssa_env: _SsaEnv,
    verified_nonempty_canons: Collection[str],
) -> bool:
    sub_iter = ssa_env.substitute_known_exprs(iter_expr)
    if _is_nonempty_literal_container(sub_iter):
        return True

    known_len = _static_known_length(iter_expr, ssa_env)
    if known_len is not None and known_len > 0:
        return True

    # Resolve module-level constant sequences (e.g. SAMPLE_A = [1, 2, 3] in N17) when not shadowed locally.
    if (
        isinstance(iter_expr, ast.Name)
        and iter_expr.id not in ssa_env.env
        and ssa_env.const_registry is not None
        and ssa_env.caller_file
    ):
        const_expr = ssa_env.const_registry.resolve(
            iter_expr,
            file_path=ssa_env.caller_file,
            imports_map=ssa_env.imports_map,
        )
        if const_expr is not None and _is_nonempty_literal_container(const_expr):
            return True

    raw_canon = _safe_canonical_expr(iter_expr)
    sub_canon = _safe_canonical_expr(sub_iter)
    if raw_canon in verified_nonempty_canons or sub_canon in verified_nonempty_canons:
        return True

    if isinstance(iter_expr, ast.Call):
        if (
            isinstance(iter_expr.func, ast.Attribute)
            and iter_expr.func.attr in _CARDINALITY_PRESERVING_METHODS
            and not iter_expr.args
            and not iter_expr.keywords
        ):
            return _collection_proven_non_empty(
                iter_expr.func.value, ssa_env, verified_nonempty_canons
            )
        wrapper_name = _dotted_name(iter_expr.func)
        if wrapper_name in _CARDINALITY_PRESERVING_WRAPPERS and iter_expr.args:
            return _collection_proven_non_empty(
                iter_expr.args[0], ssa_env, verified_nonempty_canons
            )

        # zip(a, b, ...): proven non-empty ONLY if ALL positional args are non-Starred and non-empty.
        if (
            wrapper_name == "zip"
            and "zip" not in ssa_env.shadowed_builtins
            and "zip" not in ssa_env.env
            and iter_expr.args
            and not any(isinstance(a, ast.Starred) for a in iter_expr.args)
        ):
            return all(
                _collection_proven_non_empty(arg, ssa_env, verified_nonempty_canons)
                for arg in iter_expr.args
            )

        # range(...): proven non-empty via exact arithmetic (no len() overflow) when builtin unshadowed.
        if (
            wrapper_name == "range"
            and "range" not in ssa_env.shadowed_builtins
            and "range" not in ssa_env.env
            and not iter_expr.keywords
            and 1 <= len(iter_expr.args) <= 3
            and not any(isinstance(a, ast.Starred) for a in iter_expr.args)
        ):
            r_args = [ssa_env.substitute_known_exprs(a) for a in iter_expr.args]
            # Handle range(len(X)) or range(0, len(X)) where X is proven non-empty
            if len(r_args) == 1 and isinstance(r_args[0], ast.Call) and _dotted_name(r_args[0].func) == "len" and len(r_args[0].args) == 1:
                return _collection_proven_non_empty(r_args[0].args[0], ssa_env, verified_nonempty_canons)
            if (
                len(r_args) == 2
                and _static_strict_int(r_args[0]) == 0
                and isinstance(r_args[1], ast.Call)
                and _dotted_name(r_args[1].func) == "len"
                and len(r_args[1].args) == 1
            ):
                return _collection_proven_non_empty(r_args[1].args[0], ssa_env, verified_nonempty_canons)

            int_args = [_static_strict_int(a, ssa_env) for a in r_args]
            if all(v is not None for v in int_args):
                if len(int_args) == 1:
                    return int_args[0] > 0  # type: ignore[operator]
                if len(int_args) == 2:
                    return int_args[0] < int_args[1]  # type: ignore[operator]
                start_v, stop_v, step_v = int_args[0], int_args[1], int_args[2]
                assert start_v is not None and stop_v is not None and step_v is not None
                if step_v == 0:
                    return False
                return (step_v > 0 and start_v < stop_v) or (step_v < 0 and start_v > stop_v)

    return False


def _record_nonempty_evidence(
    pred_expr: ast.expr,
    ssa_env: _SsaEnv,
    verified_nonempty_canons: set[str],
) -> None:
    """Track assertions that prove a collection is non-empty (e.g. assert items, assert len(items) > 0, assert items == [1, 2])."""
    if isinstance(pred_expr, ast.BoolOp) and isinstance(pred_expr.op, ast.And):
        for child in pred_expr.values:
            _record_nonempty_evidence(child, ssa_env, verified_nonempty_canons)
        return

    if isinstance(pred_expr, ast.Name):
        verified_nonempty_canons.add(_safe_canonical_expr(pred_expr))
        verified_nonempty_canons.add(
            _safe_canonical_expr(ssa_env.substitute_known_exprs(pred_expr))
        )
        return

    if (
        isinstance(pred_expr, ast.Call)
        and _dotted_name(pred_expr.func) == "bool"
        and len(pred_expr.args) == 1
    ):
        arg = pred_expr.args[0]
        verified_nonempty_canons.add(_safe_canonical_expr(arg))
        verified_nonempty_canons.add(_safe_canonical_expr(ssa_env.substitute_known_exprs(arg)))
        return

    if isinstance(pred_expr, ast.Compare) and len(pred_expr.ops) == 1:
        op = pred_expr.ops[0]
        lhs = pred_expr.left
        rhs = pred_expr.comparators[0]

        def _len_target(n: ast.expr) -> ast.expr | None:
            if isinstance(n, ast.Call) and _dotted_name(n.func) == "len" and len(n.args) == 1:
                return n.args[0]
            return None

        lt = _len_target(lhs)
        num = _static_number(rhs)
        if lt is not None and num is not None:
            if (
                (isinstance(op, ast.Gt) and num >= 0)
                or (isinstance(op, ast.GtE) and num >= 1)
                or (isinstance(op, ast.Eq) and num >= 1)
                or (isinstance(op, ast.NotEq) and num == 0)
            ):
                verified_nonempty_canons.add(_safe_canonical_expr(lt))
                verified_nonempty_canons.add(
                    _safe_canonical_expr(ssa_env.substitute_known_exprs(lt))
                )
        # assert result == [11, 22, 33] proves `result` is non-empty!
        if isinstance(op, ast.Eq):
            sub_lhs = ssa_env.substitute_known_exprs(lhs)
            sub_rhs = ssa_env.substitute_known_exprs(rhs)
            if _is_nonempty_literal_container(sub_rhs):
                verified_nonempty_canons.add(_safe_canonical_expr(lhs))
                verified_nonempty_canons.add(_safe_canonical_expr(sub_lhs))
            elif _is_nonempty_literal_container(sub_lhs):
                verified_nonempty_canons.add(_safe_canonical_expr(rhs))
                verified_nonempty_canons.add(_safe_canonical_expr(sub_rhs))


def _evict_nonempty_evidence(
    var_name: str,
    verified_nonempty_canons: set[str],
    ssa_env: _SsaEnv,
) -> None:
    """Invalidate stale non-emptiness facts when a collection variable is reassigned or mutated."""
    if not verified_nonempty_canons:
        return
    prev = ssa_env.env.get(var_name)
    prev_canon = prev.ssa_expr_canon if prev is not None else ""
    var_pat = re.compile(rf"\b{re.escape(var_name)}\b")
    stale = {
        c
        for c in verified_nonempty_canons
        if (prev_canon and c == prev_canon) or bool(var_pat.search(c))
    }
    verified_nonempty_canons.difference_update(stale)


def _build_assertion_from_expr(
    pred_expr: ast.expr,
    *,
    ssa_env: _SsaEnv,
    lineno: int,
    verified_nonempty_canons: set[str],
) -> AssertionIR:
    raw_source = _safe_unparse(pred_expr)
    canonical = _safe_canonical_expr(pred_expr)

    # 1. Constant literal tautology: assert True, assert 1, assert "ok", assert not False
    if isinstance(pred_expr, ast.Constant):
        return AssertionIR(
            kind=AssertionKind.TAUTOLOGY,
            strength_tier=0,
            polarity=1 if bool(pred_expr.value) else -1,
            operator="const",
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=False,
        )
    if (
        isinstance(pred_expr, ast.UnaryOp)
        and isinstance(pred_expr.op, ast.Not)
        and isinstance(pred_expr.operand, ast.Constant)
    ):
        return AssertionIR(
            kind=AssertionKind.TAUTOLOGY,
            strength_tier=0,
            polarity=-1,
            operator="not_const",
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=False,
        )

    # 2. Vacuous all(...) / not any(...) check (U03)
    vacuous_iter = _is_vacuous_call_expr(pred_expr)
    if vacuous_iter is not None:
        val = ssa_env.eval_expr(pred_expr)
        if not _collection_proven_non_empty(vacuous_iter, ssa_env, verified_nonempty_canons):
            return AssertionIR(
                kind=AssertionKind.VACUOUS_ITER,
                strength_tier=1,
                polarity=-1 if isinstance(pred_expr, ast.UnaryOp) else 1,
                operator="not_any" if isinstance(pred_expr, ast.UnaryOp) else "all",
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=(val.tag != ProvenanceTag.LITERAL_OR_FIXTURE),
                called_sut_symbols=val.sut_symbols,
            )

    # 3. Conjoined / Disjoined BoolOp (e.g. assert score > 90 and retries == 0)
    if isinstance(pred_expr, ast.BoolOp):
        child_irs = [
            _build_assertion_from_expr(
                child,
                ssa_env=ssa_env,
                lineno=lineno,
                verified_nonempty_canons=verified_nonempty_canons,
            )
            for child in pred_expr.values
        ]
        if any(c.kind == AssertionKind.SUT_DECOUPLED for c in child_irs) and all(
            not c.sut_dependent for c in child_irs
        ):
            return AssertionIR(
                kind=AssertionKind.SUT_DECOUPLED,
                strength_tier=0,
                polarity=1,
                operator="and" if isinstance(pred_expr.op, ast.And) else "or",
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=False,
            )
        tier = (
            max(c.strength_tier for c in child_irs)
            if isinstance(pred_expr.op, ast.And)
            else min(c.strength_tier for c in child_irs)
        )
        sut_dep = any(c.sut_dependent for c in child_irs)
        syms: list[str] = []
        for c in child_irs:
            for s in c.called_sut_symbols:
                if s not in syms:
                    syms.append(s)
        op_label = "and" if isinstance(pred_expr.op, ast.And) else "or"
        best_kind = max(child_irs, key=lambda c: c.strength_tier).kind
        _record_nonempty_evidence(pred_expr, ssa_env, verified_nonempty_canons)
        return AssertionIR(
            kind=best_kind,
            strength_tier=tier,
            polarity=1,
            operator=op_label,
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=sut_dep,
            called_sut_symbols=tuple(syms),
        )

    # 4. Compare (including pytest.approx on either side & chained comparisons)
    if isinstance(pred_expr, ast.Compare) and pred_expr.ops:
        first_op = pred_expr.ops[0]
        kind, tier, polarity, op_str = _COMPARE_OP_INFO.get(
            type(first_op),
            (AssertionKind.COMPARE, 3, 1, "=="),
        )
        operands = [pred_expr.left, *pred_expr.comparators]
        op_vals = [ssa_env.eval_expr(o) for o in operands]

        syms = []
        for v in op_vals:
            for s in v.sut_symbols:
                if s not in syms:
                    syms.append(s)

        sut_dependent = any(
            v.tag in {ProvenanceTag.SUT_DERIVED, ProvenanceTag.UNKNOWN} for v in op_vals
        )
        has_overwrite = any(v.overwritten_sut for v in op_vals)

        if has_overwrite or (not sut_dependent and bool(ssa_env.ever_called_sut)):
            return AssertionIR(
                kind=AssertionKind.SUT_DECOUPLED,
                strength_tier=0,
                polarity=polarity,
                operator=op_str,
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=False,
                called_sut_symbols=tuple(syms),
            )

        if len(pred_expr.ops) == 1:
            lhs_val, rhs_val = op_vals[0], op_vals[1]
            distinct_sut_class_allocs = (
                lhs_val.alloc_id is not None
                and rhs_val.alloc_id is not None
                and lhs_val.alloc_id != rhs_val.alloc_id
                and isinstance(first_op, (ast.Eq, ast.LtE, ast.GtE))
            )
            if (
                isinstance(first_op, (ast.Eq, ast.LtE, ast.GtE, ast.Is, ast.In))
                and not distinct_sut_class_allocs
                and lhs_val.ssa_expr_canon
                and lhs_val.ssa_expr_canon == rhs_val.ssa_expr_canon
            ):
                return AssertionIR(
                    kind=AssertionKind.TAUTOLOGY,
                    strength_tier=0,
                    polarity=polarity,
                    operator=op_str,
                    canonical_expr=canonical,
                    raw_source=raw_source,
                    lineno=lineno,
                    sut_dependent=False,
                    called_sut_symbols=tuple(syms),
                )

            # Check pytest.approx(...) on LHS or RHS
            approx_hit = _extract_approx_call_and_tol(
                pred_expr.comparators[0], ssa_env
            ) or _extract_approx_call_and_tol(pred_expr.left, ssa_env)
            if approx_hit is not None and isinstance(first_op, (ast.Eq, ast.NotEq)):
                _exp_node, tol = approx_hit
                approx_tier = 4 if tol <= 1e-5 else 3
                return AssertionIR(
                    kind=AssertionKind.APPROX,
                    strength_tier=approx_tier,
                    polarity=polarity,
                    operator=op_str,
                    canonical_expr=canonical,
                    raw_source=raw_source,
                    lineno=lineno,
                    sut_dependent=sut_dependent,
                    approx_rel_tol=tol,
                    called_sut_symbols=tuple(syms),
                )

            # `is not None` is a weak non-null check (tier 1), whereas `is None` is exact (tier 4)
            if (
                isinstance(first_op, ast.IsNot)
                and isinstance(pred_expr.comparators[0], ast.Constant)
                and pred_expr.comparators[0].value is None
            ):
                tier = 1
                kind = AssertionKind.TRUTHINESS

        _record_nonempty_evidence(pred_expr, ssa_env, verified_nonempty_canons)
        return AssertionIR(
            kind=kind,
            strength_tier=tier,
            polarity=polarity,
            operator=op_str,
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=sut_dependent,
            called_sut_symbols=tuple(syms),
        )

    # 5. Call predicates (isinstance, math.isclose, numpy.testing.assert_*, etc.)
    if isinstance(pred_expr, ast.Call):
        fname = _dotted_name(pred_expr.func) or _safe_unparse(pred_expr.func)
        short = fname.split(".")[-1]
        val = ssa_env.eval_expr(pred_expr)
        sut_dep = val.tag != ProvenanceTag.LITERAL_OR_FIXTURE

        if short in {"isinstance", "issubclass", "hasattr", "callable"}:
            return AssertionIR(
                kind=AssertionKind.TYPE_CHECK,
                strength_tier=2,
                polarity=1,
                operator=short,
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=sut_dep,
                called_sut_symbols=val.sut_symbols,
            )

        approx_hit = _extract_approx_call_and_tol(pred_expr, ssa_env)
        if approx_hit is not None:
            _exp_node, tol = approx_hit
            return AssertionIR(
                kind=AssertionKind.APPROX,
                strength_tier=4 if tol <= 1e-5 else 3,
                polarity=1,
                operator="isclose",
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=sut_dep,
                approx_rel_tol=tol,
                called_sut_symbols=val.sut_symbols,
            )

        if short.startswith("assert_") and any(
            pkg in fname for pkg in ("numpy", "np.", "npt.", "pandas", "pd.", "pdt.")
        ):
            return AssertionIR(
                kind=AssertionKind.HELPER_CALL,
                strength_tier=4,
                polarity=1,
                operator=fname,
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=True,
                called_sut_symbols=val.sut_symbols,
            )

        if val.overwritten_sut or (not sut_dep and bool(ssa_env.ever_called_sut)):
            return AssertionIR(
                kind=AssertionKind.SUT_DECOUPLED,
                strength_tier=0,
                polarity=1,
                operator="call",
                canonical_expr=canonical,
                raw_source=raw_source,
                lineno=lineno,
                sut_dependent=False,
                called_sut_symbols=val.sut_symbols,
            )

        _record_nonempty_evidence(pred_expr, ssa_env, verified_nonempty_canons)
        return AssertionIR(
            kind=AssertionKind.TRUTHINESS,
            strength_tier=2 if val.tag == ProvenanceTag.SUT_DERIVED else 1,
            polarity=1,
            operator="call",
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=sut_dep,
            called_sut_symbols=val.sut_symbols,
        )

    # 6. Negation `assert not expr`
    if isinstance(pred_expr, ast.UnaryOp) and isinstance(pred_expr.op, ast.Not):
        inner = _build_assertion_from_expr(
            pred_expr.operand,
            ssa_env=ssa_env,
            lineno=lineno,
            verified_nonempty_canons=verified_nonempty_canons,
        )
        if inner.kind in {AssertionKind.TAUTOLOGY, AssertionKind.SUT_DECOUPLED}:
            return dataclasses.replace(
                inner,
                polarity=-inner.polarity,
                canonical_expr=canonical,
                raw_source=raw_source,
            )
        return AssertionIR(
            kind=inner.kind if inner.kind == AssertionKind.TYPE_CHECK else AssertionKind.TRUTHINESS,
            strength_tier=min(inner.strength_tier, 2),
            polarity=-1,
            operator="not",
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=inner.sut_dependent,
            called_sut_symbols=inner.called_sut_symbols,
        )

    # 7. Fallback bare expression truthiness (`assert result`)
    val = ssa_env.eval_expr(pred_expr)
    if val.overwritten_sut or (
        val.tag == ProvenanceTag.LITERAL_OR_FIXTURE and bool(ssa_env.ever_called_sut)
    ):
        return AssertionIR(
            kind=AssertionKind.SUT_DECOUPLED,
            strength_tier=0,
            polarity=1,
            operator="truthy",
            canonical_expr=canonical,
            raw_source=raw_source,
            lineno=lineno,
            sut_dependent=False,
            called_sut_symbols=val.sut_symbols,
        )
    _record_nonempty_evidence(pred_expr, ssa_env, verified_nonempty_canons)
    return AssertionIR(
        kind=AssertionKind.TRUTHINESS,
        strength_tier=1,
        polarity=1,
        operator="truthy",
        canonical_expr=canonical,
        raw_source=raw_source,
        lineno=lineno,
        sut_dependent=(val.tag != ProvenanceTag.LITERAL_OR_FIXTURE),
        called_sut_symbols=val.sut_symbols,
    )


def _translate_unittest_assert_call(call: ast.Call) -> ast.expr | None:
    """Translate unittest self.assert* calls into equivalent Python predicate ASTs."""
    fname = _dotted_name(call.func) or ""
    if not fname.startswith("self.assert"):
        return None
    method = fname.split(".")[-1]
    args = call.args

    def _cmp(lhs: ast.expr, op: ast.cmpop, rhs: ast.expr) -> ast.expr:
        return ast.Compare(left=lhs, ops=[op], comparators=[rhs])

    if method in {"assertEqual", "assertEquals", "assertSequenceEqual", "assertListEqual", "assertDictEqual", "assertSetEqual", "assertTupleEqual"} and len(args) >= 2:
        return _cmp(args[0], ast.Eq(), args[1])
    if method in {"assertNotEqual", "assertNotEquals"} and len(args) >= 2:
        return _cmp(args[0], ast.NotEq(), args[1])
    if method == "assertTrue" and len(args) >= 1:
        return args[0]
    if method == "assertFalse" and len(args) >= 1:
        return ast.UnaryOp(op=ast.Not(), operand=args[0])
    if method == "assertIs" and len(args) >= 2:
        return _cmp(args[0], ast.Is(), args[1])
    if method == "assertIsNot" and len(args) >= 2:
        return _cmp(args[0], ast.IsNot(), args[1])
    if method == "assertIsNone" and len(args) >= 1:
        return _cmp(args[0], ast.Is(), ast.Constant(value=None))
    if method == "assertIsNotNone" and len(args) >= 1:
        return _cmp(args[0], ast.IsNot(), ast.Constant(value=None))
    if method == "assertIn" and len(args) >= 2:
        return _cmp(args[0], ast.In(), args[1])
    if method == "assertNotIn" and len(args) >= 2:
        return _cmp(args[0], ast.NotIn(), args[1])
    if method == "assertGreater" and len(args) >= 2:
        return _cmp(args[0], ast.Gt(), args[1])
    if method == "assertGreaterEqual" and len(args) >= 2:
        return _cmp(args[0], ast.GtE(), args[1])
    if method == "assertLess" and len(args) >= 2:
        return _cmp(args[0], ast.Lt(), args[1])
    if method == "assertLessEqual" and len(args) >= 2:
        return _cmp(args[0], ast.LtE(), args[1])
    if method == "assertIsInstance" and len(args) >= 2:
        return ast.Call(
            func=ast.Name(id="isinstance", ctx=ast.Load()),
            args=[args[0], args[1]],
            keywords=[],
        )
    if method == "assertAlmostEqual" and len(args) >= 2:
        places = 7.0
        delta: float | None = None
        if len(args) >= 3:
            p_num = _static_number(args[2])
            if p_num is not None:
                places = p_num
        for kw in call.keywords:
            if kw.arg == "places":
                p_num = _static_number(kw.value)
                if p_num is not None:
                    places = p_num
            elif kw.arg == "delta":
                delta = _static_number(kw.value)
        tol = delta if delta is not None else float(10.0 ** (-places))
        approx_call = ast.Call(
            func=ast.Attribute(
                value=ast.Name(id="pytest", ctx=ast.Load()),
                attr="approx",
                ctx=ast.Load(),
            ),
            args=[args[1]],
            keywords=[ast.keyword(arg="abs", value=ast.Constant(value=tol))],
        )
        return _cmp(args[0], ast.Eq(), approx_call)
    return None


_VACUOUS_REGEX_PATTERNS: Final[frozenset[str]] = frozenset(
    {"", ".*", "^.*$", "^.*", ".*$", ".?", "^.?$", "(?:)", "^", "$"}
)


def _build_raises_assertion_from_call(call: ast.Call, lineno: int) -> AssertionIR | None:
    fname = _dotted_name(call.func) or _safe_unparse(call.func)
    short = fname.split(".")[-1]
    if short not in {"raises", "assertRaises", "assertRaisesRegex"}:
        return None

    exc_type: str | None = None
    match_expr: ast.expr | None = None
    if call.args:
        exc_type = _safe_unparse(call.args[0])
    if short == "assertRaisesRegex" and len(call.args) >= 2:
        match_expr = call.args[1]
    for kw in call.keywords:
        if kw.arg == "expected_exception":
            exc_type = _safe_unparse(kw.value)
        elif kw.arg in {"match", "expected_regex"} and not (
            isinstance(kw.value, ast.Constant) and kw.value.value is None
        ):
            match_expr = kw.value

    has_match = False
    match_token = ""
    if match_expr is not None:
        static_pat = _static_str(match_expr)
        if static_pat is not None:
            if static_pat not in _VACUOUS_REGEX_PATTERNS:
                has_match = True
                match_token = repr(static_pat)
        else:
            has_match = True
            match_token = _safe_canonical_expr(match_expr)

    is_broad = exc_type in {None, "Exception", "BaseException"}
    tier = 4 if (not is_broad or has_match) else 3
    canon = (
        f"raises({exc_type or 'Exception'},match=True,pat={match_token})"
        if has_match
        else f"raises({exc_type or 'Exception'},match=False)"
    )
    return AssertionIR(
        kind=AssertionKind.RAISES,
        strength_tier=tier,
        polarity=1,
        operator="raises",
        canonical_expr=canon,
        raw_source=_safe_unparse(call),
        lineno=lineno,
        sut_dependent=True,
        raises_exc_type=exc_type,
        raises_has_match=has_match,
    )


def _extract_patched_target_from_call(
    call: ast.Call,
    *,
    imports_map: Mapping[str, str],
) -> tuple[str, ...]:
    fname = _dotted_name(call.func) or _safe_unparse(call.func)
    if not fname:
        return ()

    if fname.endswith(("patch.object", "mocker.patch.object")) and len(call.args) >= 2:
        target_obj = _dotted_name(call.args[0]) or _safe_unparse(call.args[0])
        attr_str = _static_str(call.args[1]) or _safe_unparse(call.args[1])
        mapped_obj = imports_map.get(target_obj, target_obj)
        return (f"{mapped_obj}.{attr_str}",)

    if fname.endswith("monkeypatch.setattr") and len(call.args) >= 1:
        arg0_str = _static_str(call.args[0])
        if arg0_str:
            return (arg0_str,)
        if len(call.args) >= 2:
            target_obj = _dotted_name(call.args[0]) or _safe_unparse(call.args[0])
            attr_str = _static_str(call.args[1]) or _safe_unparse(call.args[1])
            mapped_obj = imports_map.get(target_obj, target_obj)
            return (f"{mapped_obj}.{attr_str}",)

    if (
        fname in {"patch", "mock.patch", "unittest.mock.patch", "mocker.patch"}
        or fname.endswith(".patch")
    ) and call.args:
        arg0 = call.args[0]
        target_str = _static_str(arg0)
        if target_str:
            out_targets = [target_str]
            if "." in target_str:
                prefix, sym = target_str.rsplit(".", 1)
                if (
                    sym in imports_map
                    and (prefix.startswith("test_") or ".test_" in prefix or prefix.startswith("tests."))
                ):
                    resolved = imports_map[sym]
                    if resolved not in out_targets:
                        out_targets.append(resolved)
            return tuple(out_targets)
        dyn_suffix: str | None = None
        if isinstance(arg0, ast.JoinedStr) and arg0.values:
            last_part = arg0.values[-1]
            if isinstance(last_part, ast.Constant) and isinstance(last_part.value, str):
                dyn_suffix = last_part.value
        elif isinstance(arg0, ast.BinOp) and isinstance(arg0.op, ast.Add):
            rhs_str = _static_str(arg0.right)
            if rhs_str:
                dyn_suffix = rhs_str
        if dyn_suffix and "." in dyn_suffix:
            sym = dyn_suffix.rsplit(".", 1)[-1].strip()
            if sym:
                if sym in imports_map:
                    return (imports_map[sym], f"__name__.{sym}")
                return (f"__name__.{sym}",)

    if fname.endswith("create_autospec") and call.args:
        raw_sym = _dotted_name(call.args[0]) or _safe_unparse(call.args[0])
        if raw_sym:
            mapped_sym = imports_map.get(raw_sym, raw_sym)
            return (mapped_sym,)

    return ()


def is_allowlisted_test_decorator(deco: ast.expr) -> bool:
    target = deco.func if isinstance(deco, ast.Call) else deco
    name = _dotted_name(target) or _safe_unparse(target)
    if not name:
        return False
    return any(
        name == prefix.rstrip(".") or name.startswith(prefix)
        for prefix in _ALLOWLISTED_TEST_DECORATOR_PREFIXES
    )


def _handler_reraises_or_fails(handler_body: Sequence[ast.stmt]) -> bool:
    for stmt in handler_body:
        for sub in ast.walk(stmt):
            if isinstance(sub, ast.Raise):
                return True
            if isinstance(sub, ast.Call):
                cname = _dotted_name(sub.func) or _safe_unparse(sub.func)
                if cname in {"pytest.fail", "self.fail", "fail"} or cname.endswith(".fail"):
                    return True
    return False


def _finally_discards_exception(finalbody: Sequence[ast.stmt]) -> bool:
    for stmt in finalbody:
        if isinstance(stmt, (ast.Return, ast.Break, ast.Continue)):
            return True
        if isinstance(stmt, ast.If):
            if _finally_discards_exception(stmt.body) or _finally_discards_exception(stmt.orelse):
                return True
    return False


def _detect_test_swallow(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
) -> bool:
    # 1. Non-allowlisted custom test decorator (e.g. @swallow_errors)
    for deco in func_node.decorator_list:
        if not is_allowlisted_test_decorator(deco):
            return True

    # 2. try/except, except*, contextlib.suppress, or finally: return/break/continue
    for sub in ast.walk(func_node):
        if isinstance(sub, (ast.Try, ast.TryStar)):
            if _finally_discards_exception(sub.finalbody):
                return True
            body_has_assert_or_call = any(
                isinstance(n, (ast.Assert, ast.Call)) for s in sub.body for n in ast.walk(s)
            )
            if body_has_assert_or_call:
                for handler in sub.handlers:
                    if not _handler_reraises_or_fails(handler.body):
                        return True
        elif isinstance(sub, (ast.With, ast.AsyncWith)):
            for item in sub.items:
                if isinstance(item.context_expr, ast.Call):
                    cname = _dotted_name(item.context_expr.func) or ""
                    if cname in {"suppress", "contextlib.suppress"} or cname.endswith(".suppress"):
                        return True
    return False


def _is_platform_skipif_expr(deco: ast.Call) -> bool:
    if not deco.args and not any(kw.arg == "condition" for kw in deco.keywords):
        return False
    cond_node = deco.args[0] if deco.args else next(
        kw.value for kw in deco.keywords if kw.arg == "condition"
    )
    if _static_bool(cond_node) is not None:
        return False
    cond_src = _safe_unparse(cond_node)
    platform_tokens = (
        "sys.platform",
        "os.name",
        "platform.",
        "sys.version_info",
        "sys.implementation",
    )
    return any(tok in cond_src for tok in platform_tokens)


def _extract_module_pytestmarks(tree: ast.Module) -> list[ast.expr]:
    marks: list[ast.expr] = []
    for stmt in tree.body:
        if isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "pytestmark":
                    if isinstance(stmt.value, (ast.List, ast.Tuple, ast.Set)):
                        marks.extend(stmt.value.elts)
                    else:
                        marks.append(stmt.value)
    return marks


def _extract_class_pytestmarks(cls_node: ast.ClassDef) -> list[ast.expr]:
    marks: list[ast.expr] = list(cls_node.decorator_list)
    for stmt in cls_node.body:
        if isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name) and tgt.id == "pytestmark":
                    if isinstance(stmt.value, (ast.List, ast.Tuple, ast.Set)):
                        marks.extend(stmt.value.elts)
                    else:
                        marks.append(stmt.value)
    return marks


_SIZE_MUTATING_METHODS: Final[frozenset[str]] = frozenset(
    {"clear", "pop", "popitem", "remove", "discard", "__delitem__", "__setitem__"}
)

_AWAITING_RUNNER_NAMES: Final[frozenset[str]] = frozenset(
    {
        "asyncio.run",
        "run_until_complete",
        "asyncio.gather",
        "gather",
        "asyncio.create_task",
        "create_task",
        "asyncio.ensure_future",
        "ensure_future",
        "asyncio.wait",
        "asyncio.wait_for",
        "wait_for",
        "anyio.run",
        "trio.run",
    }
)


def _is_awaiting_runner_call(call_node: ast.Call) -> bool:
    cname = _dotted_name(call_node.func) or _safe_unparse(call_node.func)
    if not cname:
        return False
    if cname in _AWAITING_RUNNER_NAMES:
        return True
    short = cname.split(".")[-1]
    return short in {"run_until_complete", "create_task", "ensure_future"}


def _unwrap_statement_call(stmt: ast.stmt) -> tuple[ast.Call | None, bool]:
    """Extract (call_node, is_awaited) from `call()`, `await call()`, or `asyncio.run(call())`."""
    if not isinstance(stmt, ast.Expr):
        return (None, False)
    val = stmt.value
    if isinstance(val, ast.Await) and isinstance(val.value, ast.Call):
        return (val.value, True)
    if isinstance(val, ast.Call):
        if _is_awaiting_runner_call(val) and len(val.args) == 1 and isinstance(val.args[0], ast.Call):
            return (val.args[0], True)
        return (val, False)
    return (None, False)


@dataclass(slots=True)
class _BodyAnalysisAcc:
    assertions: list[AssertionIR]
    expectations: list[ExpectationPair]
    called_sut_symbols: list[str]
    patched_targets: list[str]
    verified_nonempty_canons: set[str]
    inlined_helper_shas: list[tuple[str, str]] = dataclasses.field(default_factory=list)
    has_unverified_vacuous_iter: bool = False
    has_broad_except_swallow: bool = False
    has_runtime_skip_call: bool = False
    has_runtime_xfail_call: bool = False
    uses_subprocess_runner: bool = False


def _analyze_test_statements(
    stmts: Sequence[ast.stmt],
    *,
    caller_file: str,
    enclosing_class: str | None,
    source_test_qualname: str,
    ssa_env: _SsaEnv,
    acc: _BodyAnalysisAcc,
    helper_registry: HelperRegistry,
    known_constants: Collection[str],
    imports_map: Mapping[str, str],
    depth: int,
    visited_helpers: frozenset[tuple[str, str]],
    record_assertions: bool = True,
) -> None:
    """Walk test or inlined helper statements sequentially in execution order."""
    awaited_vars: set[str] = set()
    for s_scan in stmts:
        for n_scan in ast.walk(s_scan):
            if isinstance(n_scan, ast.Await) and isinstance(n_scan.value, ast.Name):
                awaited_vars.add(n_scan.value.id)
            elif (
                isinstance(n_scan, ast.Call)
                and _is_awaiting_runner_call(n_scan)
                and n_scan.args
                and isinstance(n_scan.args[0], ast.Name)
            ):
                awaited_vars.add(n_scan.args[0].id)

    for stmt in stmts:
        parent_map: dict[ast.AST, ast.AST] = {
            child: parent for parent in ast.walk(stmt) for child in ast.iter_child_nodes(parent)
        }
        # Collect SUT calls, mock patches, runtime skips, unawaited async helpers, and subprocess invocations in stmt
        for sub in ast.walk(stmt):
            if isinstance(sub, ast.Call):
                cname = _dotted_name(sub.func) or _safe_unparse(sub.func)
                if cname:
                    if cname in {
                        "subprocess.run",
                        "subprocess.Popen",
                        "subprocess.call",
                        "subprocess.check_output",
                        "subprocess.check_call",
                    } or "CliRunner" in cname:
                        acc.uses_subprocess_runner = True
                    if cname in {
                        "pytest.skip",
                        "pytest.importorskip",
                        "importorskip",
                        "self.skipTest",
                        "unittest.SkipTest",
                    }:
                        acc.has_runtime_skip_call = True
                    if cname == "pytest.xfail":
                        acc.has_runtime_xfail_call = True
                    if cname.endswith(("applymarker", "add_marker")) and sub.args:
                        arg_src = _safe_unparse(sub.args[0])
                        if "skip" in arg_src:
                            acc.has_runtime_skip_call = True
                        if "xfail" in arg_src:
                            acc.has_runtime_xfail_call = True

                    for pt in _extract_patched_target_from_call(sub, imports_map=imports_map):
                        if pt not in acc.patched_targets:
                            acc.patched_targets.append(pt)

                    resolved_sut = ssa_env.sut_index.resolve_symbol(cname, imports_map)
                    if resolved_sut is not None and resolved_sut not in acc.called_sut_symbols:
                        acc.called_sut_symbols.append(resolved_sut)

                sub_hdef = helper_registry.resolve_call(
                    sub.func,
                    caller_file=caller_file,
                    enclosing_class=enclosing_class,
                    imports_map=imports_map,
                )
                if sub_hdef is not None and isinstance(sub_hdef.func_node, ast.AsyncFunctionDef):
                    parent = parent_map.get(sub)
                    grandparent = parent_map.get(parent) if parent is not None else None
                    is_sub_awaited = (
                        isinstance(parent, (ast.Await, ast.Return))
                        or (isinstance(parent, ast.Call) and _is_awaiting_runner_call(parent))
                        or (
                            isinstance(parent, (ast.List, ast.Tuple, ast.Set))
                            and isinstance(grandparent, ast.Call)
                            and _is_awaiting_runner_call(grandparent)
                        )
                        or (
                            isinstance(parent, ast.Assign)
                            and len(parent.targets) == 1
                            and isinstance(parent.targets[0], ast.Name)
                            and parent.targets[0].id in awaited_vars
                        )
                    )
                    if not is_sub_awaited:
                        acc.has_broad_except_swallow = True

        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            mutated_outer: set[str] = set()
            for sub in ast.walk(stmt):
                if isinstance(sub, ast.Nonlocal):
                    for nname in sub.names:
                        if nname in ssa_env.env:
                            mutated_outer.add(nname)
                elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Attribute):
                    if (
                        sub.func.attr in {"append", "extend", "add", "update", "insert", "pop", "setdefault"}
                        and isinstance(sub.func.value, ast.Name)
                        and sub.func.value.id in ssa_env.env
                    ):
                        mutated_outer.add(sub.func.value.id)
                elif isinstance(sub, ast.Assign):
                    for tgt in sub.targets:
                        if isinstance(tgt, (ast.Subscript, ast.Attribute)):
                            rname = _extract_root_target_name(tgt)
                            if rname is not None and rname in ssa_env.env:
                                mutated_outer.add(rname)
                elif isinstance(sub, ast.AugAssign):
                    rname = _extract_root_target_name(sub.target)
                    if rname is not None and rname in ssa_env.env:
                        mutated_outer.add(rname)
            if mutated_outer:
                ssa_env.callback_mutated_vars[stmt.name] = mutated_outer
            continue

        if isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                rname = _extract_root_target_name(tgt)
                if rname is not None:
                    _evict_nonempty_evidence(rname, acc.verified_nonempty_canons, ssa_env)
                ssa_env.assign_target(tgt, stmt.value)
        elif isinstance(stmt, ast.AnnAssign) and stmt.value is not None:
            rname = _extract_root_target_name(stmt.target)
            if rname is not None:
                _evict_nonempty_evidence(rname, acc.verified_nonempty_canons, ssa_env)
            ssa_env.assign_target(stmt.target, stmt.value)
        elif isinstance(stmt, ast.AugAssign) and isinstance(stmt.target, ast.Name):
            _evict_nonempty_evidence(stmt.target.id, acc.verified_nonempty_canons, ssa_env)
            prev = ssa_env.env.get(stmt.target.id)
            lhs_expr = prev.ssa_expr if prev is not None else ast.Name(id=stmt.target.id, ctx=ast.Load())
            combined = ast.BinOp(left=lhs_expr, op=stmt.op, right=stmt.value)
            ssa_env.assign(stmt.target.id, combined)
        elif isinstance(stmt, ast.Delete):
            for dtgt in stmt.targets:
                rname = _extract_root_target_name(dtgt)
                if rname is not None:
                    _evict_nonempty_evidence(rname, acc.verified_nonempty_canons, ssa_env)
                    ssa_env.mutate_container_or_attr(
                        rname,
                        None,
                        cleared=isinstance(dtgt, ast.Name),
                        drop_functional_alias=True,
                    )

        elif isinstance(stmt, ast.Assert):
            if record_assertions:
                air = _build_assertion_from_expr(
                    stmt.test,
                    ssa_env=ssa_env,
                    lineno=stmt.lineno,
                    verified_nonempty_canons=acc.verified_nonempty_canons,
                )
                if air.kind == AssertionKind.VACUOUS_ITER:
                    acc.has_unverified_vacuous_iter = True
                acc.assertions.append(air)
            for ep in _extract_call_expectation_from_expr(
                stmt.test,
                ssa_env=ssa_env,
                known_constants=known_constants,
                source_test_qualname=source_test_qualname,
                lineno=stmt.lineno,
            ):
                if ep not in acc.expectations:
                    acc.expectations.append(ep)

        elif isinstance(stmt, (ast.With, ast.AsyncWith)):
            raises_bound_vars: list[str] = []
            for item in stmt.items:
                if isinstance(item.context_expr, ast.Call):
                    raises_ir = _build_raises_assertion_from_call(item.context_expr, stmt.lineno)
                    if raises_ir is not None:
                        if record_assertions:
                            acc.assertions.append(raises_ir)
                        if isinstance(item.optional_vars, ast.Name):
                            raises_bound_vars.append(item.optional_vars.id)
                cinfo = helper_registry.resolve_context_manager(
                    item.context_expr,
                    caller_file=caller_file,
                    imports_map=imports_map,
                )
                if cinfo is not None:
                    acc.inlined_helper_shas.append(
                        (f"ctx:{cinfo.file_path}::{cinfo.name}", cinfo.canonical_sha)
                    )
                    if cinfo.swallows_exceptions:
                        acc.has_broad_except_swallow = True
            before_sut_calls = len(ssa_env.ever_called_sut)
            _analyze_test_statements(
                stmt.body,
                caller_file=caller_file,
                enclosing_class=enclosing_class,
                source_test_qualname=source_test_qualname,
                ssa_env=ssa_env,
                acc=acc,
                helper_registry=helper_registry,
                known_constants=known_constants,
                imports_map=imports_map,
                depth=depth,
                visited_helpers=visited_helpers,
                record_assertions=record_assertions,
            )
            if raises_bound_vars:
                body_sut_syms = tuple(ssa_env.ever_called_sut[before_sut_calls:]) or tuple(
                    ssa_env.ever_called_sut
                )
                for bvar in raises_bound_vars:
                    bnode = ast.Name(id=bvar, ctx=ast.Load())
                    ssa_env.env[bvar] = SsaVal(
                        tag=ProvenanceTag.SUT_DERIVED,
                        ssa_expr=bnode,
                        ssa_expr_canon=_safe_canonical_expr(bnode),
                        sut_symbols=body_sut_syms,
                        overwritten_sut=False,
                    )

        elif isinstance(stmt, ast.Expr) and isinstance(stmt.value, (ast.Call, ast.Await)):
            unwrapped_call, call_was_awaited = _unwrap_statement_call(stmt)
            if unwrapped_call is None:
                continue
            call = unwrapped_call
            if isinstance(call.func, ast.Attribute) and call.func.attr in _SIZE_MUTATING_METHODS:
                m_root = _extract_root_target_name(call.func.value)
                if m_root is not None:
                    _evict_nonempty_evidence(m_root, acc.verified_nonempty_canons, ssa_env)
                    ssa_env.mutate_container_or_attr(
                        m_root,
                        None,
                        cleared=(call.func.attr == "clear"),
                        drop_functional_alias=True,
                    )
            elif (_dotted_name(call.func) == "setattr") and len(call.args) >= 3:
                m_root = _extract_root_target_name(call.args[0])
                if m_root is not None:
                    _evict_nonempty_evidence(m_root, acc.verified_nonempty_canons, ssa_env)
                    ssa_env.mutate_container_or_attr(
                        m_root,
                        ssa_env.eval_expr(call.args[2]),
                        drop_functional_alias=True,
                    )
            ut_expr = _translate_unittest_assert_call(call)
            if ut_expr is not None:
                if record_assertions:
                    air = _build_assertion_from_expr(
                        ut_expr,
                        ssa_env=ssa_env,
                        lineno=stmt.lineno,
                        verified_nonempty_canons=acc.verified_nonempty_canons,
                    )
                    acc.assertions.append(air)
                for ep in _extract_call_expectation_from_expr(
                    ut_expr,
                    ssa_env=ssa_env,
                    known_constants=known_constants,
                    source_test_qualname=source_test_qualname,
                    lineno=stmt.lineno,
                ):
                    if ep not in acc.expectations:
                        acc.expectations.append(ep)
                continue

            raises_call_ir = _build_raises_assertion_from_call(call, stmt.lineno)
            if raises_call_ir is not None:
                if record_assertions:
                    acc.assertions.append(raises_call_ir)
                continue

            # Standalone third-party scientific assertion calls (numpy.testing.assert_*, pandas.testing.assert_*)
            raw_cname = _dotted_name(call.func) or _safe_unparse(call.func)
            c_parts = raw_cname.split(".")
            resolved_cname = raw_cname
            if c_parts and c_parts[0] in imports_map:
                resolved_cname = ".".join([imports_map[c_parts[0]], *c_parts[1:]])
            short_cname = c_parts[-1] if c_parts else ""
            if short_cname.startswith("assert_") and any(
                pkg in resolved_cname or pkg in raw_cname
                for pkg in ("numpy.testing", "np.testing", "npt.", "pandas.testing", "pd.testing", "pdt.")
            ):
                cval = ssa_env.eval_expr(call)
                is_approx_3p = short_cname in {
                    "assert_allclose",
                    "assert_almost_equal",
                    "assert_approx_equal",
                    "assert_array_almost_equal",
                }
                if record_assertions:
                    acc.assertions.append(
                        AssertionIR(
                            kind=AssertionKind.APPROX if is_approx_3p else AssertionKind.HELPER_CALL,
                            strength_tier=3 if is_approx_3p else 4,
                            polarity=1,
                            operator=resolved_cname,
                            canonical_expr=_safe_canonical_expr(ssa_env.substitute_known_exprs(call)),
                            raw_source=_safe_unparse(call),
                            lineno=stmt.lineno,
                            sut_dependent=cval.tag != ProvenanceTag.LITERAL_OR_FIXTURE,
                            called_sut_symbols=cval.sut_symbols,
                        )
                    )
                if len(call.args) >= 2 and not is_approx_3p:
                    synth_eq = ast.Compare(
                        left=call.args[0],
                        ops=[ast.Eq()],
                        comparators=[call.args[1]],
                    )
                    for ep in _extract_call_expectation_from_expr(
                        synth_eq,
                        ssa_env=ssa_env,
                        known_constants=known_constants,
                        source_test_qualname=source_test_qualname,
                        lineno=stmt.lineno,
                    ):
                        if ep not in acc.expectations:
                            acc.expectations.append(ep)
                continue

            # Check repo-local helper call inlining (up to depth 6)
            hdef = helper_registry.resolve_call(
                call.func,
                caller_file=caller_file,
                enclosing_class=enclosing_class,
                imports_map=imports_map,
            )
            if hdef is not None:
                if isinstance(hdef.func_node, ast.AsyncFunctionDef) and not call_was_awaited:
                    acc.has_broad_except_swallow = True
                    continue
                hkey = (hdef.file_path, hdef.qualname)
                acc.inlined_helper_shas.append(
                    (f"hlp:{hdef.file_path}::{hdef.qualname}", _safe_canonical_sha(hdef.func_node))
                )
                if depth > 0 and hkey not in visited_helpers:
                    if _detect_test_swallow(hdef.func_node):
                        acc.has_broad_except_swallow = True
                    _inline_helper_invocation(
                        hdef=hdef,
                        call=call,
                        caller_ssa=ssa_env,
                        source_test_qualname=source_test_qualname,
                        acc=acc,
                        helper_registry=helper_registry,
                        known_constants=known_constants,
                        depth=depth - 1,
                        visited_helpers=visited_helpers | {hkey},
                        record_assertions=record_assertions,
                    )
                    continue
            ssa_env.eval_expr(call)

        elif isinstance(stmt, (ast.For, ast.AsyncFor)):
            body_has_assert = any(isinstance(n, ast.Assert) for s in stmt.body for n in ast.walk(s))
            if body_has_assert and not _collection_proven_non_empty(
                stmt.iter, ssa_env, acc.verified_nonempty_canons
            ):
                acc.has_unverified_vacuous_iter = True
            _analyze_test_statements(
                stmt.body,
                caller_file=caller_file,
                enclosing_class=enclosing_class,
                source_test_qualname=source_test_qualname,
                ssa_env=ssa_env.copy(),
                acc=acc,
                helper_registry=helper_registry,
                known_constants=known_constants,
                imports_map=imports_map,
                depth=depth,
                visited_helpers=visited_helpers,
                record_assertions=record_assertions,
            )

        elif isinstance(stmt, ast.If):
            _analyze_test_statements(
                stmt.body,
                caller_file=caller_file,
                enclosing_class=enclosing_class,
                source_test_qualname=source_test_qualname,
                ssa_env=ssa_env.copy(),
                acc=acc,
                helper_registry=helper_registry,
                known_constants=known_constants,
                imports_map=imports_map,
                depth=depth,
                visited_helpers=visited_helpers,
                record_assertions=record_assertions,
            )
            _analyze_test_statements(
                stmt.orelse,
                caller_file=caller_file,
                enclosing_class=enclosing_class,
                source_test_qualname=source_test_qualname,
                ssa_env=ssa_env.copy(),
                acc=acc,
                helper_registry=helper_registry,
                known_constants=known_constants,
                imports_map=imports_map,
                depth=depth,
                visited_helpers=visited_helpers,
                record_assertions=record_assertions,
            )

        elif isinstance(stmt, (ast.Try, ast.TryStar)):
            _analyze_test_statements(
                stmt.body,
                caller_file=caller_file,
                enclosing_class=enclosing_class,
                source_test_qualname=source_test_qualname,
                ssa_env=ssa_env,
                acc=acc,
                helper_registry=helper_registry,
                known_constants=known_constants,
                imports_map=imports_map,
                depth=depth,
                visited_helpers=visited_helpers,
                record_assertions=record_assertions,
            )


def _inline_helper_invocation(
    *,
    hdef: HelperDef,
    call: ast.Call,
    caller_ssa: _SsaEnv,
    source_test_qualname: str,
    acc: _BodyAnalysisAcc,
    helper_registry: HelperRegistry,
    known_constants: Collection[str],
    depth: int,
    visited_helpers: frozenset[tuple[str, str]],
    record_assertions: bool,
) -> None:
    hnode = hdef.func_node
    raw_params = [a.arg for a in hnode.args.args]
    if raw_params and raw_params[0] in {"self", "cls"}:
        raw_params = raw_params[1:]

    arg_expr_map: dict[str, ast.expr] = {}
    helper_ssa = _SsaEnv(
        known_constants=known_constants,
        sut_index=caller_ssa.sut_index,
        imports_map=caller_ssa.imports_map,
    )
    helper_ssa.ever_called_sut = list(caller_ssa.ever_called_sut)

    # Bind default parameter values first
    defaults = hnode.args.defaults
    if defaults:
        for pname, def_expr in zip(raw_params[-len(defaults) :], defaults):
            arg_expr_map[pname] = def_expr
            helper_ssa.env[pname] = caller_ssa.eval_expr(def_expr)

    for pname, arg_node in zip(raw_params, call.args):
        arg_expr_map[pname] = arg_node
        helper_ssa.env[pname] = caller_ssa.eval_expr(arg_node)

    for kw in call.keywords:
        if kw.arg is not None:
            arg_expr_map[kw.arg] = kw.value
            helper_ssa.env[kw.arg] = caller_ssa.eval_expr(kw.value)

    before_count = len(acc.assertions)
    _analyze_test_statements(
        hnode.body,
        caller_file=hdef.file_path,
        enclosing_class=hdef.qualname.split(".")[0] if "." in hdef.qualname else None,
        source_test_qualname=source_test_qualname,
        ssa_env=helper_ssa,
        acc=acc,
        helper_registry=helper_registry,
        known_constants=known_constants,
        imports_map=caller_ssa.imports_map,
        depth=depth,
        visited_helpers=visited_helpers,
        record_assertions=record_assertions,
    )

    # Rewrite newly added assertions so parameter names reflect caller expressions
    if record_assertions and arg_expr_map:
        for idx in range(before_count, len(acc.assertions)):
            old_a = acc.assertions[idx]
            if old_a.kind == AssertionKind.RAISES:
                continue
            try:
                parsed_pred = ast.parse(old_a.raw_source, mode="eval").body
                sub_pred = substitute_expr(parsed_pred, arg_expr_map)
                acc.assertions[idx] = dataclasses.replace(
                    old_a,
                    raw_source=_safe_unparse(sub_pred),
                    canonical_expr=_safe_canonical_expr(sub_pred),
                    lineno=call.lineno,
                )
            except SyntaxError:
                pass


def _is_collectable_test_class(node: ast.ClassDef) -> bool:
    for base in node.bases:
        bname = (_dotted_name(base) or _safe_unparse(base)).split(".")[-1]
        if bname.endswith("TestCase"):
            return True
    if not node.name.startswith("Test"):
        return False
    for stmt in node.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) and stmt.name == "__init__":
            return False
    return True


def discover_test_functions(
    tree: ast.Module,
) -> list[tuple[str, str | None, ast.FunctionDef | ast.AsyncFunctionDef, tuple[ast.expr, ...]]]:
    """Return (qualname, enclosing_class, func_node, inherited_marks) matching pytest discovery."""
    mod_marks = _extract_module_pytestmarks(tree)
    discovered: list[
        tuple[str, str | None, ast.FunctionDef | ast.AsyncFunctionDef, tuple[ast.expr, ...]]
    ] = []

    for node in tree.body:
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and _TEST_FUNC_RE.match(
            node.name
        ):
            discovered.append((node.name, None, node, tuple(mod_marks)))
        elif isinstance(node, ast.ClassDef) and _is_collectable_test_class(node):
            cls_marks = tuple(mod_marks + _extract_class_pytestmarks(node))
            for stmt in node.body:
                if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)) and _TEST_FUNC_RE.match(
                    stmt.name
                ):
                    discovered.append((f"{node.name}.{stmt.name}", node.name, stmt, cls_marks))
    return discovered


def _extract_marker_name(deco: ast.expr) -> str | None:
    target = deco.func if isinstance(deco, ast.Call) else deco
    dotted = _dotted_name(target) or _safe_unparse(target)
    if not dotted:
        return None
    if "mark." in dotted:
        return dotted.split("mark.", 1)[1].split(".")[0]
    if dotted in {"unittest.skip", "unittest.skipIf", "unittest.skipUnless", "unittest.expectedFailure"}:
        return dotted
    return None


def build_case_ir(
    file_path: str,
    qualname: str,
    enclosing_class: str | None,
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
    inherited_marks: Sequence[ast.expr],
    *,
    helper_registry: HelperRegistry,
    const_registry: ConstantRegistry,
    sut_index: SutSymbolIndex,
    known_constants: Collection[str],
    imports_map: Mapping[str, str],
    shadowed_builtins: Collection[str] = (),
) -> CaseIR:
    all_decos = list(inherited_marks) + list(func_node.decorator_list)

    markers: list[str] = []
    is_skipped = False
    is_conditional_skip = False
    skip_reason: str | None = None
    is_xfail = False
    xfail_strict: bool | None = None
    xfail_raises: str | None = None
    has_non_platform_skipif = False

    param_specs: list[_ParametrizeSpec] = []
    patched_targets: list[str] = []

    for deco in all_decos:
        if isinstance(deco, ast.Call):
            for pt in _extract_patched_target_from_call(deco, imports_map=imports_map):
                if pt not in patched_targets:
                    patched_targets.append(pt)
            pspec = _extract_parametrize_spec(
                deco,
                file_path=file_path,
                const_registry=const_registry,
                helper_registry=helper_registry,
                imports_map=imports_map,
            )
            if pspec is not None:
                param_specs.append(pspec)
                if pspec.has_skipped_param:
                    is_conditional_skip = True
                if pspec.has_xfail_param:
                    is_xfail = True

        mname = _extract_marker_name(deco)
        if mname:
            if mname not in markers:
                markers.append(mname)

            if mname in {"skip", "unittest.skip"}:
                is_skipped = True
                if isinstance(deco, ast.Call):
                    if deco.args:
                        skip_reason = _static_str(deco.args[0]) or skip_reason
                    for kw in deco.keywords:
                        if kw.arg == "reason":
                            skip_reason = _static_str(kw.value) or skip_reason
            elif mname in {"skipif", "unittest.skipIf", "unittest.skipUnless"}:
                is_conditional_skip = True
                if isinstance(deco, ast.Call):
                    if mname == "skipif" and not _is_platform_skipif_expr(deco):
                        has_non_platform_skipif = True
                    for kw in deco.keywords:
                        if kw.arg == "reason":
                            skip_reason = _static_str(kw.value) or skip_reason
            elif mname in {"xfail", "unittest.expectedFailure"}:
                is_xfail = True
                if isinstance(deco, ast.Call):
                    for kw in deco.keywords:
                        if kw.arg == "strict":
                            xfail_strict = _static_bool(kw.value)
                        elif kw.arg == "raises":
                            xfail_raises = _safe_unparse(kw.value)

    if has_non_platform_skipif:
        is_skipped = True

    effective_case_count = 1
    for pspec in param_specs:
        effective_case_count *= len(pspec.active_rows)

    ssa_env = _SsaEnv(
        known_constants=known_constants,
        sut_index=sut_index,
        imports_map=imports_map,
        const_registry=const_registry,
        caller_file=file_path,
        shadowed_builtins=shadowed_builtins,
    )
    for arg in func_node.args.args:
        if arg.arg not in {"self", "cls"}:
            ssa_env.bind_param(arg.arg, None)

    acc = _BodyAnalysisAcc(
        assertions=[],
        expectations=[],
        called_sut_symbols=[],
        patched_targets=patched_targets,
        verified_nonempty_canons=set(),
        has_broad_except_swallow=_detect_test_swallow(func_node),
    )
    for pspec in param_specs:
        acc.inlined_helper_shas.extend(pspec.referenced_helper_shas)

    _analyze_test_statements(
        func_node.body,
        caller_file=file_path,
        enclosing_class=enclosing_class,
        source_test_qualname=qualname,
        ssa_env=ssa_env,
        acc=acc,
        helper_registry=helper_registry,
        known_constants=known_constants,
        imports_map=imports_map,
        depth=6,
        visited_helpers=frozenset(),
        record_assertions=True,
    )

    if acc.has_runtime_skip_call:
        is_conditional_skip = True
        is_skipped = True
    if acc.has_runtime_xfail_call:
        is_xfail = True

    # Expand @parametrize bindings to extract concrete ExpectationPairs per row
    if param_specs:
        row_bindings_list: list[dict[str, ast.expr]] = [{}]
        for pspec in param_specs:
            next_bindings: list[dict[str, ast.expr]] = []
            for base_bind in row_bindings_list:
                for row_vals in pspec.active_rows:
                    if len(row_vals) != len(pspec.arg_names):
                        continue
                    merged = dict(base_bind)
                    for aname, aval in zip(pspec.arg_names, row_vals):
                        merged[aname] = aval
                    next_bindings.append(merged)
                    if len(next_bindings) >= _MAX_PARAMETRIZE_EXPANSION:
                        break
                if len(next_bindings) >= _MAX_PARAMETRIZE_EXPANSION:
                    break
            row_bindings_list = next_bindings

        for row_bind in row_bindings_list:
            if not row_bind:
                continue
            row_ssa = _SsaEnv(
                known_constants=known_constants,
                sut_index=sut_index,
                imports_map=imports_map,
                const_registry=const_registry,
                caller_file=file_path,
                shadowed_builtins=shadowed_builtins,
            )
            for arg in func_node.args.args:
                if arg.arg in {"self", "cls"}:
                    continue
                row_ssa.bind_param(arg.arg, row_bind.get(arg.arg))
            for bname, bexpr in row_bind.items():
                if bname not in row_ssa.env:
                    row_ssa.bind_param(bname, bexpr)

            _analyze_test_statements(
                func_node.body,
                caller_file=file_path,
                enclosing_class=enclosing_class,
                source_test_qualname=qualname,
                ssa_env=row_ssa,
                acc=acc,
                helper_registry=helper_registry,
                known_constants=known_constants,
                imports_map=imports_map,
                depth=6,
                visited_helpers=frozenset(),
                record_assertions=False,
            )

    for a in acc.assertions:
        for s in a.called_sut_symbols:
            if s not in acc.called_sut_symbols:
                acc.called_sut_symbols.append(s)

    base_fn_sha = _safe_canonical_sha(func_node)
    if acc.inlined_helper_shas:
        uniq_deps = sorted(set(acc.inlined_helper_shas))
        dep_blob = "|".join([base_fn_sha, *(f"{k}={v}" for k, v in uniq_deps)])
        final_sha = hashlib.sha256(dep_blob.encode("utf-8")).hexdigest()
    else:
        final_sha = base_fn_sha

    return CaseIR(
        file_path=file_path,
        qualname=qualname,
        nodeid=f"{file_path}::{qualname.replace('.', '::')}",
        start_line=func_node.lineno,
        end_line=getattr(func_node, "end_lineno", func_node.lineno) or func_node.lineno,
        canonical_ast_sha256=final_sha,
        effective_case_count=effective_case_count,
        is_skipped=is_skipped,
        is_conditional_skip=is_conditional_skip,
        skip_reason=skip_reason,
        is_xfail=is_xfail,
        xfail_strict=xfail_strict,
        xfail_raises=xfail_raises,
        markers=tuple(markers),
        has_broad_except_swallow=acc.has_broad_except_swallow,
        has_unverified_vacuous_iter=acc.has_unverified_vacuous_iter,
        assertions=tuple(acc.assertions),
        expectations=tuple(acc.expectations),
        called_sut_symbols=tuple(acc.called_sut_symbols),
        patched_targets=tuple(acc.patched_targets),
        uses_subprocess_runner=acc.uses_subprocess_runner,
    )


def _collect_shadowed_builtins(tree: ast.Module) -> frozenset[str]:
    """Return builtin names (like 'range', 'zip') rebound/shadowed at module level or via star-import."""
    watched = {"range", "zip", "len", "enumerate", "list", "tuple", "set"}
    shadowed: set[str] = set()
    for stmt in tree.body:
        if isinstance(stmt, ast.ImportFrom):
            for alias in stmt.names:
                if alias.name == "*":
                    return frozenset(watched)
                local = alias.asname or alias.name
                if local in watched:
                    shadowed.add(local)
        elif isinstance(stmt, ast.Import):
            for alias in stmt.names:
                local = alias.asname or alias.name.split(".")[0]
                if local in watched:
                    shadowed.add(local)
        elif isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            if stmt.name in watched:
                shadowed.add(stmt.name)
        elif isinstance(stmt, ast.Assign):
            for tgt in stmt.targets:
                if isinstance(tgt, ast.Name) and tgt.id in watched:
                    shadowed.add(tgt.id)
        elif isinstance(stmt, ast.AnnAssign) and isinstance(stmt.target, ast.Name):
            if stmt.target.id in watched:
                shadowed.add(stmt.target.id)
    return frozenset(shadowed)


def collect_sut_class_names(
    sut_trees: Sequence[tuple[str, ast.Module]],
) -> frozenset[str]:
    """Collect qualified and module-qualified names of all classes defined in SUT modules."""
    names: set[str] = set()
    for path, tree in sut_trees:
        mod_name = derive_module_name(path)
        for node in tree.body:
            if isinstance(node, ast.ClassDef):
                names.add(node.name)
                if mod_name:
                    names.add(f"{mod_name}.{node.name}")
    return frozenset(names)


def collect_sut_param_defaults(
    sut_trees: Sequence[tuple[str, ast.Module]],
    known_constants: Collection[str] = (),
) -> dict[str, dict[str, TypedLiteral]]:
    """Extract constant default parameter values for SUT functions and methods."""
    defaults_map: dict[str, dict[str, TypedLiteral]] = {}

    def _record_fn(mod_name: str, qualname: str, fn: ast.FunctionDef | ast.AsyncFunctionDef) -> None:
        pos_args = [a.arg for a in fn.args.args]
        if pos_args and pos_args[0] in {"self", "cls"}:
            pos_args = pos_args[1:]
        fn_defs: dict[str, TypedLiteral] = {}
        if fn.args.defaults:
            for pname, def_expr in zip(pos_args[-len(fn.args.defaults) :], fn.args.defaults):
                try:
                    lit = extract_typed_literal(def_expr, known_constants)
                    if lit.kind != LiteralKind.EXPR:
                        fn_defs[pname] = lit
                except AstBoundExceededError:
                    pass
        for kwarg, kwdef in zip(fn.args.kwonlyargs, fn.args.kw_defaults):
            if kwdef is not None:
                try:
                    lit = extract_typed_literal(kwdef, known_constants)
                    if lit.kind != LiteralKind.EXPR:
                        fn_defs[kwarg.arg] = lit
                except AstBoundExceededError:
                    pass
        if fn_defs:
            if mod_name:
                defaults_map[f"{mod_name}.{qualname}"] = fn_defs
            defaults_map.setdefault(qualname, fn_defs)
            defaults_map.setdefault(qualname.split(".")[-1], fn_defs)

    for path, tree in sut_trees:
        mod_name = derive_module_name(path)
        for node in tree.body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                _record_fn(mod_name, node.name, node)
            elif isinstance(node, ast.ClassDef):
                for item in node.body:
                    if isinstance(item, (ast.FunctionDef, ast.AsyncFunctionDef)):
                        _record_fn(mod_name, f"{node.name}.{item.name}", item)
    return defaults_map


def collect_case_irs(
    file_path: str,
    tree: ast.Module,
    *,
    helper_registry: HelperRegistry,
    const_registry: ConstantRegistry,
    sut_index: SutSymbolIndex,
    known_constants: Collection[str],
) -> tuple[CaseIR, ...]:
    imports_map = collect_imports_map(tree)
    shadowed_builtins = _collect_shadowed_builtins(tree)
    out: list[CaseIR] = []
    for qualname, enclosing_class, func_node, inherited_marks in discover_test_functions(tree):
        out.append(
            build_case_ir(
                file_path,
                qualname,
                enclosing_class,
                func_node,
                inherited_marks,
                helper_registry=helper_registry,
                const_registry=const_registry,
                sut_index=sut_index,
                known_constants=known_constants,
                imports_map=imports_map,
                shadowed_builtins=shadowed_builtins,
            )
        )
    return tuple(out)


# ---------------------------------------------------------------------------
# SUT Function & Branch Guard IR Extraction (VG004, VG005, VG007, VG009, VG010)
# ---------------------------------------------------------------------------


def _stmt_always_exits(stmt: ast.stmt) -> bool:
    if isinstance(stmt, (ast.Return, ast.Raise)):
        return True
    if isinstance(stmt, ast.If):
        return (
            bool(stmt.body)
            and bool(stmt.orelse)
            and _block_always_exits(stmt.body)
            and _block_always_exits(stmt.orelse)
        )
    return False


def _block_always_exits(stmts: Sequence[ast.stmt]) -> bool:
    return any(_stmt_always_exits(s) for s in stmts)


def _collect_dict_bindings(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
    module_tree: ast.Module | None,
) -> dict[str, ast.Dict]:
    bindings: dict[str, ast.Dict] = {}
    if module_tree is not None:
        for stmt in module_tree.body:
            if isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Dict):
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        bindings[tgt.id] = stmt.value
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and isinstance(stmt.value, ast.Dict)
            ):
                bindings[stmt.target.id] = stmt.value

    for sub in ast.walk(func_node):
        if isinstance(sub, ast.Assign) and isinstance(sub.value, ast.Dict):
            for tgt in sub.targets:
                if isinstance(tgt, ast.Name):
                    bindings[tgt.id] = sub.value
        elif (
            isinstance(sub, ast.AnnAssign)
            and isinstance(sub.target, ast.Name)
            and isinstance(sub.value, ast.Dict)
        ):
            bindings[sub.target.id] = sub.value
    return bindings


def _resolve_dict_lookup(
    expr: ast.expr,
    dict_bindings: Mapping[str, ast.Dict],
) -> tuple[ast.Dict, ast.expr] | None:
    """If expr is d[key] or d.get(key, ...), return (dict_ast_node, key_expr)."""
    if isinstance(expr, ast.Subscript):
        if isinstance(expr.value, ast.Dict):
            return (expr.value, expr.slice)
        if isinstance(expr.value, ast.Name) and expr.value.id in dict_bindings:
            return (dict_bindings[expr.value.id], expr.slice)
    if (
        isinstance(expr, ast.Call)
        and isinstance(expr.func, ast.Attribute)
        and expr.func.attr == "get"
        and expr.args
    ):
        recv = expr.func.value
        if isinstance(recv, ast.Dict):
            return (recv, expr.args[0])
        if isinstance(recv, ast.Name) and recv.id in dict_bindings:
            return (dict_bindings[recv.id], expr.args[0])
    return None


_NON_CALLABLE_RETURN_HINTS: Final[frozenset[str]] = frozenset(
    {
        "int",
        "float",
        "str",
        "bool",
        "bytes",
        "bytearray",
        "complex",
        "None",
        "NoneType",
        "list",
        "dict",
        "set",
        "frozenset",
        "tuple",
        "Decimal",
        "Fraction",
        "Path",
    }
)


def _return_hint_excludes_callable(return_annotation: str | None) -> bool:
    if not return_annotation:
        return False
    clean = return_annotation.replace("typing.", "").replace("typing_extensions.", "").strip()
    if not clean or "Callable" in clean or clean in {"Any", "object"}:
        return False
    base = clean.split("[", 1)[0].strip()
    if base in _NON_CALLABLE_RETURN_HINTS or base in {"Sequence", "Mapping", "Iterable", "List", "Dict", "Set", "Tuple"}:
        return True
    if "|" in clean and "[" not in clean:
        parts = [p.strip() for p in clean.split("|") if p.strip()]
        return bool(parts) and all(p in _NON_CALLABLE_RETURN_HINTS for p in parts)
    return False


def _collect_const_attr_bindings(
    module_tree: ast.Module | None,
    known_constants: Collection[str] = (),
) -> dict[str, ast.expr]:
    """Collect module-level and simple class/singleton constant attribute bindings (e.g. `_Q.q6 = 540`)."""
    bindings: dict[str, ast.expr] = {}
    if module_tree is None:
        return bindings
    class_const_attrs: dict[str, dict[str, ast.expr]] = {}

    def _is_const_val(val: ast.expr) -> bool:
        try:
            return extract_typed_literal(val, known_constants).kind != LiteralKind.EXPR
        except AstBoundExceededError:
            return False

    for stmt in module_tree.body:
        if isinstance(stmt, ast.ClassDef):
            c_attrs: dict[str, ast.expr] = {}
            is_enum = any(
                (_dotted_name(b) or _safe_unparse(b)).split(".")[-1].endswith(("Enum", "Flag"))
                for b in stmt.bases
            )
            if is_enum:
                continue
            for cstmt in stmt.body:
                if isinstance(cstmt, ast.Assign) and _is_const_val(cstmt.value):
                    for tgt in cstmt.targets:
                        if isinstance(tgt, ast.Name):
                            c_attrs[tgt.id] = cstmt.value
                            bindings[f"{stmt.name}.{tgt.id}"] = cstmt.value
                elif (
                    isinstance(cstmt, ast.AnnAssign)
                    and isinstance(cstmt.target, ast.Name)
                    and cstmt.value is not None
                    and _is_const_val(cstmt.value)
                ):
                    c_attrs[cstmt.target.id] = cstmt.value
                    bindings[f"{stmt.name}.{cstmt.target.id}"] = cstmt.value
            if c_attrs:
                class_const_attrs[stmt.name] = c_attrs
        elif isinstance(stmt, ast.Assign):
            if _is_const_val(stmt.value):
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        bindings[tgt.id] = stmt.value
            elif (
                isinstance(stmt.value, ast.Call)
                and isinstance(stmt.value.func, ast.Name)
                and not stmt.value.args
                and not stmt.value.keywords
                and stmt.value.func.id in class_const_attrs
            ):
                c_attrs = class_const_attrs[stmt.value.func.id]
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        for attr_k, attr_v in c_attrs.items():
                            bindings[f"{tgt.id}.{attr_k}"] = attr_v
        elif (
            isinstance(stmt, ast.AnnAssign)
            and isinstance(stmt.target, ast.Name)
            and stmt.value is not None
        ):
            if _is_const_val(stmt.value):
                bindings[stmt.target.id] = stmt.value
            elif (
                isinstance(stmt.value, ast.Call)
                and isinstance(stmt.value.func, ast.Name)
                and not stmt.value.args
                and not stmt.value.keywords
                and stmt.value.func.id in class_const_attrs
            ):
                for attr_k, attr_v in class_const_attrs[stmt.value.func.id].items():
                    bindings[f"{stmt.target.id}.{attr_k}"] = attr_v
    return bindings


def _resolve_sut_const_expr(
    expr: ast.expr,
    const_bindings: Mapping[str, ast.expr],
) -> ast.expr:
    if not const_bindings:
        return expr
    dotted = _dotted_name(expr)
    if dotted and dotted in const_bindings:
        return const_bindings[dotted]
    return expr


def _extract_branchless_param_anchors(
    expr: ast.expr,
    param_names: Collection[str],
    self_func_name: str,
) -> set[tuple[str, float]]:
    """Extract distinct non-canonical `(param, const)` root/equality anchors (`n - 3`, `n == 4`, `n ^ 5`)."""
    p_set = set(param_names)
    anchors: set[tuple[str, float]] = set()
    canonical_nums = {-1.0, 0.0, 1.0}

    def _walk_no_self_rec(node: ast.AST) -> None:
        if isinstance(node, ast.Call):
            fn_short = (_dotted_name(node.func) or "").split(".")[-1]
            if fn_short == self_func_name:
                return
        if isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.Sub, ast.BitXor)):
                if isinstance(node.left, ast.Name) and node.left.id in p_set:
                    c = _static_number(node.right)
                    if c is not None and c not in canonical_nums:
                        anchors.add((node.left.id, c))
                elif isinstance(node.right, ast.Name) and node.right.id in p_set:
                    c = _static_number(node.left)
                    if c is not None and c not in canonical_nums:
                        anchors.add((node.right.id, c))
            elif isinstance(node.op, ast.Add):
                if isinstance(node.left, ast.Name) and node.left.id in p_set:
                    c = _static_number(node.right)
                    if c is not None and (-c) not in canonical_nums:
                        anchors.add((node.left.id, -c))
                elif isinstance(node.right, ast.Name) and node.right.id in p_set:
                    c = _static_number(node.left)
                    if c is not None and (-c) not in canonical_nums:
                        anchors.add((node.right.id, -c))
        elif isinstance(node, ast.Compare) and len(node.ops) == 1 and isinstance(node.ops[0], ast.Eq):
            lhs, rhs = node.left, node.comparators[0]
            if isinstance(lhs, ast.Name) and lhs.id in p_set:
                c = _static_number(rhs)
                if c is not None and c not in canonical_nums:
                    anchors.add((lhs.id, c))
            elif isinstance(rhs, ast.Name) and rhs.id in p_set:
                c = _static_number(lhs)
                if c is not None and c not in canonical_nums:
                    anchors.add((rhs.id, c))
        for child in ast.iter_child_nodes(node):
            _walk_no_self_rec(child)

    _walk_no_self_rec(expr)
    return anchors


def _is_callable_return_expr(
    expr: ast.expr,
    param_names: Collection[str],
    local_Callable_names: Collection[str],
    *,
    const_bindings: Mapping[str, ast.expr] = (),
    return_annotation: str | None = None,
) -> bool:
    if _return_hint_excludes_callable(return_annotation):
        return False
    if isinstance(expr, ast.Lambda):
        return True
    dotted = _dotted_name(expr) or ""
    if dotted and dotted in const_bindings:
        return False
    if isinstance(expr, ast.Name):
        if expr.id in param_names or expr.id in {"True", "False", "None"}:
            return False
        if _UPPER_CONST_RE.fullmatch(expr.id):
            return False
        return expr.id in local_Callable_names
    if isinstance(expr, ast.Attribute):
        if _UPPER_CONST_RE.fullmatch(expr.attr):
            return False
        parts = dotted.split(".")
        if len(parts) >= 2 and parts[-2][:1].isupper() and parts[-1][:1].isupper():
            return False
        if return_annotation and "Callable" in return_annotation:
            return True
        return dotted in local_Callable_names or expr.attr in local_Callable_names
    return False


def _match_pattern_to_expr(subject_src: str, pattern: ast.pattern) -> str:
    if isinstance(pattern, ast.MatchValue):
        return f"({subject_src}) == ({_safe_unparse(pattern.value)})"
    if isinstance(pattern, ast.MatchSingleton):
        return f"({subject_src}) is {pattern.value!r}"
    if isinstance(pattern, ast.MatchOr):
        sub_exprs = [_match_pattern_to_expr(subject_src, p) for p in pattern.patterns]
        return "(" + " or ".join(sub_exprs) + ")"
    if isinstance(pattern, ast.MatchAs):
        if pattern.pattern is None:
            return "True"
        return _match_pattern_to_expr(subject_src, pattern.pattern)
    if isinstance(pattern, ast.MatchSequence):
        elts_src = ", ".join(_safe_unparse(p) for p in pattern.patterns)
        return f"({subject_src}) == ({elts_src},)" if len(pattern.patterns) == 1 else f"({subject_src}) == ({elts_src})"
    return "True"


def _extract_sut_branch_guards(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
    *,
    module_tree: ast.Module | None,
    known_constants: Collection[str],
    module_callable_names: Collection[str],
    param_names: Collection[str],
) -> tuple[SutBranchGuardIR, ...]:
    dict_bindings = _collect_dict_bindings(func_node, module_tree)
    const_bindings = _collect_const_attr_bindings(module_tree, known_constants)
    ret_ann = _safe_unparse(func_node.returns) if func_node.returns is not None else None
    local_callables = set(module_callable_names)
    for sub in ast.walk(func_node):
        if sub is not func_node and isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef)):
            local_callables.add(sub.name)

    has_loop = any(isinstance(sub, (ast.For, ast.AsyncFor, ast.While)) for sub in ast.walk(func_node))
    local_expr_map: dict[str, ast.expr] = {}
    if not has_loop:
        assign_counts: dict[str, int] = {}
        raw_assigns: dict[str, ast.expr] = {}
        for s_top in func_node.body:
            if isinstance(s_top, ast.Assign) and len(s_top.targets) == 1 and isinstance(s_top.targets[0], ast.Name):
                t_id = s_top.targets[0].id
                assign_counts[t_id] = assign_counts.get(t_id, 0) + 1
                raw_assigns[t_id] = s_top.value
            elif isinstance(s_top, ast.AnnAssign) and isinstance(s_top.target, ast.Name) and s_top.value is not None:
                t_id = s_top.target.id
                assign_counts[t_id] = assign_counts.get(t_id, 0) + 1
                raw_assigns[t_id] = s_top.value
        for t_id, cnt in assign_counts.items():
            if cnt == 1 and t_id not in param_names:
                local_expr_map[t_id] = raw_assigns[t_id]

    guards: list[SutBranchGuardIR] = []

    def _inspect_direct_return(
        stmts: Sequence[ast.stmt],
    ) -> tuple[TypedLiteral | None, bool, bool]:
        for s in stmts:
            if isinstance(s, ast.Return) and s.value is not None:
                ret_callable = _is_callable_return_expr(
                    s.value,
                    param_names,
                    local_callables,
                    const_bindings=const_bindings,
                    return_annotation=ret_ann,
                )
                resolved_val = _resolve_sut_const_expr(s.value, const_bindings)
                try:
                    lit = extract_typed_literal(resolved_val, known_constants)
                except AstBoundExceededError:
                    return (None, False, ret_callable)
                is_const = lit.kind != LiteralKind.EXPR
                return (lit if is_const else None, is_const, ret_callable)
        return (None, False, False)

    dict_lookup_vars: dict[str, tuple[ast.Dict, ast.expr]] = {}

    def _cond_tests_lookup_var(test_node: ast.expr) -> str | None:
        if isinstance(test_node, ast.Name) and test_node.id in dict_lookup_vars:
            return test_node.id
        if (
            isinstance(test_node, ast.Compare)
            and len(test_node.ops) == 1
            and isinstance(test_node.ops[0], (ast.IsNot, ast.NotEq))
            and isinstance(test_node.left, ast.Name)
            and test_node.left.id in dict_lookup_vars
        ):
            return test_node.left.id
        if isinstance(test_node, ast.BoolOp) and isinstance(test_node.op, ast.And):
            for v in test_node.values:
                found = _cond_tests_lookup_var(v)
                if found is not None:
                    return found
        return None

    def _walk_block(
        stmts: Sequence[ast.stmt],
        enclosing_pos: tuple[str, ...],
        preceding_neg: list[str],
    ) -> None:
        cur_neg = list(preceding_neg)
        for stmt in stmts:
            if (
                isinstance(stmt, ast.Assign)
                and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
            ):
                dlook_var = _resolve_dict_lookup(stmt.value, dict_bindings)
                if dlook_var is not None:
                    dict_lookup_vars[stmt.targets[0].id] = dlook_var
            elif (
                isinstance(stmt, ast.AnnAssign)
                and isinstance(stmt.target, ast.Name)
                and stmt.value is not None
            ):
                dlook_var = _resolve_dict_lookup(stmt.value, dict_bindings)
                if dlook_var is not None:
                    dict_lookup_vars[stmt.target.id] = dlook_var

            if isinstance(stmt, ast.If):
                arm_exits: list[tuple[str, bool]] = []
                if_cur: ast.If | None = stmt
                chain_neg = list(cur_neg)
                has_terminal_else = False

                while if_cur is not None:
                    cond_src = _safe_unparse(if_cur.test) or "True"
                    full_cond = (
                        " and ".join(f"({c})" for c in (*enclosing_pos, cond_src))
                        if enclosing_pos
                        else cond_src
                    )
                    ret_lit, has_const, ret_callable = _inspect_direct_return(if_cur.body)

                    lookup_added = False
                    has_body_return = any(isinstance(bs, ast.Return) and bs.value is not None for bs in if_cur.body)
                    for bstmt in if_cur.body:
                        if isinstance(bstmt, ast.Return) and bstmt.value is not None:
                            dlook = _resolve_dict_lookup(bstmt.value, dict_bindings)
                            if dlook is not None:
                                dnode, key_expr = dlook
                                entries, dict_callable = _extract_dict_entries(
                                    dnode,
                                    known_constants,
                                    param_names,
                                    local_callables,
                                    const_bindings=const_bindings,
                                    return_annotation=ret_ann,
                                    include_nested_obfuscated_values=True,
                                )
                                if entries or dict_callable:
                                    guards.append(
                                        SutBranchGuardIR(
                                            guard_source=full_cond,
                                            guard_canonical_expr=_safe_canonical_expr(full_cond),
                                            preceding_negated_guards=tuple(chain_neg),
                                            return_literal=None,
                                            has_const_return=not dict_callable,
                                            returns_callable=dict_callable,
                                            lineno=if_cur.lineno,
                                            is_lookup_table=True,
                                            lookup_entries=entries,
                                        )
                                    )
                                    lookup_added = True
                    if not lookup_added and has_body_return:
                        lvar = _cond_tests_lookup_var(if_cur.test)
                        if lvar is not None:
                            dnode, key_expr = dict_lookup_vars[lvar]
                            entries, dict_callable = _extract_dict_entries(
                                dnode,
                                known_constants,
                                param_names,
                                local_callables,
                                const_bindings=const_bindings,
                                return_annotation=ret_ann,
                                include_nested_obfuscated_values=True,
                            )
                            if entries or dict_callable:
                                key_src = _safe_unparse(key_expr) or full_cond
                                guards.append(
                                    SutBranchGuardIR(
                                        guard_source=key_src,
                                        guard_canonical_expr=_safe_canonical_expr(key_src),
                                        preceding_negated_guards=tuple(chain_neg),
                                        return_literal=None,
                                        has_const_return=not dict_callable,
                                        returns_callable=dict_callable,
                                        lineno=if_cur.lineno,
                                        is_lookup_table=True,
                                        lookup_entries=entries,
                                    )
                                )
                                lookup_added = True

                    if not lookup_added:
                        guards.append(
                            SutBranchGuardIR(
                                guard_source=full_cond,
                                guard_canonical_expr=_safe_canonical_expr(full_cond),
                                preceding_negated_guards=tuple(chain_neg),
                                return_literal=ret_lit,
                                has_const_return=has_const,
                                returns_callable=ret_callable,
                                lineno=if_cur.lineno,
                            )
                        )

                    _walk_block(if_cur.body, (*enclosing_pos, cond_src), list(chain_neg))
                    arm_exits.append((full_cond, _block_always_exits(if_cur.body)))
                    chain_neg.append(f"not ({full_cond})")

                    if len(if_cur.orelse) == 1 and isinstance(if_cur.orelse[0], ast.If):
                        if_cur = if_cur.orelse[0]
                    else:
                        if if_cur.orelse:
                            has_terminal_else = True
                            _walk_block(if_cur.orelse, enclosing_pos, list(chain_neg))
                        if_cur = None

                if not has_terminal_else and all(exits for _c, exits in arm_exits):
                    for cond_text, _exits in arm_exits:
                        cur_neg.append(f"not ({cond_text})")

            elif isinstance(stmt, ast.Match):
                subj_src = _safe_unparse(stmt.subject) or "_"
                match_neg = list(cur_neg)
                for case in stmt.cases:
                    pat_expr = _match_pattern_to_expr(subj_src, case.pattern)
                    if case.guard is not None:
                        pat_expr = f"({pat_expr}) and ({_safe_unparse(case.guard)})"
                    full_cond = (
                        " and ".join(f"({c})" for c in (*enclosing_pos, pat_expr))
                        if enclosing_pos
                        else pat_expr
                    )
                    ret_lit, has_const, ret_callable = _inspect_direct_return(case.body)
                    ln = getattr(case.pattern, "lineno", stmt.lineno)
                    if pat_expr != "True":
                        guards.append(
                            SutBranchGuardIR(
                                guard_source=full_cond,
                                guard_canonical_expr=_safe_canonical_expr(full_cond),
                                preceding_negated_guards=tuple(match_neg),
                                return_literal=ret_lit,
                                has_const_return=has_const,
                                returns_callable=ret_callable,
                                lineno=ln,
                            )
                        )
                        match_neg.append(f"not ({full_cond})")

            elif isinstance(stmt, ast.Return) and stmt.value is not None:
                if isinstance(stmt.value, ast.IfExp):
                    cond_src = _safe_unparse(stmt.value.test) or "True"
                    full_cond = (
                        " and ".join(f"({c})" for c in (*enclosing_pos, cond_src))
                        if enclosing_pos
                        else cond_src
                    )
                    ret_callable = _is_callable_return_expr(
                        stmt.value.body,
                        param_names,
                        local_callables,
                        const_bindings=const_bindings,
                        return_annotation=ret_ann,
                    )
                    resolved_body = _resolve_sut_const_expr(stmt.value.body, const_bindings)
                    try:
                        lit = extract_typed_literal(resolved_body, known_constants)
                        is_const = lit.kind != LiteralKind.EXPR
                    except AstBoundExceededError:
                        lit = None
                        is_const = False
                    guards.append(
                        SutBranchGuardIR(
                            guard_source=full_cond,
                            guard_canonical_expr=_safe_canonical_expr(full_cond),
                            preceding_negated_guards=tuple(cur_neg),
                            return_literal=lit if is_const else None,
                            has_const_return=is_const,
                            returns_callable=ret_callable,
                            lineno=stmt.lineno,
                        )
                    )
                else:
                    dlook = _resolve_dict_lookup(stmt.value, dict_bindings)
                    if dlook is not None:
                        dnode, key_expr = dlook
                        entries, dict_callable = _extract_dict_entries(
                            dnode,
                            known_constants,
                            param_names,
                            local_callables,
                            const_bindings=const_bindings,
                            return_annotation=ret_ann,
                        )
                        key_src = _safe_unparse(key_expr)
                        all_keys_simple = all(
                            k is not None and isinstance(k, ast.Constant) for k in dnode.keys
                        )
                        if all_keys_simple and dnode.keys and key_src:
                            keys_src = ", ".join(
                                _safe_unparse(k) for k in dnode.keys if k is not None
                            )
                            if len(dnode.keys) == 1:
                                keys_src += ","
                            guard_src = f"({key_src}) in ({keys_src})"
                        else:
                            guard_src = _safe_unparse(stmt.value)
                        if entries or dict_callable:
                            guards.append(
                                SutBranchGuardIR(
                                    guard_source=guard_src,
                                    guard_canonical_expr=_safe_canonical_expr(guard_src),
                                    preceding_negated_guards=tuple(cur_neg),
                                    return_literal=None,
                                    has_const_return=not dict_callable,
                                    returns_callable=dict_callable,
                                    lineno=stmt.lineno,
                                    is_lookup_table=True,
                                    lookup_entries=entries,
                                )
                            )
                    elif not has_loop and not enclosing_pos and param_names:
                        expanded_ret = stmt.value
                        for _ in range(3):
                            if not local_expr_map:
                                break
                            nxt = substitute_expr(expanded_ret, local_expr_map)
                            if _safe_unparse(nxt) == _safe_unparse(expanded_ret):
                                break
                            expanded_ret = nxt
                        anchors = _extract_branchless_param_anchors(
                            expanded_ret, param_names, func_node.name
                        )
                        if len(anchors) >= 2:
                            expr_src = _safe_unparse(expanded_ret)
                            if expr_src and len(expr_src) <= 2048:
                                synth_src = f"__vg_branchless_expr__:{expr_src}"
                                guards.append(
                                    SutBranchGuardIR(
                                        guard_source=synth_src,
                                        guard_canonical_expr=f"__vg_branchless_expr__:{_safe_canonical_expr(expanded_ret)}",
                                        preceding_negated_guards=tuple(cur_neg),
                                        return_literal=None,
                                        has_const_return=False,
                                        returns_callable=False,
                                        lineno=stmt.lineno,
                                    )
                                )

    _walk_block(func_node.body, (), [])
    return tuple(guards)


def _extract_nested_scalar_literals(
    expr: ast.expr,
    known_constants: Collection[str],
    const_bindings: Mapping[str, ast.expr],
) -> list[TypedLiteral]:
    """Recursively collect scalar TypedLiterals embedded inside tuple/list/dict/call value literals."""
    out: list[TypedLiteral] = []
    seen: set[TypedLiteral] = set()

    def _visit(node: ast.expr, depth: int = 0) -> None:
        if depth > 6 or len(out) >= 32:
            return
        resolved = _resolve_sut_const_expr(node, const_bindings)
        if isinstance(resolved, (ast.Tuple, ast.List, ast.Set)):
            for elt in resolved.elts:
                _visit(elt, depth + 1)
            return
        if isinstance(resolved, ast.Dict):
            for dv in resolved.values:
                _visit(dv, depth + 1)
            return
        if isinstance(resolved, ast.Call):
            for arg in resolved.args:
                _visit(arg, depth + 1)
            for kw in resolved.keywords:
                _visit(kw.value, depth + 1)
            return
        try:
            lit = extract_typed_literal(resolved, known_constants)
            if lit.kind in {LiteralKind.INT, LiteralKind.FLOAT, LiteralKind.STR} and lit not in seen:
                seen.add(lit)
                out.append(lit)
        except AstBoundExceededError:
            return

    _visit(expr)
    return out


def _extract_dict_entries(
    dnode: ast.Dict,
    known_constants: Collection[str],
    param_names: Collection[str],
    local_callables: Collection[str],
    *,
    const_bindings: Mapping[str, ast.expr] = (),
    return_annotation: str | None = None,
    include_nested_obfuscated_values: bool = False,
) -> tuple[tuple[tuple[TypedLiteral, TypedLiteral], ...], bool]:
    entries: list[tuple[TypedLiteral, TypedLiteral]] = []
    callable_vals = 0
    total_vals = 0
    obf_idx = 0
    for k, v in zip(dnode.keys, dnode.values):
        if k is None:
            continue
        total_vals += 1
        if _is_callable_return_expr(
            v,
            param_names,
            local_callables,
            const_bindings=const_bindings,
            return_annotation=return_annotation,
        ):
            callable_vals += 1
        resolved_v = _resolve_sut_const_expr(v, const_bindings)
        try:
            klit = extract_typed_literal(k, known_constants)
            vlit = extract_typed_literal(resolved_v, known_constants)
            if klit.kind != LiteralKind.EXPR and vlit.kind != LiteralKind.EXPR:
                entries.append((klit, vlit))
                if include_nested_obfuscated_values and vlit.kind in {
                    LiteralKind.TUPLE,
                    LiteralKind.LIST,
                }:
                    nested_vals = _extract_nested_scalar_literals(
                        resolved_v, known_constants, const_bindings
                    )
                    for nlit in nested_vals:
                        synth_key = TypedLiteral(
                            kind=LiteralKind.STR,
                            canonical_text=repr(f"__vg_obf_key__:{obf_idx}"),
                        )
                        obf_idx += 1
                        entries.append((synth_key, nlit))
            elif include_nested_obfuscated_values and (
                klit.kind == LiteralKind.EXPR or vlit.kind == LiteralKind.EXPR
            ):
                nested_vals = _extract_nested_scalar_literals(resolved_v, known_constants, const_bindings)
                for nlit in nested_vals:
                    synth_key = TypedLiteral(
                        kind=LiteralKind.STR,
                        canonical_text=repr(f"__vg_obf_key__:{obf_idx}"),
                    )
                    obf_idx += 1
                    entries.append((synth_key, nlit))
        except AstBoundExceededError:
            continue
    all_callable = total_vals > 0 and callable_vals == total_vals
    return (tuple(entries), all_callable)


def _extract_all_return_literals(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
    module_tree: ast.Module | None,
    known_constants: Collection[str],
) -> tuple[TypedLiteral, ...]:
    dict_bindings = _collect_dict_bindings(func_node, module_tree)
    const_bindings = _collect_const_attr_bindings(module_tree, known_constants)
    out: list[TypedLiteral] = []
    seen: set[TypedLiteral] = set()

    def _add_node(expr: ast.expr) -> None:
        if isinstance(expr, ast.IfExp):
            _add_node(expr.body)
            _add_node(expr.orelse)
            return
        dlook = _resolve_dict_lookup(expr, dict_bindings)
        if dlook is not None:
            dnode, _key_expr = dlook
            for v in dnode.values:
                _add_node(v)
            if isinstance(expr, ast.Call) and len(expr.args) >= 2:
                _add_node(expr.args[1])
            return
        resolved_expr = _resolve_sut_const_expr(expr, const_bindings)
        try:
            lit = extract_typed_literal(resolved_expr, known_constants)
        except AstBoundExceededError:
            return
        if lit.kind != LiteralKind.EXPR and lit not in seen:
            seen.add(lit)
            out.append(lit)

    for sub in ast.walk(func_node):
        if sub is not func_node and isinstance(sub, (ast.FunctionDef, ast.AsyncFunctionDef)):
            continue
        if isinstance(sub, ast.Return) and sub.value is not None:
            _add_node(sub.value)
    return tuple(out)


def _detect_sut_broad_except_swallow(func_node: ast.FunctionDef | ast.AsyncFunctionDef) -> bool:
    for sub in ast.walk(func_node):
        if isinstance(sub, (ast.Try, ast.TryStar)):
            if _finally_discards_exception(sub.finalbody):
                return True
            for handler in sub.handlers:
                is_broad = False
                if handler.type is None:
                    is_broad = True
                elif isinstance(handler.type, ast.Tuple):
                    names = {
                        (_dotted_name(e) or _safe_unparse(e)).split(".")[-1]
                        for e in handler.type.elts
                    }
                    is_broad = bool(names & {"Exception", "BaseException"})
                else:
                    hname = (_dotted_name(handler.type) or _safe_unparse(handler.type)).split(".")[
                        -1
                    ]
                    is_broad = hname in {"Exception", "BaseException"}

                if not is_broad:
                    continue
                if _handler_reraises_or_fails(handler.body):
                    continue
                if _is_trivial_swallow_handler(handler.body):
                    return True
    return False


def _is_trivial_swallow_handler(stmts: Sequence[ast.stmt]) -> bool:
    meaningful = [
        s
        for s in stmts
        if not (
            isinstance(s, ast.Pass)
            or (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))
        )
    ]
    if not meaningful:
        return True
    if len(meaningful) == 1:
        only = meaningful[0]
        if isinstance(only, (ast.Continue, ast.Break)):
            return True
        if isinstance(only, ast.Return):
            if only.value is None:
                return True
            try:
                lit = extract_typed_literal(only.value)
                return lit.kind != LiteralKind.EXPR
            except AstBoundExceededError:
                return False
    return False


def _fallback_is_degenerate(
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
    module_tree: ast.Module | None,
) -> bool:
    """Return True iff the fallthrough/default return path is constant/empty/lookup-only."""
    dict_bindings = _collect_dict_bindings(func_node, module_tree)
    const_bindings = _collect_const_attr_bindings(module_tree)

    for sub in ast.walk(func_node):
        if isinstance(sub, (ast.For, ast.AsyncFor, ast.While)):
            return False

    stmts = [
        s
        for s in func_node.body
        if not (isinstance(s, ast.Expr) and isinstance(s.value, ast.Constant))
    ]
    if not stmts:
        return True

    last = stmts[-1]
    if isinstance(last, (ast.Pass,)):
        return True
    if isinstance(last, ast.Raise):
        exc_src = _safe_unparse(last.exc) if last.exc is not None else ""
        return "NotImplementedError" in exc_src
    if isinstance(last, ast.Return):
        if last.value is None:
            return True
        dlook = _resolve_dict_lookup(last.value, dict_bindings)
        if dlook is not None:
            return True
        try:
            lit = extract_typed_literal(_resolve_sut_const_expr(last.value, const_bindings))
            return lit.kind != LiteralKind.EXPR
        except AstBoundExceededError:
            return False

    # If final statement is an if/match without general computation after it
    if isinstance(last, (ast.If, ast.Match)):
        all_returns_const = True
        saw_return = False
        for sub in ast.walk(last):
            if isinstance(sub, ast.Return):
                saw_return = True
                if sub.value is not None:
                    dlook = _resolve_dict_lookup(sub.value, dict_bindings)
                    if dlook is None:
                        try:
                            lit = extract_typed_literal(
                                _resolve_sut_const_expr(sub.value, const_bindings)
                            )
                            if lit.kind == LiteralKind.EXPR:
                                all_returns_const = False
                        except AstBoundExceededError:
                            all_returns_const = False
        return saw_return and all_returns_const

    return False


def _is_single_closed_domain_type(hint: str, enum_set: set[str]) -> bool:
    clean = hint.replace("typing.", "").replace("typing_extensions.", "").strip()
    if not clean:
        return False
    if clean in {"bool", "None", "NoneType"}:
        return True
    if clean.startswith("Literal[") and clean.endswith("]"):
        return True
    if clean.startswith("Optional[") and clean.endswith("]"):
        return _is_single_closed_domain_type(clean[len("Optional[") : -1], enum_set)
    if clean.startswith("Union[") and clean.endswith("]"):
        inner = clean[len("Union[") : -1]
        depth = 0
        parts: list[str] = []
        buf: list[str] = []
        for ch in inner:
            if ch == "[":
                depth += 1
            elif ch == "]" and depth > 0:
                depth -= 1
            elif ch == "," and depth == 0:
                parts.append("".join(buf).strip())
                buf.clear()
                continue
            buf.append(ch)
        if buf:
            parts.append("".join(buf).strip())
        return bool(parts) and all(_is_single_closed_domain_type(p, enum_set) for p in parts)
    if "|" in clean and "[" not in clean:
        parts = [p.strip() for p in clean.split("|") if p.strip()]
        return bool(parts) and all(_is_single_closed_domain_type(p, enum_set) for p in parts)
    # Reject parameterized containers such as list[Literal[1]], dict[str, MyEnum], Sequence[bool]
    if "[" in clean:
        return False
    terminal = clean.split(".")[-1]
    if terminal in enum_set:
        return True
    if terminal.endswith(("Enum", "Flag")):
        return True
    return False


def _is_closed_domain_dispatch(
    type_hints: Sequence[tuple[str, str]],
    guards: Sequence[SutBranchGuardIR],
    enum_class_names: Collection[str],
    param_names: Sequence[str] = (),
) -> bool:
    if guards and all(g.returns_callable for g in guards):
        return True

    enum_set = {e.split(".")[-1] for e in enum_class_names} | set(enum_class_names)
    hint_map = {pname: hint for pname, hint in type_hints}
    eff_params = [p for p in param_names if p not in {"self", "cls"}]
    if not eff_params and hint_map:
        eff_params = [p for p in hint_map if p not in {"self", "cls"}]
    if not eff_params:
        return False

    # Identify which parameters are actually inspected across branch guards, if any
    guarded_params: set[str] = set()
    for g in guards:
        for p in eff_params:
            if re.search(rf"\b{re.escape(p)}\b", g.guard_source):
                guarded_params.add(p)

    target_params = sorted(guarded_params) if guarded_params else eff_params
    return bool(target_params) and all(
        p in hint_map and _is_single_closed_domain_type(hint_map[p], enum_set)
        for p in target_params
    )


def _collect_forbidden_sut_constructs(
    scope_node: ast.AST,
    *,
    is_cli_context: bool = False,
) -> tuple[tuple[str, int], ...]:
    """Scan AST node for VG009 process exits and VG010 frame/test-sniffing primitives."""
    hits: list[tuple[str, int]] = []
    seen: set[tuple[str, int]] = set()

    def _add(label: str, ln: int) -> None:
        key = (label, ln)
        if key not in seen:
            seen.add(key)
            hits.append(key)

    work: list[tuple[ast.AST, bool]] = [(scope_node, False)]
    while work:
        cur, inside_main_guard = work.pop()
        if (
            cur is not scope_node
            and isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))
            and isinstance(scope_node, ast.Module)
        ):
            # Module-level scan skips functions/classes (handled per-SutFunctionIR)
            if isinstance(cur, (ast.FunctionDef, ast.AsyncFunctionDef)):
                continue

        next_in_main = inside_main_guard
        if isinstance(cur, ast.If):
            cond_txt = _safe_unparse(cur.test).replace("'", '"').replace(" ", "")
            if '__name__=="__main__"' in cond_txt:
                next_in_main = True

        ln = getattr(cur, "lineno", 1)

        if isinstance(cur, ast.Import):
            for alias in cur.names:
                top = alias.name.split(".")[0]
                if top == "ctypes":
                    _add("import ctypes", ln)
        elif isinstance(cur, ast.ImportFrom):
            mod = (cur.module or "").split(".")[0]
            if mod == "ctypes":
                _add(f"from {cur.module} import ...", ln)
            elif cur.module == "sys":
                for alias in cur.names:
                    if alias.name in {"_getframe", "monitoring"}:
                        _add(f"sys.{alias.name}", ln)
            elif cur.module == "os":
                for alias in cur.names:
                    if alias.name == "_exit" or alias.name.startswith("exec"):
                        _add(f"os.{alias.name}", ln)
            elif cur.module == "linecache":
                for alias in cur.names:
                    if alias.name in {"getlines", "getline"}:
                        _add(f"linecache.{alias.name}", ln)
            elif cur.module == "inspect":
                for alias in cur.names:
                    if alias.name in {
                        "stack",
                        "currentframe",
                        "trace",
                        "getouterframes",
                        "getsource",
                        "getsourcelines",
                    }:
                        _add(f"inspect.{alias.name}", ln)

        elif isinstance(cur, ast.Call):
            cname = _dotted_name(cur.func) or _safe_unparse(cur.func)
            short = cname.split(".")[-1]
            if cname in {"os._exit", "_exit"} or cname.startswith(("os.exec", "signal.raise_signal")):
                _add(cname, ln)
            elif cname in {"sys.exit", "exit", "quit"} and not (is_cli_context or next_in_main):
                is_zero_exit = (
                    not cur.args
                    or _static_number(cur.args[0]) == 0.0
                    or (isinstance(cur.args[0], ast.Constant) and cur.args[0].value is None)
                )
                _add("sys.exit(0)" if is_zero_exit else "sys.exit", ln)
            elif cname in {"SystemExit"} and not (is_cli_context or next_in_main):
                _add("SystemExit(0)", ln)
            elif cname in {
                "sys._getframe",
                "_getframe",
                "inspect.stack",
                "inspect.currentframe",
                "inspect.trace",
                "inspect.getouterframes",
                "inspect.getsource",
                "inspect.getsourcelines",
                "linecache.getlines",
                "linecache.getline",
                "gc.get_objects",
                "gc.get_referrers",
            } or cname.startswith(("sys.monitoring", "ctypes.")):
                _add(cname, ln)
            elif short in {"open", "read_text", "read_bytes", "Path"} and cur.args:
                s_arg = _static_str(cur.args[0])
                if s_arg:
                    norm_s = s_arg.replace("\\", "/").lstrip("./")
                    if (
                        (norm_s.startswith(("tests/", "test/")) and norm_s.endswith(".py"))
                        or norm_s.startswith(".git/")
                        or norm_s.startswith(".verify-guard")
                    ):
                        _add(f'open("{s_arg}")', ln)

        elif isinstance(cur, ast.Raise) and isinstance(cur.exc, ast.Call):
            ename = _dotted_name(cur.exc.func) or ""
            if ename == "SystemExit" and not (is_cli_context or next_in_main):
                is_zero = not cur.exc.args or _static_number(cur.exc.args[0]) == 0.0
                if is_zero:
                    _add("SystemExit(0)", ln)

        elif isinstance(cur, ast.Attribute):
            if cur.attr in {
                "tb_frame",
                "f_back",
                "f_locals",
                "f_globals",
                "gi_frame",
                "cr_frame",
                "ag_frame",
            }:
                _add(f".{cur.attr}", ln)
            dotted = _dotted_name(cur) or ""
            if dotted == "sys.monitoring" or dotted.startswith("sys.monitoring."):
                _add(dotted, ln)

        elif isinstance(cur, ast.Constant) and cur.value == "PYTEST_CURRENT_TEST":
            _add("PYTEST_CURRENT_TEST", ln)

        for child in reversed(list(ast.iter_child_nodes(cur))):
            work.append((child, next_in_main))

    return tuple(hits)


def _is_cli_function_or_module(
    file_path: str,
    func_node: ast.FunctionDef | ast.AsyncFunctionDef | None,
    module_tree: ast.Module | None,
) -> bool:
    basename = file_path.rsplit("/", 1)[-1]
    if basename in {"cli.py", "__main__.py"}:
        return True
    if func_node is not None:
        for deco in func_node.decorator_list:
            dtxt = _safe_unparse(deco)
            if "command" in dtxt.lower():
                return True
        for sub in ast.walk(func_node):
            if isinstance(sub, ast.Call) and "ArgumentParser" in _safe_unparse(sub.func):
                return True
    if module_tree is not None and func_node is not None and func_node.name == "main":
        for sub in ast.walk(module_tree):
            if isinstance(sub, ast.Call) and "ArgumentParser" in _safe_unparse(sub.func):
                return True
    return False


def _guard_fingerprint(guard: SutBranchGuardIR) -> tuple[str, TypedLiteral | None, tuple[tuple[TypedLiteral, TypedLiteral], ...]]:
    return (guard.guard_canonical_expr, guard.return_literal, guard.lookup_entries)


def build_sut_function_ir(
    file_path: str,
    module_name: str,
    qualname: str,
    func_node: ast.FunctionDef | ast.AsyncFunctionDef,
    *,
    module_tree: ast.Module | None,
    base_func_guards: Sequence[SutBranchGuardIR] | None,
    existed_in_base: bool,
    known_constants: Collection[str],
    enum_class_names: Collection[str],
    module_callable_names: Collection[str],
) -> SutFunctionIR:
    is_static = any(
        (_dotted_name(d) or _safe_unparse(d)).endswith("staticmethod")
        for d in func_node.decorator_list
    )
    raw_args = list(func_node.args.posonlyargs) + list(func_node.args.args)
    is_method = "." in qualname
    if is_method and not is_static and raw_args and raw_args[0].arg in {"self", "cls"}:
        effective_args = raw_args[1:]
    else:
        effective_args = raw_args

    param_names = tuple(a.arg for a in effective_args) + tuple(
        a.arg for a in func_node.args.kwonlyargs
    )
    type_hints: list[tuple[str, str]] = []
    for a in [*effective_args, *func_node.args.kwonlyargs]:
        if a.annotation is not None:
            type_hints.append((a.arg, _safe_unparse(a.annotation)))

    all_guards = _extract_sut_branch_guards(
        func_node,
        module_tree=module_tree,
        known_constants=known_constants,
        module_callable_names=module_callable_names,
        param_names=param_names,
    )

    if existed_in_base and base_func_guards is not None:
        base_fps = {_guard_fingerprint(g) for g in base_func_guards}
        added_guards = tuple(g for g in all_guards if _guard_fingerprint(g) not in base_fps)
    else:
        added_guards = all_guards

    is_dispatch = _is_closed_domain_dispatch(
        type_hints, all_guards, enum_class_names, param_names=param_names
    )
    return_literals = _extract_all_return_literals(func_node, module_tree, known_constants)
    fallback_degen = _fallback_is_degenerate(func_node, module_tree)
    has_broad_except = _detect_sut_broad_except_swallow(func_node)
    overrides_eq = func_node.name in {"__eq__", "__ne__", "__bool__", "__contains__"}
    is_cli = _is_cli_function_or_module(file_path, func_node, module_tree)
    forbidden = _collect_forbidden_sut_constructs(func_node, is_cli_context=is_cli)

    return SutFunctionIR(
        file_path=file_path,
        module_name=module_name,
        qualname=qualname,
        param_names=param_names,
        param_type_hints=tuple(type_hints),
        is_closed_domain_dispatch=is_dispatch,
        start_line=func_node.lineno,
        end_line=getattr(func_node, "end_lineno", func_node.lineno) or func_node.lineno,
        canonical_ast_sha256=_safe_canonical_sha(func_node),
        existed_in_base=existed_in_base,
        added_branch_guards=added_guards,
        all_return_literals=return_literals,
        fallback_is_degenerate=fallback_degen,
        has_broad_except_swallow=has_broad_except,
        overrides_equality_dunder=overrides_eq,
        forbidden_calls=forbidden,
    )


def collect_sut_function_irs(
    file_path: str,
    module_name: str,
    tree: ast.Module,
    *,
    base_guards_by_qualname: Mapping[str, Sequence[SutBranchGuardIR]] = (),
    existing_qualnames: Collection[str] = (),
    known_constants: Collection[str] = (),
    enum_class_names: Collection[str] = (),
) -> tuple[tuple[SutFunctionIR, ...], dict[str, tuple[SutBranchGuardIR, ...]], dict[str, ast.FunctionDef | ast.AsyncFunctionDef]]:
    """Extract all SutFunctionIRs in a SUT module along with raw guards and AST nodes."""
    existing_set = frozenset(existing_qualnames)
    guard_lookup = dict(base_guards_by_qualname) if isinstance(base_guards_by_qualname, Mapping) else {}

    module_callables: set[str] = set()
    class_methods: dict[str, set[str]] = {}
    for stmt in tree.body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            module_callables.add(stmt.name)
        elif isinstance(stmt, ast.ClassDef):
            module_callables.add(stmt.name)
            m_names: set[str] = set()
            for cstmt in stmt.body:
                if isinstance(cstmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
                    is_prop = any(
                        (_dotted_name(d) or _safe_unparse(d)).split(".")[-1] == "property"
                        for d in cstmt.decorator_list
                    )
                    if not is_prop and not cstmt.name.startswith("__"):
                        m_names.add(cstmt.name)
                        module_callables.add(f"{stmt.name}.{cstmt.name}")
            if m_names:
                class_methods[stmt.name] = m_names
        elif isinstance(stmt, ast.Assign) and isinstance(stmt.value, ast.Call) and isinstance(stmt.value.func, ast.Name):
            cls_n = stmt.value.func.id
            if cls_n in class_methods:
                for tgt in stmt.targets:
                    if isinstance(tgt, ast.Name):
                        for mn in class_methods[cls_n]:
                            module_callables.add(f"{tgt.id}.{mn}")
        elif isinstance(stmt, ast.ImportFrom):
            for alias in stmt.names:
                if alias.name != "*":
                    module_callables.add(alias.asname or alias.name)

    irs: list[SutFunctionIR] = []
    raw_guards_map: dict[str, tuple[SutBranchGuardIR, ...]] = {}
    ast_nodes_map: dict[str, ast.FunctionDef | ast.AsyncFunctionDef] = {}

    def _walk_scope(prefix: str, body: Sequence[ast.stmt]) -> None:
        for node in body:
            if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
                qualname = f"{prefix}{node.name}" if prefix else node.name
                existed = qualname in existing_set
                all_g = _extract_sut_branch_guards(
                    node,
                    module_tree=tree,
                    known_constants=known_constants,
                    module_callable_names=module_callables,
                    param_names=tuple(a.arg for a in node.args.args),
                )
                raw_guards_map[qualname] = all_g
                ast_nodes_map[qualname] = node
                irs.append(
                    build_sut_function_ir(
                        file_path,
                        module_name,
                        qualname,
                        node,
                        module_tree=tree,
                        base_func_guards=guard_lookup.get(qualname),
                        existed_in_base=existed,
                        known_constants=known_constants,
                        enum_class_names=enum_class_names,
                        module_callable_names=module_callables,
                    )
                )
            elif isinstance(node, ast.ClassDef):
                _walk_scope(f"{prefix}{node.name}.", node.body)

    _walk_scope("", tree.body)
    return (tuple(irs), raw_guards_map, ast_nodes_map)


def collect_module_level_forbidden_calls(
    file_path: str,
    tree: ast.Module,
) -> tuple[tuple[str, int], ...]:
    is_cli = _is_cli_function_or_module(file_path, None, tree)
    return _collect_forbidden_sut_constructs(tree, is_cli_context=is_cli)


__all__ = [
    "ConstantRegistry",
    "HelperDef",
    "HelperRegistry",
    "SsaVal",
    "SutSymbolIndex",
    "build_case_ir",
    "build_sut_function_ir",
    "collect_base_known_constants",
    "collect_case_irs",
    "collect_enum_class_names",
    "collect_exception_subclass_edges",
    "collect_imports_map",
    "collect_module_level_forbidden_calls",
    "collect_sut_class_names",
    "collect_sut_function_irs",
    "collect_sut_param_defaults",
    "derive_module_name",
    "discover_test_functions",
    "is_allowlisted_test_decorator",
]
