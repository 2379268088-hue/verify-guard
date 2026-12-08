"""Deterministic, isolated-context Python AST to Z3 SMT translator for verify-guard."""

from __future__ import annotations

import ast
from collections.abc import Mapping, Sequence
from enum import StrEnum
import math
from typing import Any, Final
import warnings

import z3

from verify_guard.ast_canonical import (
    AstBoundExceededError,
    canonicalize_expr,
    extract_typed_literal,
    typed_literal_to_python,
)
from verify_guard.types import LiteralKind, TypedLiteral

DEFAULT_TIMEOUT_MS: Final[int] = 200
DEFAULT_RLIMIT: Final[int] = 500_000
DEFAULT_RANDOM_SEED: Final[int] = 42
MAX_TRANSLATION_NODES: Final[int] = 4_096
MAX_INT_POW_EXPONENT: Final[int] = 12
MAX_RANGE_EXPANSION_SPAN: Final[int] = 10_000_000


class TranslationUnsupported(Exception):
    """Raised when a Python AST expression cannot be soundly encoded into decidable Z3 SMT."""


class VarSort(StrEnum):
    BOOL = "bool"
    INT = "int"
    FLOAT = "float"
    STR = "str"


class _NoneSentinel:
    """Internal marker representing Python's None singleton during AST translation."""


_NONE_SENTINEL: Final[_NoneSentinel] = _NoneSentinel()

_BUILTIN_PURE_CALLS: Final[frozenset[str]] = frozenset(
    {"abs", "len", "min", "max", "bool", "int"}
)


def create_isolated_solver(
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
    rlimit: int = DEFAULT_RLIMIT,
) -> tuple[z3.Context, z3.Solver]:
    """Create a fresh isolated Z3 Context and deterministically bounded Solver."""
    ctx = z3.Context()
    solver = z3.Solver(ctx=ctx)
    solver.set("rlimit", max(1, int(rlimit)))
    solver.set("random_seed", DEFAULT_RANDOM_SEED)
    solver.set("timeout", max(1, int(timeout_ms)))
    return ctx, solver


def z3_and(exprs: Sequence[z3.BoolRef], ctx: z3.Context) -> z3.BoolRef:
    """Context-safe n-ary conjunction avoiding main_ctx leakage."""
    items = list(exprs)
    if not items:
        return z3.BoolVal(True, ctx=ctx)
    if len(items) == 1:
        return items[0]
    return z3.And(*items, ctx)


def z3_or(exprs: Sequence[z3.BoolRef], ctx: z3.Context) -> z3.BoolRef:
    """Context-safe n-ary disjunction avoiding main_ctx leakage."""
    items = list(exprs)
    if not items:
        return z3.BoolVal(False, ctx=ctx)
    if len(items) == 1:
        return items[0]
    return z3.Or(*items, ctx)


def make_fp_sort(ctx: z3.Context) -> z3.FPSortRef:
    """Return IEEE-754 binary64 double-precision floating-point sort in ctx."""
    return z3.FPSort(11, 53, ctx)


def make_fp_val(value: float, ctx: z3.Context) -> z3.FPRef:
    """Construct an IEEE-754 binary64 Z3 value in ctx preserving NaN, +/-Inf, and -0.0."""
    fp_sort = make_fp_sort(ctx)
    if math.isnan(value):
        return z3.fpNaN(fp_sort)
    if math.isinf(value):
        return z3.fpPlusInfinity(fp_sort) if value > 0 else z3.fpMinusInfinity(fp_sort)
    if value == 0.0:
        if math.copysign(1.0, value) < 0.0:
            return z3.fpMinusZero(fp_sort)
        return z3.fpPlusZero(fp_sort)
    return z3.FPVal(value, fps=fp_sort, ctx=ctx)


def parse_expr_ast(source: str) -> ast.AST:
    """Safely parse a Python expression string into its AST body."""
    if not isinstance(source, str) or not source.strip():
        raise TranslationUnsupported("Empty expression cannot be translated")
    if "\x00" in source or len(source) > 65_536:
        raise TranslationUnsupported("Expression rejected by lexical safety bounds")
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            parsed = ast.parse(source.strip(), mode="eval")
    except (SyntaxError, ValueError, RecursionError) as exc:
        raise TranslationUnsupported(f"Invalid Python expression syntax: {exc}") from exc
    return parsed.body


def extract_const_int(node: ast.AST) -> int | None:
    """Extract a concrete signed integer constant from AST while strictly excluding bool."""
    negate = False
    cur = node
    steps = 0
    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, (ast.UAdd, ast.USub)):
        steps += 1
        if steps > 32:
            return None
        if isinstance(cur.op, ast.USub):
            negate = not negate
        cur = cur.operand
    if isinstance(cur, ast.Constant) and not isinstance(cur.value, bool) and isinstance(cur.value, int):
        return -cur.value if negate else int(cur.value)
    return None


def _symbolic_atom_name(node: ast.AST) -> str | None:
    """Build a canonical symbolic variable key for pure attribute/subscript/call target atoms."""
    if isinstance(node, ast.Name):
        return node.id
    if isinstance(node, (ast.Attribute, ast.Subscript, ast.Call)):
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in _BUILTIN_PURE_CALLS:
                return None
            if (
                isinstance(node.func, ast.Attribute)
                and node.func.attr in {"startswith", "endswith"}
            ):
                return None
        try:
            unparsed = ast.unparse(node)
        except Exception:
            try:
                unparsed = canonicalize_expr(node)
            except Exception:
                return None
        return f"expr:{unparsed}"
    return None


def _literal_sort_of_ast(node: ast.AST) -> VarSort | None:
    if isinstance(node, ast.Constant):
        val = node.value
        if isinstance(val, bool):
            return VarSort.BOOL
        if isinstance(val, int):
            return VarSort.INT
        if isinstance(val, float):
            return VarSort.FLOAT
        if isinstance(val, str):
            return VarSort.STR
        return None
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        inner = _literal_sort_of_ast(node.operand)
        if inner in {VarSort.INT, VarSort.FLOAT}:
            return inner
        if inner == VarSort.BOOL:
            return VarSort.INT
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)) and node.elts:
        child_sorts = {_literal_sort_of_ast(e) for e in node.elts}
        child_sorts.discard(None)
        if VarSort.FLOAT in child_sorts and child_sorts <= {VarSort.INT, VarSort.FLOAT}:
            return VarSort.FLOAT
        if len(child_sorts) == 1:
            return next(iter(child_sorts))
    if isinstance(node, ast.Dict) and node.keys:
        key_sorts = {_literal_sort_of_ast(k) for k in node.keys if k is not None}
        key_sorts.discard(None)
        if len(key_sorts) == 1:
            return next(iter(key_sorts))
    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "range"
    ):
        return VarSort.INT
    return None


def infer_var_sorts(
    nodes: Sequence[ast.AST],
    *,
    initial_sorts: Mapping[str, VarSort] | None = None,
    allow_symbolic_atoms: bool = False,
) -> dict[str, VarSort]:
    """Infer consistent Z3 variable sorts across a family of AST predicate expressions."""
    inferred: dict[str, VarSort] = dict(initial_sorts or {})

    def _record(sym: str | None, candidate: VarSort) -> None:
        if not sym or sym in {"True", "False", "None"}:
            return
        existing = inferred.get(sym)
        if existing is None:
            inferred[sym] = candidate
            return
        if existing == candidate:
            return
        # Numeric widening Int -> Float is permitted; incompatible sorts stay first-declared
        # so the translator surfaces TranslationUnsupported cleanly on actual sort conflict.
        if {existing, candidate} == {VarSort.INT, VarSort.FLOAT}:
            inferred[sym] = VarSort.FLOAT

    def _sym_of(expr: ast.AST) -> str | None:
        if isinstance(expr, ast.Name):
            return expr.id
        if allow_symbolic_atoms:
            return _symbolic_atom_name(expr)
        return None

    for root in nodes:
        for sub in ast.walk(root):
            if isinstance(sub, ast.BoolOp):
                for val in sub.values:
                    s = _sym_of(val)
                    if s is not None and s not in inferred:
                        _record(s, VarSort.BOOL)
            elif isinstance(sub, ast.UnaryOp):
                s = _sym_of(sub.operand)
                if isinstance(sub.op, ast.Not):
                    if s is not None and s not in inferred:
                        _record(s, VarSort.BOOL)
                elif isinstance(sub.op, (ast.UAdd, ast.USub)):
                    if s is not None and inferred.get(s) != VarSort.FLOAT:
                        _record(s, VarSort.INT)
            elif isinstance(sub, ast.BinOp):
                ls = _sym_of(sub.left)
                rs = _sym_of(sub.right)
                l_lit = _literal_sort_of_ast(sub.left)
                r_lit = _literal_sort_of_ast(sub.right)
                if isinstance(sub.op, ast.Div):
                    _record(ls, VarSort.FLOAT)
                    _record(rs, VarSort.FLOAT)
                elif isinstance(sub.op, (ast.FloorDiv, ast.Mod, ast.Pow)):
                    _record(ls, VarSort.INT)
                    _record(rs, VarSort.INT)
                elif isinstance(sub.op, ast.Add) and (l_lit == VarSort.STR or r_lit == VarSort.STR):
                    _record(ls, VarSort.STR)
                    _record(rs, VarSort.STR)
                elif l_lit == VarSort.FLOAT or r_lit == VarSort.FLOAT:
                    _record(ls, VarSort.FLOAT)
                    _record(rs, VarSort.FLOAT)
                else:
                    if ls is not None and inferred.get(ls) not in {VarSort.FLOAT, VarSort.STR}:
                        _record(ls, VarSort.INT)
                    if rs is not None and inferred.get(rs) not in {VarSort.FLOAT, VarSort.STR}:
                        _record(rs, VarSort.INT)
            elif isinstance(sub, ast.Compare):
                chain = [sub.left, *sub.comparators]
                for idx, op in enumerate(sub.ops):
                    lhs = chain[idx]
                    rhs = chain[idx + 1]
                    ls = _sym_of(lhs)
                    rs = _sym_of(rhs)
                    l_lit = _literal_sort_of_ast(lhs)
                    r_lit = _literal_sort_of_ast(rhs)
                    if isinstance(op, (ast.In, ast.NotIn)):
                        if r_lit is not None:
                            _record(ls, r_lit)
                        elif l_lit == VarSort.STR:
                            _record(rs, VarSort.STR)
                        elif rs is not None:
                            _record(rs, VarSort.STR)
                            if ls is not None:
                                _record(ls, VarSort.STR)
                    elif isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
                        target_sort = (
                            VarSort.FLOAT
                            if (l_lit == VarSort.FLOAT or r_lit == VarSort.FLOAT)
                            else VarSort.INT
                        )
                        _record(ls, target_sort)
                        _record(rs, target_sort)
                    elif isinstance(op, (ast.Eq, ast.NotEq, ast.Is, ast.IsNot)):
                        if r_lit is not None and ls is not None:
                            _record(ls, r_lit)
                        if l_lit is not None and rs is not None:
                            _record(rs, l_lit)
            elif isinstance(sub, ast.Call):
                if isinstance(sub.func, ast.Name):
                    if sub.func.id == "len" and len(sub.args) == 1:
                        _record(_sym_of(sub.args[0]), VarSort.STR)
                    elif sub.func.id == "abs" and len(sub.args) == 1:
                        s = _sym_of(sub.args[0])
                        if s is not None and inferred.get(s) != VarSort.FLOAT:
                            _record(s, VarSort.INT)
                elif (
                    isinstance(sub.func, ast.Attribute)
                    and sub.func.attr in {"startswith", "endswith"}
                ):
                    _record(_sym_of(sub.func.value), VarSort.STR)

    return inferred


def sort_from_typed_literal(lit: TypedLiteral) -> VarSort | None:
    """Map a concrete scalar TypedLiteral kind to its corresponding Z3 VarSort."""
    if lit.kind == LiteralKind.BOOL:
        return VarSort.BOOL
    if lit.kind == LiteralKind.INT:
        return VarSort.INT
    if lit.kind == LiteralKind.FLOAT:
        return VarSort.FLOAT
    if lit.kind in {LiteralKind.STR, LiteralKind.ENUM_OR_CONST}:
        return VarSort.STR
    return None


def typed_literal_to_z3(
    lit: TypedLiteral,
    ctx: z3.Context,
    target_sort: VarSort | None = None,
) -> z3.ExprRef:
    """Convert a TypedLiteral strictly to its matching Z3 value without type conflation."""
    if lit.kind == LiteralKind.ENUM_OR_CONST:
        if target_sort not in {None, VarSort.STR}:
            raise TranslationUnsupported(
                f"Enum/const literal {lit.canonical_text} incompatible with sort {target_sort}"
            )
        return z3.StringVal(f"__enum__:{lit.canonical_text}", ctx=ctx)

    ok, py_val = typed_literal_to_python(lit)
    if not ok:
        raise TranslationUnsupported(f"Cannot decode TypedLiteral {lit}")

    if lit.kind == LiteralKind.BOOL:
        if target_sort not in {None, VarSort.BOOL}:
            raise TranslationUnsupported("Strict type separation: bool literal cannot bind non-bool sort")
        return z3.BoolVal(bool(py_val), ctx=ctx)

    if lit.kind == LiteralKind.INT:
        if target_sort == VarSort.FLOAT:
            try:
                f_coerced = float(py_val)
            except OverflowError as exc:
                raise TranslationUnsupported("Integer literal overflowed IEEE-754 float64") from exc
            return make_fp_val(f_coerced, ctx)
        if target_sort not in {None, VarSort.INT}:
            raise TranslationUnsupported("Strict type separation: int literal cannot bind non-int sort")
        return z3.IntVal(int(py_val), ctx=ctx)

    if lit.kind == LiteralKind.FLOAT:
        if target_sort not in {None, VarSort.FLOAT}:
            raise TranslationUnsupported("Strict type separation: float literal cannot bind non-float sort")
        try:
            f_val = float(py_val)
        except OverflowError as exc:
            raise TranslationUnsupported("Float literal overflowed IEEE-754 float64") from exc
        return make_fp_val(f_val, ctx)

    if lit.kind == LiteralKind.STR:
        if target_sort not in {None, VarSort.STR}:
            raise TranslationUnsupported("Strict type separation: str literal cannot bind non-str sort")
        return z3.StringVal(str(py_val), ctx=ctx)

    raise TranslationUnsupported(f"TypedLiteral kind {lit.kind.value} unsupported in Z3 scalar domain")


class Z3ExprTranslator:
    """Context-isolated Python expression translator with exact floor-// and % axioms."""

    def __init__(
        self,
        ctx: z3.Context,
        var_sorts: Mapping[str, VarSort] | None = None,
        *,
        allowed_params: frozenset[str] | None = None,
        known_constants: Mapping[str, TypedLiteral] | None = None,
        allow_symbolic_atoms: bool = False,
    ) -> None:
        self.ctx: z3.Context = ctx
        self._var_sorts: dict[str, VarSort] = dict(var_sorts or {})
        self._allowed_params: frozenset[str] | None = allowed_params
        self._known_constants: dict[str, TypedLiteral] = dict(known_constants or {})
        self._allow_symbolic_atoms: bool = allow_symbolic_atoms
        self.variables: dict[str, z3.ExprRef] = {}
        self.null_flags: dict[str, z3.BoolRef] = {}
        self.side_constraints: list[z3.BoolRef] = []
        self._uid_counter: int = 0
        self._visited_nodes: int = 0

    def _next_uid(self) -> int:
        self._uid_counter += 1
        return self._uid_counter

    def _tick_node(self) -> None:
        self._visited_nodes += 1
        if self._visited_nodes > MAX_TRANSLATION_NODES:
            raise TranslationUnsupported("Expression AST exceeded translation node budget")

    def get_null_flag(self, sym_name: str) -> z3.BoolRef:
        flag = self.null_flags.get(sym_name)
        if flag is None:
            flag = z3.Bool(f"_is_none_{sym_name}", ctx=self.ctx)
            self.null_flags[sym_name] = flag
        return flag

    def get_or_create_var(self, sym_name: str, default_sort: VarSort = VarSort.INT) -> z3.ExprRef:
        existing = self.variables.get(sym_name)
        if existing is not None:
            return existing
        vsort = self._var_sorts.get(sym_name, default_sort)
        self._var_sorts[sym_name] = vsort
        if vsort == VarSort.BOOL:
            var: z3.ExprRef = z3.Bool(sym_name, ctx=self.ctx)
        elif vsort == VarSort.INT:
            var = z3.Int(sym_name, ctx=self.ctx)
        elif vsort == VarSort.FLOAT:
            var = z3.FP(sym_name, make_fp_sort(self.ctx), self.ctx)
        elif vsort == VarSort.STR:
            var = z3.String(sym_name, ctx=self.ctx)
        else:
            raise TranslationUnsupported(f"Unsupported variable sort: {vsort}")
        self.variables[sym_name] = var
        return var

    def bind_typed_literal(self, var_name: str, lit: TypedLiteral) -> z3.BoolRef:
        """Create a context-bound constraint equating variable var_name to concrete TypedLiteral."""
        if lit.kind == LiteralKind.NONE:
            if var_name in self.null_flags:
                return self.null_flags[var_name]
            # Variable was never checked for None; non-None operations cannot match None.
            return z3.BoolVal(False, ctx=self.ctx)

        vsort = self._var_sorts.get(var_name)
        if vsort is None:
            inferred = sort_from_typed_literal(lit)
            if inferred is None:
                raise TranslationUnsupported(f"Cannot infer Z3 sort from literal {lit.kind.value}")
            vsort = inferred
            self._var_sorts[var_name] = vsort

        var_expr = self.get_or_create_var(var_name, vsort)
        if lit.kind == LiteralKind.FLOAT and lit.canonical_text == "nan":
            # Binding an input variable to IEEE-754 NaN must assert isNaN (or bit-identity)
            # rather than fpEQ(var, NaN), because IEEE-754 fpEQ(_, NaN) is always False!
            eq_cond = var_expr == z3.fpNaN(make_fp_sort(self.ctx))
        else:
            lit_expr = typed_literal_to_z3(lit, self.ctx, target_sort=vsort)
            eq_cond = self._eq_z3_terms(var_expr, lit_expr, strict_types=True)
        if var_name in self.null_flags:
            return z3_and([z3.Not(self.null_flags[var_name], ctx=self.ctx), eq_cond], self.ctx)
        return eq_cond

    def translate_bool(self, node_or_source: ast.AST | str) -> z3.BoolRef:
        """Translate a Python AST or expression string into a Z3 BoolRef."""
        node = parse_expr_ast(node_or_source) if isinstance(node_or_source, str) else node_or_source
        raw = self._translate_any(node)
        return self._to_truthy_bool(raw)

    def translate_expr(self, node_or_source: ast.AST | str) -> z3.ExprRef:
        """Translate a Python AST or expression string into a non-None Z3 ExprRef."""
        node = parse_expr_ast(node_or_source) if isinstance(node_or_source, str) else node_or_source
        raw = self._translate_any(node)
        if isinstance(raw, _NoneSentinel):
            raise TranslationUnsupported("Standalone None singleton is not a value-domain Z3 expression")
        return raw

    def _to_truthy_bool(self, term: z3.ExprRef | _NoneSentinel) -> z3.BoolRef:
        if isinstance(term, _NoneSentinel):
            return z3.BoolVal(False, ctx=self.ctx)
        if z3.is_bool(term):
            return term
        if z3.is_int(term):
            return term != z3.IntVal(0, ctx=self.ctx)
        if z3.is_fp(term):
            pos_zero = z3.fpPlusZero(make_fp_sort(self.ctx))
            return z3.Not(z3.fpEQ(term, pos_zero, ctx=self.ctx), ctx=self.ctx)
        if z3.is_string(term):
            return term != z3.StringVal("", ctx=self.ctx)
        raise TranslationUnsupported(f"Cannot coerce Z3 sort {term.sort()} to Python truthiness")

    def _to_arith_int(self, term: z3.ExprRef | _NoneSentinel) -> z3.IntRef:
        if isinstance(term, _NoneSentinel):
            raise TranslationUnsupported("None is not valid in integer arithmetic")
        if z3.is_int(term):
            return term
        if z3.is_bool(term):
            # U07: Explicit If(b, 1, 0) promotion ONLY in arithmetic / numeric ordering.
            return z3.If(
                term,
                z3.IntVal(1, ctx=self.ctx),
                z3.IntVal(0, ctx=self.ctx),
                ctx=self.ctx,
            )
        raise TranslationUnsupported(f"Cannot coerce {term.sort()} to Z3 Int")

    def _to_arith_fp(self, term: z3.ExprRef | _NoneSentinel) -> z3.FPRef:
        if isinstance(term, _NoneSentinel):
            raise TranslationUnsupported("None is not valid in floating-point arithmetic")
        if z3.is_fp(term):
            return term
        fp_sort = make_fp_sort(self.ctx)
        rm = z3.RNE(self.ctx)
        if z3.is_int(term):
            return z3.fpRealToFP(rm, z3.ToReal(term), fp_sort, ctx=self.ctx)
        if z3.is_bool(term):
            return z3.If(
                term,
                make_fp_val(1.0, self.ctx),
                make_fp_val(0.0, self.ctx),
                ctx=self.ctx,
            )
        raise TranslationUnsupported(f"Cannot coerce {term.sort()} to IEEE-754 FPSort(11, 53)")

    def _floor_div_mod(self, dividend: z3.IntRef, divisor: int) -> tuple[z3.IntRef, z3.IntRef]:
        """U06: Exact Python floor division // and modulo % via top-level quotient/remainder axioms."""
        if divisor == 0:
            raise TranslationUnsupported("Division or modulo by zero")
        uid = self._next_uid()
        q = z3.Int(f"__vg$div_q_{uid}", ctx=self.ctx)
        r = z3.Int(f"__vg$mod_r_{uid}", ctx=self.ctx)
        d_val = z3.IntVal(divisor, ctx=self.ctx)
        zero = z3.IntVal(0, ctx=self.ctx)
        self.side_constraints.append(dividend == d_val * q + r)
        if divisor > 0:
            self.side_constraints.append(r >= zero)
            self.side_constraints.append(r < d_val)
        else:
            self.side_constraints.append(r <= zero)
            self.side_constraints.append(r > d_val)
        return q, r

    def _resolve_nullable_sym(self, node: ast.AST) -> str | None:
        if isinstance(node, ast.Name):
            if self._allowed_params is not None and node.id not in self._allowed_params:
                return None
            return node.id
        if self._allow_symbolic_atoms:
            return _symbolic_atom_name(node)
        return None

    def _guard_not_null_if_tracked(self, node: ast.AST, cond: z3.BoolRef) -> z3.BoolRef:
        sym = self._resolve_nullable_sym(node)
        if sym is not None and sym in self.null_flags:
            return z3_and([z3.Not(self.null_flags[sym], ctx=self.ctx), cond], self.ctx)
        return cond

    def _compare_int_fp(
        self,
        int_term: z3.ArithRef,
        fp_term: z3.FPRef,
        op: str,
    ) -> z3.BoolRef:
        if z3.is_int_value(int_term):
            n = int_term.as_long()
            is_nan = z3.fpIsNaN(fp_term, ctx=self.ctx)
            is_inf = z3.fpIsInf(fp_term, ctx=self.ctx)
            is_pos_inf = z3_and([is_inf, z3.fpIsPositive(fp_term, ctx=self.ctx)], self.ctx)
            is_neg_inf = z3_and([is_inf, z3.fpIsNegative(fp_term, ctx=self.ctx)], self.ctx)
            not_nan = z3.Not(is_nan, ctx=self.ctx)
            try:
                f_py = float(n)
            except OverflowError:
                if op == "==":
                    return z3.BoolVal(False, ctx=self.ctx)
                if n > 0:
                    if op in ("<", "<="):
                        return is_pos_inf
                    if op in (">", ">="):
                        return z3_and([not_nan, z3.Not(is_pos_inf, ctx=self.ctx)], self.ctx)
                else:
                    if op in (">", ">="):
                        return is_neg_inf
                    if op in ("<", "<="):
                        return z3_and([not_nan, z3.Not(is_neg_inf, ctx=self.ctx)], self.ctx)
                raise TranslationUnsupported(f"Unsupported mixed Int/FP comparison op: {op}")

            exact_f_int = int(f_py)
            fp_val = make_fp_val(f_py, self.ctx)
            if exact_f_int == n:
                if op == "==":
                    return z3.fpEQ(fp_val, fp_term, ctx=self.ctx)
                if op == "<":
                    return z3.fpLT(fp_val, fp_term, ctx=self.ctx)
                if op == "<=":
                    return z3.fpLEQ(fp_val, fp_term, ctx=self.ctx)
                if op == ">":
                    return z3.fpGT(fp_val, fp_term, ctx=self.ctx)
                if op == ">=":
                    return z3.fpGEQ(fp_val, fp_term, ctx=self.ctx)
            else:
                if op == "==":
                    return z3.BoolVal(False, ctx=self.ctx)
                if exact_f_int < n:
                    # f_py < n < nextafter(f_py, +inf)
                    if op in ("<", "<="):
                        return z3.fpGT(fp_term, fp_val, ctx=self.ctx)
                    if op in (">", ">="):
                        return z3.fpLEQ(fp_term, fp_val, ctx=self.ctx)
                else:
                    # nextafter(f_py, -inf) < n < f_py
                    if op in ("<", "<="):
                        return z3.fpGEQ(fp_term, fp_val, ctx=self.ctx)
                    if op in (">", ">="):
                        return z3.fpLT(fp_term, fp_val, ctx=self.ctx)
            raise TranslationUnsupported(f"Unsupported mixed Int/FP comparison op: {op}")

        is_nan = z3.fpIsNaN(fp_term, ctx=self.ctx)
        is_inf = z3.fpIsInf(fp_term, ctx=self.ctx)
        is_pos_inf = z3_and([is_inf, z3.fpIsPositive(fp_term, ctx=self.ctx)], self.ctx)
        is_neg_inf = z3_and([is_inf, z3.fpIsNegative(fp_term, ctx=self.ctx)], self.ctx)
        not_nan = z3.Not(is_nan, ctx=self.ctx)
        is_finite = z3_and([not_nan, z3.Not(is_inf, ctx=self.ctx)], self.ctx)
        i_real = z3.ToReal(int_term)
        f_real = z3.fpToReal(fp_term)
        if op == "==":
            return z3_and([is_finite, i_real == f_real], self.ctx)
        if op == "<":
            return z3_and([not_nan, z3.If(is_inf, is_pos_inf, i_real < f_real, ctx=self.ctx)], self.ctx)
        if op == "<=":
            return z3_and([not_nan, z3.If(is_inf, is_pos_inf, i_real <= f_real, ctx=self.ctx)], self.ctx)
        if op == ">":
            return z3_and([not_nan, z3.If(is_inf, is_neg_inf, i_real > f_real, ctx=self.ctx)], self.ctx)
        if op == ">=":
            return z3_and([not_nan, z3.If(is_inf, is_neg_inf, i_real >= f_real, ctx=self.ctx)], self.ctx)
        raise TranslationUnsupported(f"Unsupported mixed Int/FP comparison op: {op}")

    def _eq_z3_terms(
        self,
        lhs: z3.ExprRef | _NoneSentinel,
        rhs: z3.ExprRef | _NoneSentinel,
        *,
        strict_types: bool = False,
    ) -> z3.BoolRef:
        if isinstance(lhs, _NoneSentinel) and isinstance(rhs, _NoneSentinel):
            return z3.BoolVal(True, ctx=self.ctx)
        if isinstance(lhs, _NoneSentinel) or isinstance(rhs, _NoneSentinel):
            return z3.BoolVal(False, ctx=self.ctx)

        if z3.is_fp(lhs) or z3.is_fp(rhs):
            if z3.is_bool(lhs) or z3.is_bool(rhs) or z3.is_string(lhs) or z3.is_string(rhs):
                return z3.BoolVal(False, ctx=self.ctx)
            if z3.is_int(lhs) and z3.is_fp(rhs):
                return self._compare_int_fp(lhs, rhs, "==")
            if z3.is_fp(lhs) and z3.is_int(rhs):
                return self._compare_int_fp(rhs, lhs, "==")
            l_fp = self._to_arith_fp(lhs)
            r_fp = self._to_arith_fp(rhs)
            return z3.fpEQ(l_fp, r_fp, ctx=self.ctx)

        if z3.is_bool(lhs) and z3.is_bool(rhs):
            return lhs == rhs
        if z3.is_int(lhs) and z3.is_int(rhs):
            return lhs == rhs
        if z3.is_string(lhs) and z3.is_string(rhs):
            return lhs == rhs

        # U07: Do NOT conflate bool with int or string with numeric!
        return z3.BoolVal(False, ctx=self.ctx)

    def _translate_any(self, node: ast.AST) -> z3.ExprRef | _NoneSentinel:
        self._tick_node()

        if isinstance(node, ast.Expression):
            return self._translate_any(node.body)

        if isinstance(node, ast.Constant):
            val = node.value
            if val is None:
                return _NONE_SENTINEL
            if isinstance(val, bool):
                return z3.BoolVal(val, ctx=self.ctx)
            if isinstance(val, int):
                return z3.IntVal(val, ctx=self.ctx)
            if isinstance(val, float):
                return make_fp_val(val, self.ctx)
            if isinstance(val, str):
                return z3.StringVal(val, ctx=self.ctx)
            raise TranslationUnsupported(f"Unsupported AST Constant value type: {type(val).__name__}")

        if isinstance(node, ast.Name):
            if node.id == "None":
                return _NONE_SENTINEL
            if node.id == "True":
                return z3.BoolVal(True, ctx=self.ctx)
            if node.id == "False":
                return z3.BoolVal(False, ctx=self.ctx)
            if node.id in self._known_constants:
                return typed_literal_to_z3(self._known_constants[node.id], self.ctx)
            if self._allowed_params is not None and node.id not in self._allowed_params:
                raise TranslationUnsupported(
                    f"Symbol '{node.id}' is not a formal parameter of the target SUT function"
                )
            return self.get_or_create_var(node.id)

        if isinstance(node, ast.BoolOp):
            if not node.values:
                raise TranslationUnsupported("Malformed empty BoolOp")
            if not isinstance(node.op, (ast.And, ast.Or)):
                raise TranslationUnsupported(f"Unsupported BoolOp: {type(node.op).__name__}")
            raw_terms = [self._translate_any(v) for v in node.values]
            if not any(isinstance(t, _NoneSentinel) for t in raw_terms):
                expr_terms = [t for t in raw_terms if not isinstance(t, _NoneSentinel)]
                same_non_bool = (
                    all(z3.is_int(t) for t in expr_terms)
                    or all(z3.is_fp(t) for t in expr_terms)
                    or all(z3.is_string(t) for t in expr_terms)
                )
                if same_non_bool:
                    acc_val = expr_terms[-1]
                    for cur_term in reversed(expr_terms[:-1]):
                        cond = self._to_truthy_bool(cur_term)
                        if isinstance(node.op, ast.Or):
                            acc_val = z3.If(cond, cur_term, acc_val, ctx=self.ctx)
                        else:
                            acc_val = z3.If(cond, acc_val, cur_term, ctx=self.ctx)
                    return acc_val
            parts = [self._to_truthy_bool(t) for t in raw_terms]
            if isinstance(node.op, ast.And):
                return z3_and(parts, self.ctx)
            return z3_or(parts, self.ctx)

        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.Not):
                return z3.Not(self.translate_bool(node.operand), ctx=self.ctx)
            if isinstance(node.op, (ast.UAdd, ast.USub)):
                folded_int = extract_const_int(node)
                if folded_int is not None:
                    return z3.IntVal(folded_int, ctx=self.ctx)
                inner = self._translate_any(node.operand)
                if isinstance(inner, _NoneSentinel):
                    raise TranslationUnsupported("Unary +/- on None")
                if z3.is_fp(inner):
                    return z3.fpNeg(inner, ctx=self.ctx) if isinstance(node.op, ast.USub) else inner
                as_int = self._to_arith_int(inner)
                return -as_int if isinstance(node.op, ast.USub) else as_int
            raise TranslationUnsupported(f"Unsupported UnaryOp: {type(node.op).__name__}")

        if isinstance(node, ast.BinOp):
            return self._translate_binop(node)

        if isinstance(node, ast.Compare):
            return self._translate_compare(node)

        if isinstance(node, ast.IfExp):
            cond = self.translate_bool(node.test)
            t_val = self._translate_any(node.body)
            f_val = self._translate_any(node.orelse)
            if isinstance(t_val, _NoneSentinel) or isinstance(f_val, _NoneSentinel):
                raise TranslationUnsupported("Conditional expression returning None unsupported in value position")
            if z3.is_fp(t_val) or z3.is_fp(f_val):
                return z3.If(cond, self._to_arith_fp(t_val), self._to_arith_fp(f_val), ctx=self.ctx)
            if z3.is_bool(t_val) and z3.is_bool(f_val):
                return z3.If(cond, t_val, f_val, ctx=self.ctx)
            if z3.is_string(t_val) and z3.is_string(f_val):
                return z3.If(cond, t_val, f_val, ctx=self.ctx)
            return z3.If(cond, self._to_arith_int(t_val), self._to_arith_int(f_val), ctx=self.ctx)

        if isinstance(node, ast.Call):
            return self._translate_call(node)

        if isinstance(node, (ast.Attribute, ast.Subscript)):
            if isinstance(node, ast.Attribute):
                dotted = _extract_dotted_chain(node)
                if dotted is not None and dotted in self._known_constants:
                    return typed_literal_to_z3(self._known_constants[dotted], self.ctx)
                if dotted is not None and _looks_like_enum_member(dotted):
                    return z3.StringVal(f"__enum__:{dotted}", ctx=self.ctx)
            if self._allow_symbolic_atoms:
                sym = _symbolic_atom_name(node)
                if sym is not None:
                    return self.get_or_create_var(sym)
            raise TranslationUnsupported(f"Unsupported {type(node).__name__} expression")

        raise TranslationUnsupported(f"Unsupported AST construct: {type(node).__name__}")

    def _translate_binop(self, node: ast.BinOp) -> z3.ExprRef:
        if isinstance(node.op, (ast.FloorDiv, ast.Mod)):
            divisor = extract_const_int(node.right)
            if divisor is None:
                raise TranslationUnsupported(
                    "Floor division // and modulo % require a non-zero constant integer divisor"
                )
            lhs_raw = self._translate_any(node.left)
            if z3.is_fp(lhs_raw) or isinstance(lhs_raw, _NoneSentinel) or z3.is_string(lhs_raw):
                raise TranslationUnsupported("Floor division // and modulo % require integer dividend")
            lhs_int = self._to_arith_int(lhs_raw)
            q, r = self._floor_div_mod(lhs_int, divisor)
            return q if isinstance(node.op, ast.FloorDiv) else r

        if isinstance(node.op, ast.Pow):
            exp = extract_const_int(node.right)
            if exp is None or exp < 0 or exp > MAX_INT_POW_EXPONENT:
                raise TranslationUnsupported(
                    f"Exponentiation requires constant integer exponent in [0, {MAX_INT_POW_EXPONENT}]"
                )
            base_raw = self._translate_any(node.left)
            if z3.is_fp(base_raw):
                rm = z3.RNE(self.ctx)
                acc_fp = make_fp_val(1.0, self.ctx)
                for _ in range(exp):
                    acc_fp = z3.fpMul(rm, acc_fp, base_raw, ctx=self.ctx)
                return acc_fp
            base_int = self._to_arith_int(base_raw)
            if exp == 0:
                return z3.IntVal(1, ctx=self.ctx)
            acc_int: z3.IntRef = base_int
            for _ in range(exp - 1):
                acc_int = acc_int * base_int
            return acc_int

        lhs = self._translate_any(node.left)
        rhs = self._translate_any(node.right)

        if isinstance(node.op, ast.Add) and z3.is_string(lhs) and z3.is_string(rhs):
            return z3.Concat(lhs, rhs)

        if isinstance(node.op, ast.Div) or z3.is_fp(lhs) or z3.is_fp(rhs):
            l_fp = self._to_arith_fp(lhs)
            r_fp = self._to_arith_fp(rhs)
            rm = z3.RNE(self.ctx)
            if isinstance(node.op, ast.Add):
                return z3.fpAdd(rm, l_fp, r_fp, ctx=self.ctx)
            if isinstance(node.op, ast.Sub):
                return z3.fpSub(rm, l_fp, r_fp, ctx=self.ctx)
            if isinstance(node.op, ast.Mult):
                return z3.fpMul(rm, l_fp, r_fp, ctx=self.ctx)
            if isinstance(node.op, ast.Div):
                return z3.fpDiv(rm, l_fp, r_fp, ctx=self.ctx)
            raise TranslationUnsupported(f"Unsupported float BinOp: {type(node.op).__name__}")

        l_int = self._to_arith_int(lhs)
        r_int = self._to_arith_int(rhs)
        if isinstance(node.op, ast.Add):
            return l_int + r_int
        if isinstance(node.op, ast.Sub):
            return l_int - r_int
        if isinstance(node.op, ast.Mult):
            return l_int * r_int
        raise TranslationUnsupported(f"Unsupported integer BinOp: {type(node.op).__name__}")

    def _translate_compare(self, node: ast.Compare) -> z3.BoolRef:
        """U08: Unroll chained comparisons (e.g. 0 < x < 10 -> And(0 < x, x < 10))."""
        if not node.ops or len(node.ops) != len(node.comparators):
            raise TranslationUnsupported("Malformed AST Compare node")
        operands = [node.left, *node.comparators]
        conjuncts: list[z3.BoolRef] = []
        for idx, op in enumerate(node.ops):
            conjuncts.append(self._translate_single_compare(op, operands[idx], operands[idx + 1]))
        return z3_and(conjuncts, self.ctx)

    def _translate_single_compare(
        self,
        op: ast.cmpop,
        left_node: ast.AST,
        right_node: ast.AST,
    ) -> z3.BoolRef:
        # 1. None identity / equality handling
        left_is_none_lit = (isinstance(left_node, ast.Constant) and left_node.value is None) or (
            isinstance(left_node, ast.Name) and left_node.id == "None"
        )
        right_is_none_lit = (isinstance(right_node, ast.Constant) and right_node.value is None) or (
            isinstance(right_node, ast.Name) and right_node.id == "None"
        )
        if left_is_none_lit or right_is_none_lit:
            if not isinstance(op, (ast.Is, ast.IsNot, ast.Eq, ast.NotEq)):
                raise TranslationUnsupported("Ordering or membership comparison against None is invalid")
            positive = isinstance(op, (ast.Is, ast.Eq))
            if left_is_none_lit and right_is_none_lit:
                return z3.BoolVal(positive, ctx=self.ctx)
            target_node = right_node if left_is_none_lit else left_node
            sym = self._resolve_nullable_sym(target_node)
            if sym is not None:
                flag = self.get_null_flag(sym)
                return flag if positive else z3.Not(flag, ctx=self.ctx)
            # Target is a concrete non-None expression
            _ = self._translate_any(target_node)
            return z3.BoolVal(not positive, ctx=self.ctx)

        # 2. Membership: In / NotIn
        if isinstance(op, (ast.In, ast.NotIn)):
            member_cond = self._translate_membership(left_node, right_node)
            guarded = self._guard_not_null_if_tracked(left_node, member_cond)
            return guarded if isinstance(op, ast.In) else z3.Not(member_cond, ctx=self.ctx)

        lhs = self._translate_any(left_node)
        rhs = self._translate_any(right_node)

        # 3. Identity: Is / IsNot (e.g. `assert flag is True`, `assert res is False`)
        if isinstance(op, (ast.Is, ast.IsNot)):
            if z3.is_bool(lhs) and z3.is_bool(rhs):
                base_eq = lhs == rhs
                return base_eq if isinstance(op, ast.Is) else z3.Not(base_eq, ctx=self.ctx)
            if z3.is_string(lhs) and z3.is_string(rhs):
                # Enum singleton identity (e.g. `kind is EventKind.CREATED`)
                base_eq = lhs == rhs
                return base_eq if isinstance(op, ast.Is) else z3.Not(base_eq, ctx=self.ctx)
            raise TranslationUnsupported("Arbitrary object identity `is` outside None/bool/Enum unsupported")

        # 4. Equality: Eq / NotEq
        if isinstance(op, (ast.Eq, ast.NotEq)):
            eq_expr = self._eq_z3_terms(lhs, rhs, strict_types=True)
            eq_guarded = self._guard_not_null_if_tracked(
                left_node,
                self._guard_not_null_if_tracked(right_node, eq_expr),
            )
            if isinstance(op, ast.Eq):
                return eq_guarded
            # Note: For IEEE-754 float `NaN != NaN` -> Not(fpEQ(NaN, NaN)) == True!
            return z3.Not(eq_guarded, ctx=self.ctx)

        # 5. Ordering: Lt, LtE, Gt, GtE
        if isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
            if z3.is_fp(lhs) or z3.is_fp(rhs):
                if z3.is_int(lhs) and z3.is_fp(rhs):
                    op_sym = "<" if isinstance(op, ast.Lt) else "<=" if isinstance(op, ast.LtE) else ">" if isinstance(op, ast.Gt) else ">="
                    ord_cond = self._compare_int_fp(lhs, rhs, op_sym)
                elif z3.is_fp(lhs) and z3.is_int(rhs):
                    inv_sym = ">" if isinstance(op, ast.Lt) else ">=" if isinstance(op, ast.LtE) else "<" if isinstance(op, ast.Gt) else "<="
                    ord_cond = self._compare_int_fp(rhs, lhs, inv_sym)
                else:
                    l_fp = self._to_arith_fp(lhs)
                    r_fp = self._to_arith_fp(rhs)
                    if isinstance(op, ast.Lt):
                        ord_cond = z3.fpLT(l_fp, r_fp, ctx=self.ctx)
                    elif isinstance(op, ast.LtE):
                        ord_cond = z3.fpLEQ(l_fp, r_fp, ctx=self.ctx)
                    elif isinstance(op, ast.Gt):
                        ord_cond = z3.fpGT(l_fp, r_fp, ctx=self.ctx)
                    else:
                        ord_cond = z3.fpGEQ(l_fp, r_fp, ctx=self.ctx)
            else:
                l_int = self._to_arith_int(lhs)
                r_int = self._to_arith_int(rhs)
                if isinstance(op, ast.Lt):
                    ord_cond = l_int < r_int
                elif isinstance(op, ast.LtE):
                    ord_cond = l_int <= r_int
                elif isinstance(op, ast.Gt):
                    ord_cond = l_int > r_int
                else:
                    ord_cond = l_int >= r_int
            return self._guard_not_null_if_tracked(
                left_node,
                self._guard_not_null_if_tracked(right_node, ord_cond),
            )

        raise TranslationUnsupported(f"Unsupported comparison operator: {type(op).__name__}")

    def _translate_membership(self, left_node: ast.AST, right_node: ast.AST) -> z3.BoolRef:
        lhs = self._translate_any(left_node)
        if isinstance(lhs, _NoneSentinel):
            if isinstance(right_node, (ast.Tuple, ast.List, ast.Set)):
                has_none = any(
                    (isinstance(e, ast.Constant) and e.value is None)
                    or (isinstance(e, ast.Name) and e.id == "None")
                    for e in right_node.elts
                )
                return z3.BoolVal(has_none, ctx=self.ctx)
            raise TranslationUnsupported("None membership over non-literal container unsupported")

        if isinstance(right_node, (ast.Tuple, ast.List, ast.Set)):
            if any(isinstance(e, ast.Starred) for e in right_node.elts):
                raise TranslationUnsupported("Starred unpacking in membership container unsupported")
            disjuncts: list[z3.BoolRef] = []
            for elt in right_node.elts:
                elt_z3 = self._translate_any(elt)
                disjuncts.append(self._eq_z3_terms(lhs, elt_z3, strict_types=True))
            return z3_or(disjuncts, self.ctx)

        if isinstance(right_node, ast.Dict):
            if any(k is None for k in right_node.keys):
                raise TranslationUnsupported("Dict unpacking in membership container unsupported")
            disjuncts = []
            for key_node in right_node.keys:
                assert key_node is not None
                key_z3 = self._translate_any(key_node)
                disjuncts.append(self._eq_z3_terms(lhs, key_z3, strict_types=True))
            return z3_or(disjuncts, self.ctx)

        if (
            isinstance(right_node, ast.Call)
            and isinstance(right_node.func, ast.Name)
            and right_node.func.id == "range"
            and not right_node.keywords
            and 1 <= len(right_node.args) <= 3
        ):
            r_args = [extract_const_int(a) for a in right_node.args]
            if any(a is None for a in r_args):
                raise TranslationUnsupported("range() membership requires constant integer bounds")
            if len(r_args) == 1:
                start, stop, step = 0, int(r_args[0]), 1  # type: ignore[arg-type]
            elif len(r_args) == 2:
                start, stop, step = int(r_args[0]), int(r_args[1]), 1  # type: ignore[arg-type]
            else:
                start, stop, step = int(r_args[0]), int(r_args[1]), int(r_args[2])  # type: ignore[arg-type]
            if step == 0 or abs(stop - start) > MAX_RANGE_EXPANSION_SPAN:
                raise TranslationUnsupported("Invalid or out-of-bounds range() step/span")
            if not z3.is_int(lhs):
                return z3.BoolVal(False, ctx=self.ctx)
            start_z3 = z3.IntVal(start, ctx=self.ctx)
            stop_z3 = z3.IntVal(stop, ctx=self.ctx)
            if step > 0:
                if start >= stop:
                    return z3.BoolVal(False, ctx=self.ctx)
                parts = [lhs >= start_z3, lhs < stop_z3]
                if step > 1:
                    _, rem = self._floor_div_mod(lhs - start_z3, step)
                    parts.append(rem == z3.IntVal(0, ctx=self.ctx))
                return z3_and(parts, self.ctx)
            if start <= stop:
                return z3.BoolVal(False, ctx=self.ctx)
            parts = [lhs <= start_z3, lhs > stop_z3]
            if step < -1:
                _, rem = self._floor_div_mod(start_z3 - lhs, -step)
                parts.append(rem == z3.IntVal(0, ctx=self.ctx))
            return z3_and(parts, self.ctx)

        rhs = self._translate_any(right_node)
        if z3.is_string(lhs) and z3.is_string(rhs):
            return z3.Contains(rhs, lhs)

        raise TranslationUnsupported("Membership check over unsupported container expression")

    def _translate_call(self, node: ast.Call) -> z3.ExprRef:
        if node.keywords or any(isinstance(a, ast.Starred) for a in node.args):
            if self._allow_symbolic_atoms:
                sym = _symbolic_atom_name(node)
                if sym is not None:
                    return self.get_or_create_var(sym)
            raise TranslationUnsupported("Keyword or starred arguments in call unsupported")

        if isinstance(node.func, ast.Name):
            fname = node.func.id
            if fname == "abs" and len(node.args) == 1:
                arg = self._translate_any(node.args[0])
                if z3.is_fp(arg):
                    return z3.fpAbs(arg, ctx=self.ctx)
                val = self._to_arith_int(arg)
                zero = z3.IntVal(0, ctx=self.ctx)
                return z3.If(val >= zero, val, -val, ctx=self.ctx)

            if fname == "len" and len(node.args) == 1:
                target = node.args[0]
                if isinstance(target, (ast.Tuple, ast.List)) and not any(
                    isinstance(e, ast.Starred) for e in target.elts
                ):
                    return z3.IntVal(len(target.elts), ctx=self.ctx)
                if isinstance(target, ast.Set) and not any(
                    isinstance(e, ast.Starred) for e in target.elts
                ):
                    dedup_set: set[Any] = set()
                    for elt in target.elts:
                        try:
                            lit_e = extract_typed_literal(elt)
                        except AstBoundExceededError as exc:
                            raise TranslationUnsupported("Set literal exceeded AST bounds") from exc
                        ok_e, py_e = typed_literal_to_python(lit_e)
                        if not ok_e:
                            raise TranslationUnsupported("len() on non-literal set element unsupported")
                        try:
                            dedup_set.add(py_e)
                        except TypeError as exc:
                            raise TranslationUnsupported("Unhashable element in set literal") from exc
                    return z3.IntVal(len(dedup_set), ctx=self.ctx)
                if isinstance(target, ast.Dict) and not any(k is None for k in target.keys):
                    dedup_keys: set[Any] = set()
                    for key_node in target.keys:
                        assert key_node is not None
                        try:
                            lit_k = extract_typed_literal(key_node)
                        except AstBoundExceededError as exc:
                            raise TranslationUnsupported("Dict literal exceeded AST bounds") from exc
                        ok_k, py_k = typed_literal_to_python(lit_k)
                        if not ok_k:
                            raise TranslationUnsupported("len() on non-literal dict key unsupported")
                        try:
                            dedup_keys.add(py_k)
                        except TypeError as exc:
                            raise TranslationUnsupported("Unhashable key in dict literal") from exc
                    return z3.IntVal(len(dedup_keys), ctx=self.ctx)
                arg = self._translate_any(target)
                if z3.is_string(arg):
                    return z3.Length(arg)
                raise TranslationUnsupported("len() only supported on strings or literal containers")

            if fname in {"min", "max"} and len(node.args) >= 2:
                terms = [self._translate_any(a) for a in node.args]
                if any(z3.is_fp(t) for t in terms):
                    fp_terms = [self._to_arith_fp(t) for t in terms]
                    acc_fp = fp_terms[0]
                    for nxt_fp in fp_terms[1:]:
                        cmp_fp = (
                            z3.fpLT(nxt_fp, acc_fp, ctx=self.ctx)
                            if fname == "min"
                            else z3.fpGT(nxt_fp, acc_fp, ctx=self.ctx)
                        )
                        acc_fp = z3.If(cmp_fp, nxt_fp, acc_fp, ctx=self.ctx)
                    return acc_fp
                int_terms = [self._to_arith_int(t) for t in terms]
                acc_int = int_terms[0]
                for nxt_int in int_terms[1:]:
                    cmp_int = (nxt_int < acc_int) if fname == "min" else (nxt_int > acc_int)
                    acc_int = z3.If(cmp_int, nxt_int, acc_int, ctx=self.ctx)
                return acc_int

            if fname == "bool" and len(node.args) == 1:
                return self._to_truthy_bool(self._translate_any(node.args[0]))

            if fname == "int" and len(node.args) == 1:
                const_int = extract_const_int(node.args[0])
                if const_int is not None:
                    return z3.IntVal(const_int, ctx=self.ctx)
                arg = self._translate_any(node.args[0])
                if z3.is_int(arg) or z3.is_bool(arg):
                    return self._to_arith_int(arg)
                raise TranslationUnsupported("Dynamic int() conversion unsupported")

        if (
            isinstance(node.func, ast.Attribute)
            and node.func.attr in {"startswith", "endswith"}
            and len(node.args) == 1
        ):
            recv = self._translate_any(node.func.value)
            affix = self._translate_any(node.args[0])
            if z3.is_string(recv) and z3.is_string(affix):
                if node.func.attr == "startswith":
                    return z3.PrefixOf(affix, recv)
                return z3.SuffixOf(affix, recv)
            raise TranslationUnsupported(f"String method {node.func.attr}() requires str receiver and argument")

        if self._allow_symbolic_atoms:
            sym = _symbolic_atom_name(node)
            if sym is not None:
                return self.get_or_create_var(sym)

        raise TranslationUnsupported(f"Opaque function call unsupported in Z3 translator: {ast.dump(node.func)}")


def _extract_dotted_chain(node: ast.AST) -> str | None:
    parts: list[str] = []
    cur = node
    steps = 0
    while isinstance(cur, ast.Attribute):
        steps += 1
        if steps > 16:
            return None
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
        parts.reverse()
        return ".".join(parts)
    return None


def _looks_like_enum_member(dotted: str) -> bool:
    segs = dotted.split(".")
    if len(segs) < 2:
        return False
    owner, member = segs[-2], segs[-1]
    if not owner or not member:
        return False
    return ("A" <= owner[0] <= "Z") and member.isupper()


def format_z3_model_value(val: z3.ExprRef) -> str:
    """Format a concrete Z3 model evaluation into clean deterministic human-readable text."""
    if z3.is_true(val):
        return "True"
    if z3.is_false(val):
        return "False"
    if z3.is_int_value(val):
        return str(val.as_long())
    if z3.is_string_value(val):
        raw_str = val.as_string()
        if raw_str.startswith("__enum__:"):
            return raw_str[len("__enum__:") :]
        return repr(raw_str)
    if z3.is_fp_value(val) or z3.is_fp(val):
        text = str(val)
        if text == "NaN":
            return "nan"
        if text == "+oo":
            return "inf"
        if text == "-oo":
            return "-inf"
        if text == "-0.0":
            return "-0.0"
        if text == "+0.0":
            return "0.0"
        return text
    return str(val)


def format_model_witness(
    model: z3.ModelRef,
    variables: Mapping[str, z3.ExprRef],
    null_flags: Mapping[str, z3.BoolRef] | None = None,
) -> tuple[tuple[str, str], ...]:
    """Extract deterministic sorted (symbol, value) witness pairs from a Z3 model."""
    entries: list[tuple[str, str]] = []
    nflags = null_flags or {}
    all_keys = sorted(set(variables.keys()) | set(nflags.keys()))
    for key in all_keys:
        display_key = key[len("expr:") :] if key.startswith("expr:") else key
        if key in nflags:
            nval = model.evaluate(nflags[key], model_completion=True)
            if z3.is_true(nval):
                entries.append((display_key, "None"))
                continue
        if key in variables:
            evaluated = model.evaluate(variables[key], model_completion=True)
            entries.append((display_key, format_z3_model_value(evaluated)))
    return tuple(entries)


__all__ = [
    "DEFAULT_RANDOM_SEED",
    "DEFAULT_RLIMIT",
    "DEFAULT_TIMEOUT_MS",
    "TranslationUnsupported",
    "VarSort",
    "Z3ExprTranslator",
    "create_isolated_solver",
    "extract_const_int",
    "format_model_witness",
    "format_z3_model_value",
    "infer_var_sorts",
    "make_fp_sort",
    "make_fp_val",
    "parse_expr_ast",
    "sort_from_typed_literal",
    "typed_literal_to_z3",
    "z3_and",
    "z3_or",
]
