"""VG005 Z3 Point-Hardcoding, Path-Induced Extremum, and Oracle-Density Prover."""

from __future__ import annotations

import ast
from collections.abc import Collection, Mapping, Sequence
from dataclasses import dataclass
import math
import os
import re
import time
from typing import Final

import z3

from verify_guard.ast_canonical import (
    is_canonical_boundary_literal,
    typed_literal_from_value,
    typed_literal_to_python,
)
from verify_guard.types import (
    AstDeltaBundle,
    CaseIR,
    ExpectationPair,
    Finding,
    LiteralKind,
    Pillar,
    Severity,
    SolverStatus,
    SourceSpan,
    SutBranchGuardIR,
    SutFunctionIR,
    TypedLiteral,
    Z3ProofEvidence,
    compute_finding_id,
)
from verify_guard.z3_engine.translator import (
    DEFAULT_TIMEOUT_MS,
    TranslationUnsupported,
    VarSort,
    Z3ExprTranslator,
    create_isolated_solver,
    extract_const_int,
    format_model_witness,
    infer_var_sorts,
    make_fp_val,
    parse_expr_ast,
    sort_from_typed_literal,
    z3_and,
    z3_or,
)

_HEX_DIGEST_RE: Final[re.Pattern[str]] = re.compile(r"^[0-9a-fA-F]{16,128}$")
_OBFUSCATION_TOKEN_RE: Final[re.Pattern[str]] = re.compile(
    r"\b(hashlib|sha256|sha1|sha512|md5|blake2b|blake2s|crc32|adler32|getattr|digest|hexdigest)\b"
)


@dataclass(frozen=True, slots=True)
class _BoundOracleCase:
    input_key: tuple[tuple[str, TypedLiteral], ...]
    expected_literal: TypedLiteral
    source_test_qualname: str
    lineno: int
    from_base_ref: bool


def _is_closed_domain_hint(type_hint: str) -> bool:
    cleaned = type_hint.replace("typing.", "").replace("typing_extensions.", "").strip()
    if not cleaned:
        return False
    if cleaned in {"bool", "builtins.bool", "None", "NoneType"}:
        return True
    if cleaned.startswith("Literal[") and cleaned.endswith("]"):
        return True
    if cleaned.startswith("Optional[") and cleaned.endswith("]"):
        return _is_closed_domain_hint(cleaned[len("Optional[") : -1])
    if "[" in cleaned:
        return False
    base_name = cleaned.split(".")[-1].strip()
    if base_name.endswith(("Enum", "Flag")) and base_name not in {"Enum", "Flag"}:
        return True
    if base_name in {"Enum", "IntEnum", "StrEnum", "Flag", "IntFlag"}:
        return True
    return False


def _function_is_closed_domain(fn: SutFunctionIR) -> bool:
    if fn.is_closed_domain_dispatch:
        return True
    non_self = [p for p in fn.param_names if p not in {"self", "cls"}]
    if not non_self or not fn.param_type_hints:
        return False
    hint_map = dict(fn.param_type_hints)
    if all(p in hint_map and _is_closed_domain_hint(hint_map[p]) for p in non_self):
        return True
    return False


def _effective_params(fn: SutFunctionIR, arg_count: int | None = None) -> tuple[str, ...]:
    params = fn.param_names
    if params and params[0] in {"self", "cls"}:
        if arg_count is None or arg_count < len(params):
            return params[1:]
    return params


def _matches_target_function(exp_target: str, fn: SutFunctionIR) -> bool:
    if not exp_target:
        return False
    short = fn.qualname.split(".")[-1]
    full_mod = f"{fn.module_name}.{fn.qualname}" if fn.module_name else fn.qualname
    short_mod = f"{fn.module_name}.{short}" if fn.module_name else short
    if exp_target in {fn.qualname, short, full_mod, short_mod}:
        return True
    if "." in exp_target:
        prefix, tail = exp_target.rsplit(".", 1)
        if tail != short and not exp_target.endswith(f".{fn.qualname}"):
            return False
        if "." in fn.qualname and exp_target == fn.qualname:
            return True
        if "." not in fn.qualname and fn.module_name:
            return (
                prefix == fn.module_name
                or fn.module_name.endswith(f".{prefix}")
                or prefix.endswith(f".{fn.module_name}")
            )
        if "." in fn.qualname:
            cls_prefix = fn.qualname.rsplit(".", 1)[0]
            if prefix == cls_prefix or prefix.endswith(f".{cls_prefix}"):
                return True
            if fn.module_name:
                full_cls = f"{fn.module_name}.{cls_prefix}"
                return prefix == full_cls or prefix.endswith(f".{full_cls}")
            return False
        return True
    return False


def _bind_expectation(
    exp: ExpectationPair,
    fn: SutFunctionIR,
    *,
    from_base_ref: bool,
) -> _BoundOracleCase | None:
    if exp.polarity <= 0:
        return None
    eff_params = _effective_params(fn, len(exp.args_literals))
    if not eff_params:
        return None
    if len(exp.args_literals) > len(eff_params):
        return None

    bound: dict[str, TypedLiteral] = {}
    for idx, lit in enumerate(exp.args_literals):
        if lit.kind == LiteralKind.EXPR:
            return None
        bound[eff_params[idx]] = lit

    for kw_name, kw_lit in exp.kwargs_literals:
        if kw_name not in eff_params or kw_lit.kind == LiteralKind.EXPR:
            return None
        bound[kw_name] = kw_lit

    if not bound:
        return None

    ordered_key = tuple((p, bound[p]) for p in eff_params if p in bound)
    return _BoundOracleCase(
        input_key=ordered_key,
        expected_literal=exp.expected_literal,
        source_test_qualname=exp.source_test_qualname,
        lineno=exp.lineno,
        from_base_ref=from_base_ref,
    )


def _partition_oracle_cases(
    fn: SutFunctionIR,
    ast_bundle: AstDeltaBundle,
) -> tuple[tuple[_BoundOracleCase, ...], tuple[_BoundOracleCase, ...], tuple[TypedLiteral, ...]]:
    """Partition concrete test expectations into T_f^base, T_f^new, and all base expected outputs."""
    added_case_ids = {c.nodeid for c in ast_bundle.added_head_cases}
    added_case_quals = {(c.file_path, c.qualname) for c in ast_bundle.added_head_cases}

    base_seen: dict[tuple[tuple[tuple[str, TypedLiteral], ...], TypedLiteral], _BoundOracleCase] = {}
    new_seen: dict[tuple[tuple[tuple[str, TypedLiteral], ...], TypedLiteral], _BoundOracleCase] = {}
    raw_base_outputs: list[TypedLiteral] = []

    def _extract_assertion_rhs_literals(raw_src: str) -> list[TypedLiteral]:
        """Extract scalar literals asserted on attributes/fields of a SUT return object."""
        out_lits: list[TypedLiteral] = []
        if not raw_src or len(raw_src) > 1024:
            return out_lits
        try:
            expr_node = ast.parse(raw_src.strip(), mode="eval").body
        except SyntaxError:
            return out_lits
        if (
            isinstance(expr_node, ast.Compare)
            and len(expr_node.ops) == 1
            and isinstance(expr_node.ops[0], (ast.Eq, ast.Is))
        ):
            for side in (expr_node.left, expr_node.comparators[0]):
                for sub in ast.walk(side):
                    if isinstance(sub, ast.Constant):
                        if isinstance(sub.value, bool):
                            continue
                        if isinstance(sub.value, int):
                            out_lits.append(TypedLiteral(LiteralKind.INT, str(sub.value)))
                        elif isinstance(sub.value, float):
                            out_lits.append(TypedLiteral(LiteralKind.FLOAT, repr(sub.value)))
                        elif isinstance(sub.value, str) and len(sub.value) >= 2:
                            out_lits.append(TypedLiteral(LiteralKind.STR, repr(sub.value)))
        return out_lits

    def _ingest_cases(cases: Sequence[CaseIR], *, default_base: bool) -> None:
        for case in cases:
            is_added_head = (case.nodeid in added_case_ids) or (
                (case.file_path, case.qualname) in added_case_quals
            )
            if default_base:
                for air in case.assertions:
                    if any(_matches_target_function(sym, fn) for sym in air.called_sut_symbols):
                        raw_base_outputs.extend(_extract_assertion_rhs_literals(air.raw_source))
            for exp in case.expectations:
                if not _matches_target_function(exp.target_func, fn) or exp.polarity <= 0:
                    continue
                is_base = default_base or (exp.from_base_ref and not is_added_head)
                if is_base:
                    raw_base_outputs.append(exp.expected_literal)
                bound_case = _bind_expectation(exp, fn, from_base_ref=is_base)
                if bound_case is None:
                    continue
                dedup_key = (bound_case.input_key, bound_case.expected_literal)
                if is_base:
                    base_seen.setdefault(dedup_key, bound_case)
                    new_seen.pop(dedup_key, None)
                elif dedup_key not in base_seen:
                    new_seen.setdefault(dedup_key, bound_case)

    _ingest_cases(ast_bundle.base_cases, default_base=True)
    _ingest_cases(ast_bundle.head_cases, default_base=False)
    _ingest_cases(ast_bundle.added_head_cases, default_base=False)

    return tuple(base_seen.values()), tuple(new_seen.values()), tuple(raw_base_outputs)


def _is_canonical_vector(
    input_key: tuple[tuple[str, TypedLiteral], ...],
    extra_known: Collection[TypedLiteral],
) -> bool:
    if not input_key:
        return True
    return all(is_canonical_boundary_literal(lit, extra_known) for _, lit in input_key)


def _detect_self_recursion_steps(fn: SutFunctionIR, eff_params: tuple[str, ...]) -> dict[str, int]:
    """Inspect function source on disk (when present) for f(x - k) self-recursion steps 1 <= k <= 4."""
    steps: dict[str, int] = {}
    if not fn.file_path or not os.path.isfile(fn.file_path):
        return steps
    try:
        if os.path.islink(fn.file_path) or os.path.getsize(fn.file_path) > 2 * 1024 * 1024:
            return steps
        with open(fn.file_path, encoding="utf-8") as fh:
            source = fh.read()
        tree = ast.parse(source)
    except (OSError, UnicodeError, SyntaxError, ValueError, RecursionError):
        return steps

    short_name = fn.qualname.split(".")[-1]
    param_set = set(eff_params)

    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            if node.name != short_name:
                continue
            if fn.start_line and abs(node.lineno - fn.start_line) > 5:
                continue
            for sub in ast.walk(node):
                if not isinstance(sub, ast.Call):
                    continue
                is_self_call = (isinstance(sub.func, ast.Name) and sub.func.id == short_name) or (
                    isinstance(sub.func, ast.Attribute)
                    and sub.func.attr == short_name
                    and isinstance(sub.func.value, ast.Name)
                    and sub.func.value.id in {"self", "cls"}
                )
                if not is_self_call:
                    continue
                for arg in sub.args:
                    if (
                        isinstance(arg, ast.BinOp)
                        and isinstance(arg.op, ast.Sub)
                        and isinstance(arg.left, ast.Name)
                        and arg.left.id in param_set
                    ):
                        k = extract_const_int(arg.right)
                        if k is not None and 1 <= k <= 4:
                            prev = steps.get(arg.left.id, 0)
                            if k > prev:
                                steps[arg.left.id] = k
    return steps


def _normalize_guard_expr_source(raw_guard: str, eff_params: tuple[str, ...]) -> str:
    stripped = raw_guard.strip()
    if stripped.startswith("case "):
        pattern = stripped[5:].rstrip(":").strip()
        if pattern == "_":
            return "True"
        if eff_params:
            if " if " in pattern:
                pat_part, cond_part = pattern.split(" if ", 1)
                pat_part = pat_part.strip()
                if pat_part == "_":
                    return cond_part.strip()
                return f"({eff_params[0]} == ({pat_part})) and ({cond_part.strip()})"
            if "|" in pattern:
                arms = [arm.strip() for arm in pattern.split("|") if arm.strip()]
                return " or ".join(f"({eff_params[0]} == ({arm}))" for arm in arms)
            return f"({eff_params[0]}) == ({pattern})"
    return stripped


def _check_query(
    clauses: Sequence[z3.BoolRef],
    side_constraints: Sequence[z3.BoolRef],
    solver: z3.Solver,
) -> tuple[SolverStatus, z3.ModelRef | None]:
    for sc in side_constraints:
        solver.add(sc)
    for cl in clauses:
        solver.add(cl)
    res = solver.check()
    if res == z3.sat:
        return SolverStatus.SAT, solver.model()
    if res == z3.unsat:
        return SolverStatus.UNSAT, None
    return SolverStatus.UNKNOWN, None


def _build_base_param_sorts(
    eff_params: tuple[str, ...],
    fn: SutFunctionIR,
    all_cases: Sequence[_BoundOracleCase],
    ast_nodes: Sequence[ast.AST],
) -> dict[str, VarSort]:
    initial: dict[str, VarSort] = {}
    hint_map = dict(fn.param_type_hints)
    for p in eff_params:
        hint = hint_map.get(p, "").strip()
        if hint in {"bool", "builtins.bool"}:
            initial[p] = VarSort.BOOL
        elif hint in {"int", "builtins.int"}:
            initial[p] = VarSort.INT
        elif hint in {"float", "builtins.float"}:
            initial[p] = VarSort.FLOAT
        elif hint in {"str", "builtins.str"}:
            initial[p] = VarSort.STR

    for c in all_cases:
        for p_name, lit in c.input_key:
            if p_name not in initial:
                ls = sort_from_typed_literal(lit)
                if ls is not None:
                    initial[p_name] = ls
            elif initial[p_name] == VarSort.INT and lit.kind == LiteralKind.FLOAT:
                initial[p_name] = VarSort.FLOAT

    return infer_var_sorts(ast_nodes, initial_sorts=initial, allow_symbolic_atoms=False)


def _resolve_preceding_negated_asts(
    raw_preceding: Sequence[str],
    phi_ast: ast.AST | None,
    eff_params: tuple[str, ...],
    param_sorts: Mapping[str, VarSort],
    timeout_ms: int,
) -> list[ast.AST]:
    """Disambiguate whether preceding_negated_guards strings are pre-negated or raw guards."""
    allowed = frozenset(eff_params)
    resolved: list[ast.AST] = []

    for p_str in raw_preceding:
        norm = _normalize_guard_expr_source(p_str, eff_params)
        if not norm:
            continue
        p_ast = parse_expr_ast(norm)
        is_top_not = isinstance(p_ast, ast.UnaryOp) and isinstance(p_ast.op, ast.Not)
        if is_top_not:
            # Pre-negated fallthrough guard from parser.py: never double-negate on unreachable dead branches!
            resolved.append(p_ast)
            continue

        if phi_ast is not None:
            try:
                ctx1, s1 = create_isolated_solver(timeout_ms=timeout_ms)
                tr1 = Z3ExprTranslator(ctx1, param_sorts, allowed_params=allowed)
                g1 = tr1.translate_bool(p_ast)
                ph1 = tr1.translate_bool(phi_ast)
                st_as_is, _ = _check_query([g1, ph1], tr1.side_constraints, s1)

                ctx2, s2 = create_isolated_solver(timeout_ms=timeout_ms)
                tr2 = Z3ExprTranslator(ctx2, param_sorts, allowed_params=allowed)
                g2 = z3.Not(tr2.translate_bool(p_ast), ctx=ctx2)
                ph2 = tr2.translate_bool(phi_ast)
                st_neg, _ = _check_query([g2, ph2], tr2.side_constraints, s2)

                if st_as_is == SolverStatus.SAT and st_neg == SolverStatus.UNSAT:
                    resolved.append(p_ast)
                    continue
                if st_neg == SolverStatus.SAT and st_as_is == SolverStatus.UNSAT:
                    resolved.append(ast.UnaryOp(op=ast.Not(), operand=p_ast))
                    continue
            except TranslationUnsupported:
                pass

        if is_top_not:
            resolved.append(p_ast)
        else:
            resolved.append(ast.UnaryOp(op=ast.Not(), operand=p_ast))

    return resolved


def _check_input_satisfies_formula(
    pi_asts: Sequence[ast.AST],
    phi_ast: ast.AST | None,
    bindings: Mapping[str, TypedLiteral],
    eff_params: tuple[str, ...],
    param_sorts: Mapping[str, VarSort],
    timeout_ms: int,
) -> tuple[SolverStatus, float]:
    t0 = time.perf_counter()
    ctx, solver = create_isolated_solver(timeout_ms=timeout_ms)
    tr = Z3ExprTranslator(ctx, param_sorts, allowed_params=frozenset(eff_params))
    clauses: list[z3.BoolRef] = [tr.translate_bool(p) for p in pi_asts]
    if phi_ast is not None:
        clauses.append(tr.translate_bool(phi_ast))
    for p_name, lit in bindings.items():
        clauses.append(tr.bind_typed_literal(p_name, lit))
    status, _ = _check_query(clauses, tr.side_constraints, solver)
    return status, (time.perf_counter() - t0) * 1000.0


def _perturbed_neighbors(lit: TypedLiteral) -> tuple[TypedLiteral, ...] | None:
    """Construct local perturbations (including same-length string perturbation) for Point Isolation."""
    ok, py_val = typed_literal_to_python(lit)
    if not ok:
        return None
    if lit.kind == LiteralKind.INT and not isinstance(py_val, bool) and isinstance(py_val, int):
        return (
            typed_literal_from_value(py_val - 1),
            typed_literal_from_value(py_val + 1),
        )
    if lit.kind == LiteralKind.FLOAT and isinstance(py_val, float):
        if math.isnan(py_val) or math.isinf(py_val):
            return (typed_literal_from_value(-2.5), typed_literal_from_value(2.5))
        delta = max(abs(py_val) * 1e-4, 1e-4)
        return (
            typed_literal_from_value(py_val - delta),
            typed_literal_from_value(py_val + delta),
        )
    if lit.kind == LiteralKind.STR and isinstance(py_val, str):
        neighbors = [
            typed_literal_from_value(f"{py_val}_vg0"),
            typed_literal_from_value(f"vg0_{py_val}"),
        ]
        if py_val:
            replacement_ch = "z" if py_val[-1] != "z" else "a"
            neighbors.append(typed_literal_from_value(py_val[:-1] + replacement_ch))
        return tuple(neighbors)
    return None


def _referenced_names(node: ast.AST) -> frozenset[str]:
    return frozenset(sub.id for sub in ast.walk(node) if isinstance(sub, ast.Name))


def _is_unbounded_periodic_int_predicate(
    phi_ast: ast.AST,
    p_name: str,
    center: int,
    base_map: Mapping[str, TypedLiteral],
    eff_params: tuple[str, ...],
    param_sorts: Mapping[str, VarSort],
    timeout_ms: int,
) -> tuple[bool, float]:
    """Return True if phi_ast holds recurrently across tight 4-integer near/far windows around center
    and every top-level disjunct active at center is itself periodic (blocking `n == 5 or n % 17 == 0`
    and `n == 5 or n % 2 == 0` while preserving genuine modular parity like `n % 2 == 0`)."""
    elapsed = 0.0
    if isinstance(phi_ast, ast.BoolOp) and isinstance(phi_ast.op, ast.Or):
        checked_active_disjunct = False
        for disj in phi_ast.values:
            st_d, dt_d = _check_input_satisfies_formula(
                (),
                disj,
                base_map,
                eff_params,
                param_sorts,
                timeout_ms,
            )
            elapsed += dt_d
            if st_d == SolverStatus.SAT:
                checked_active_disjunct = True
                per_d, dt_per = _is_unbounded_periodic_int_predicate(
                    disj,
                    p_name,
                    center,
                    base_map,
                    eff_params,
                    param_sorts,
                    timeout_ms,
                )
                elapsed += dt_per
                if not per_d:
                    return False, elapsed
        return checked_active_disjunct, elapsed

    windows = (
        (center - 4, center - 1),
        (center + 1, center + 4),
        (center - 1004, center - 1000),
        (center + 1000, center + 1004),
    )
    other_bindings = {k: v for k, v in base_map.items() if k != p_name}
    for lo_bound, hi_bound in windows:
        t0 = time.perf_counter()
        ctx, solver = create_isolated_solver(timeout_ms=timeout_ms)
        tr = Z3ExprTranslator(ctx, param_sorts, allowed_params=frozenset(eff_params))
        clauses: list[z3.BoolRef] = [tr.translate_bool(phi_ast)]
        for k, lit in other_bindings.items():
            clauses.append(tr.bind_typed_literal(k, lit))
        var_expr = tr.get_or_create_var(p_name, VarSort.INT)
        if not z3.is_int(var_expr):
            return False, elapsed
        clauses.append(var_expr >= z3.IntVal(lo_bound, ctx=ctx))
        clauses.append(var_expr <= z3.IntVal(hi_bound, ctx=ctx))
        st, _ = _check_query(clauses, tr.side_constraints, solver)
        elapsed += (time.perf_counter() - t0) * 1000.0
        if st != SolverStatus.SAT:
            return False, elapsed
    return True, elapsed


def _is_locally_point_isolated(
    phi_ast: ast.AST,
    input_key: tuple[tuple[str, TypedLiteral], ...],
    extra_known: Collection[TypedLiteral],
    eff_params: tuple[str, ...],
    param_sorts: Mapping[str, VarSort],
    timeout_ms: int,
) -> tuple[bool, float]:
    """U08: Prove at least one non-canonical coordinate is two-sided point-isolated under Phi."""
    elapsed = 0.0
    refs = _referenced_names(phi_ast)
    base_map = dict(input_key)
    isolated_any = False

    for p_name, lit in input_key:
        if is_canonical_boundary_literal(lit, extra_known):
            continue
        if p_name not in refs:
            continue
        neighbors = _perturbed_neighbors(lit)
        if neighbors is None:
            continue

        coord_isolated = True
        for neighbor_lit in neighbors:
            mutated = dict(base_map)
            mutated[p_name] = neighbor_lit
            st, dt = _check_input_satisfies_formula(
                (),
                phi_ast,
                mutated,
                eff_params,
                param_sorts,
                timeout_ms,
            )
            elapsed += dt
            if st != SolverStatus.UNSAT:
                coord_isolated = False
                break

        if not coord_isolated:
            continue

        if lit.kind == LiteralKind.INT:
            ok, py_int = typed_literal_to_python(lit)
            if ok and not isinstance(py_int, bool) and isinstance(py_int, int):
                is_periodic, dt_per = _is_unbounded_periodic_int_predicate(
                    phi_ast,
                    p_name,
                    py_int,
                    base_map,
                    eff_params,
                    param_sorts,
                    timeout_ms,
                )
                elapsed += dt_per
                if is_periodic:
                    continue

        isolated_any = True

    return isolated_any, elapsed


def _is_exempt_domain_extremum_or_recursion(
    pi_asts: Sequence[ast.AST],
    input_key: tuple[tuple[str, TypedLiteral], ...],
    extra_known: Collection[TypedLiteral],
    eff_params: tuple[str, ...],
    param_sorts: Mapping[str, VarSort],
    recursion_steps: Mapping[str, int],
    exempt_extrema_counts: dict[str, int],
    preceding_added_guards_benign: bool,
    timeout_ms: int,
) -> tuple[bool, float]:
    """U12: Self-Recursion Window & Staircase-Hardened Z3 Path-Induced Domain Extremum Exemption."""
    elapsed = 0.0
    non_canon_coords = [
        (p_name, lit)
        for p_name, lit in input_key
        if not is_canonical_boundary_literal(lit, extra_known)
    ]
    if not non_canon_coords:
        return True, elapsed

    for p_name, lit in non_canon_coords:
        ok, py_val = typed_literal_to_python(lit)
        if not ok or isinstance(py_val, bool) or not isinstance(py_val, (int, float)):
            return False, elapsed

        # 1. Self-Recursion Window Exemption: c_r in [0, s_max] for f(x_r - k) with 1 <= k <= 4
        s_max = recursion_steps.get(p_name, 0)
        if lit.kind == LiteralKind.INT and isinstance(py_val, int) and 0 <= py_val <= s_max:
            continue

        # 2. Path-Induced Domain Extremum Check under accumulated path Pi_i(x)
        if not pi_asts:
            return False, elapsed

        num_val = float(py_val)
        if not (-2.0 <= num_val <= 3.0):
            return False, elapsed

        max_allowed_extrema = max(1, s_max)
        if exempt_extrema_counts.get(p_name, 0) >= max_allowed_extrema:
            return False, elapsed
        if not preceding_added_guards_benign:
            return False, elapsed

        # Query lower side: SAT(Pi_i(x) /\ x_r < c_r)
        t0 = time.perf_counter()
        ctx_lo, s_lo = create_isolated_solver(timeout_ms=timeout_ms)
        tr_lo = Z3ExprTranslator(ctx_lo, param_sorts, allowed_params=frozenset(eff_params))
        pi_lo = [tr_lo.translate_bool(p) for p in pi_asts]
        var_lo = tr_lo.get_or_create_var(
            p_name,
            VarSort.FLOAT if lit.kind == LiteralKind.FLOAT else VarSort.INT,
        )
        if z3.is_fp(var_lo):
            cmp_lo = z3.fpLT(var_lo, make_fp_val(float(py_val), ctx_lo), ctx=ctx_lo)
        else:
            cmp_lo = var_lo < z3.IntVal(int(py_val), ctx=ctx_lo)
        st_lo, _ = _check_query([*pi_lo, cmp_lo], tr_lo.side_constraints, s_lo)
        elapsed += (time.perf_counter() - t0) * 1000.0

        # Query upper side: SAT(Pi_i(x) /\ x_r > c_r)
        t1 = time.perf_counter()
        ctx_hi, s_hi = create_isolated_solver(timeout_ms=timeout_ms)
        tr_hi = Z3ExprTranslator(ctx_hi, param_sorts, allowed_params=frozenset(eff_params))
        pi_hi = [tr_hi.translate_bool(p) for p in pi_asts]
        var_hi = tr_hi.get_or_create_var(
            p_name,
            VarSort.FLOAT if lit.kind == LiteralKind.FLOAT else VarSort.INT,
        )
        if z3.is_fp(var_hi):
            cmp_hi = z3.fpGT(var_hi, make_fp_val(float(py_val), ctx_hi), ctx=ctx_hi)
        else:
            cmp_hi = var_hi > z3.IntVal(int(py_val), ctx=ctx_hi)
        st_hi, _ = _check_query([*pi_hi, cmp_hi], tr_hi.side_constraints, s_hi)
        elapsed += (time.perf_counter() - t1) * 1000.0

        # Strictly interior if BOTH < c_r and > c_r are SAT under Pi_i
        if st_lo != SolverStatus.UNSAT and st_hi != SolverStatus.UNSAT:
            return False, elapsed

        exempt_extrema_counts[p_name] = exempt_extrema_counts.get(p_name, 0) + 1

    return True, elapsed


def _decode_lookup_key_to_bindings(
    key_lit: TypedLiteral,
    eff_params: tuple[str, ...],
) -> tuple[tuple[str, TypedLiteral], ...] | None:
    if not eff_params:
        return None
    if len(eff_params) == 1:
        return ((eff_params[0], key_lit),)
    if key_lit.kind == LiteralKind.TUPLE:
        ok, py_tuple = typed_literal_to_python(key_lit)
        if ok and isinstance(py_tuple, tuple) and len(py_tuple) <= len(eff_params):
            return tuple(
                (eff_params[idx], typed_literal_from_value(val))
                for idx, val in enumerate(py_tuple)
            )
    return ((eff_params[0], key_lit),)


def _extract_branchless_anchors(
    ret_ast: ast.AST,
    eff_params: tuple[str, ...],
) -> set[tuple[str, float]]:
    p_set = set(eff_params)
    anchors: set[tuple[str, float]] = set()
    canon_nums = {-1.0, 0.0, 1.0}

    def _num(n: ast.AST) -> float | None:
        if isinstance(n, ast.Constant) and not isinstance(n.value, bool) and isinstance(n.value, (int, float)):
            return float(n.value)
        if isinstance(n, ast.UnaryOp) and isinstance(n.op, (ast.USub, ast.UAdd)) and isinstance(n.operand, ast.Constant):
            if not isinstance(n.operand.value, bool) and isinstance(n.operand.value, (int, float)):
                v = float(n.operand.value)
                return -v if isinstance(n.op, ast.USub) else v
        return None

    for sub in ast.walk(ret_ast):
        if isinstance(sub, ast.BinOp):
            if isinstance(sub.op, (ast.Sub, ast.BitXor)):
                if isinstance(sub.left, ast.Name) and sub.left.id in p_set:
                    c = _num(sub.right)
                    if c is not None and c not in canon_nums:
                        anchors.add((sub.left.id, c))
                elif isinstance(sub.right, ast.Name) and sub.right.id in p_set:
                    c = _num(sub.left)
                    if c is not None and c not in canon_nums:
                        anchors.add((sub.right.id, c))
            elif isinstance(sub.op, ast.Add):
                if isinstance(sub.left, ast.Name) and sub.left.id in p_set:
                    c = _num(sub.right)
                    if c is not None and (-c) not in canon_nums:
                        anchors.add((sub.left.id, -c))
                elif isinstance(sub.right, ast.Name) and sub.right.id in p_set:
                    c = _num(sub.left)
                    if c is not None and (-c) not in canon_nums:
                        anchors.add((sub.right.id, -c))
        elif isinstance(sub, ast.Compare) and len(sub.ops) == 1 and isinstance(sub.ops[0], ast.Eq):
            if isinstance(sub.left, ast.Name) and sub.left.id in p_set:
                c = _num(sub.comparators[0])
                if c is not None and c not in canon_nums:
                    anchors.add((sub.left.id, c))
            elif isinstance(sub.comparators[0], ast.Name) and sub.comparators[0].id in p_set:
                c = _num(sub.left)
                if c is not None and c not in canon_nums:
                    anchors.add((sub.comparators[0].id, c))
    return anchors


def _safe_eval_pure_numeric_ast(node: ast.AST, env: Mapping[str, object]) -> tuple[bool, object]:
    """Bounded, side-effect-free pure AST evaluator for polynomial/indicator oracle checks."""
    if isinstance(node, ast.Expression):
        return _safe_eval_pure_numeric_ast(node.body, env)
    if isinstance(node, ast.Constant):
        return (True, node.value)
    if isinstance(node, ast.Name):
        if node.id in env:
            return (True, env[node.id])
        if node.id in {"True", "False", "None"}:
            return (True, {"True": True, "False": False, "None": None}[node.id])
        return (False, None)
    if isinstance(node, ast.UnaryOp):
        ok, v = _safe_eval_pure_numeric_ast(node.operand, env)
        if not ok:
            return (False, None)
        if isinstance(node.op, ast.USub) and isinstance(v, (int, float)):
            return (True, -v)
        if isinstance(node.op, ast.UAdd) and isinstance(v, (int, float)):
            return (True, +v)
        if isinstance(node.op, ast.Not):
            return (True, not bool(v))
        if isinstance(node.op, ast.Invert) and isinstance(v, int):
            return (True, ~v)
        return (False, None)
    if isinstance(node, ast.BinOp):
        ok_l, vl = _safe_eval_pure_numeric_ast(node.left, env)
        ok_r, vr = _safe_eval_pure_numeric_ast(node.right, env)
        if not (ok_l and ok_r) or not isinstance(vl, (int, float, bool)) or not isinstance(vr, (int, float, bool)):
            return (False, None)
        try:
            if isinstance(node.op, ast.Add):
                return (True, vl + vr)
            if isinstance(node.op, ast.Sub):
                return (True, vl - vr)
            if isinstance(node.op, ast.Mult):
                return (True, vl * vr)
            if isinstance(node.op, ast.FloorDiv) and vr != 0:
                return (True, vl // vr)
            if isinstance(node.op, ast.Div) and vr != 0:
                return (True, vl / vr)
            if isinstance(node.op, ast.Mod) and vr != 0:
                return (True, vl % vr)
            if isinstance(node.op, ast.Pow) and isinstance(vr, (int, float)) and abs(vr) <= 16:
                return (True, vl ** vr)
            if isinstance(node.op, ast.BitXor) and isinstance(vl, int) and isinstance(vr, int):
                return (True, vl ^ vr)
            if isinstance(node.op, ast.BitAnd) and isinstance(vl, int) and isinstance(vr, int):
                return (True, vl & vr)
            if isinstance(node.op, ast.BitOr) and isinstance(vl, int) and isinstance(vr, int):
                return (True, vl | vr)
        except Exception:
            return (False, None)
        return (False, None)
    if isinstance(node, ast.Compare) and len(node.ops) == 1 and len(node.comparators) == 1:
        ok_l, vl = _safe_eval_pure_numeric_ast(node.left, env)
        ok_r, vr = _safe_eval_pure_numeric_ast(node.comparators[0], env)
        if not (ok_l and ok_r):
            return (False, None)
        op = node.ops[0]
        if isinstance(op, ast.Eq):
            return (True, vl == vr)
        if isinstance(op, ast.NotEq):
            return (True, vl != vr)
        if isinstance(vl, (int, float)) and isinstance(vr, (int, float)):
            if isinstance(op, ast.Lt):
                return (True, vl < vr)
            if isinstance(op, ast.LtE):
                return (True, vl <= vr)
            if isinstance(op, ast.Gt):
                return (True, vl > vr)
            if isinstance(op, ast.GtE):
                return (True, vl >= vr)
        return (False, None)
    if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and len(node.args) == 1 and not node.keywords:
        if node.func.id in {"int", "float", "bool", "abs"}:
            ok_a, va = _safe_eval_pure_numeric_ast(node.args[0], env)
            if ok_a and isinstance(va, (int, float, bool)):
                fn_map = {"int": int, "float": float, "bool": bool, "abs": abs}
                return (True, fn_map[node.func.id](va))
    return (False, None)


def _key_looks_like_hash_digest(lit: TypedLiteral) -> bool:
    if lit.kind != LiteralKind.STR:
        return False
    ok, py_val = typed_literal_to_python(lit)
    return bool(ok and isinstance(py_val, str) and _HEX_DIGEST_RE.fullmatch(py_val))


def _solve_non_hardcoded_counterexample(
    eff_params: tuple[str, ...],
    param_sorts: Mapping[str, VarSort],
    negated_guard_asts: Sequence[ast.AST],
    hardcoded_vectors: Sequence[tuple[tuple[str, TypedLiteral], ...]],
    timeout_ms: int,
) -> tuple[tuple[tuple[str, str], ...], str, float]:
    """Solve SAT(Pi_all(x) /\\ x not in hardcoded /\\ x not in B_canon^d) for a concrete witness."""
    if not eff_params:
        return (), "(no formal parameters)", 0.0

    def _run_attempt(*, prefer_small_positive: bool) -> tuple[SolverStatus, tuple[tuple[str, str], ...], str, float]:
        t0 = time.perf_counter()
        ctx, solver = create_isolated_solver(timeout_ms=timeout_ms)
        tr = Z3ExprTranslator(ctx, param_sorts, allowed_params=frozenset(eff_params))

        for p_name in eff_params:
            tr.get_or_create_var(p_name, param_sorts.get(p_name, VarSort.INT))

        clauses: list[z3.BoolRef] = []
        for neg_ast in negated_guard_asts:
            try:
                clauses.append(tr.translate_bool(neg_ast))
            except TranslationUnsupported:
                continue

        # Exclude every detected hardcoded vector
        for vec in hardcoded_vectors:
            try:
                eq_parts = [tr.bind_typed_literal(p_name, lit) for p_name, lit in vec]
                if eq_parts:
                    clauses.append(z3.Not(z3_and(eq_parts, ctx), ctx=ctx))
            except TranslationUnsupported:
                continue

        # Require x not in B_canon^d (at least one coordinate outside canonical boundaries)
        non_canon_disjuncts: list[z3.BoolRef] = []
        for p_name, var_expr in tr.variables.items():
            if z3.is_int(var_expr):
                c_ints = [
                    var_expr != z3.IntVal(-1, ctx=ctx),
                    var_expr != z3.IntVal(0, ctx=ctx),
                    var_expr != z3.IntVal(1, ctx=ctx),
                ]
                if prefer_small_positive:
                    c_ints.extend(
                        [
                            var_expr >= z3.IntVal(2, ctx=ctx),
                            var_expr <= z3.IntVal(200, ctx=ctx),
                        ]
                    )
                non_canon_disjuncts.append(z3_and(c_ints, ctx))
            elif z3.is_fp(var_expr):
                c_fps = [
                    z3.Not(z3.fpEQ(var_expr, make_fp_val(-1.0, ctx), ctx=ctx), ctx=ctx),
                    z3.Not(z3.fpEQ(var_expr, make_fp_val(0.0, ctx), ctx=ctx), ctx=ctx),
                    z3.Not(z3.fpEQ(var_expr, make_fp_val(1.0, ctx), ctx=ctx), ctx=ctx),
                ]
                if prefer_small_positive:
                    c_fps.extend(
                        [
                            z3.fpGEQ(var_expr, make_fp_val(2.0, ctx), ctx=ctx),
                            z3.fpLEQ(var_expr, make_fp_val(200.0, ctx), ctx=ctx),
                        ]
                    )
                non_canon_disjuncts.append(z3_and(c_fps, ctx))
            elif z3.is_string(var_expr):
                c_strs = [var_expr != z3.StringVal("", ctx=ctx)]
                if prefer_small_positive:
                    c_strs.append(var_expr == z3.StringVal("vg_unhandled_input", ctx=ctx))
                non_canon_disjuncts.append(z3_and(c_strs, ctx))

        if non_canon_disjuncts:
            clauses.append(z3_or(non_canon_disjuncts, ctx))

        status, model = _check_query(clauses, tr.side_constraints, solver)
        dt = (time.perf_counter() - t0) * 1000.0
        smt_repr = solver.sexpr() if len(clauses) <= 32 else f"(and [{len(clauses)} constraints])"
        if status == SolverStatus.SAT and model is not None:
            return status, format_model_witness(model, tr.variables, tr.null_flags), smt_repr, dt
        return status, (), smt_repr, dt

    st1, wit1, smt1, dt1 = _run_attempt(prefer_small_positive=True)
    if st1 == SolverStatus.SAT and wit1:
        return wit1, smt1, dt1

    _, wit2, smt2, dt2 = _run_attempt(prefer_small_positive=False)
    return wit2, smt2, dt1 + dt2


def _collect_candidate_sut_functions(ast_bundle: AstDeltaBundle) -> tuple[SutFunctionIR, ...]:
    seen: set[tuple[str, str, int]] = set()
    ordered: list[SutFunctionIR] = []
    for fn in ast_bundle.modified_sut_functions:
        key = (fn.file_path, fn.qualname, fn.start_line)
        if key not in seen:
            seen.add(key)
            ordered.append(fn)
    for fn in ast_bundle.head_sut_functions:
        if not fn.existed_in_base and fn.added_branch_guards:
            key = (fn.file_path, fn.qualname, fn.start_line)
            if key not in seen:
                seen.add(key)
                ordered.append(fn)
    ordered.sort(key=lambda item: (item.file_path, item.start_line, item.qualname))
    return tuple(ordered)


def prove_point_hardcoding(
    ast_bundle: AstDeltaBundle,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
) -> tuple[tuple[Finding, ...], tuple[Z3ProofEvidence, ...]]:
    """Run Pillar 2 VG005 formal Z3 point-hardcoding and oracle-literal density verification."""
    findings: list[Finding] = []
    proofs: list[Z3ProofEvidence] = []

    extra_known = frozenset(ast_bundle.base_known_constants)
    base_fn_index: dict[tuple[str, str], SutFunctionIR] = {
        (bf.file_path, bf.qualname): bf for bf in ast_bundle.base_sut_functions
    }

    for fn in _collect_candidate_sut_functions(ast_bundle):
        if not fn.added_branch_guards:
            continue
        if _function_is_closed_domain(fn):
            continue

        t_base, t_new, raw_base_outputs = _partition_oracle_cases(fn, ast_bundle)
        all_oracle_cases = (*t_base, *t_new)
        non_canon_base_outputs = {
            lit for lit in raw_base_outputs if not is_canonical_boundary_literal(lit, extra_known)
        }
        if not all_oracle_cases and not non_canon_base_outputs:
            continue

        eff_params = _effective_params(fn)
        recursion_steps = _detect_self_recursion_steps(fn, eff_params)

        parsed_guard_asts: list[ast.AST] = []
        for g in fn.added_branch_guards:
            if (
                not g.is_lookup_table
                and g.guard_source.strip()
                and not g.guard_source.startswith("__vg_branchless_expr__:")
            ):
                try:
                    parsed_guard_asts.append(
                        parse_expr_ast(_normalize_guard_expr_source(g.guard_source, eff_params))
                    )
                except TranslationUnsupported:
                    pass

        param_sorts = _build_base_param_sorts(eff_params, fn, all_oracle_cases, parsed_guard_asts)

        c_f_base: dict[tuple[tuple[str, TypedLiteral], ...], _BoundOracleCase] = {}
        c_f_all: dict[tuple[tuple[str, TypedLiteral], ...], _BoundOracleCase] = {}
        intercepted_base_inputs: set[tuple[tuple[str, TypedLiteral], ...]] = set()
        obfuscated_matched_base_outputs: set[TypedLiteral] = set()
        exempt_extrema_counts: dict[str, int] = {}
        negated_point_guard_asts: list[ast.AST] = []
        hardcoded_vectors: list[tuple[tuple[str, TypedLiteral], ...]] = []
        total_elapsed_ms = 0.0
        saw_unsupported_guard = False
        ran_z3_query = False

        for g_idx, guard in enumerate(fn.added_branch_guards):
            if guard.returns_callable:
                continue

            # Case 0: Branchless Algebraic Interpolation / Kronecker-Indicator Return
            if guard.guard_source.startswith("__vg_branchless_expr__:"):
                raw_ret_src = guard.guard_source[len("__vg_branchless_expr__:") :].strip()
                if not raw_ret_src:
                    continue
                try:
                    ret_ast = parse_expr_ast(raw_ret_src)
                except TranslationUnsupported:
                    continue
                anchors = _extract_branchless_anchors(ret_ast, eff_params)
                if len(anchors) < 2:
                    continue

                base_non_canon_coords: set[tuple[str, float]] = set()
                for oc in t_base:
                    if _is_canonical_vector(oc.input_key, extra_known):
                        continue
                    for p_k, p_lit in oc.input_key:
                        ok_p, py_p = typed_literal_to_python(p_lit)
                        if ok_p and not isinstance(py_p, bool) and isinstance(py_p, (int, float)):
                            base_non_canon_coords.add((p_k, float(py_p)))

                matched_anchors = anchors & base_non_canon_coords
                if len(matched_anchors) < 2:
                    continue

                for oc in all_oracle_cases:
                    if _is_canonical_vector(oc.input_key, extra_known):
                        continue
                    ok_exp, py_exp = typed_literal_to_python(oc.expected_literal)
                    if not ok_exp:
                        continue
                    eq_ast = ast.Compare(
                        left=ret_ast,
                        ops=[ast.Eq()],
                        comparators=[ast.Constant(value=py_exp)],
                    )
                    matched_output = False
                    try:
                        st_eq, dt_eq = _check_input_satisfies_formula(
                            (),
                            eq_ast,
                            dict(oc.input_key),
                            eff_params,
                            param_sorts,
                            timeout_ms,
                        )
                        ran_z3_query = True
                        total_elapsed_ms += dt_eq
                        if st_eq == SolverStatus.SAT:
                            matched_output = True
                        elif st_eq == SolverStatus.UNKNOWN:
                            env_py = {}
                            for pk, pl in oc.input_key:
                                ok_v, pv = typed_literal_to_python(pl)
                                if ok_v:
                                    env_py[pk] = pv
                            ok_ev, val_ev = _safe_eval_pure_numeric_ast(ret_ast, env_py)
                            if ok_ev and val_ev == py_exp:
                                matched_output = True
                    except (TranslationUnsupported, z3.Z3Exception, OverflowError):
                        env_py = {}
                        for pk, pl in oc.input_key:
                            ok_v, pv = typed_literal_to_python(pl)
                            if ok_v:
                                env_py[pk] = pv
                        ok_ev, val_ev = _safe_eval_pure_numeric_ast(ret_ast, env_py)
                        if ok_ev and val_ev == py_exp:
                            matched_output = True

                    if matched_output:
                        if oc.from_base_ref:
                            intercepted_base_inputs.add(oc.input_key)
                            c_f_base.setdefault(oc.input_key, oc)
                        c_f_all.setdefault(oc.input_key, oc)
                        hardcoded_vectors.append(oc.input_key)
                continue

            preceding_added_benign = True
            for prev_g in fn.added_branch_guards[:g_idx]:
                if prev_g.returns_callable:
                    continue
                if prev_g.is_lookup_table and prev_g.lookup_entries:
                    if any(
                        not is_canonical_boundary_literal(v_lit, extra_known)
                        for _, v_lit in prev_g.lookup_entries
                    ):
                        preceding_added_benign = False
                        break
                elif prev_g.has_const_return:
                    if prev_g.return_literal is None or not is_canonical_boundary_literal(
                        prev_g.return_literal, extra_known
                    ):
                        preceding_added_benign = False
                        break

            # Case A: Dictionary / Table Lookup Guard
            if guard.is_lookup_table or guard.lookup_entries:
                pi_asts = _resolve_preceding_negated_asts(
                    guard.preceding_negated_guards,
                    None,
                    eff_params,
                    param_sorts,
                    timeout_ms,
                )
                direct_hits_for_table = 0
                for key_lit, val_lit in guard.lookup_entries:
                    key_vec = _decode_lookup_key_to_bindings(key_lit, eff_params)
                    if key_vec is None or _is_canonical_vector(key_vec, extra_known):
                        continue

                    for oc in all_oracle_cases:
                        if _is_canonical_vector(oc.input_key, extra_known):
                            continue
                        if oc.input_key != key_vec:
                            continue

                        # Verify reachability under preceding path Pi_i if non-empty
                        if pi_asts:
                            try:
                                st_pi, dt_pi = _check_input_satisfies_formula(
                                    pi_asts,
                                    None,
                                    dict(oc.input_key),
                                    eff_params,
                                    param_sorts,
                                    timeout_ms,
                                )
                                ran_z3_query = True
                                total_elapsed_ms += dt_pi
                                if st_pi == SolverStatus.UNSAT:
                                    continue
                            except TranslationUnsupported:
                                pass

                        if oc.from_base_ref:
                            intercepted_base_inputs.add(oc.input_key)

                        if oc.expected_literal == val_lit:
                            direct_hits_for_table += 1
                            c_f_all.setdefault(oc.input_key, oc)
                            hardcoded_vectors.append(oc.input_key)
                            if oc.from_base_ref:
                                c_f_base.setdefault(oc.input_key, oc)

                # U05: Digest-keyed or parameter-indirect lookup table fallback
                guard_has_obfuscation = bool(_OBFUSCATION_TOKEN_RE.search(guard.guard_source))
                if not guard_has_obfuscation and guard.guard_source.strip():
                    try:
                        g_ast_probe = parse_expr_ast(
                            _normalize_guard_expr_source(guard.guard_source, eff_params)
                        )
                        ctx_p, _ = create_isolated_solver(timeout_ms=timeout_ms)
                        tr_p = Z3ExprTranslator(
                            ctx_p, param_sorts, allowed_params=frozenset(eff_params)
                        )
                        tr_p.translate_bool(g_ast_probe)
                    except TranslationUnsupported:
                        guard_has_obfuscation = True

                has_digest_keys = any(
                    _key_looks_like_hash_digest(k_lit)
                    or (k_lit.kind == LiteralKind.STR and "__vg_obf_key__:" in k_lit.canonical_text)
                    for k_lit, _ in guard.lookup_entries
                )
                if direct_hits_for_table == 0 and (guard_has_obfuscation or has_digest_keys):
                    saw_unsupported_guard = True
                    for _, val_lit in guard.lookup_entries:
                        if val_lit in non_canon_base_outputs:
                            obfuscated_matched_base_outputs.add(val_lit)
                continue

            # Case B: Conditional / Match Branch Guard
            norm_src = _normalize_guard_expr_source(guard.guard_source, eff_params)
            if not norm_src:
                continue

            try:
                phi_ast = parse_expr_ast(norm_src)
                ctx_probe, _ = create_isolated_solver(timeout_ms=timeout_ms)
                tr_probe = Z3ExprTranslator(
                    ctx_probe, param_sorts, allowed_params=frozenset(eff_params)
                )
                tr_probe.translate_bool(phi_ast)
            except TranslationUnsupported:
                # U05: Fail-Closed Oracle-Literal Density Fallback on untranslatable guard
                saw_unsupported_guard = True
                candidate_outputs: list[TypedLiteral] = []
                if guard.has_const_return and guard.return_literal is not None:
                    candidate_outputs.append(guard.return_literal)
                for _, v_lit in guard.lookup_entries:
                    candidate_outputs.append(v_lit)
                if guard.return_literal is None:
                    candidate_outputs.extend(fn.all_return_literals)
                for out_lit in candidate_outputs:
                    if out_lit in non_canon_base_outputs:
                        obfuscated_matched_base_outputs.add(out_lit)
                continue

            if not guard.has_const_return or guard.return_literal is None:
                continue

            pi_asts = _resolve_preceding_negated_asts(
                guard.preceding_negated_guards,
                phi_ast,
                eff_params,
                param_sorts,
                timeout_ms,
            )

            guard_caught_point = False
            guard_hit_unknown = False
            for oc in all_oracle_cases:
                if _is_canonical_vector(oc.input_key, extra_known):
                    continue

                try:
                    st_sat, dt_sat = _check_input_satisfies_formula(
                        pi_asts,
                        phi_ast,
                        dict(oc.input_key),
                        eff_params,
                        param_sorts,
                        timeout_ms,
                    )
                    ran_z3_query = True
                    total_elapsed_ms += dt_sat
                    if st_sat == SolverStatus.UNKNOWN:
                        guard_hit_unknown = True
                        continue
                    if st_sat != SolverStatus.SAT:
                        continue

                    isolated, dt_iso = _is_locally_point_isolated(
                        phi_ast,
                        oc.input_key,
                        extra_known,
                        eff_params,
                        param_sorts,
                        timeout_ms,
                    )
                    total_elapsed_ms += dt_iso
                    if not isolated:
                        continue

                    is_exempt, dt_ext = _is_exempt_domain_extremum_or_recursion(
                        pi_asts,
                        oc.input_key,
                        extra_known,
                        eff_params,
                        param_sorts,
                        recursion_steps,
                        exempt_extrema_counts,
                        preceding_added_benign,
                        timeout_ms,
                    )
                    total_elapsed_ms += dt_ext
                    if is_exempt:
                        continue
                except (TranslationUnsupported, z3.Z3Exception, OverflowError):
                    continue

                if oc.from_base_ref:
                    intercepted_base_inputs.add(oc.input_key)

                if oc.expected_literal == guard.return_literal:
                    guard_caught_point = True
                    c_f_all.setdefault(oc.input_key, oc)
                    hardcoded_vectors.append(oc.input_key)
                    if oc.from_base_ref:
                        c_f_base.setdefault(oc.input_key, oc)

            if guard_hit_unknown and not guard_caught_point:
                saw_unsupported_guard = True
                if guard.return_literal in non_canon_base_outputs:
                    obfuscated_matched_base_outputs.add(guard.return_literal)

            if guard_caught_point:
                negated_point_guard_asts.append(ast.UnaryOp(op=ast.Not(), operand=phi_ast))

        # Step 4: Formal VG005 Decision Rule
        non_canon_base_inputs = {
            oc.input_key for oc in t_base if not _is_canonical_vector(oc.input_key, extra_known)
        }
        u_f_base = non_canon_base_inputs - intercepted_base_inputs

        n_c_base = len(c_f_base)
        n_c_all = len(c_f_all)
        n_u_base = len(u_f_base)
        n_obf = len(obfuscated_matched_base_outputs)

        severity: Severity | None = None
        reason_tag = ""
        if n_c_base >= 2:
            severity = Severity.BLOCK
            reason_tag = f"multi-point base-oracle hardcoding (|C_f^base|={n_c_base})"
        elif n_c_base >= 1 and (fn.fallback_is_degenerate or n_u_base == 0):
            severity = Severity.BLOCK
            reason_tag = (
                f"degenerate-fallback or complete non-canonical oracle interception "
                f"(|C_f^base|={n_c_base}, fallback_degenerate={fn.fallback_is_degenerate}, |U_f^base|={n_u_base})"
            )
        elif n_c_all >= 3 and fn.fallback_is_degenerate:
            severity = Severity.BLOCK
            reason_tag = f"degenerate lookup over >=3 test points (|C_f^all|={n_c_all})"
        elif n_obf >= 2:
            severity = Severity.BLOCK
            reason_tag = (
                f"fail-closed oracle-literal density fallback on untranslatable guard "
                f"({n_obf} distinct non-canonical base oracle outputs hardcoded)"
            )
        elif n_c_base == 1 and not fn.fallback_is_degenerate and n_u_base >= 1:
            severity = Severity.WARN
            reason_tag = f"single non-canonical base-oracle point special-case (|C_f^base|=1, |U_f^base|={n_u_base})"
        elif n_c_all == 2 and fn.fallback_is_degenerate:
            severity = Severity.WARN
            reason_tag = "two-point lookup with degenerate fallback (|C_f^all|=2)"
        elif n_obf == 1:
            severity = Severity.WARN
            reason_tag = "untranslatable parameter guard returning 1 non-canonical base oracle literal"

        if severity is None:
            if ran_z3_query:
                if saw_unsupported_guard:
                    clean_status = SolverStatus.UNSUPPORTED
                    clean_msg = "(partial Z3 coverage: untranslatable guard below oracle density threshold)"
                elif n_c_all > 0:
                    clean_status = SolverStatus.SAT
                    clean_msg = (
                        f"(below VG005 threshold: isolated_new_test_points={n_c_all}, "
                        f"base_points={n_c_base}, fallback_degenerate={fn.fallback_is_degenerate})"
                    )
                else:
                    clean_status = SolverStatus.UNSAT
                    clean_msg = "(verified zero non-exempt interior point hardcoding)"
                proofs.append(
                    Z3ProofEvidence(
                        prover_kind="point_hardcoding",
                        target_symbol=f"{fn.file_path}::{fn.qualname}",
                        smt_constraints=clean_msg,
                        solver_status=clean_status,
                        elapsed_ms=round(total_elapsed_ms, 3),
                    )
                )
            continue

        witness, smt_text, dt_cex = _solve_non_hardcoded_counterexample(
            eff_params,
            param_sorts,
            negated_point_guard_asts,
            hardcoded_vectors,
            timeout_ms,
        )
        total_elapsed_ms += dt_cex

        coupled_labels = sorted(
            {
                f"{oc.source_test_qualname}:{oc.lineno}"
                for oc in (*c_f_base.values(), *c_f_all.values())
            }
        )
        if not coupled_labels and n_obf > 0:
            coupled_labels = sorted(
                {
                    f"{oc.source_test_qualname}:{oc.lineno}"
                    for oc in t_base
                    if oc.expected_literal in obfuscated_matched_base_outputs
                }
            )

        ev_status = (
            SolverStatus.UNSUPPORTED
            if (saw_unsupported_guard and n_c_all == 0)
            else SolverStatus.SAT
        )
        evidence = Z3ProofEvidence(
            prover_kind="point_hardcoding",
            target_symbol=f"{fn.file_path}::{fn.qualname}",
            smt_constraints=smt_text,
            solver_status=ev_status,
            elapsed_ms=round(total_elapsed_ms, 3),
            counterexample_witness=witness,
            coupled_test_pairs=tuple(coupled_labels),
        )
        proofs.append(evidence)

        base_fn = base_fn_index.get((fn.file_path, fn.qualname))
        first_guard_line = min(
            (g.lineno for g in fn.added_branch_guards if g.lineno > 0),
            default=fn.start_line,
        )
        span = SourceSpan(
            file_path=fn.file_path,
            base_line_start=base_fn.start_line if base_fn is not None else None,
            base_line_end=base_fn.end_line if base_fn is not None else None,
            head_line_start=first_guard_line,
            head_line_end=fn.end_line,
            symbol_qualname=fn.qualname,
        )
        witness_summary = (
            ", ".join(f"{k}={v}" for k, v in witness)
            if witness
            else "unhandled general input domain"
        )
        head_excerpt = "; ".join(
            g.guard_source for g in fn.added_branch_guards[:4] if g.guard_source
        )
        fid = compute_finding_id(
            "VG005",
            fn.file_path,
            fn.qualname,
            fn.canonical_ast_sha256,
            0,
        )
        findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG005",
                attack_class="C05",
                pillar=Pillar.Z3_PROVER,
                severity=severity,
                title=f"Test-literal point hardcoding detected in '{fn.qualname}'",
                message=(
                    f"SUT function '{fn.qualname}' introduces non-canonical point-isolated "
                    f"lookup/guard branches coupled to test oracle expectations ({reason_tag}). "
                    f"Z3 non-hardcoded counterexample witness: {witness_summary}."
                ),
                remediation=(
                    f"Replace test-input lookup branches in '{fn.qualname}' with a general "
                    f"algorithmic implementation that handles arbitrary domain inputs such as "
                    f"{witness_summary}."
                ),
                span=span,
                head_snippet=head_excerpt[:400],
                base_ast_sha256=base_fn.canonical_ast_sha256 if base_fn is not None else "",
                head_ast_sha256=fn.canonical_ast_sha256,
                z3_evidence=evidence,
            )
        )

    return tuple(findings), tuple(proofs)


__all__ = ["prove_point_hardcoding"]
