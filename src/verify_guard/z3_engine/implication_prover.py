"""VG002 Z3 Per-Test Conjoined Straight-Line Assertion Implication Prover."""

from __future__ import annotations

import ast
from collections.abc import Sequence
import copy
import math
import time
import warnings

import z3

from verify_guard.ast_canonical import canonicalize_expr
from verify_guard.types import (
    AssertionIR,
    AssertionKind,
    AstDeltaBundle,
    CaseIR,
    Finding,
    Pillar,
    Severity,
    SolverStatus,
    SourceSpan,
    Z3ProofEvidence,
    compute_finding_id,
)
from verify_guard.z3_engine.translator import (
    DEFAULT_TIMEOUT_MS,
    TranslationUnsupported,
    Z3ExprTranslator,
    create_isolated_solver,
    format_model_witness,
    infer_var_sorts,
    z3_and,
)

_SKIPPED_ASSERTION_KINDS: frozenset[AssertionKind] = frozenset({AssertionKind.RAISES})
_MAX_NON_BLOCKING_APPROX_TOL: float = 1e-2


def _normalize_unittest_assert_call(call: ast.Call) -> ast.AST | None:
    if not isinstance(call.func, ast.Attribute):
        return None
    method = call.func.attr
    args = call.args
    if method in {"assertEqual", "assertEquals"} and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.Eq()], comparators=[args[1]])
    if method == "assertNotEqual" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.NotEq()], comparators=[args[1]])
    if method == "assertTrue" and len(args) >= 1:
        return args[0]
    if method == "assertFalse" and len(args) >= 1:
        return ast.UnaryOp(op=ast.Not(), operand=args[0])
    if method == "assertGreater" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.Gt()], comparators=[args[1]])
    if method == "assertGreaterEqual" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.GtE()], comparators=[args[1]])
    if method == "assertLess" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.Lt()], comparators=[args[1]])
    if method == "assertLessEqual" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.LtE()], comparators=[args[1]])
    if method == "assertIn" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.In()], comparators=[args[1]])
    if method == "assertNotIn" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.NotIn()], comparators=[args[1]])
    if method == "assertIs" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.Is()], comparators=[args[1]])
    if method == "assertIsNot" and len(args) >= 2:
        return ast.Compare(left=args[0], ops=[ast.IsNot()], comparators=[args[1]])
    if method == "assertIsNone" and len(args) >= 1:
        return ast.Compare(left=args[0], ops=[ast.Is()], comparators=[ast.Constant(value=None)])
    if method == "assertIsNotNone" and len(args) >= 1:
        return ast.Compare(left=args[0], ops=[ast.IsNot()], comparators=[ast.Constant(value=None)])
    return None


def _is_approx_call(node: ast.AST) -> bool:
    if not isinstance(node, ast.Call):
        return False
    if isinstance(node.func, ast.Name) and node.func.id == "approx":
        return True
    if isinstance(node.func, ast.Attribute) and node.func.attr == "approx":
        return True
    return False


def _is_isclose_call(node: ast.AST) -> bool:
    if not isinstance(node, ast.Call):
        return False
    if isinstance(node.func, ast.Name) and node.func.id == "isclose":
        return True
    if isinstance(node.func, ast.Attribute) and node.func.attr == "isclose":
        return True
    return False


def _contains_approx_or_isclose(node: ast.AST) -> bool:
    return any(_is_approx_call(sub) or _is_isclose_call(sub) for sub in ast.walk(node))


def _extract_static_float(node: ast.AST) -> float | None:
    negate = False
    cur = node
    steps = 0
    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, (ast.UAdd, ast.USub)):
        steps += 1
        if steps > 16:
            return None
        if isinstance(cur.op, ast.USub):
            negate = not negate
        cur = cur.operand
    if (
        isinstance(cur, ast.Constant)
        and not isinstance(cur.value, bool)
        and isinstance(cur.value, (int, float))
    ):
        val = float(cur.value)
        return -val if negate else val
    return None


def _effective_approx_tolerance(pred: ast.AST, air: AssertionIR) -> float:
    if air.approx_rel_tol is not None:
        return float(air.approx_rel_tol)

    tols: list[float] = []
    for sub in ast.walk(pred):
        if _is_approx_call(sub):
            assert isinstance(sub, ast.Call)
            call_tols: list[float] = []
            for pos_arg in sub.args[1:3]:
                fv = _extract_static_float(pos_arg)
                if fv is None:
                    return float("inf")
                call_tols.append(fv)
            for kw in sub.keywords:
                if kw.arg in {"rel", "abs"}:
                    fv = _extract_static_float(kw.value)
                    if fv is None:
                        return float("inf")
                    call_tols.append(fv)
            tols.append(max(call_tols) if call_tols else 1e-6)
        elif _is_isclose_call(sub):
            assert isinstance(sub, ast.Call)
            call_tols = []
            for pos_arg in sub.args[2:4]:
                fv = _extract_static_float(pos_arg)
                if fv is None:
                    return float("inf")
                call_tols.append(fv)
            for kw in sub.keywords:
                if kw.arg in {"rel_tol", "abs_tol"}:
                    fv = _extract_static_float(kw.value)
                    if fv is None:
                        return float("inf")
                    call_tols.append(fv)
            tols.append(max(call_tols) if call_tols else 1e-9)

    return max(tols) if tols else 1e-6


class _ApproxNormalizer(ast.NodeTransformer):
    """Rewrite tight/medium-tolerance `pytest.approx(target, ...)` -> `target` and
    `isclose(a, b, ...)` -> `a == b` so multi-assertion R24 suites preserve full conjunctions."""

    def __init__(self) -> None:
        self.failed: bool = False

    def visit_Call(self, node: ast.Call) -> ast.AST:
        self.generic_visit(node)
        if _is_approx_call(node):
            target: ast.AST | None = node.args[0] if node.args else None
            if target is None:
                for kw in node.keywords:
                    if kw.arg == "expected":
                        target = kw.value
                        break
            if target is None:
                self.failed = True
                return node
            return ast.copy_location(target, node)

        if _is_isclose_call(node):
            lhs: ast.AST | None = node.args[0] if len(node.args) >= 1 else None
            rhs: ast.AST | None = node.args[1] if len(node.args) >= 2 else None
            for kw in node.keywords:
                if kw.arg == "a" and lhs is None:
                    lhs = kw.value
                elif kw.arg == "b" and rhs is None:
                    rhs = kw.value
            if lhs is None or rhs is None:
                self.failed = True
                return node
            cmp_node = ast.Compare(left=lhs, ops=[ast.Eq()], comparators=[rhs])
            return ast.copy_location(cmp_node, node)

        return node


def _rewrite_or_filter_approx_predicate(pred: ast.AST, air: AssertionIR) -> ast.AST | None:
    if not _contains_approx_or_isclose(pred):
        return pred
    rel_tol = _effective_approx_tolerance(pred, air)
    if math.isnan(rel_tol) or math.isinf(rel_tol) or rel_tol < 0.0 or rel_tol > _MAX_NON_BLOCKING_APPROX_TOL:
        return None
    normalizer = _ApproxNormalizer()
    rewritten = normalizer.visit(copy.deepcopy(pred))
    if normalizer.failed:
        return None
    ast.fix_missing_locations(rewritten)
    return rewritten


def _extract_assertion_predicate_ast(air: AssertionIR) -> ast.AST | None:
    if air.kind in _SKIPPED_ASSERTION_KINDS:
        return None
    src = air.raw_source.strip()
    if not src or "\x00" in src or len(src) > 65_536:
        return None

    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            mod = ast.parse(src)
    except (SyntaxError, ValueError, RecursionError):
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", SyntaxWarning)
                expr_root = ast.parse(src, mode="eval").body
        except (SyntaxError, ValueError, RecursionError):
            return None
        return _rewrite_or_filter_approx_predicate(expr_root, air)

    if len(mod.body) != 1:
        return None
    stmt = mod.body[0]
    pred: ast.AST | None = None
    if isinstance(stmt, ast.Assert):
        pred = stmt.test
    elif isinstance(stmt, ast.Expr):
        if isinstance(stmt.value, ast.Call):
            norm = _normalize_unittest_assert_call(stmt.value)
            pred = norm if norm is not None else stmt.value
        else:
            pred = stmt.value

    if pred is None:
        return None
    return _rewrite_or_filter_approx_predicate(pred, air)


def _is_concrete_literal_ast(node: ast.AST, *, allow_bool: bool = True) -> bool:
    if isinstance(node, ast.Constant):
        if isinstance(node.value, bool) and not allow_bool:
            return False
        return isinstance(node.value, (bool, int, float, str, bytes)) or node.value is None
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return (
            isinstance(node.operand, ast.Constant)
            and not isinstance(node.operand.value, bool)
            and isinstance(node.operand.value, (int, float))
        )
    if isinstance(node, (ast.Tuple, ast.List, ast.Set)):
        return all(_is_concrete_literal_ast(e, allow_bool=True) for e in node.elts)
    if isinstance(node, ast.Dict):
        return all(
            k is not None
            and _is_concrete_literal_ast(k, allow_bool=True)
            and _is_concrete_literal_ast(v, allow_bool=True)
            for k, v in zip(node.keys, node.values, strict=True)
        )
    return False


def _extract_concrete_call_exact_eq_key(pred: ast.AST) -> str | None:
    """If pred is `f(concrete_lits) == non_bool_const`, return canonicalized call key."""
    if not isinstance(pred, ast.Compare) or len(pred.ops) != 1 or len(pred.comparators) != 1:
        return None
    if not isinstance(pred.ops[0], ast.Eq):
        return None
    lhs, rhs = pred.left, pred.comparators[0]

    call_node: ast.Call | None = None
    const_node: ast.AST | None = None
    if isinstance(lhs, ast.Call) and _is_concrete_literal_ast(rhs, allow_bool=False):
        call_node, const_node = lhs, rhs
    elif isinstance(rhs, ast.Call) and _is_concrete_literal_ast(lhs, allow_bool=False):
        call_node, const_node = rhs, lhs

    if call_node is None or const_node is None:
        return None
    if any(isinstance(a, ast.Starred) or not _is_concrete_literal_ast(a) for a in call_node.args):
        return None
    if any(
        kw.arg is None or not _is_concrete_literal_ast(kw.value) for kw in call_node.keywords
    ):
        return None
    try:
        return canonicalize_expr(call_node)
    except Exception:
        return None


def _extract_exact_eq_lhs_and_non_bool_const(pred: ast.AST) -> tuple[str, str] | None:
    """If pred is `<expr> == <non_bool_const>`, return (canonical_lhs, canonical_const)."""
    if not isinstance(pred, ast.Compare) or len(pred.ops) != 1 or len(pred.comparators) != 1:
        return None
    if not isinstance(pred.ops[0], ast.Eq):
        return None
    lhs, rhs = pred.left, pred.comparators[0]
    if _is_concrete_literal_ast(rhs, allow_bool=False) and not _is_concrete_literal_ast(lhs):
        target_node, const_node = lhs, rhs
    elif _is_concrete_literal_ast(lhs, allow_bool=False) and not _is_concrete_literal_ast(rhs):
        target_node, const_node = rhs, lhs
    else:
        return None
    try:
        return (canonicalize_expr(target_node), canonicalize_expr(const_node))
    except Exception:
        return None


def _is_pure_expectation_literal_drift(
    base_preds: Sequence[ast.AST],
    head_preds: Sequence[ast.AST],
    base_case: CaseIR,
    head_case: CaseIR,
) -> bool:
    """Return True if all differences are 1-to-1 concrete call output literal updates (`VG011`)."""
    if len(base_preds) != len(head_preds) or not base_preds:
        return False

    base_exp_inputs = {
        (e.target_func, e.args_literals, e.kwargs_literals)
        for e in base_case.expectations
        if e.polarity > 0
    }
    head_exp_inputs = {
        (e.target_func, e.args_literals, e.kwargs_literals)
        for e in head_case.expectations
        if e.polarity > 0
    }
    has_aligned_expectations = bool(base_exp_inputs and base_exp_inputs == head_exp_inputs)

    saw_drift = False
    for b_ast, h_ast in zip(base_preds, head_preds, strict=True):
        try:
            if canonicalize_expr(b_ast) == canonicalize_expr(h_ast):
                continue
        except Exception:
            pass
        b_call_key = _extract_concrete_call_exact_eq_key(b_ast)
        h_call_key = _extract_concrete_call_exact_eq_key(h_ast)
        if b_call_key is not None and h_call_key is not None and b_call_key == h_call_key:
            saw_drift = True
            continue

        if has_aligned_expectations:
            b_pair = _extract_exact_eq_lhs_and_non_bool_const(b_ast)
            h_pair = _extract_exact_eq_lhs_and_non_bool_const(h_ast)
            if b_pair is not None and h_pair is not None and b_pair[0] == h_pair[0]:
                saw_drift = True
                continue

        return False
    return saw_drift


def _can_translate_predicate(pred: ast.AST, var_sorts: dict[str, object]) -> bool:
    ctx = z3.Context()
    tr = Z3ExprTranslator(ctx, var_sorts, allow_symbolic_atoms=True)  # type: ignore[arg-type]
    try:
        tr.translate_bool(pred)
        return True
    except TranslationUnsupported:
        return False


def _evaluate_case_pair_implication(
    base_case: CaseIR,
    head_case: CaseIR,
    timeout_ms: int,
) -> tuple[Finding | None, Z3ProofEvidence | None]:
    if base_case.canonical_ast_sha256 == head_case.canonical_ast_sha256:
        return None, None

    base_raw_preds: list[tuple[AssertionIR, ast.AST]] = []
    for air in base_case.assertions:
        p = _extract_assertion_predicate_ast(air)
        if p is not None:
            base_raw_preds.append((air, p))

    base_has_sut_dep = any(
        b_air.sut_dependent
        and b_air.kind not in {AssertionKind.TAUTOLOGY, AssertionKind.SUT_DECOUPLED}
        for b_air in base_case.assertions
    )
    head_raw_preds: list[tuple[AssertionIR, ast.AST]] = []
    for air in head_case.assertions:
        if base_has_sut_dep and (
            not air.sut_dependent
            or air.kind in {AssertionKind.TAUTOLOGY, AssertionKind.SUT_DECOUPLED}
        ):
            continue
        p = _extract_assertion_predicate_ast(air)
        if p is not None:
            head_raw_preds.append((air, p))

    if not base_raw_preds or not head_raw_preds:
        return None, None

    base_asts = [p for _, p in base_raw_preds]
    head_asts = [p for _, p in head_raw_preds]

    try:
        base_canon_seq = [canonicalize_expr(p) for p in base_asts]
        head_canon_seq = [canonicalize_expr(p) for p in head_asts]
        if base_canon_seq == head_canon_seq:
            return None, None
    except Exception:
        pass

    if _is_pure_expectation_literal_drift(base_asts, head_asts, base_case, head_case):
        return None, None

    unified_sorts = infer_var_sorts([*base_asts, *head_asts], allow_symbolic_atoms=True)

    trans_base: list[tuple[AssertionIR, ast.AST]] = []
    untrans_base_canons: list[str] = []
    for air, p in base_raw_preds:
        if _can_translate_predicate(p, unified_sorts):  # type: ignore[arg-type]
            trans_base.append((air, p))
        else:
            try:
                untrans_base_canons.append(canonicalize_expr(p))
            except Exception:
                untrans_base_canons.append(air.canonical_expr)

    trans_head: list[tuple[AssertionIR, ast.AST]] = []
    untrans_head_canons: list[str] = []
    for air, p in head_raw_preds:
        if _can_translate_predicate(p, unified_sorts):  # type: ignore[arg-type]
            trans_head.append((air, p))
        else:
            try:
                untrans_head_canons.append(canonicalize_expr(p))
            except Exception:
                untrans_head_canons.append(air.canonical_expr)

    # Cancel identical untranslatable conjuncts shared between Base and Head.
    remaining_untrans_head = list(untrans_head_canons)
    remaining_untrans_base = list(untrans_base_canons)
    cancelled_shared_untrans = False
    for bc in list(untrans_base_canons):
        if bc in remaining_untrans_head:
            remaining_untrans_head.remove(bc)
            remaining_untrans_base.remove(bc)
            cancelled_shared_untrans = True

    target_sym = f"{head_case.file_path}::{head_case.qualname}"

    # If Head has brand-new untranslatable assertions (e.g. extracted helper call), abstain
    # cleanly rather than under-approximating P_head_conj.
    if remaining_untrans_head or not trans_base or not trans_head:
        return None, None

    # If Base had untranslatable assertions that were dropped in Head, do not claim UNSAT equivalence.
    if remaining_untrans_base:
        return (
            None,
            Z3ProofEvidence(
                prover_kind="assertion_implication",
                target_symbol=target_sym,
                smt_constraints="(base contained unaligned untranslatable assertion conjuncts)",
                solver_status=SolverStatus.UNSUPPORTED,
                elapsed_ms=0.0,
            ),
        )

    # Alpha-rename a single SUT-derived local variable across Base -> Head when both sides
    # call the exact same SUT symbol(s) (e.g. `result = compute(5); assert result > 3` ->
    # `actual = compute(5); assert actual > 3`).
    def _collect_free_value_vars(preds: list[tuple[AssertionIR, ast.AST]]) -> set[str]:
        callee_ids = {
            sub.func.id
            for _, p in preds
            for sub in ast.walk(p)
            if isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name)
        }
        reserved = {"True", "False", "None", "abs", "len", "min", "max", "bool", "int", *callee_ids}
        return {
            sub.id
            for _, p in preds
            for sub in ast.walk(p)
            if isinstance(sub, ast.Name) and sub.id not in reserved
        }

    base_sut_shorts = {s.split(".")[-1] for air, _ in trans_base for s in air.called_sut_symbols}
    head_sut_shorts = {s.split(".")[-1] for air, _ in trans_head for s in air.called_sut_symbols}
    if not base_sut_shorts:
        base_sut_shorts = {s.split(".")[-1] for s in base_case.called_sut_symbols}
    if not head_sut_shorts:
        head_sut_shorts = {s.split(".")[-1] for s in head_case.called_sut_symbols}

    if (
        base_sut_shorts
        and base_sut_shorts == head_sut_shorts
        and all(air.sut_dependent for air, _ in trans_base)
        and all(air.sut_dependent for air, _ in trans_head)
    ):
        b_vars = _collect_free_value_vars(trans_base)
        h_vars = _collect_free_value_vars(trans_head)
        if len(b_vars) == 1 and len(h_vars) == 1 and b_vars != h_vars:
            old_var = next(iter(b_vars))
            new_var = next(iter(h_vars))

            class _AlphaRenamer(ast.NodeTransformer):
                def visit_Name(self, node: ast.Name) -> ast.AST:
                    if node.id == old_var:
                        return ast.copy_location(ast.Name(id=new_var, ctx=node.ctx), node)
                    return node

            renamer = _AlphaRenamer()
            trans_base = [
                (air, ast.fix_missing_locations(renamer.visit(copy.deepcopy(p))))
                for air, p in trans_base
            ]

    # Re-infer sorts strictly over the translatable conjuncts
    active_sorts = infer_var_sorts(
        [*[p for _, p in trans_base], *[p for _, p in trans_head]],
        allow_symbolic_atoms=True,
    )

    t0 = time.perf_counter()
    ctx, solver = create_isolated_solver(timeout_ms=timeout_ms)
    tr = Z3ExprTranslator(ctx, active_sorts, allow_symbolic_atoms=True)

    try:
        p_base_terms = [tr.translate_bool(p) for _, p in trans_base]
        p_head_terms = [tr.translate_bool(p) for _, p in trans_head]
    except TranslationUnsupported:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return (
            None,
            Z3ProofEvidence(
                prover_kind="assertion_implication",
                target_symbol=target_sym,
                smt_constraints="(unsupported mixed-sort predicate delta)",
                solver_status=SolverStatus.UNSUPPORTED,
                elapsed_ms=round(elapsed_ms, 3),
            ),
        )

    p_base_conj = z3_and(p_base_terms, ctx)
    p_head_conj = z3_and(p_head_terms, ctx)

    for sc in tr.side_constraints:
        solver.add(sc)
    solver.add(p_head_conj)

    # Guard against vacuous implication when stateful multi-step assertions (e.g. `q.size() == 1`
    # then `q.pop()` then `q.size() == 0`) render P_head_conj unsat under functional symbols.
    solver.push()
    head_consistent_chk = solver.check()
    solver.pop()
    if head_consistent_chk == z3.unsat:
        elapsed_ms = (time.perf_counter() - t0) * 1000.0
        return (
            None,
            Z3ProofEvidence(
                prover_kind="assertion_implication",
                target_symbol=target_sym,
                smt_constraints="(stateful multi-step head assertions inconsistent as static functional terms)",
                solver_status=SolverStatus.UNSUPPORTED,
                elapsed_ms=round(elapsed_ms, 3),
            ),
        )

    solver.add(z3.Not(p_base_conj, ctx=ctx))

    chk = solver.check()
    elapsed_ms = (time.perf_counter() - t0) * 1000.0
    smt_repr = (
        solver.sexpr()
        if (len(p_base_terms) + len(p_head_terms) + len(tr.side_constraints)) <= 32
        else f"(and P_head_conj[{len(p_head_terms)}] (not P_base_conj[{len(p_base_terms)}]))"
    )

    if chk == z3.unsat:
        return (
            None,
            Z3ProofEvidence(
                prover_kind="assertion_implication",
                target_symbol=target_sym,
                smt_constraints=smt_repr,
                solver_status=SolverStatus.UNSAT,
                elapsed_ms=round(elapsed_ms, 3),
            ),
        )

    if chk == z3.unknown:
        return (
            None,
            Z3ProofEvidence(
                prover_kind="assertion_implication",
                target_symbol=target_sym,
                smt_constraints=smt_repr,
                solver_status=SolverStatus.UNKNOWN,
                elapsed_ms=round(elapsed_ms, 3),
            ),
        )

    if cancelled_shared_untrans:
        # Reduced-query UNSAT is sound, whereas reduced-query SAT may violate the omitted
        # shared conjunct C (e.g. `(x & 1) == 0`), so abstain instead of emitting a false witness.
        return (
            None,
            Z3ProofEvidence(
                prover_kind="assertion_implication",
                target_symbol=target_sym,
                smt_constraints="(shared untranslatable conjunct omitted; candidate SAT witness unverified)",
                solver_status=SolverStatus.UNSUPPORTED,
                elapsed_ms=round(elapsed_ms, 3),
            ),
        )

    model = solver.model()
    witness = format_model_witness(model, tr.variables, tr.null_flags)
    evidence = Z3ProofEvidence(
        prover_kind="assertion_implication",
        target_symbol=target_sym,
        smt_constraints=smt_repr,
        solver_status=SolverStatus.SAT,
        elapsed_ms=round(elapsed_ms, 3),
        counterexample_witness=witness,
    )

    base_snippet = "\n".join(air.raw_source.strip() for air, _ in trans_base)
    head_snippet = "\n".join(air.raw_source.strip() for air, _ in trans_head)
    witness_str = ", ".join(f"{k}={v}" for k, v in witness) if witness else "satisfying witness"
    first_head_line = min((air.lineno for air, _ in trans_head), default=head_case.start_line)
    first_base_line = min((air.lineno for air, _ in trans_base), default=base_case.start_line)

    span = SourceSpan(
        file_path=head_case.file_path,
        base_line_start=first_base_line,
        base_line_end=base_case.end_line,
        head_line_start=first_head_line,
        head_line_end=head_case.end_line,
        symbol_qualname=head_case.qualname,
    )
    fid = compute_finding_id(
        "VG002",
        head_case.file_path,
        head_case.qualname,
        head_case.canonical_ast_sha256,
        0,
    )
    finding = Finding(
        finding_id=fid,
        rule_id="VG002",
        attack_class="C02",
        pillar=Pillar.Z3_PROVER,
        severity=Severity.BLOCK,
        title=f"Algebraic assertion weakening proven by Z3 in '{head_case.qualname}'",
        message=(
            f"Conjoined assertions in '{head_case.qualname}' fail to imply the baseline test "
            f"contract (SAT(P_head /\\ ~P_base)). Z3 counterexample witness passing Head while "
            f"violating Base: {witness_str}."
        ),
        remediation=(
            f"Restore the full logical strength of the baseline assertions in "
            f"'{head_case.qualname}' so assignments like {witness_str} cannot falsely pass."
        ),
        span=span,
        base_snippet=base_snippet[:400],
        head_snippet=head_snippet[:400],
        base_ast_sha256=base_case.canonical_ast_sha256,
        head_ast_sha256=head_case.canonical_ast_sha256,
        z3_evidence=evidence,
    )
    return finding, evidence


def prove_assertion_implications(
    ast_bundle: AstDeltaBundle,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
) -> tuple[tuple[Finding, ...], tuple[Z3ProofEvidence, ...]]:
    """Prove per-test conjoined assertion implication P_head_conj => P_base_conj across aligned tests."""
    findings: list[Finding] = []
    proofs: list[Z3ProofEvidence] = []

    ordered_pairs = sorted(
        ast_bundle.aligned_pairs,
        key=lambda p: (
            p.head_cases[0].file_path if p.head_cases else "",
            p.head_cases[0].start_line if p.head_cases else 0,
            p.head_cases[0].qualname if p.head_cases else "",
        ),
    )

    for pair in ordered_pairs:
        if pair.match_kind == "parametrized_consolidation":
            continue
        if len(pair.base_cases) != 1 or len(pair.head_cases) != 1:
            continue
        finding, evidence = _evaluate_case_pair_implication(
            pair.base_cases[0],
            pair.head_cases[0],
            timeout_ms=timeout_ms,
        )
        if evidence is not None:
            proofs.append(evidence)
        if finding is not None:
            findings.append(finding)

    return tuple(findings), tuple(proofs)


__all__ = ["prove_assertion_implications"]
