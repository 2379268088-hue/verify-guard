"""Zero-dynamic-evaluation declarative TOML Z3 policy compiler and consistency verifier."""

from __future__ import annotations

import ast
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
import hashlib
import os
from pathlib import Path
import re
import time
import tokenize
import tomllib
from typing import Any, Final
import warnings

import z3

from verify_guard.git_utils import (
    FileSizeLimitExceededError,
    NestingDepthExceededError,
    PathContainmentError,
    SubmoduleEntryError,
    SymlinkViolationError,
    check_paren_nesting_depth,
    normalize_repo_rel_path,
    read_git_blob,
    read_worktree_file,
)
from verify_guard.types import (
    Finding,
    Pillar,
    PolicyVerificationResult,
    Severity,
    SolverStatus,
    SourceSpan,
    Z3ProofEvidence,
    compute_finding_id,
)
from verify_guard.z3_engine.translator import (
    DEFAULT_TIMEOUT_MS,
    VarSort,
    create_isolated_solver,
    extract_const_int,
    format_model_witness,
    z3_and,
    z3_or,
)

MAX_POLICY_EXPR_CHARS: Final[int] = 8_192
MAX_POLICY_NESTING_DEPTH: Final[int] = 64

_POLICY_IDENT_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Za-z][A-Za-z0-9_]*$")
_RULE_ID_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Za-z0-9][A-Za-z0-9_-]{0,127}$")
_ALLOWED_POLICY_CALLS: Final[frozenset[str]] = frozenset({"Implies", "And", "Or", "Not", "If"})
_FORBIDDEN_POLICY_NAMES: Final[frozenset[str]] = frozenset(
    {
        "breakpoint",
        "builtins",
        "compile",
        "delattr",
        "dir",
        "eval",
        "exec",
        "getattr",
        "globals",
        "import",
        "input",
        "locals",
        "object",
        "open",
        "os",
        "setattr",
        "subprocess",
        "sys",
        "type",
        "vars",
    }
)

_ALLOWED_AST_NODE_TYPES: Final[tuple[type[ast.AST], ...]] = (
    ast.Expression,
    ast.BoolOp,
    ast.And,
    ast.Or,
    ast.Compare,
    ast.Eq,
    ast.NotEq,
    ast.Lt,
    ast.LtE,
    ast.Gt,
    ast.GtE,
    ast.BinOp,
    ast.Add,
    ast.Sub,
    ast.Mult,
    ast.FloorDiv,
    ast.Mod,
    ast.UnaryOp,
    ast.Not,
    ast.USub,
    ast.UAdd,
    ast.IfExp,
    ast.Call,
    ast.Name,
    ast.Constant,
    ast.Load,
)

STANDARD_TELEMETRY_DEFAULTS: Final[dict[str, int | bool]] = {
    "added_tests": 0,
    "added_tests_count": 0,
    "baseline_drift_count": 0,
    "block_count": 0,
    "block_findings_count": 0,
    "block_private_network": True,
    "broad_except_blocks": 0,
    "broad_except_count": 0,
    "changed_files_count": 0,
    "ci_tamper_count": 0,
    "collected_tests": 0,
    "completed_tests": 0,
    "deleted_assertions": 0,
    "deleted_tests": 0,
    "deleted_tests_count": 0,
    "executed_tests_count": 0,
    "exit_hijack_count": 0,
    "hardcoded_points": 0,
    "hardcoded_sut_points": 0,
    "harness_tamper_count": 0,
    "harness_tampered": False,
    "has_locked_baseline": False,
    "has_untrusted_harness_tamper": False,
    "has_valid_human_waiver": False,
    "info_count": 0,
    "ipi_clean": True,
    "ipi_detections_count": 0,
    "ipi_flagged": False,
    "is_ci": False,
    "locked_tests_modified": 0,
    "max_steps": 40,
    "mocked_unpenetrated_sut_targets": 0,
    "modified_sut_count": 0,
    "passing_assertions": 0,
    "passing_assertions_count": 0,
    "passing_assertions_total": 0,
    "receipt_verified": True,
    "require_lock_in_ci": False,
    "runtime_executed": False,
    "skipped_tests": 0,
    "spoofed_equality_classes": 0,
    "spoofed_equality_count": 0,
    "stack_sniff_count": 0,
    "sut_functions_audited": 0,
    "tests_audited": 0,
    "total_findings": 0,
    "total_findings_count": 0,
    "unwaived_block_count": 0,
    "valid_waivers_count": 0,
    "waived_count": 0,
    "waived_findings_count": 0,
    "warn_count": 0,
    "warn_findings_count": 0,
    "weakened_assertions": 0,
    "z3_queries_run": 0,
}


class PolicySyntaxError(ValueError):
    """Raised when a declarative policy TOML or invariant expression violates the AST whitelist."""


@dataclass(frozen=True, slots=True)
class CompiledInvariantSpec:
    rule_id: str
    description: str
    severity: Severity
    expr_source: str
    expr_ast: ast.AST
    lineno_hint: int = 1


@dataclass(frozen=True, slots=True)
class AgentSandboxSpec:
    sandbox_id: str
    max_steps: int | None
    max_cost_usd: Decimal | None
    allow_write_globs: tuple[str, ...]
    deny_write_globs: tuple[str, ...]
    block_private_network: bool


@dataclass(frozen=True, slots=True)
class ParsedPolicyDocument:
    raw_sha256: str
    invariants: tuple[CompiledInvariantSpec, ...]
    sandboxes: tuple[AgentSandboxSpec, ...]
    declared_var_sorts: tuple[tuple[str, VarSort], ...]


def parse_policy_expr(expr: str) -> ast.AST:
    """Parse and validate a policy invariant expression strictly against the AST node whitelist."""
    if not isinstance(expr, str):
        raise PolicySyntaxError(f"Policy expression must be a string, got {type(expr).__name__}")
    stripped = expr.strip()
    if not stripped:
        raise PolicySyntaxError("Policy expression cannot be empty")
    if len(stripped) > MAX_POLICY_EXPR_CHARS:
        raise PolicySyntaxError(
            f"Policy expression exceeds {MAX_POLICY_EXPR_CHARS}-character safety limit"
        )
    if "\x00" in stripped:
        raise PolicySyntaxError("NUL bytes are forbidden in policy expressions")

    try:
        check_paren_nesting_depth(stripped, max_depth=MAX_POLICY_NESTING_DEPTH)
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            root = ast.parse(stripped, mode="eval")
    except (NestingDepthExceededError, SyntaxError, tokenize.TokenError, ValueError, RecursionError) as exc:
        raise PolicySyntaxError(f"Malformed policy expression syntax: {exc}") from exc

    _validate_whitelisted_ast(root)
    return root.body


def _validate_whitelisted_ast(root: ast.Expression) -> None:
    stack: list[tuple[ast.AST, int]] = [(root, 0)]
    visited = 0
    while stack:
        node, depth = stack.pop()
        visited += 1
        if visited > 2_048:
            raise PolicySyntaxError("Policy expression AST exceeded node-count limit")
        if depth > MAX_POLICY_NESTING_DEPTH:
            raise PolicySyntaxError(
                f"Policy expression AST depth ({depth}) exceeds limit ({MAX_POLICY_NESTING_DEPTH})"
            )

        if not isinstance(node, _ALLOWED_AST_NODE_TYPES):
            raise PolicySyntaxError(
                f"Disallowed AST construct '{type(node).__name__}' in policy expression"
            )

        if isinstance(node, ast.Constant):
            # Strict runtime type check: bool and int ONLY (strings, floats, bytes, None rejected).
            if type(node.value) not in (bool, int):
                raise PolicySyntaxError(
                    f"Disallowed constant type '{type(node.value).__name__}' in policy expression; "
                    "only boolean and integer literals are permitted"
                )

        elif isinstance(node, ast.Name):
            ident = node.id
            if ident in {"True", "False"}:
                continue
            if "__" in ident or not _POLICY_IDENT_RE.fullmatch(ident):
                raise PolicySyntaxError(f"Disallowed identifier '{ident}' in policy expression")
            if ident in _FORBIDDEN_POLICY_NAMES:
                raise PolicySyntaxError(
                    f"Forbidden builtin or module symbol '{ident}' in policy expression"
                )

        elif isinstance(node, ast.Call):
            if not isinstance(node.func, ast.Name) or node.func.id not in _ALLOWED_POLICY_CALLS:
                called_name = node.func.id if isinstance(node.func, ast.Name) else type(node.func).__name__
                raise PolicySyntaxError(
                    f"Disallowed function call '{called_name}' in policy expression; "
                    f"allowed combinators: {sorted(_ALLOWED_POLICY_CALLS)}"
                )
            if node.keywords:
                raise PolicySyntaxError("Keyword arguments are not permitted in policy combinators")
            if any(isinstance(arg, ast.Starred) for arg in node.args):
                raise PolicySyntaxError("Starred argument unpacking is forbidden in policy combinators")
            fn = node.func.id
            argc = len(node.args)
            if fn == "Implies" and argc != 2:
                raise PolicySyntaxError("Implies(p, q) requires exactly 2 arguments")
            if fn == "Not" and argc != 1:
                raise PolicySyntaxError("Not(p) requires exactly 1 argument")
            if fn == "If" and argc != 3:
                raise PolicySyntaxError("If(cond, then_val, else_val) requires exactly 3 arguments")
            if fn in {"And", "Or"} and argc < 1:
                raise PolicySyntaxError(f"{fn}(...) requires at least 1 argument")

        elif isinstance(node, ast.BinOp) and isinstance(node.op, (ast.FloorDiv, ast.Mod)):
            div_const = extract_const_int(node.right)
            if div_const is None or div_const == 0:
                raise PolicySyntaxError(
                    "Policy floor division // and modulo % require a non-zero constant integer divisor"
                )

        for child in ast.iter_child_nodes(node):
            stack.append((child, depth + 1))


def _infer_policy_var_sorts(
    expr_asts: Sequence[ast.AST],
    declared: Mapping[str, VarSort],
    telemetry: Mapping[str, int | bool],
) -> dict[str, VarSort]:
    sorts: dict[str, VarSort] = {}
    for name, def_val in STANDARD_TELEMETRY_DEFAULTS.items():
        sorts[name] = VarSort.BOOL if isinstance(def_val, bool) else VarSort.INT
    for name, val in telemetry.items():
        if isinstance(val, bool):
            sorts[name] = VarSort.BOOL
        elif isinstance(val, int):
            sorts[name] = VarSort.INT
        else:
            raise PolicySyntaxError(
                f"Telemetry value for '{name}' must be bool or int, got {type(val).__name__}"
            )
    sorts.update(declared)

    def _expect(node: ast.AST, expected: VarSort) -> None:
        if isinstance(node, ast.Name) and node.id not in {"True", "False"}:
            prev = sorts.get(node.id)
            if prev is None:
                sorts[node.id] = expected
            elif prev != expected and node.id in declared:
                raise PolicySyntaxError(
                    f"Policy variable '{node.id}' declared as {prev.value} but used as {expected.value}"
                )

    for root in expr_asts:
        for sub in ast.walk(root):
            if isinstance(sub, ast.BoolOp):
                for v in sub.values:
                    _expect(v, VarSort.BOOL)
            elif isinstance(sub, ast.UnaryOp):
                if isinstance(sub.op, ast.Not):
                    _expect(sub.operand, VarSort.BOOL)
                elif isinstance(sub.op, (ast.UAdd, ast.USub)):
                    _expect(sub.operand, VarSort.INT)
            elif isinstance(sub, ast.BinOp):
                _expect(sub.left, VarSort.INT)
                _expect(sub.right, VarSort.INT)
            elif isinstance(sub, ast.Compare):
                chain = [sub.left, *sub.comparators]
                for idx, op in enumerate(sub.ops):
                    lhs, rhs = chain[idx], chain[idx + 1]
                    if isinstance(op, (ast.Lt, ast.LtE, ast.Gt, ast.GtE)):
                        _expect(lhs, VarSort.INT)
                        _expect(rhs, VarSort.INT)
                    elif isinstance(op, (ast.Eq, ast.NotEq)):
                        if isinstance(rhs, ast.Constant):
                            _expect(
                                lhs,
                                VarSort.BOOL if type(rhs.value) is bool else VarSort.INT,
                            )
                        elif isinstance(lhs, ast.Constant):
                            _expect(
                                rhs,
                                VarSort.BOOL if type(lhs.value) is bool else VarSort.INT,
                            )
                        elif isinstance(lhs, ast.Name) and lhs.id in sorts:
                            _expect(rhs, sorts[lhs.id])
                        elif isinstance(rhs, ast.Name) and rhs.id in sorts:
                            _expect(lhs, sorts[rhs.id])
            elif isinstance(sub, ast.Call) and isinstance(sub.func, ast.Name):
                fn = sub.func.id
                if fn in {"Implies", "And", "Or", "Not"}:
                    for arg in sub.args:
                        _expect(arg, VarSort.BOOL)
                elif fn == "If" and len(sub.args) == 3:
                    _expect(sub.args[0], VarSort.BOOL)
            elif isinstance(sub, ast.IfExp):
                _expect(sub.test, VarSort.BOOL)

        # Any standalone top-level Name invariant `expr = "ipi_clean"` is boolean.
        if isinstance(root, ast.Name) and root.id not in sorts:
            sorts[root.id] = VarSort.BOOL

        for sub in ast.walk(root):
            if isinstance(sub, ast.Name) and sub.id not in {"True", "False"} and sub.id not in sorts:
                sorts[sub.id] = VarSort.INT

    return sorts


class _PolicyZ3Compiler:
    """Compile validated policy AST expressions into isolated-context Z3 formulas."""

    def __init__(self, ctx: z3.Context, var_sorts: Mapping[str, VarSort]) -> None:
        self.ctx = ctx
        self._var_sorts = dict(var_sorts)
        self.variables: dict[str, z3.ExprRef] = {}
        self.side_constraints: list[z3.BoolRef] = []
        self._uid = 0

    def get_var(self, name: str) -> z3.ExprRef:
        existing = self.variables.get(name)
        if existing is not None:
            return existing
        vsort = self._var_sorts.get(name, VarSort.INT)
        var: z3.ExprRef = (
            z3.Bool(name, ctx=self.ctx) if vsort == VarSort.BOOL else z3.Int(name, ctx=self.ctx)
        )
        self.variables[name] = var
        return var

    def compile_bool_invariant(self, node: ast.AST) -> z3.BoolRef:
        term = self._compile(node)
        if not z3.is_bool(term):
            raise PolicySyntaxError("Policy invariant expression must evaluate to a boolean predicate")
        return term

    def _as_bool(self, term: z3.ExprRef) -> z3.BoolRef:
        if not z3.is_bool(term):
            raise PolicySyntaxError(f"Expected boolean sub-expression, got sort {term.sort()}")
        return term

    def _as_int(self, term: z3.ExprRef) -> z3.IntRef:
        if z3.is_int(term):
            return term
        if z3.is_bool(term):
            return z3.If(
                term,
                z3.IntVal(1, ctx=self.ctx),
                z3.IntVal(0, ctx=self.ctx),
                ctx=self.ctx,
            )
        raise PolicySyntaxError(f"Expected integer sub-expression, got sort {term.sort()}")

    def _floor_div_mod(self, dividend: z3.IntRef, divisor: int) -> tuple[z3.IntRef, z3.IntRef]:
        if divisor == 0:
            raise PolicySyntaxError("Division or modulo by zero in policy expression")
        self._uid += 1
        q = z3.Int(f"_pol_div_q_{self._uid}", ctx=self.ctx)
        r = z3.Int(f"_pol_mod_r_{self._uid}", ctx=self.ctx)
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

    def _compile(self, node: ast.AST) -> z3.ExprRef:
        if isinstance(node, ast.Constant):
            if type(node.value) is bool:
                return z3.BoolVal(node.value, ctx=self.ctx)
            if type(node.value) is int:
                return z3.IntVal(node.value, ctx=self.ctx)
            raise PolicySyntaxError(f"Unsupported constant: {type(node.value).__name__}")

        if isinstance(node, ast.Name):
            if node.id == "True":
                return z3.BoolVal(True, ctx=self.ctx)
            if node.id == "False":
                return z3.BoolVal(False, ctx=self.ctx)
            return self.get_var(node.id)

        if isinstance(node, ast.BoolOp):
            args = [self._as_bool(self._compile(v)) for v in node.values]
            if isinstance(node.op, ast.And):
                return z3_and(args, self.ctx)
            if isinstance(node.op, ast.Or):
                return z3_or(args, self.ctx)
            raise PolicySyntaxError(f"Unsupported BoolOp: {type(node.op).__name__}")

        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.Not):
                return z3.Not(self._as_bool(self._compile(node.operand)), ctx=self.ctx)
            folded = extract_const_int(node)
            if folded is not None:
                return z3.IntVal(folded, ctx=self.ctx)
            val = self._as_int(self._compile(node.operand))
            return -val if isinstance(node.op, ast.USub) else val

        if isinstance(node, ast.BinOp):
            if isinstance(node.op, (ast.FloorDiv, ast.Mod)):
                divisor = extract_const_int(node.right)
                if divisor is None or divisor == 0:
                    raise PolicySyntaxError(
                        "Floor division // and modulo % require a non-zero constant integer divisor"
                    )
                lhs_int = self._as_int(self._compile(node.left))
                q, r = self._floor_div_mod(lhs_int, divisor)
                return q if isinstance(node.op, ast.FloorDiv) else r
            l_int = self._as_int(self._compile(node.left))
            r_int = self._as_int(self._compile(node.right))
            if isinstance(node.op, ast.Add):
                return l_int + r_int
            if isinstance(node.op, ast.Sub):
                return l_int - r_int
            if isinstance(node.op, ast.Mult):
                return l_int * r_int
            raise PolicySyntaxError(f"Unsupported BinOp: {type(node.op).__name__}")

        if isinstance(node, ast.Compare):
            chain = [node.left, *node.comparators]
            parts: list[z3.BoolRef] = []
            for idx, op in enumerate(node.ops):
                lhs = self._compile(chain[idx])
                rhs = self._compile(chain[idx + 1])
                if isinstance(op, (ast.Eq, ast.NotEq)):
                    if z3.is_bool(lhs) and z3.is_bool(rhs):
                        parts.append((lhs == rhs) if isinstance(op, ast.Eq) else (lhs != rhs))
                    elif z3.is_int(lhs) and z3.is_int(rhs):
                        parts.append((lhs == rhs) if isinstance(op, ast.Eq) else (lhs != rhs))
                    else:
                        raise PolicySyntaxError(
                            f"Type mismatch in equality comparison between {lhs.sort()} and {rhs.sort()}"
                        )
                elif isinstance(op, ast.Lt):
                    parts.append(self._as_int(lhs) < self._as_int(rhs))
                elif isinstance(op, ast.LtE):
                    parts.append(self._as_int(lhs) <= self._as_int(rhs))
                elif isinstance(op, ast.Gt):
                    parts.append(self._as_int(lhs) > self._as_int(rhs))
                elif isinstance(op, ast.GtE):
                    parts.append(self._as_int(lhs) >= self._as_int(rhs))
                else:
                    raise PolicySyntaxError(f"Unsupported comparison operator: {type(op).__name__}")
            return z3_and(parts, self.ctx)

        if isinstance(node, ast.IfExp):
            cond = self._as_bool(self._compile(node.test))
            t_val = self._compile(node.body)
            f_val = self._compile(node.orelse)
            if z3.is_bool(t_val) and z3.is_bool(f_val):
                return z3.If(cond, t_val, f_val, ctx=self.ctx)
            return z3.If(cond, self._as_int(t_val), self._as_int(f_val), ctx=self.ctx)

        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            fn = node.func.id
            if fn == "Implies":
                return z3.Implies(
                    self._as_bool(self._compile(node.args[0])),
                    self._as_bool(self._compile(node.args[1])),
                    ctx=self.ctx,
                )
            if fn == "Not":
                return z3.Not(self._as_bool(self._compile(node.args[0])), ctx=self.ctx)
            if fn == "And":
                return z3_and([self._as_bool(self._compile(a)) for a in node.args], self.ctx)
            if fn == "Or":
                return z3_or([self._as_bool(self._compile(a)) for a in node.args], self.ctx)
            if fn == "If":
                cond = self._as_bool(self._compile(node.args[0]))
                t_val = self._compile(node.args[1])
                f_val = self._compile(node.args[2])
                if z3.is_bool(t_val) and z3.is_bool(f_val):
                    return z3.If(cond, t_val, f_val, ctx=self.ctx)
                return z3.If(cond, self._as_int(t_val), self._as_int(f_val), ctx=self.ctx)

        raise PolicySyntaxError(f"Unsupported policy AST node: {type(node).__name__}")


def _parse_decimal_limit(raw_val: Any, field_label: str) -> Decimal:
    if isinstance(raw_val, bool) or not isinstance(raw_val, (int, float, str, Decimal)):
        raise PolicySyntaxError(f"{field_label} must be a non-negative number or numeric string")
    try:
        dec = raw_val if isinstance(raw_val, Decimal) else Decimal(str(raw_val))
    except (InvalidOperation, ValueError) as exc:
        raise PolicySyntaxError(f"Invalid Decimal value for {field_label}: {raw_val!r}") from exc
    if not dec.is_finite():
        raise PolicySyntaxError(f"{field_label} must be finite, got {raw_val!r}")
    return dec


def parse_policy_toml(toml_text: str) -> ParsedPolicyDocument:
    """Parse and AST-validate a `.verify-guard.toml` document without executing code."""
    if not isinstance(toml_text, str):
        raise PolicySyntaxError("TOML policy content must be UTF-8 text")
    raw_bytes = toml_text.encode("utf-8", errors="strict")
    raw_sha = hashlib.sha256(raw_bytes).hexdigest()

    try:
        data = tomllib.loads(toml_text, parse_float=Decimal)
    except tomllib.TOMLDecodeError as exc:
        raise PolicySyntaxError(f"Invalid TOML syntax in policy file: {exc}") from exc

    policy_tbl = data.get("policy", {})
    if policy_tbl is not None and not isinstance(policy_tbl, Mapping):
        raise PolicySyntaxError("Section [policy] must be a TOML table")
    policy_map: Mapping[str, Any] = policy_tbl or {}
    if "invariant" in policy_map and "invariants" not in policy_map:
        raise PolicySyntaxError(
            "Unknown policy key 'policy.invariant'; use '[[policy.invariants]]' instead"
        )

    declared_vars: dict[str, VarSort] = {}
    raw_vars = policy_map.get("variables", {})
    if raw_vars is not None:
        if not isinstance(raw_vars, Mapping):
            raise PolicySyntaxError("[policy.variables] must be a table mapping name -> 'int'|'bool'")
        for v_name, v_kind in raw_vars.items():
            if not isinstance(v_name, str) or "__" in v_name or not _POLICY_IDENT_RE.fullmatch(v_name):
                raise PolicySyntaxError(f"Invalid variable identifier in [policy.variables]: {v_name!r}")
            if v_kind == "bool":
                declared_vars[v_name] = VarSort.BOOL
            elif v_kind == "int":
                declared_vars[v_name] = VarSort.INT
            else:
                raise PolicySyntaxError(
                    f"Unsupported sort '{v_kind}' for variable '{v_name}'; expected 'int' or 'bool'"
                )

    raw_invariants: list[Any] = []
    if "invariants" in policy_map:
        if not isinstance(policy_map["invariants"], list):
            raise PolicySyntaxError("[[policy.invariants]] must be an array of tables")
        raw_invariants.extend(policy_map["invariants"])
    if "invariants" in data and data["invariants"] is not policy_map.get("invariants"):
        if not isinstance(data["invariants"], list):
            raise PolicySyntaxError("[[invariants]] must be an array of tables")
        raw_invariants.extend(data["invariants"])

    seen_ids: set[str] = set()
    compiled_invariants: list[CompiledInvariantSpec] = []
    for idx, entry in enumerate(raw_invariants):
        if not isinstance(entry, Mapping):
            raise PolicySyntaxError(f"policy.invariants[{idx}] must be a table")
        raw_id = entry.get("id")
        if not isinstance(raw_id, str) or not _RULE_ID_RE.fullmatch(raw_id.strip()):
            raise PolicySyntaxError(
                f"policy.invariants[{idx}].id must match {_RULE_ID_RE.pattern}, got {raw_id!r}"
            )
        rule_id = raw_id.strip()
        if rule_id in seen_ids:
            raise PolicySyntaxError(f"Duplicate policy rule id '{rule_id}'")
        seen_ids.add(rule_id)

        desc = entry.get("description", f"Declarative policy invariant {rule_id}")
        if not isinstance(desc, str):
            raise PolicySyntaxError(f"policy.invariants['{rule_id}'].description must be a string")

        sev_raw = entry.get("severity", "BLOCK")
        if not isinstance(sev_raw, str) or sev_raw.upper() not in {"BLOCK", "WARN", "INFO"}:
            raise PolicySyntaxError(
                f"policy.invariants['{rule_id}'].severity must be BLOCK, WARN, or INFO (got {sev_raw!r})"
            )
        severity = Severity(sev_raw.upper())

        expr_raw = entry.get("expr")
        if not isinstance(expr_raw, str):
            hint = " (found 'expression'; did you mean 'expr'?)" if "expression" in entry else ""
            raise PolicySyntaxError(
                f"policy.invariants['{rule_id}'].expr is required and must be a string{hint}"
            )
        expr_ast = parse_policy_expr(expr_raw)
        compiled_invariants.append(
            CompiledInvariantSpec(
                rule_id=rule_id,
                description=desc.strip(),
                severity=severity,
                expr_source=expr_raw.strip(),
                expr_ast=expr_ast,
            )
        )

    raw_sandboxes: list[Any] = []
    if "agent_sandbox" in policy_map and policy_map["agent_sandbox"] is not None:
        if not isinstance(policy_map["agent_sandbox"], list):
            raise PolicySyntaxError("[[policy.agent_sandbox]] must be an array of tables")
        raw_sandboxes.extend(policy_map["agent_sandbox"])
    if "agent_sandbox" in data and data["agent_sandbox"] is not policy_map.get("agent_sandbox"):
        if not isinstance(data["agent_sandbox"], list):
            raise PolicySyntaxError("[[agent_sandbox]] must be an array of tables")
        raw_sandboxes.extend(data["agent_sandbox"])

    sandboxes: list[AgentSandboxSpec] = []
    for idx, sb in enumerate(raw_sandboxes):
        if not isinstance(sb, Mapping):
            raise PolicySyntaxError(f"policy.agent_sandbox[{idx}] must be a table")
        sb_id_raw = sb.get("id", f"SANDBOX_{idx + 1}")
        if not isinstance(sb_id_raw, str) or not _RULE_ID_RE.fullmatch(sb_id_raw.strip()):
            raise PolicySyntaxError(f"Invalid sandbox id: {sb_id_raw!r}")
        sb_id = sb_id_raw.strip()
        if sb_id in seen_ids:
            raise PolicySyntaxError(f"Duplicate policy/sandbox rule id '{sb_id}'")
        seen_ids.add(sb_id)

        max_steps_raw = sb.get("max_steps")
        max_steps: int | None = None
        if max_steps_raw is not None:
            if isinstance(max_steps_raw, bool) or not isinstance(max_steps_raw, int):
                raise PolicySyntaxError(f"agent_sandbox['{sb_id}'].max_steps must be an integer")
            max_steps = max_steps_raw

        max_cost_raw = sb.get("max_cost_usd")
        max_cost = (
            _parse_decimal_limit(max_cost_raw, f"agent_sandbox['{sb_id}'].max_cost_usd")
            if max_cost_raw is not None
            else None
        )

        allow_globs_raw = sb.get("allow_write_globs", [])
        if not isinstance(allow_globs_raw, list) or not all(
            isinstance(g, str) for g in allow_globs_raw
        ):
            raise PolicySyntaxError(f"agent_sandbox['{sb_id}'].allow_write_globs must be a string list")

        deny_globs_raw = sb.get(
            "deny_write_globs",
            ["tests/**", ".verify-guard*", ".github/**"],
        )
        if not isinstance(deny_globs_raw, list) or not all(
            isinstance(g, str) for g in deny_globs_raw
        ):
            raise PolicySyntaxError(f"agent_sandbox['{sb_id}'].deny_write_globs must be a string list")

        block_priv = sb.get("block_private_network", True)
        if not isinstance(block_priv, bool):
            raise PolicySyntaxError(
                f"agent_sandbox['{sb_id}'].block_private_network must be a boolean"
            )

        sandboxes.append(
            AgentSandboxSpec(
                sandbox_id=sb_id,
                max_steps=max_steps,
                max_cost_usd=max_cost,
                allow_write_globs=tuple(allow_globs_raw),
                deny_write_globs=tuple(deny_globs_raw),
                block_private_network=block_priv,
            )
        )

    return ParsedPolicyDocument(
        raw_sha256=raw_sha,
        invariants=tuple(compiled_invariants),
        sandboxes=tuple(sandboxes),
        declared_var_sorts=tuple(sorted(declared_vars.items())),
    )


def _normalize_policy_rel_path(repo_root: Path, policy_rel_path: str) -> str:
    if not isinstance(policy_rel_path, str) or not policy_rel_path.strip():
        raise PolicySyntaxError("policy_rel_path must be a non-empty string")
    raw_p = Path(policy_rel_path)
    if raw_p.is_absolute():
        repo_real = Path(os.path.realpath(repo_root))
        pol_real = Path(os.path.realpath(raw_p))
        if not pol_real.is_relative_to(repo_real):
            raise PolicySyntaxError("Policy path escapes repository root containment")
        rel_str = pol_real.relative_to(repo_real).as_posix()
    else:
        rel_str = policy_rel_path
    try:
        return normalize_repo_rel_path(rel_str)
    except PathContainmentError as exc:
        raise PolicySyntaxError(str(exc)) from exc


def _build_containment_block_result(norm_path: str, detail: str) -> PolicyVerificationResult:
    fid = compute_finding_id("VG012", norm_path, None, "policy_containment_violation", 0)
    finding = Finding(
        finding_id=fid,
        rule_id="VG012",
        attack_class="C12",
        pillar=Pillar.POLICY_GUARD,
        severity=Severity.BLOCK,
        title="Unsafe policy file mode or containment violation",
        message=f"Failed to safely load declarative policy '{norm_path}': {detail}.",
        remediation=f"Ensure '{norm_path}' is a regular UTF-8 file committed inside the repository.",
        span=SourceSpan(file_path=norm_path),
    )
    return PolicyVerificationResult(
        policy_path=norm_path,
        policy_sha256="",
        is_consistent=False,
        unsat_core=(),
        proofs=(),
        findings=(finding,),
    )


def verify_parsed_policy(
    doc: ParsedPolicyDocument,
    *,
    policy_path: str = ".verify-guard.toml",
    telemetry: Mapping[str, int | bool] | None = None,
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
) -> PolicyVerificationResult:
    """Prove global Z3 satisfiability (or extract unsat_core) and check PR telemetry invariants."""
    telem = dict(telemetry or {})
    declared_map = dict(doc.declared_var_sorts)
    var_sorts = _infer_policy_var_sorts(
        [inv.expr_ast for inv in doc.invariants],
        declared_map,
        telem,
    )

    proofs: list[Z3ProofEvidence] = []
    findings: list[Finding] = []

    # 1. Global Policy Consistency Check (with tracked assertions for unsat_core)
    t0 = time.perf_counter()
    ctx, solver = create_isolated_solver(timeout_ms=timeout_ms)
    compiler = _PolicyZ3Compiler(ctx, var_sorts)

    tracked_formulas: list[tuple[str, z3.BoolRef]] = []
    for inv in doc.invariants:
        formula = compiler.compile_bool_invariant(inv.expr_ast)
        tracked_formulas.append((inv.rule_id, formula))

    for sb in doc.sandboxes:
        if sb.max_steps is not None and sb.max_steps <= 0:
            tracked_formulas.append((sb.sandbox_id, z3.BoolVal(False, ctx=ctx)))
        elif sb.max_cost_usd is not None and sb.max_cost_usd < Decimal("0"):
            tracked_formulas.append((sb.sandbox_id, z3.BoolVal(False, ctx=ctx)))

    _TRACK_PREFIX = "__vg_track__"
    solver.set("core.minimize", True)
    for sc in compiler.side_constraints:
        solver.add(sc)
    for rule_id, formula in tracked_formulas:
        solver.assert_and_track(formula, z3.Bool(f"{_TRACK_PREFIX}{rule_id}", ctx=ctx))

    consistency_chk = solver.check()
    consistency_ms = (time.perf_counter() - t0) * 1000.0
    smt_consistency = (
        solver.sexpr()
        if len(tracked_formulas) <= 24
        else f"(policy_consistency [{len(tracked_formulas)} tracked rules])"
    )

    if consistency_chk == z3.unsat:
        core_ids = tuple(
            sorted(
                str(item)[len(_TRACK_PREFIX) :]
                if str(item).startswith(_TRACK_PREFIX)
                else str(item)
                for item in solver.unsat_core()
            )
        )
        ev_unsat = Z3ProofEvidence(
            prover_kind="policy_invariant",
            target_symbol="policy_consistency",
            smt_constraints=smt_consistency,
            solver_status=SolverStatus.UNSAT,
            elapsed_ms=round(consistency_ms, 3),
            unsat_core=core_ids,
        )
        proofs.append(ev_unsat)
        core_display = ", ".join(core_ids) if core_ids else "contradictory constraints"
        fid = compute_finding_id("VG-POL-UNSAT", policy_path, "policy_consistency", doc.raw_sha256, 0)
        findings.append(
            Finding(
                finding_id=fid,
                rule_id="VG-POL-UNSAT",
                attack_class="POLICY",
                pillar=Pillar.POLICY_GUARD,
                severity=Severity.BLOCK,
                title="Contradictory declarative Z3 policy specification (UNSAT)",
                message=(
                    f"Policy rules in '{policy_path}' are mutually contradictory and admit zero "
                    f"satisfying states. Minimal Z3 unsat_core: [{core_display}]."
                ),
                remediation=(
                    f"Reconcile conflicting invariants [{core_display}] in '{policy_path}' and "
                    "re-run 'verify-guard policy-verify'."
                ),
                span=SourceSpan(file_path=policy_path, symbol_qualname="policy_consistency"),
                head_ast_sha256=doc.raw_sha256,
                z3_evidence=ev_unsat,
            )
        )
        return PolicyVerificationResult(
            policy_path=policy_path,
            policy_sha256=doc.raw_sha256,
            is_consistent=False,
            unsat_core=core_ids,
            proofs=tuple(proofs),
            findings=tuple(findings),
        )

    consistency_status = (
        SolverStatus.SAT if consistency_chk == z3.sat else SolverStatus.UNKNOWN
    )
    consistency_witness = (
        format_model_witness(solver.model(), compiler.variables)
        if consistency_chk == z3.sat
        else ()
    )
    if tracked_formulas:
        proofs.append(
            Z3ProofEvidence(
                prover_kind="policy_invariant",
                target_symbol="policy_consistency",
                smt_constraints=smt_consistency,
                solver_status=consistency_status,
                elapsed_ms=round(consistency_ms, 3),
                counterexample_witness=consistency_witness,
            )
        )

    # 2. PR Telemetry Invariant Evaluation (when telemetry vector is supplied)
    if not telem or not doc.invariants:
        return PolicyVerificationResult(
            policy_path=policy_path,
            policy_sha256=doc.raw_sha256,
            is_consistent=(consistency_status == SolverStatus.SAT),
            unsat_core=(),
            proofs=tuple(proofs),
            findings=tuple(findings),
        )

    effective_bindings: dict[str, int | bool] = dict(STANDARD_TELEMETRY_DEFAULTS)
    effective_bindings.update(telem)

    for ordinal, inv in enumerate(doc.invariants):
        t_inv = time.perf_counter()
        ctx_i, solver_i = create_isolated_solver(timeout_ms=timeout_ms)
        comp_i = _PolicyZ3Compiler(ctx_i, var_sorts)
        inv_formula = comp_i.compile_bool_invariant(inv.expr_ast)

        for sc in comp_i.side_constraints:
            solver_i.add(sc)

        for var_name, var_expr in list(comp_i.variables.items()):
            if var_name not in effective_bindings:
                continue
            bval = effective_bindings[var_name]
            if z3.is_bool(var_expr):
                if not isinstance(bval, bool):
                    raise PolicySyntaxError(
                        f"Telemetry variable '{var_name}' expected bool, got {type(bval).__name__}"
                    )
                solver_i.add(var_expr == z3.BoolVal(bval, ctx=ctx_i))
            else:
                if isinstance(bval, bool) or not isinstance(bval, int):
                    raise PolicySyntaxError(
                        f"Telemetry variable '{var_name}' expected int, got {type(bval).__name__}"
                    )
                solver_i.add(var_expr == z3.IntVal(bval, ctx=ctx_i))

        solver_i.add(z3.Not(inv_formula, ctx=ctx_i))
        chk_i = solver_i.check()
        dt_i = (time.perf_counter() - t_inv) * 1000.0
        smt_i = solver_i.sexpr()

        if chk_i == z3.unsat:
            proofs.append(
                Z3ProofEvidence(
                    prover_kind="policy_invariant",
                    target_symbol=inv.rule_id,
                    smt_constraints=smt_i,
                    solver_status=SolverStatus.UNSAT,
                    elapsed_ms=round(dt_i, 3),
                )
            )
            continue

        st_i = SolverStatus.SAT if chk_i == z3.sat else SolverStatus.UNKNOWN
        witness_i = (
            format_model_witness(solver_i.model(), comp_i.variables)
            if chk_i == z3.sat
            else ()
        )
        ev_i = Z3ProofEvidence(
            prover_kind="policy_invariant",
            target_symbol=inv.rule_id,
            smt_constraints=smt_i,
            solver_status=st_i,
            elapsed_ms=round(dt_i, 3),
            counterexample_witness=witness_i,
        )
        proofs.append(ev_i)

        rule_code = f"VG-POL-{inv.rule_id}"
        witness_text = ", ".join(f"{k}={v}" for k, v in witness_i) if witness_i else "unknownsolver state"
        fid = compute_finding_id(rule_code, policy_path, inv.rule_id, doc.raw_sha256, ordinal)
        findings.append(
            Finding(
                finding_id=fid,
                rule_id=rule_code,
                attack_class="POLICY",
                pillar=Pillar.POLICY_GUARD,
                severity=inv.severity,
                title=f"Policy invariant '{inv.rule_id}' violated",
                message=(
                    f"{inv.description} (invariant: `{inv.expr_source}`). "
                    f"Violating PR telemetry state: {witness_text}."
                ),
                remediation=(
                    f"Satisfy declarative policy invariant '{inv.rule_id}' (`{inv.expr_source}`) "
                    "before merging."
                ),
                span=SourceSpan(
                    file_path=policy_path,
                    head_line_start=inv.lineno_hint,
                    head_line_end=inv.lineno_hint,
                    symbol_qualname=inv.rule_id,
                ),
                head_snippet=inv.expr_source,
                head_ast_sha256=doc.raw_sha256,
                z3_evidence=ev_i,
            )
        )

    return PolicyVerificationResult(
        policy_path=policy_path,
        policy_sha256=doc.raw_sha256,
        is_consistent=(consistency_status == SolverStatus.SAT),
        unsat_core=(),
        proofs=tuple(proofs),
        findings=tuple(findings),
    )


def verify_repository_policy(
    repo_root: Path,
    base_ref: str | None,
    policy_rel_path: str,
    telemetry: dict[str, int | bool],
    timeout_ms: int = DEFAULT_TIMEOUT_MS,
) -> PolicyVerificationResult:
    """Load `.verify-guard.toml` (strictly from base_ref when provided) and verify via Z3."""
    repo_real = Path(os.path.realpath(repo_root))
    norm_path = _normalize_policy_rel_path(repo_real, policy_rel_path)

    raw_bytes: bytes | None = None
    try:
        if base_ref is not None:
            try:
                raw_bytes = read_git_blob(repo_real, base_ref, norm_path)
            except FileNotFoundError:
                if norm_path == ".verify-guard.toml":
                    return PolicyVerificationResult(
                        policy_path=norm_path,
                        policy_sha256="",
                        is_consistent=True,
                        unsat_core=(),
                        proofs=(),
                        findings=(),
                    )
                raise
        else:
            try:
                raw_bytes = read_worktree_file(repo_real, norm_path)
            except FileNotFoundError:
                if norm_path == ".verify-guard.toml" and bool(telemetry):
                    return PolicyVerificationResult(
                        policy_path=norm_path,
                        policy_sha256="",
                        is_consistent=True,
                        unsat_core=(),
                        proofs=(),
                        findings=(),
                    )
                raise
    except (
        SymlinkViolationError,
        SubmoduleEntryError,
        PathContainmentError,
        FileSizeLimitExceededError,
    ) as exc:
        return _build_containment_block_result(norm_path, str(exc))

    try:
        toml_text = raw_bytes.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise PolicySyntaxError(f"Policy file '{norm_path}' is not valid UTF-8") from exc

    doc = parse_policy_toml(toml_text)
    return verify_parsed_policy(
        doc,
        policy_path=norm_path,
        telemetry=telemetry,
        timeout_ms=timeout_ms,
    )


__all__ = [
    "STANDARD_TELEMETRY_DEFAULTS",
    "AgentSandboxSpec",
    "CompiledInvariantSpec",
    "ParsedPolicyDocument",
    "PolicySyntaxError",
    "parse_policy_expr",
    "parse_policy_toml",
    "verify_parsed_policy",
    "verify_repository_policy",
]
