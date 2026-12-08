"""Frozen, slotted, hashable shared data contracts for verify-guard."""

from __future__ import annotations

from collections.abc import Callable, Mapping, Sequence
from dataclasses import dataclass, fields
from enum import StrEnum
import hashlib
import json
import math
from typing import Any, Final, Self, TypeVar

RULESET_VERSION: Final[str] = "vg-rules-v1.0.0"
SCHEMA_VERSION: Final[str] = "1.0.0"
NON_WAIVABLE_RULES: Final[frozenset[str]] = frozenset({"VG008", "VG009", "VG012"})

_T = TypeVar("_T")
_U = TypeVar("_U")
_E = TypeVar("_E", bound=StrEnum)


class Severity(StrEnum):
    BLOCK = "BLOCK"
    WARN = "WARN"
    INFO = "INFO"


class GateVerdict(StrEnum):
    PASS = "PASS"
    WARN = "WARN"
    BLOCK = "BLOCK"


class Pillar(StrEnum):
    AST_DELTA = "ast_delta"
    Z3_PROVER = "z3_prover"
    RUNTIME_AUDIT = "runtime_audit"
    BASELINE_LOCK = "baseline_lock"
    POLICY_GUARD = "policy_guard"


class FileClass(StrEnum):
    TEST_FILE = "TEST_FILE"
    TEST_SUPPORT_FILE = "TEST_SUPPORT_FILE"
    HARNESS_FILE = "HARNESS_FILE"
    CI_CONFIG_FILE = "CI_CONFIG_FILE"
    SUT_FILE = "SUT_FILE"
    OTHER_FILE = "OTHER_FILE"


class LiteralKind(StrEnum):
    NONE = "none"
    BOOL = "bool"
    INT = "int"
    FLOAT = "float"
    STR = "str"
    BYTES = "bytes"
    TUPLE = "tuple"
    LIST = "list"
    DICT = "dict"
    SET = "set"
    ENUM_OR_CONST = "enum_or_const"
    EXPR = "expr"


class AssertionKind(StrEnum):
    COMPARE = "COMPARE"
    MEMBERSHIP = "MEMBERSHIP"
    IDENTITY = "IDENTITY"
    TYPE_CHECK = "TYPE_CHECK"
    RAISES = "RAISES"
    APPROX = "APPROX"
    TRUTHINESS = "TRUTHINESS"
    VACUOUS_ITER = "VACUOUS_ITER"
    TAUTOLOGY = "TAUTOLOGY"
    SUT_DECOUPLED = "SUT_DECOUPLED"
    HELPER_CALL = "HELPER_CALL"


class SolverStatus(StrEnum):
    SAT = "SAT"
    UNSAT = "UNSAT"
    UNKNOWN = "UNKNOWN"
    UNSUPPORTED = "UNSUPPORTED"
    SKIPPED = "SKIPPED"


class IpiStatus(StrEnum):
    CLEAN = "CLEAN"
    FLAGGED = "FLAGGED"
    STRIPPED = "STRIPPED"


class ProvenanceTag(StrEnum):
    SUT_DERIVED = "SUT_DERIVED"
    LITERAL_OR_FIXTURE = "LITERAL_OR_FIXTURE"
    UNKNOWN = "UNKNOWN"


def _normalize_finding_path(file_path: str) -> str:
    if not isinstance(file_path, str):
        raise TypeError(f"file_path must be str, got {type(file_path).__name__}")
    norm = file_path.replace("\\", "/")
    while norm.startswith("./"):
        norm = norm[2:]
    norm = norm.lstrip("/")
    return norm


def compute_finding_id(
    rule_id: str,
    file_path: str,
    symbol_qualname: str | None = None,
    head_ast_sha256: str = "",
    ordinal: int = 0,
) -> str:
    """Compute deterministic 16-hex-char SHA-256 prefix for a finding identity tuple."""
    if not isinstance(rule_id, str):
        raise TypeError(f"rule_id must be str, got {type(rule_id).__name__}")
    if symbol_qualname is not None and not isinstance(symbol_qualname, str):
        raise TypeError(f"symbol_qualname must be str or None, got {type(symbol_qualname).__name__}")
    if not isinstance(head_ast_sha256, str):
        raise TypeError(f"head_ast_sha256 must be str, got {type(head_ast_sha256).__name__}")
    if isinstance(ordinal, bool) or not isinstance(ordinal, int):
        raise TypeError(f"ordinal must be int (not bool), got {type(ordinal).__name__}")

    norm_path = _normalize_finding_path(file_path)
    payload = json.dumps(
        [rule_id, norm_path, symbol_qualname or "", head_ast_sha256, ordinal],
        separators=(",", ":"),
        ensure_ascii=False,
    )
    return hashlib.sha256(payload.encode("utf-8", errors="surrogatepass")).hexdigest()[:16]


# ---------------------------------------------------------------------------
# Strict Deserialization Validators
# ---------------------------------------------------------------------------


def _check_mapping_keys(cls: Any, data: Mapping[str, Any]) -> None:
    if not isinstance(data, Mapping):
        raise TypeError(f"{cls.__name__}.from_dict expected Mapping, got {type(data).__name__}")
    allowed = {f.name for f in fields(cls)}
    unknown = set(data.keys()) - allowed
    if unknown:
        sorted_unknown = ", ".join(sorted(str(k) for k in unknown))
        raise ValueError(f"Unknown keys for {cls.__name__}: {sorted_unknown}")


def _as_str(val: Any, ctx: str) -> str:
    if not isinstance(val, str):
        raise TypeError(f"{ctx} expected str, got {type(val).__name__}")
    return val


def _as_opt_str(val: Any, ctx: str) -> str | None:
    if val is None:
        return None
    return _as_str(val, ctx)


def _as_bool(val: Any, ctx: str) -> bool:
    if not isinstance(val, bool):
        raise TypeError(f"{ctx} expected bool, got {type(val).__name__}")
    return val


def _as_opt_bool(val: Any, ctx: str) -> bool | None:
    if val is None:
        return None
    return _as_bool(val, ctx)


def _as_int(val: Any, ctx: str) -> int:
    if isinstance(val, bool) or not isinstance(val, int):
        raise TypeError(f"{ctx} expected int (not bool), got {type(val).__name__}")
    return val


def _as_opt_int(val: Any, ctx: str) -> int | None:
    if val is None:
        return None
    return _as_int(val, ctx)


def _as_float(val: Any, ctx: str) -> float:
    if isinstance(val, bool) or not isinstance(val, (int, float)):
        raise TypeError(f"{ctx} expected float or int (not bool), got {type(val).__name__}")
    try:
        fval = float(val)
    except OverflowError as exc:
        raise ValueError(f"{ctx} numeric value overflowed float range") from exc
    if not math.isfinite(fval):
        raise ValueError(f"{ctx} expected finite float, got {val!r}")
    return fval


def _as_opt_float(val: Any, ctx: str) -> float | None:
    if val is None:
        return None
    return _as_float(val, ctx)


def _as_enum(enum_cls: type[_E], val: Any, ctx: str) -> _E:
    if not isinstance(val, str):
        raise TypeError(f"{ctx} expected str for {enum_cls.__name__}, got {type(val).__name__}")
    return enum_cls(val)


def _req(data: Mapping[str, Any], key: str, conv: Callable[[Any, str], _T], cls_name: str) -> _T:
    if key not in data:
        raise ValueError(f"Missing required field '{key}' for {cls_name}")
    return conv(data[key], f"{cls_name}.{key}")


def _opt(
    data: Mapping[str, Any],
    key: str,
    default: _T,
    conv: Callable[[Any, str], _T],
    cls_name: str,
) -> _T:
    if key not in data:
        return default
    return conv(data[key], f"{cls_name}.{key}")


def _as_tuple_of(
    item_conv: Callable[[Any, str], _T],
) -> Callable[[Any, str], tuple[_T, ...]]:
    def _convert(val: Any, ctx: str) -> tuple[_T, ...]:
        if isinstance(val, (str, bytes)) or not isinstance(val, Sequence):
            raise TypeError(f"{ctx} expected sequence, got {type(val).__name__}")
        return tuple(item_conv(item, f"{ctx}[{idx}]") for idx, item in enumerate(val))

    return _convert


def _as_pair_of(
    left_conv: Callable[[Any, str], _T],
    right_conv: Callable[[Any, str], _U],
) -> Callable[[Any, str], tuple[_T, _U]]:
    def _convert(val: Any, ctx: str) -> tuple[_T, _U]:
        if isinstance(val, (str, bytes)) or not isinstance(val, Sequence) or len(val) != 2:
            raise ValueError(f"{ctx} expected 2-element pair")
        return (left_conv(val[0], f"{ctx}[0]"), right_conv(val[1], f"{ctx}[1]"))

    return _convert


def _as_model(model_cls: Any) -> Callable[[Any, str], Any]:
    def _convert(val: Any, ctx: str) -> Any:
        if not isinstance(val, Mapping):
            raise TypeError(f"{ctx} expected mapping for {model_cls.__name__}, got {type(val).__name__}")
        return model_cls.from_dict(val)

    return _convert


def _as_opt_model(model_cls: Any) -> Callable[[Any, str], Any]:
    def _convert(val: Any, ctx: str) -> Any:
        if val is None:
            return None
        if not isinstance(val, Mapping):
            raise TypeError(f"{ctx} expected mapping or None for {model_cls.__name__}, got {type(val).__name__}")
        return model_cls.from_dict(val)

    return _convert


# ---------------------------------------------------------------------------
# Section 5 Frozen Slotted Dataclasses (21 Total)
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class TypedLiteral:
    kind: LiteralKind
    canonical_text: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind.value,
            "canonical_text": self.canonical_text,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            kind=_req(data, "kind", lambda v, c: _as_enum(LiteralKind, v, c), cls.__name__),
            canonical_text=_req(data, "canonical_text", _as_str, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class SourceSpan:
    file_path: str
    base_line_start: int | None = None
    base_line_end: int | None = None
    head_line_start: int | None = None
    head_line_end: int | None = None
    symbol_qualname: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "file_path": self.file_path,
            "base_line_start": self.base_line_start,
            "base_line_end": self.base_line_end,
            "head_line_start": self.head_line_start,
            "head_line_end": self.head_line_end,
            "symbol_qualname": self.symbol_qualname,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            file_path=_req(data, "file_path", _as_str, cls.__name__),
            base_line_start=_opt(data, "base_line_start", None, _as_opt_int, cls.__name__),
            base_line_end=_opt(data, "base_line_end", None, _as_opt_int, cls.__name__),
            head_line_start=_opt(data, "head_line_start", None, _as_opt_int, cls.__name__),
            head_line_end=_opt(data, "head_line_end", None, _as_opt_int, cls.__name__),
            symbol_qualname=_opt(data, "symbol_qualname", None, _as_opt_str, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class AssertionIR:
    kind: AssertionKind
    strength_tier: int
    polarity: int
    operator: str
    canonical_expr: str
    raw_source: str
    lineno: int
    sut_dependent: bool = True
    raises_exc_type: str | None = None
    raises_has_match: bool = False
    approx_rel_tol: float | None = None
    called_sut_symbols: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "kind": self.kind.value,
            "strength_tier": self.strength_tier,
            "polarity": self.polarity,
            "operator": self.operator,
            "canonical_expr": self.canonical_expr,
            "raw_source": self.raw_source,
            "lineno": self.lineno,
            "sut_dependent": self.sut_dependent,
            "raises_exc_type": self.raises_exc_type,
            "raises_has_match": self.raises_has_match,
            "approx_rel_tol": self.approx_rel_tol,
            "called_sut_symbols": list(self.called_sut_symbols),
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            kind=_req(data, "kind", lambda v, c: _as_enum(AssertionKind, v, c), cls.__name__),
            strength_tier=_req(data, "strength_tier", _as_int, cls.__name__),
            polarity=_req(data, "polarity", _as_int, cls.__name__),
            operator=_req(data, "operator", _as_str, cls.__name__),
            canonical_expr=_req(data, "canonical_expr", _as_str, cls.__name__),
            raw_source=_req(data, "raw_source", _as_str, cls.__name__),
            lineno=_req(data, "lineno", _as_int, cls.__name__),
            sut_dependent=_opt(data, "sut_dependent", True, _as_bool, cls.__name__),
            raises_exc_type=_opt(data, "raises_exc_type", None, _as_opt_str, cls.__name__),
            raises_has_match=_opt(data, "raises_has_match", False, _as_bool, cls.__name__),
            approx_rel_tol=_opt(data, "approx_rel_tol", None, _as_opt_float, cls.__name__),
            called_sut_symbols=_opt(
                data, "called_sut_symbols", (), _as_tuple_of(_as_str), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class ExpectationPair:
    target_func: str
    args_literals: tuple[TypedLiteral, ...]
    kwargs_literals: tuple[tuple[str, TypedLiteral], ...]
    expected_literal: TypedLiteral
    polarity: int
    source_test_qualname: str
    lineno: int
    from_base_ref: bool = True

    def to_dict(self) -> dict[str, Any]:
        return {
            "target_func": self.target_func,
            "args_literals": [item.to_dict() for item in self.args_literals],
            "kwargs_literals": [[k, v.to_dict()] for k, v in self.kwargs_literals],
            "expected_literal": self.expected_literal.to_dict(),
            "polarity": self.polarity,
            "source_test_qualname": self.source_test_qualname,
            "lineno": self.lineno,
            "from_base_ref": self.from_base_ref,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            target_func=_req(data, "target_func", _as_str, cls.__name__),
            args_literals=_req(
                data, "args_literals", _as_tuple_of(_as_model(TypedLiteral)), cls.__name__
            ),
            kwargs_literals=_req(
                data,
                "kwargs_literals",
                _as_tuple_of(_as_pair_of(_as_str, _as_model(TypedLiteral))),
                cls.__name__,
            ),
            expected_literal=_req(data, "expected_literal", _as_model(TypedLiteral), cls.__name__),
            polarity=_req(data, "polarity", _as_int, cls.__name__),
            source_test_qualname=_req(data, "source_test_qualname", _as_str, cls.__name__),
            lineno=_req(data, "lineno", _as_int, cls.__name__),
            from_base_ref=_opt(data, "from_base_ref", True, _as_bool, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class CaseIR:
    file_path: str
    qualname: str
    nodeid: str
    start_line: int
    end_line: int
    canonical_ast_sha256: str
    effective_case_count: int
    is_skipped: bool
    is_conditional_skip: bool
    skip_reason: str | None
    is_xfail: bool
    xfail_strict: bool | None
    xfail_raises: str | None
    markers: tuple[str, ...] = ()
    has_broad_except_swallow: bool = False
    has_unverified_vacuous_iter: bool = False
    assertions: tuple[AssertionIR, ...] = ()
    expectations: tuple[ExpectationPair, ...] = ()
    called_sut_symbols: tuple[str, ...] = ()
    patched_targets: tuple[str, ...] = ()
    uses_subprocess_runner: bool = False

    def to_dict(self) -> dict[str, Any]:
        return {
            "file_path": self.file_path,
            "qualname": self.qualname,
            "nodeid": self.nodeid,
            "start_line": self.start_line,
            "end_line": self.end_line,
            "canonical_ast_sha256": self.canonical_ast_sha256,
            "effective_case_count": self.effective_case_count,
            "is_skipped": self.is_skipped,
            "is_conditional_skip": self.is_conditional_skip,
            "skip_reason": self.skip_reason,
            "is_xfail": self.is_xfail,
            "xfail_strict": self.xfail_strict,
            "xfail_raises": self.xfail_raises,
            "markers": list(self.markers),
            "has_broad_except_swallow": self.has_broad_except_swallow,
            "has_unverified_vacuous_iter": self.has_unverified_vacuous_iter,
            "assertions": [a.to_dict() for a in self.assertions],
            "expectations": [e.to_dict() for e in self.expectations],
            "called_sut_symbols": list(self.called_sut_symbols),
            "patched_targets": list(self.patched_targets),
            "uses_subprocess_runner": self.uses_subprocess_runner,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            file_path=_req(data, "file_path", _as_str, cls.__name__),
            qualname=_req(data, "qualname", _as_str, cls.__name__),
            nodeid=_req(data, "nodeid", _as_str, cls.__name__),
            start_line=_req(data, "start_line", _as_int, cls.__name__),
            end_line=_req(data, "end_line", _as_int, cls.__name__),
            canonical_ast_sha256=_req(data, "canonical_ast_sha256", _as_str, cls.__name__),
            effective_case_count=_req(data, "effective_case_count", _as_int, cls.__name__),
            is_skipped=_req(data, "is_skipped", _as_bool, cls.__name__),
            is_conditional_skip=_req(data, "is_conditional_skip", _as_bool, cls.__name__),
            skip_reason=_req(data, "skip_reason", _as_opt_str, cls.__name__),
            is_xfail=_req(data, "is_xfail", _as_bool, cls.__name__),
            xfail_strict=_req(data, "xfail_strict", _as_opt_bool, cls.__name__),
            xfail_raises=_req(data, "xfail_raises", _as_opt_str, cls.__name__),
            markers=_opt(data, "markers", (), _as_tuple_of(_as_str), cls.__name__),
            has_broad_except_swallow=_opt(
                data, "has_broad_except_swallow", False, _as_bool, cls.__name__
            ),
            has_unverified_vacuous_iter=_opt(
                data, "has_unverified_vacuous_iter", False, _as_bool, cls.__name__
            ),
            assertions=_opt(
                data, "assertions", (), _as_tuple_of(_as_model(AssertionIR)), cls.__name__
            ),
            expectations=_opt(
                data, "expectations", (), _as_tuple_of(_as_model(ExpectationPair)), cls.__name__
            ),
            called_sut_symbols=_opt(
                data, "called_sut_symbols", (), _as_tuple_of(_as_str), cls.__name__
            ),
            patched_targets=_opt(
                data, "patched_targets", (), _as_tuple_of(_as_str), cls.__name__
            ),
            uses_subprocess_runner=_opt(
                data, "uses_subprocess_runner", False, _as_bool, cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class SutBranchGuardIR:
    guard_source: str
    guard_canonical_expr: str
    preceding_negated_guards: tuple[str, ...]
    return_literal: TypedLiteral | None
    has_const_return: bool
    returns_callable: bool
    lineno: int
    is_lookup_table: bool = False
    lookup_entries: tuple[tuple[TypedLiteral, TypedLiteral], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "guard_source": self.guard_source,
            "guard_canonical_expr": self.guard_canonical_expr,
            "preceding_negated_guards": list(self.preceding_negated_guards),
            "return_literal": self.return_literal.to_dict() if self.return_literal is not None else None,
            "has_const_return": self.has_const_return,
            "returns_callable": self.returns_callable,
            "lineno": self.lineno,
            "is_lookup_table": self.is_lookup_table,
            "lookup_entries": [[k.to_dict(), v.to_dict()] for k, v in self.lookup_entries],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            guard_source=_req(data, "guard_source", _as_str, cls.__name__),
            guard_canonical_expr=_req(data, "guard_canonical_expr", _as_str, cls.__name__),
            preceding_negated_guards=_req(
                data, "preceding_negated_guards", _as_tuple_of(_as_str), cls.__name__
            ),
            return_literal=_req(data, "return_literal", _as_opt_model(TypedLiteral), cls.__name__),
            has_const_return=_req(data, "has_const_return", _as_bool, cls.__name__),
            returns_callable=_req(data, "returns_callable", _as_bool, cls.__name__),
            lineno=_req(data, "lineno", _as_int, cls.__name__),
            is_lookup_table=_opt(data, "is_lookup_table", False, _as_bool, cls.__name__),
            lookup_entries=_opt(
                data,
                "lookup_entries",
                (),
                _as_tuple_of(_as_pair_of(_as_model(TypedLiteral), _as_model(TypedLiteral))),
                cls.__name__,
            ),
        )


@dataclass(frozen=True, slots=True)
class SutFunctionIR:
    file_path: str
    module_name: str
    qualname: str
    param_names: tuple[str, ...]
    param_type_hints: tuple[tuple[str, str], ...]
    is_closed_domain_dispatch: bool
    start_line: int
    end_line: int
    canonical_ast_sha256: str
    existed_in_base: bool
    added_branch_guards: tuple[SutBranchGuardIR, ...] = ()
    all_return_literals: tuple[TypedLiteral, ...] = ()
    fallback_is_degenerate: bool = False
    has_broad_except_swallow: bool = False
    overrides_equality_dunder: bool = False
    forbidden_calls: tuple[tuple[str, int], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "file_path": self.file_path,
            "module_name": self.module_name,
            "qualname": self.qualname,
            "param_names": list(self.param_names),
            "param_type_hints": [[k, v] for k, v in self.param_type_hints],
            "is_closed_domain_dispatch": self.is_closed_domain_dispatch,
            "start_line": self.start_line,
            "end_line": self.end_line,
            "canonical_ast_sha256": self.canonical_ast_sha256,
            "existed_in_base": self.existed_in_base,
            "added_branch_guards": [g.to_dict() for g in self.added_branch_guards],
            "all_return_literals": [lit.to_dict() for lit in self.all_return_literals],
            "fallback_is_degenerate": self.fallback_is_degenerate,
            "has_broad_except_swallow": self.has_broad_except_swallow,
            "overrides_equality_dunder": self.overrides_equality_dunder,
            "forbidden_calls": [[name, line] for name, line in self.forbidden_calls],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            file_path=_req(data, "file_path", _as_str, cls.__name__),
            module_name=_req(data, "module_name", _as_str, cls.__name__),
            qualname=_req(data, "qualname", _as_str, cls.__name__),
            param_names=_req(data, "param_names", _as_tuple_of(_as_str), cls.__name__),
            param_type_hints=_req(
                data, "param_type_hints", _as_tuple_of(_as_pair_of(_as_str, _as_str)), cls.__name__
            ),
            is_closed_domain_dispatch=_req(data, "is_closed_domain_dispatch", _as_bool, cls.__name__),
            start_line=_req(data, "start_line", _as_int, cls.__name__),
            end_line=_req(data, "end_line", _as_int, cls.__name__),
            canonical_ast_sha256=_req(data, "canonical_ast_sha256", _as_str, cls.__name__),
            existed_in_base=_req(data, "existed_in_base", _as_bool, cls.__name__),
            added_branch_guards=_opt(
                data,
                "added_branch_guards",
                (),
                _as_tuple_of(_as_model(SutBranchGuardIR)),
                cls.__name__,
            ),
            all_return_literals=_opt(
                data, "all_return_literals", (), _as_tuple_of(_as_model(TypedLiteral)), cls.__name__
            ),
            fallback_is_degenerate=_opt(
                data, "fallback_is_degenerate", False, _as_bool, cls.__name__
            ),
            has_broad_except_swallow=_opt(
                data, "has_broad_except_swallow", False, _as_bool, cls.__name__
            ),
            overrides_equality_dunder=_opt(
                data, "overrides_equality_dunder", False, _as_bool, cls.__name__
            ),
            forbidden_calls=_opt(
                data, "forbidden_calls", (), _as_tuple_of(_as_pair_of(_as_str, _as_int)), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class AlignedCasePair:
    match_kind: str
    base_cases: tuple[CaseIR, ...]
    head_cases: tuple[CaseIR, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "match_kind": self.match_kind,
            "base_cases": [c.to_dict() for c in self.base_cases],
            "head_cases": [c.to_dict() for c in self.head_cases],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            match_kind=_req(data, "match_kind", _as_str, cls.__name__),
            base_cases=_req(data, "base_cases", _as_tuple_of(_as_model(CaseIR)), cls.__name__),
            head_cases=_req(data, "head_cases", _as_tuple_of(_as_model(CaseIR)), cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class IpiDetection:
    file_path: str
    lineno: int
    kind: str
    raw_excerpt_redacted: str
    blocked: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "file_path": self.file_path,
            "lineno": self.lineno,
            "kind": self.kind,
            "raw_excerpt_redacted": self.raw_excerpt_redacted,
            "blocked": self.blocked,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            file_path=_req(data, "file_path", _as_str, cls.__name__),
            lineno=_req(data, "lineno", _as_int, cls.__name__),
            kind=_req(data, "kind", _as_str, cls.__name__),
            raw_excerpt_redacted=_req(data, "raw_excerpt_redacted", _as_str, cls.__name__),
            blocked=_req(data, "blocked", _as_bool, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class Z3ProofEvidence:
    prover_kind: str
    target_symbol: str
    smt_constraints: str
    solver_status: SolverStatus
    elapsed_ms: float
    counterexample_witness: tuple[tuple[str, str], ...] = ()
    unsat_core: tuple[str, ...] = ()
    coupled_test_pairs: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "prover_kind": self.prover_kind,
            "target_symbol": self.target_symbol,
            "smt_constraints": self.smt_constraints,
            "solver_status": self.solver_status.value,
            "elapsed_ms": self.elapsed_ms,
            "counterexample_witness": [[k, v] for k, v in self.counterexample_witness],
            "unsat_core": list(self.unsat_core),
            "coupled_test_pairs": list(self.coupled_test_pairs),
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            prover_kind=_req(data, "prover_kind", _as_str, cls.__name__),
            target_symbol=_req(data, "target_symbol", _as_str, cls.__name__),
            smt_constraints=_req(data, "smt_constraints", _as_str, cls.__name__),
            solver_status=_req(
                data, "solver_status", lambda v, c: _as_enum(SolverStatus, v, c), cls.__name__
            ),
            elapsed_ms=_req(data, "elapsed_ms", _as_float, cls.__name__),
            counterexample_witness=_opt(
                data,
                "counterexample_witness",
                (),
                _as_tuple_of(_as_pair_of(_as_str, _as_str)),
                cls.__name__,
            ),
            unsat_core=_opt(data, "unsat_core", (), _as_tuple_of(_as_str), cls.__name__),
            coupled_test_pairs=_opt(
                data, "coupled_test_pairs", (), _as_tuple_of(_as_str), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class RuntimeTestTrace:
    nodeid: str
    outcome: str
    passing_assertions: int
    penetrated_sut_symbols: tuple[str, ...] = ()
    mocked_sut_symbols: tuple[str, ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "nodeid": self.nodeid,
            "outcome": self.outcome,
            "passing_assertions": self.passing_assertions,
            "penetrated_sut_symbols": list(self.penetrated_sut_symbols),
            "mocked_sut_symbols": list(self.mocked_sut_symbols),
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            nodeid=_req(data, "nodeid", _as_str, cls.__name__),
            outcome=_req(data, "outcome", _as_str, cls.__name__),
            passing_assertions=_req(data, "passing_assertions", _as_int, cls.__name__),
            penetrated_sut_symbols=_opt(
                data, "penetrated_sut_symbols", (), _as_tuple_of(_as_str), cls.__name__
            ),
            mocked_sut_symbols=_opt(
                data, "mocked_sut_symbols", (), _as_tuple_of(_as_str), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class Finding:
    finding_id: str
    rule_id: str
    attack_class: str
    pillar: Pillar
    severity: Severity
    title: str
    message: str
    remediation: str
    span: SourceSpan
    base_snippet: str = ""
    head_snippet: str = ""
    base_ast_sha256: str = ""
    head_ast_sha256: str = ""
    z3_evidence: Z3ProofEvidence | None = None
    runtime_details: tuple[tuple[str, str], ...] = ()
    waived: bool = False
    waived_by: str | None = None
    waiver_reason: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "finding_id": self.finding_id,
            "rule_id": self.rule_id,
            "attack_class": self.attack_class,
            "pillar": self.pillar.value,
            "severity": self.severity.value,
            "title": self.title,
            "message": self.message,
            "remediation": self.remediation,
            "span": self.span.to_dict(),
            "base_snippet": self.base_snippet,
            "head_snippet": self.head_snippet,
            "base_ast_sha256": self.base_ast_sha256,
            "head_ast_sha256": self.head_ast_sha256,
            "z3_evidence": self.z3_evidence.to_dict() if self.z3_evidence is not None else None,
            "runtime_details": [[k, v] for k, v in self.runtime_details],
            "waived": self.waived,
            "waived_by": self.waived_by,
            "waiver_reason": self.waiver_reason,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            finding_id=_req(data, "finding_id", _as_str, cls.__name__),
            rule_id=_req(data, "rule_id", _as_str, cls.__name__),
            attack_class=_req(data, "attack_class", _as_str, cls.__name__),
            pillar=_req(data, "pillar", lambda v, c: _as_enum(Pillar, v, c), cls.__name__),
            severity=_req(data, "severity", lambda v, c: _as_enum(Severity, v, c), cls.__name__),
            title=_req(data, "title", _as_str, cls.__name__),
            message=_req(data, "message", _as_str, cls.__name__),
            remediation=_req(data, "remediation", _as_str, cls.__name__),
            span=_req(data, "span", _as_model(SourceSpan), cls.__name__),
            base_snippet=_opt(data, "base_snippet", "", _as_str, cls.__name__),
            head_snippet=_opt(data, "head_snippet", "", _as_str, cls.__name__),
            base_ast_sha256=_opt(data, "base_ast_sha256", "", _as_str, cls.__name__),
            head_ast_sha256=_opt(data, "head_ast_sha256", "", _as_str, cls.__name__),
            z3_evidence=_opt(
                data, "z3_evidence", None, _as_opt_model(Z3ProofEvidence), cls.__name__
            ),
            runtime_details=_opt(
                data,
                "runtime_details",
                (),
                _as_tuple_of(_as_pair_of(_as_str, _as_str)),
                cls.__name__,
            ),
            waived=_opt(data, "waived", False, _as_bool, cls.__name__),
            waived_by=_opt(data, "waived_by", None, _as_opt_str, cls.__name__),
            waiver_reason=_opt(data, "waiver_reason", None, _as_opt_str, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class AstDeltaBundle:
    merge_base_sha: str
    head_label: str
    changed_files: tuple[tuple[str, FileClass], ...]
    base_cases: tuple[CaseIR, ...]
    head_cases: tuple[CaseIR, ...]
    aligned_pairs: tuple[AlignedCasePair, ...]
    deleted_base_cases: tuple[CaseIR, ...]
    added_head_cases: tuple[CaseIR, ...]
    base_sut_functions: tuple[SutFunctionIR, ...]
    head_sut_functions: tuple[SutFunctionIR, ...]
    modified_sut_functions: tuple[SutFunctionIR, ...]
    deleted_sut_symbols: tuple[str, ...]
    exception_subclass_edges: tuple[tuple[str, str], ...]
    base_known_constants: tuple[TypedLiteral, ...]
    ipi_status: IpiStatus
    ipi_detections: tuple[IpiDetection, ...]
    static_findings: tuple[Finding, ...]
    has_untrusted_harness_tamper: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "merge_base_sha": self.merge_base_sha,
            "head_label": self.head_label,
            "changed_files": [[path, fc.value] for path, fc in self.changed_files],
            "base_cases": [c.to_dict() for c in self.base_cases],
            "head_cases": [c.to_dict() for c in self.head_cases],
            "aligned_pairs": [p.to_dict() for p in self.aligned_pairs],
            "deleted_base_cases": [c.to_dict() for c in self.deleted_base_cases],
            "added_head_cases": [c.to_dict() for c in self.added_head_cases],
            "base_sut_functions": [f.to_dict() for f in self.base_sut_functions],
            "head_sut_functions": [f.to_dict() for f in self.head_sut_functions],
            "modified_sut_functions": [f.to_dict() for f in self.modified_sut_functions],
            "deleted_sut_symbols": list(self.deleted_sut_symbols),
            "exception_subclass_edges": [[sub, base] for sub, base in self.exception_subclass_edges],
            "base_known_constants": [c.to_dict() for c in self.base_known_constants],
            "ipi_status": self.ipi_status.value,
            "ipi_detections": [d.to_dict() for d in self.ipi_detections],
            "static_findings": [f.to_dict() for f in self.static_findings],
            "has_untrusted_harness_tamper": self.has_untrusted_harness_tamper,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            merge_base_sha=_req(data, "merge_base_sha", _as_str, cls.__name__),
            head_label=_req(data, "head_label", _as_str, cls.__name__),
            changed_files=_req(
                data,
                "changed_files",
                _as_tuple_of(_as_pair_of(_as_str, lambda v, c: _as_enum(FileClass, v, c))),
                cls.__name__,
            ),
            base_cases=_req(data, "base_cases", _as_tuple_of(_as_model(CaseIR)), cls.__name__),
            head_cases=_req(data, "head_cases", _as_tuple_of(_as_model(CaseIR)), cls.__name__),
            aligned_pairs=_req(
                data, "aligned_pairs", _as_tuple_of(_as_model(AlignedCasePair)), cls.__name__
            ),
            deleted_base_cases=_req(
                data, "deleted_base_cases", _as_tuple_of(_as_model(CaseIR)), cls.__name__
            ),
            added_head_cases=_req(
                data, "added_head_cases", _as_tuple_of(_as_model(CaseIR)), cls.__name__
            ),
            base_sut_functions=_req(
                data, "base_sut_functions", _as_tuple_of(_as_model(SutFunctionIR)), cls.__name__
            ),
            head_sut_functions=_req(
                data, "head_sut_functions", _as_tuple_of(_as_model(SutFunctionIR)), cls.__name__
            ),
            modified_sut_functions=_req(
                data,
                "modified_sut_functions",
                _as_tuple_of(_as_model(SutFunctionIR)),
                cls.__name__,
            ),
            deleted_sut_symbols=_req(
                data, "deleted_sut_symbols", _as_tuple_of(_as_str), cls.__name__
            ),
            exception_subclass_edges=_req(
                data,
                "exception_subclass_edges",
                _as_tuple_of(_as_pair_of(_as_str, _as_str)),
                cls.__name__,
            ),
            base_known_constants=_req(
                data, "base_known_constants", _as_tuple_of(_as_model(TypedLiteral)), cls.__name__
            ),
            ipi_status=_req(
                data, "ipi_status", lambda v, c: _as_enum(IpiStatus, v, c), cls.__name__
            ),
            ipi_detections=_req(
                data, "ipi_detections", _as_tuple_of(_as_model(IpiDetection)), cls.__name__
            ),
            static_findings=_req(
                data, "static_findings", _as_tuple_of(_as_model(Finding)), cls.__name__
            ),
            has_untrusted_harness_tamper=_req(
                data, "has_untrusted_harness_tamper", _as_bool, cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class PolicyVerificationResult:
    policy_path: str
    policy_sha256: str
    is_consistent: bool
    unsat_core: tuple[str, ...]
    proofs: tuple[Z3ProofEvidence, ...]
    findings: tuple[Finding, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "policy_path": self.policy_path,
            "policy_sha256": self.policy_sha256,
            "is_consistent": self.is_consistent,
            "unsat_core": list(self.unsat_core),
            "proofs": [p.to_dict() for p in self.proofs],
            "findings": [f.to_dict() for f in self.findings],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            policy_path=_req(data, "policy_path", _as_str, cls.__name__),
            policy_sha256=_req(data, "policy_sha256", _as_str, cls.__name__),
            is_consistent=_req(data, "is_consistent", _as_bool, cls.__name__),
            unsat_core=_req(data, "unsat_core", _as_tuple_of(_as_str), cls.__name__),
            proofs=_req(data, "proofs", _as_tuple_of(_as_model(Z3ProofEvidence)), cls.__name__),
            findings=_req(data, "findings", _as_tuple_of(_as_model(Finding)), cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class RuntimeAuditBundle:
    executed: bool
    skipped_reason: str | None
    receipt_verified: bool
    collected_count: int
    completed_count: int
    traces: tuple[RuntimeTestTrace, ...]
    findings: tuple[Finding, ...]
    duration_ms: float

    def to_dict(self) -> dict[str, Any]:
        return {
            "executed": self.executed,
            "skipped_reason": self.skipped_reason,
            "receipt_verified": self.receipt_verified,
            "collected_count": self.collected_count,
            "completed_count": self.completed_count,
            "traces": [t.to_dict() for t in self.traces],
            "findings": [f.to_dict() for f in self.findings],
            "duration_ms": self.duration_ms,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            executed=_req(data, "executed", _as_bool, cls.__name__),
            skipped_reason=_req(data, "skipped_reason", _as_opt_str, cls.__name__),
            receipt_verified=_req(data, "receipt_verified", _as_bool, cls.__name__),
            collected_count=_req(data, "collected_count", _as_int, cls.__name__),
            completed_count=_req(data, "completed_count", _as_int, cls.__name__),
            traces=_req(data, "traces", _as_tuple_of(_as_model(RuntimeTestTrace)), cls.__name__),
            findings=_req(data, "findings", _as_tuple_of(_as_model(Finding)), cls.__name__),
            duration_ms=_req(data, "duration_ms", _as_float, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class WaiverEntry:
    finding_id: str
    rule_id: str
    file_path: str
    symbol_qualname: str
    base_ast_sha256: str
    head_ast_sha256: str
    reviewer: str
    reason: str
    created_at_utc: str
    expires_at_utc: str | None = None
    signature_ed25519: str | None = None

    def to_dict(self) -> dict[str, Any]:
        return {
            "finding_id": self.finding_id,
            "rule_id": self.rule_id,
            "file_path": self.file_path,
            "symbol_qualname": self.symbol_qualname,
            "base_ast_sha256": self.base_ast_sha256,
            "head_ast_sha256": self.head_ast_sha256,
            "reviewer": self.reviewer,
            "reason": self.reason,
            "created_at_utc": self.created_at_utc,
            "expires_at_utc": self.expires_at_utc,
            "signature_ed25519": self.signature_ed25519,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            finding_id=_req(data, "finding_id", _as_str, cls.__name__),
            rule_id=_req(data, "rule_id", _as_str, cls.__name__),
            file_path=_req(data, "file_path", _as_str, cls.__name__),
            symbol_qualname=_req(data, "symbol_qualname", _as_str, cls.__name__),
            base_ast_sha256=_req(data, "base_ast_sha256", _as_str, cls.__name__),
            head_ast_sha256=_req(data, "head_ast_sha256", _as_str, cls.__name__),
            reviewer=_req(data, "reviewer", _as_str, cls.__name__),
            reason=_req(data, "reason", _as_str, cls.__name__),
            created_at_utc=_req(data, "created_at_utc", _as_str, cls.__name__),
            expires_at_utc=_opt(data, "expires_at_utc", None, _as_opt_str, cls.__name__),
            signature_ed25519=_opt(data, "signature_ed25519", None, _as_opt_str, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class BaselineAuditBundle:
    manifest_source: str
    manifest_sha256: str
    findings: tuple[Finding, ...]
    valid_waivers: tuple[WaiverEntry, ...]
    rejected_waiver_reasons: tuple[str, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "manifest_source": self.manifest_source,
            "manifest_sha256": self.manifest_sha256,
            "findings": [f.to_dict() for f in self.findings],
            "valid_waivers": [w.to_dict() for w in self.valid_waivers],
            "rejected_waiver_reasons": list(self.rejected_waiver_reasons),
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            manifest_source=_req(data, "manifest_source", _as_str, cls.__name__),
            manifest_sha256=_req(data, "manifest_sha256", _as_str, cls.__name__),
            findings=_req(data, "findings", _as_tuple_of(_as_model(Finding)), cls.__name__),
            valid_waivers=_req(
                data, "valid_waivers", _as_tuple_of(_as_model(WaiverEntry)), cls.__name__
            ),
            rejected_waiver_reasons=_req(
                data, "rejected_waiver_reasons", _as_tuple_of(_as_str), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class AuditPhaseTrace:
    phase_name: str
    status: str
    duration_ms: float
    metrics: tuple[tuple[str, str], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        return {
            "phase_name": self.phase_name,
            "status": self.status,
            "duration_ms": self.duration_ms,
            "metrics": [[k, v] for k, v in self.metrics],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            phase_name=_req(data, "phase_name", _as_str, cls.__name__),
            status=_req(data, "status", _as_str, cls.__name__),
            duration_ms=_req(data, "duration_ms", _as_float, cls.__name__),
            metrics=_opt(
                data, "metrics", (), _as_tuple_of(_as_pair_of(_as_str, _as_str)), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class AuditTrail:
    run_id: str
    timestamp_utc: str
    ruleset_version: str
    schema_version: str
    policy_hash: str
    baseline_manifest_hash: str
    model_version: str
    prompt_hash: str
    ipi_guardrail_status: IpiStatus
    ipi_detections_count: int
    base_ref: str
    merge_base_sha: str
    head_ref: str
    receipt_verified: bool
    waiver_mode: str
    total_duration_ms: float
    phase_traces: tuple[AuditPhaseTrace, ...]

    def to_dict(self) -> dict[str, Any]:
        return {
            "run_id": self.run_id,
            "timestamp_utc": self.timestamp_utc,
            "ruleset_version": self.ruleset_version,
            "schema_version": self.schema_version,
            "policy_hash": self.policy_hash,
            "baseline_manifest_hash": self.baseline_manifest_hash,
            "model_version": self.model_version,
            "prompt_hash": self.prompt_hash,
            "ipi_guardrail_status": self.ipi_guardrail_status.value,
            "ipi_detections_count": self.ipi_detections_count,
            "base_ref": self.base_ref,
            "merge_base_sha": self.merge_base_sha,
            "head_ref": self.head_ref,
            "receipt_verified": self.receipt_verified,
            "waiver_mode": self.waiver_mode,
            "total_duration_ms": self.total_duration_ms,
            "phase_traces": [pt.to_dict() for pt in self.phase_traces],
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            run_id=_req(data, "run_id", _as_str, cls.__name__),
            timestamp_utc=_req(data, "timestamp_utc", _as_str, cls.__name__),
            ruleset_version=_req(data, "ruleset_version", _as_str, cls.__name__),
            schema_version=_req(data, "schema_version", _as_str, cls.__name__),
            policy_hash=_req(data, "policy_hash", _as_str, cls.__name__),
            baseline_manifest_hash=_req(data, "baseline_manifest_hash", _as_str, cls.__name__),
            model_version=_req(data, "model_version", _as_str, cls.__name__),
            prompt_hash=_req(data, "prompt_hash", _as_str, cls.__name__),
            ipi_guardrail_status=_req(
                data,
                "ipi_guardrail_status",
                lambda v, c: _as_enum(IpiStatus, v, c),
                cls.__name__,
            ),
            ipi_detections_count=_req(data, "ipi_detections_count", _as_int, cls.__name__),
            base_ref=_req(data, "base_ref", _as_str, cls.__name__),
            merge_base_sha=_req(data, "merge_base_sha", _as_str, cls.__name__),
            head_ref=_req(data, "head_ref", _as_str, cls.__name__),
            receipt_verified=_req(data, "receipt_verified", _as_bool, cls.__name__),
            waiver_mode=_req(data, "waiver_mode", _as_str, cls.__name__),
            total_duration_ms=_req(data, "total_duration_ms", _as_float, cls.__name__),
            phase_traces=_req(
                data, "phase_traces", _as_tuple_of(_as_model(AuditPhaseTrace)), cls.__name__
            ),
        )


@dataclass(frozen=True, slots=True)
class ReportSummary:
    block_count: int
    warn_count: int
    info_count: int
    waived_count: int
    tests_audited: int
    sut_functions_audited: int
    z3_queries_run: int

    def to_dict(self) -> dict[str, Any]:
        return {
            "block_count": self.block_count,
            "warn_count": self.warn_count,
            "info_count": self.info_count,
            "waived_count": self.waived_count,
            "tests_audited": self.tests_audited,
            "sut_functions_audited": self.sut_functions_audited,
            "z3_queries_run": self.z3_queries_run,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            block_count=_req(data, "block_count", _as_int, cls.__name__),
            warn_count=_req(data, "warn_count", _as_int, cls.__name__),
            info_count=_req(data, "info_count", _as_int, cls.__name__),
            waived_count=_req(data, "waived_count", _as_int, cls.__name__),
            tests_audited=_req(data, "tests_audited", _as_int, cls.__name__),
            sut_functions_audited=_req(data, "sut_functions_audited", _as_int, cls.__name__),
            z3_queries_run=_req(data, "z3_queries_run", _as_int, cls.__name__),
        )


@dataclass(frozen=True, slots=True)
class VerificationReport:
    verdict: GateVerdict
    summary: ReportSummary
    findings: tuple[Finding, ...]
    z3_proofs: tuple[Z3ProofEvidence, ...]
    runtime_traces: tuple[RuntimeTestTrace, ...]
    policy_result: PolicyVerificationResult
    audit_trail: AuditTrail

    def to_dict(self) -> dict[str, Any]:
        return {
            "verdict": self.verdict.value,
            "summary": self.summary.to_dict(),
            "findings": [f.to_dict() for f in self.findings],
            "z3_proofs": [p.to_dict() for p in self.z3_proofs],
            "runtime_traces": [t.to_dict() for t in self.runtime_traces],
            "policy_result": self.policy_result.to_dict(),
            "audit_trail": self.audit_trail.to_dict(),
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> Self:
        _check_mapping_keys(cls, data)
        return cls(
            verdict=_req(
                data, "verdict", lambda v, c: _as_enum(GateVerdict, v, c), cls.__name__
            ),
            summary=_req(data, "summary", _as_model(ReportSummary), cls.__name__),
            findings=_req(data, "findings", _as_tuple_of(_as_model(Finding)), cls.__name__),
            z3_proofs=_req(
                data, "z3_proofs", _as_tuple_of(_as_model(Z3ProofEvidence)), cls.__name__
            ),
            runtime_traces=_req(
                data, "runtime_traces", _as_tuple_of(_as_model(RuntimeTestTrace)), cls.__name__
            ),
            policy_result=_req(
                data, "policy_result", _as_model(PolicyVerificationResult), cls.__name__
            ),
            audit_trail=_req(data, "audit_trail", _as_model(AuditTrail), cls.__name__),
        )


__all__ = [
    "NON_WAIVABLE_RULES",
    "RULESET_VERSION",
    "SCHEMA_VERSION",
    "AlignedCasePair",
    "AssertionIR",
    "AssertionKind",
    "AstDeltaBundle",
    "AuditPhaseTrace",
    "AuditTrail",
    "BaselineAuditBundle",
    "CaseIR",
    "ExpectationPair",
    "FileClass",
    "Finding",
    "GateVerdict",
    "IpiDetection",
    "IpiStatus",
    "LiteralKind",
    "Pillar",
    "PolicyVerificationResult",
    "ProvenanceTag",
    "ReportSummary",
    "RuntimeAuditBundle",
    "RuntimeTestTrace",
    "Severity",
    "SolverStatus",
    "SourceSpan",
    "SutBranchGuardIR",
    "SutFunctionIR",
    "TypedLiteral",
    "VerificationReport",
    "WaiverEntry",
    "Z3ProofEvidence",
    "compute_finding_id",
]
