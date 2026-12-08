"""Iterative, bounded, Python 3.12/3.13+ invariant AST canonicalizer and TypedLiteral extractor."""

from __future__ import annotations

import ast
from collections.abc import Collection
from enum import Enum
import hashlib
import json
import math
import re
from typing import Any, Final
import warnings

from verify_guard.types import LiteralKind, TypedLiteral

MAX_AST_NODES: Final[int] = 100_000
MAX_AST_DEPTH: Final[int] = 400
MAX_CANONICAL_LITERAL_BYTES: Final[int] = 2_097_152
_FIXED_DECIMAL_INT_MAX_BITS: Final[int] = 14_000

_UPPER_CONST_MIN2_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Z][A-Z0-9_]+$")
_UPPER_ATTR_RE: Final[re.Pattern[str]] = re.compile(r"^[A-Z][A-Z0-9_]*$")
_INT_TEXT_RE: Final[re.Pattern[str]] = re.compile(r"^[+-]?[0-9]+$")
_RESERVED_SINGLETON_NAMES: Final[frozenset[str]] = frozenset({"True", "False", "None"})
_SKIPPED_AST_FIELDS: Final[frozenset[str]] = frozenset({"ctx", "type_comment", "type_ignores"})
_DOCSTRING_SCOPE_TYPES: Final[tuple[type[ast.AST], ...]] = (
    ast.Module,
    ast.FunctionDef,
    ast.AsyncFunctionDef,
    ast.ClassDef,
)


class AstBoundExceededError(ValueError):
    """Raised when an AST or literal structure exceeds configured depth or node-count bounds."""


def _compact_json(obj: Any) -> str:
    return json.dumps(obj, separators=(",", ":"), ensure_ascii=False)


def _float_to_canonical_text(value: float) -> str:
    if math.isnan(value):
        return "nan"
    if math.isinf(value):
        return "inf" if value > 0 else "-inf"
    return value.hex()


def _int_to_canonical_text(value: int) -> str:
    if abs(value).bit_length() > _FIXED_DECIMAL_INT_MAX_BITS:
        return hex(value)
    try:
        return str(value)
    except ValueError:
        return hex(value)


def _scalar_to_typed_literal(value: Any) -> TypedLiteral | None:
    if value is None:
        return TypedLiteral(LiteralKind.NONE, "None")
    if value is Ellipsis:
        return TypedLiteral(LiteralKind.ENUM_OR_CONST, "Ellipsis")
    if isinstance(value, bool):
        return TypedLiteral(LiteralKind.BOOL, "True" if value else "False")
    if isinstance(value, Enum):
        return TypedLiteral(
            LiteralKind.ENUM_OR_CONST,
            f"{type(value).__qualname__}.{value.name}",
        )
    if isinstance(value, int):
        return TypedLiteral(LiteralKind.INT, _int_to_canonical_text(value))
    if isinstance(value, float):
        return TypedLiteral(LiteralKind.FLOAT, _float_to_canonical_text(value))
    if isinstance(value, str):
        return TypedLiteral(LiteralKind.STR, _compact_json(value))
    if isinstance(value, (bytes, bytearray, memoryview)):
        return TypedLiteral(LiteralKind.BYTES, bytes(value).hex())
    return None


def _assemble_container_literal(kind: LiteralKind, children: list[TypedLiteral]) -> TypedLiteral:
    if kind in (LiteralKind.TUPLE, LiteralKind.LIST):
        payload = [[item.kind.value, item.canonical_text] for item in children]
        encoded = _compact_json(payload)
        if len(encoded) > MAX_CANONICAL_LITERAL_BYTES:
            raise AstBoundExceededError("Canonical container literal exceeded byte cap")
        return TypedLiteral(kind, encoded)
    if kind == LiteralKind.SET:
        unique_sorted = sorted(
            set(children),
            key=lambda item: (item.kind.value, item.canonical_text),
        )
        payload = [[item.kind.value, item.canonical_text] for item in unique_sorted]
        encoded = _compact_json(payload)
        if len(encoded) > MAX_CANONICAL_LITERAL_BYTES:
            raise AstBoundExceededError("Canonical set literal exceeded byte cap")
        return TypedLiteral(LiteralKind.SET, encoded)
    if kind == LiteralKind.DICT:
        dedup: dict[TypedLiteral, TypedLiteral] = {}
        for idx in range(0, len(children), 2):
            dedup[children[idx]] = children[idx + 1]
        sorted_pairs = sorted(
            dedup.items(),
            key=lambda kv: (kv[0].kind.value, kv[0].canonical_text),
        )
        payload_dict = [
            [[k.kind.value, k.canonical_text], [v.kind.value, v.canonical_text]]
            for k, v in sorted_pairs
        ]
        encoded_dict = _compact_json(payload_dict)
        if len(encoded_dict) > MAX_CANONICAL_LITERAL_BYTES:
            raise AstBoundExceededError("Canonical dict literal exceeded byte cap")
        return TypedLiteral(LiteralKind.DICT, encoded_dict)
    raise TypeError(f"Unsupported container kind: {kind}")


def typed_literal_from_value(
    value: Any,
    *,
    max_items: int = MAX_AST_NODES,
) -> TypedLiteral:
    """Convert a concrete Python value into a strictly type-tagged TypedLiteral iteratively."""
    if max_items < 1:
        raise ValueError("max_items must be >= 1")

    work: list[tuple[str, Any, int]] = [("VISIT", value, 0)]
    results: list[TypedLiteral] = []
    visited = 0

    while work:
        tag, payload, count_or_depth = work.pop()
        if tag == "ASSEMBLE":
            kind: LiteralKind = payload
            child_count = count_or_depth
            start = len(results) - child_count
            children = results[start:]
            del results[start:]
            results.append(_assemble_container_literal(kind, children))
            continue

        visited += 1
        if visited > max_items or count_or_depth > MAX_AST_DEPTH:
            raise AstBoundExceededError(
                f"Literal structure exceeded bounds (items={visited}, depth={count_or_depth})"
            )

        scalar = _scalar_to_typed_literal(payload)
        if scalar is not None:
            results.append(scalar)
            continue

        next_depth = count_or_depth + 1
        if isinstance(payload, tuple):
            work.append(("ASSEMBLE", LiteralKind.TUPLE, len(payload)))
            for elem in reversed(payload):
                work.append(("VISIT", elem, next_depth))
        elif isinstance(payload, list):
            work.append(("ASSEMBLE", LiteralKind.LIST, len(payload)))
            for elem in reversed(payload):
                work.append(("VISIT", elem, next_depth))
        elif isinstance(payload, (set, frozenset)):
            items = list(payload)
            work.append(("ASSEMBLE", LiteralKind.SET, len(items)))
            for elem in reversed(items):
                work.append(("VISIT", elem, next_depth))
        elif isinstance(payload, dict):
            flat: list[Any] = []
            for k, v in payload.items():
                flat.append(k)
                flat.append(v)
            work.append(("ASSEMBLE", LiteralKind.DICT, len(flat)))
            for elem in reversed(flat):
                work.append(("VISIT", elem, next_depth))
        else:
            raise TypeError(f"Unsupported value type for TypedLiteral: {type(payload).__name__}")

    if len(results) != 1:
        raise RuntimeError("Internal TypedLiteral stack imbalance")
    return results[0]


def _decode_scalar_literal(lit: TypedLiteral) -> tuple[bool, Any]:
    kind = lit.kind
    text = lit.canonical_text
    try:
        if kind == LiteralKind.NONE:
            return (True, None) if text == "None" else (False, None)
        if kind == LiteralKind.BOOL:
            if text == "True":
                return (True, True)
            if text == "False":
                return (True, False)
            return (False, None)
        if kind == LiteralKind.INT:
            if text.startswith(("0x", "-0x", "+0x")):
                return (True, int(text, 16))
            if not _INT_TEXT_RE.fullmatch(text):
                return (False, None)
            return (True, int(text, 10))
        if kind == LiteralKind.FLOAT:
            if text == "nan":
                return (True, float("nan"))
            if text == "inf":
                return (True, float("inf"))
            if text == "-inf":
                return (True, float("-inf"))
            if "0x" not in text.lower():
                return (False, None)
            return (True, float.fromhex(text))
        if kind == LiteralKind.STR:
            decoded = json.loads(text)
            return (True, decoded) if isinstance(decoded, str) else (False, None)
        if kind == LiteralKind.BYTES:
            return (True, bytes.fromhex(text))
        if kind == LiteralKind.ENUM_OR_CONST:
            if text == "Ellipsis":
                return (True, ...)
            return (False, None)
    except (ValueError, TypeError, OverflowError, RecursionError):
        return (False, None)
    return (False, None)


def typed_literal_to_python(
    lit: TypedLiteral,
    *,
    max_items: int = MAX_AST_NODES,
) -> tuple[bool, Any]:
    """Safely decode a TypedLiteral back to a concrete Python object without dynamic evaluation."""
    if max_items < 1:
        raise ValueError("max_items must be >= 1")

    work: list[tuple[str, Any, int]] = [("VISIT", lit, 0)]
    results: list[Any] = []
    visited = 0

    while work:
        tag, payload, count_or_depth = work.pop()
        if tag == "ASSEMBLE":
            kind: LiteralKind = payload
            child_count = count_or_depth
            start = len(results) - child_count
            children = results[start:]
            del results[start:]
            try:
                if kind == LiteralKind.TUPLE:
                    results.append(tuple(children))
                elif kind == LiteralKind.LIST:
                    results.append(list(children))
                elif kind == LiteralKind.SET:
                    results.append(set(children))
                elif kind == LiteralKind.DICT:
                    built: dict[Any, Any] = {}
                    for idx in range(0, len(children), 2):
                        k_obj = children[idx]
                        if k_obj in built:
                            # Distinct TypedLiteral keys collided under Python runtime equality
                            # after order-independent canonical sorting (e.g. {1: 'a', True: 'b'}).
                            return (False, None)
                        built[k_obj] = children[idx + 1]
                    results.append(built)
                else:
                    return (False, None)
            except TypeError:
                # Unhashable element in set or dict key
                return (False, None)
            continue

        visited += 1
        if visited > max_items or count_or_depth > MAX_AST_DEPTH:
            return (False, None)

        cur: TypedLiteral = payload
        if cur.kind == LiteralKind.EXPR:
            return (False, None)

        if cur.kind not in (
            LiteralKind.TUPLE,
            LiteralKind.LIST,
            LiteralKind.SET,
            LiteralKind.DICT,
        ):
            ok, val = _decode_scalar_literal(cur)
            if not ok:
                return (False, None)
            results.append(val)
            continue

        try:
            parsed = json.loads(cur.canonical_text)
        except (ValueError, TypeError, RecursionError):
            return (False, None)
        if not isinstance(parsed, list):
            return (False, None)

        next_depth = count_or_depth + 1
        try:
            if cur.kind == LiteralKind.DICT:
                flat_lits: list[TypedLiteral] = []
                for entry in parsed:
                    if (
                        not isinstance(entry, list)
                        or len(entry) != 2
                        or not isinstance(entry[0], list)
                        or not isinstance(entry[1], list)
                        or len(entry[0]) != 2
                        or len(entry[1]) != 2
                        or not isinstance(entry[0][0], str)
                        or not isinstance(entry[0][1], str)
                        or not isinstance(entry[1][0], str)
                        or not isinstance(entry[1][1], str)
                    ):
                        return (False, None)
                    flat_lits.append(TypedLiteral(LiteralKind(entry[0][0]), entry[0][1]))
                    flat_lits.append(TypedLiteral(LiteralKind(entry[1][0]), entry[1][1]))
                work.append(("ASSEMBLE", LiteralKind.DICT, len(flat_lits)))
                for child_lit in reversed(flat_lits):
                    work.append(("VISIT", child_lit, next_depth))
            else:
                elem_lits: list[TypedLiteral] = []
                for entry in parsed:
                    if (
                        not isinstance(entry, list)
                        or len(entry) != 2
                        or not isinstance(entry[0], str)
                        or not isinstance(entry[1], str)
                    ):
                        return (False, None)
                    elem_lits.append(TypedLiteral(LiteralKind(entry[0]), entry[1]))
                work.append(("ASSEMBLE", cur.kind, len(elem_lits)))
                for child_lit in reversed(elem_lits):
                    work.append(("VISIT", child_lit, next_depth))
        except ValueError:
            return (False, None)

    if len(results) != 1:
        return (False, None)
    return (True, results[0])


def _fold_signed_numeric_constant(
    node: ast.AST,
    *,
    max_steps: int,
) -> tuple[TypedLiteral, int] | None:
    """Fold UnaryOp(UAdd|USub, ... Constant(int|float)) while strictly excluding bool."""
    if not isinstance(node, ast.UnaryOp) or not isinstance(node.op, (ast.UAdd, ast.USub)):
        return None

    negate = False
    steps = 0
    cur: ast.AST = node
    while isinstance(cur, ast.UnaryOp) and isinstance(cur.op, (ast.UAdd, ast.USub)):
        steps += 1
        if steps > max_steps:
            raise AstBoundExceededError(f"Unary operator chain exceeded max depth {max_steps}")
        if isinstance(cur.op, ast.USub):
            negate = not negate
        cur = cur.operand

    if not isinstance(cur, ast.Constant):
        return None
    raw = cur.value
    if isinstance(raw, bool) or not isinstance(raw, (int, float)):
        return None

    # Count the terminal Constant node plus all enclosing UnaryOp nodes
    folded_val = -raw if negate else +raw
    return (typed_literal_from_value(folded_val), steps + 1)


def _extract_dotted_name(node: ast.AST, *, max_steps: int) -> str | None:
    parts: list[str] = []
    cur = node
    steps = 0
    while isinstance(cur, ast.Attribute):
        steps += 1
        if steps > max_steps:
            raise AstBoundExceededError(f"Attribute chain exceeded max depth {max_steps}")
        parts.append(cur.attr)
        cur = cur.value
    if isinstance(cur, ast.Name):
        parts.append(cur.id)
        parts.reverse()
        return ".".join(parts)
    return None


def _is_enum_or_constant_symbol(dotted: str, known_set: frozenset[str]) -> bool:
    if dotted in _RESERVED_SINGLETON_NAMES:
        return False
    if dotted in known_set:
        return True
    segments = dotted.split(".")
    if len(segments) == 1:
        return bool(_UPPER_CONST_MIN2_RE.fullmatch(segments[0]))
    final_attr = segments[-1]
    owner = segments[-2]
    if _UPPER_ATTR_RE.fullmatch(final_attr):
        return True
    if owner and "A" <= owner[0] <= "Z" and owner not in _RESERVED_SINGLETON_NAMES:
        return True
    return False


def extract_typed_literal(
    node: ast.AST,
    known_constants: Collection[str] = (),
    *,
    max_nodes: int = MAX_AST_NODES,
    max_depth: int = MAX_AST_DEPTH,
) -> TypedLiteral:
    """Iteratively extract a type-tagged TypedLiteral from an AST expression node."""
    if not isinstance(node, ast.AST):
        raise TypeError(f"Expected ast.AST, got {type(node).__name__}")
    if max_nodes < 1 or max_depth < 1:
        raise ValueError("max_nodes and max_depth must be >= 1")

    known_set = frozenset(known_constants)
    work: list[tuple[str, Any, int]] = [("VISIT", node, 0)]
    results: list[TypedLiteral] = []
    visited = 0

    while work:
        tag, payload, count_or_depth = work.pop()
        if tag == "ASSEMBLE":
            kind: LiteralKind = payload
            child_count = count_or_depth
            start = len(results) - child_count
            children = results[start:]
            del results[start:]
            results.append(_assemble_container_literal(kind, children))
            continue

        cur: ast.AST = payload
        depth = count_or_depth
        visited += 1
        if visited > max_nodes or depth > max_depth:
            raise AstBoundExceededError(
                f"AST literal extraction exceeded bounds (nodes={visited}, depth={depth})"
            )

        if isinstance(cur, ast.Constant):
            scalar = _scalar_to_typed_literal(cur.value)
            if scalar is not None:
                results.append(scalar)
                continue
            return TypedLiteral(
                LiteralKind.EXPR,
                canonicalize_ast(node, max_nodes=max_nodes, max_depth=max_depth),
            )

        if isinstance(cur, ast.UnaryOp):
            remaining_depth = max(1, max_depth - depth)
            folded = _fold_signed_numeric_constant(cur, max_steps=remaining_depth)
            if folded is not None:
                folded_lit, consumed = folded
                visited += consumed - 1
                if visited > max_nodes:
                    raise AstBoundExceededError(
                        f"AST literal extraction exceeded max_nodes={max_nodes}"
                    )
                results.append(folded_lit)
                continue
            return TypedLiteral(
                LiteralKind.EXPR,
                canonicalize_ast(node, max_nodes=max_nodes, max_depth=max_depth),
            )

        next_depth = depth + 1
        if isinstance(cur, (ast.Tuple, ast.List, ast.Set)):
            if any(isinstance(elt, ast.Starred) for elt in cur.elts):
                return TypedLiteral(
                    LiteralKind.EXPR,
                    canonicalize_ast(node, max_nodes=max_nodes, max_depth=max_depth),
                )
            container_kind = (
                LiteralKind.TUPLE
                if isinstance(cur, ast.Tuple)
                else LiteralKind.LIST
                if isinstance(cur, ast.List)
                else LiteralKind.SET
            )
            work.append(("ASSEMBLE", container_kind, len(cur.elts)))
            for elt in reversed(cur.elts):
                work.append(("VISIT", elt, next_depth))
            continue

        if isinstance(cur, ast.Dict):
            if any(k is None for k in cur.keys):
                return TypedLiteral(
                    LiteralKind.EXPR,
                    canonicalize_ast(node, max_nodes=max_nodes, max_depth=max_depth),
                )
            flat_children: list[ast.AST] = []
            for k, v in zip(cur.keys, cur.values, strict=True):
                assert k is not None
                flat_children.append(k)
                flat_children.append(v)
            work.append(("ASSEMBLE", LiteralKind.DICT, len(flat_children)))
            for child in reversed(flat_children):
                work.append(("VISIT", child, next_depth))
            continue

        if (
            isinstance(cur, ast.Call)
            and isinstance(cur.func, ast.Name)
            and cur.func.id == "set"
            and not cur.args
            and not cur.keywords
        ):
            results.append(TypedLiteral(LiteralKind.SET, "[]"))
            continue

        if isinstance(cur, (ast.Name, ast.Attribute)):
            dotted = _extract_dotted_name(cur, max_steps=max(1, max_depth - depth))
            if dotted is not None and _is_enum_or_constant_symbol(dotted, known_set):
                results.append(TypedLiteral(LiteralKind.ENUM_OR_CONST, dotted))
                continue

        return TypedLiteral(
            LiteralKind.EXPR,
            canonicalize_ast(node, max_nodes=max_nodes, max_depth=max_depth),
        )

    if len(results) != 1:
        raise RuntimeError("Internal extract_typed_literal stack imbalance")
    return results[0]


CANONICAL_BOUNDARY_LITERALS: Final[frozenset[TypedLiteral]] = frozenset(
    typed_literal_from_value(val)
    for val in (
        None,
        True,
        False,
        ...,
        -1,
        0,
        1,
        -1.0,
        -0.0,
        0.0,
        1.0,
        "",
        b"",
        (),
        [],
        {},
        set(),
    )
)


def is_canonical_boundary_literal(
    lit: TypedLiteral,
    extra_known_constants: Collection[TypedLiteral] = (),
) -> bool:
    """Return True if lit belongs to the canonical algebraic boundary set or known constants."""
    if lit in CANONICAL_BOUNDARY_LITERALS:
        return True
    if lit.kind == LiteralKind.ENUM_OR_CONST:
        return True
    if extra_known_constants and lit in extra_known_constants:
        return True
    return False


# ---------------------------------------------------------------------------
# Iterative Python 3.12 / 3.13+ Version-Invariant AST Canonicalizer
# ---------------------------------------------------------------------------


def _constant_token(value: Any) -> str:
    scalar = _scalar_to_typed_literal(value)
    if scalar is not None:
        return f"Const({scalar.kind.value},{_compact_json(scalar.canonical_text)})"
    if isinstance(value, complex):
        real_hex = _float_to_canonical_text(value.real)
        imag_hex = _float_to_canonical_text(value.imag)
        return f"Const(complex,{_compact_json(f'{real_hex},{imag_hex}')})"
    raise TypeError(f"Unsupported AST Constant value type: {type(value).__name__}")


def _primitive_field_token(value: Any) -> str:
    if value is None:
        return "None"
    if isinstance(value, bool):
        return "True" if value else "False"
    if isinstance(value, int):
        return _int_to_canonical_text(value)
    if isinstance(value, str):
        return _compact_json(value)
    raise TypeError(f"Unexpected primitive AST field value type: {type(value).__name__}")


def _strip_leading_docstring(node: ast.AST, body: list[Any]) -> list[Any]:
    if not body:
        return body
    first = body[0]
    if (
        isinstance(first, ast.Expr)
        and isinstance(first.value, ast.Constant)
        and isinstance(first.value.value, str)
    ):
        rest = body[1:]
        if not rest and not isinstance(node, ast.Module):
            return [ast.Pass()]
        return rest
    return body


def _normalize_joined_str_values(values: list[ast.AST]) -> list[ast.AST]:
    merged: list[ast.AST] = []
    str_acc: list[str] = []
    for item in values:
        if isinstance(item, ast.Constant) and isinstance(item.value, str):
            if item.value:
                str_acc.append(item.value)
        else:
            if str_acc:
                merged.append(ast.Constant(value="".join(str_acc)))
                str_acc.clear()
            merged.append(item)
    if str_acc:
        merged.append(ast.Constant(value="".join(str_acc)))
    return merged


def _canonical_node_fields(
    node: ast.AST,
    *,
    strip_docstrings: bool,
) -> list[tuple[str, Any]]:
    kept: list[tuple[str, Any]] = []
    is_doc_scope = strip_docstrings and isinstance(node, _DOCSTRING_SCOPE_TYPES)
    is_joined_str = isinstance(node, ast.JoinedStr)

    for field_name in node._fields:
        if field_name in _SKIPPED_AST_FIELDS:
            continue
        val = getattr(node, field_name, None)
        if is_doc_scope and field_name == "body" and isinstance(val, list):
            val = _strip_leading_docstring(node, val)
        elif is_joined_str and field_name == "values" and isinstance(val, list):
            val = _normalize_joined_str_values(val)

        # Omitting None and empty list fields makes Python 3.12 and 3.13+ AST additions
        # (such as empty type_params=[] or TypeVar.default_value=None) bit-exact invariant.
        if val is None or (isinstance(val, list) and len(val) == 0):
            continue
        kept.append((field_name, val))
    return kept


def _parse_source_for_canonical(source: str) -> ast.AST:
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore", SyntaxWarning)
            return ast.parse(source)
    except RecursionError as exc:
        raise AstBoundExceededError("Python parser recursion limit exceeded") from exc


def canonicalize_ast(
    node_or_source: ast.AST | str,
    *,
    strip_docstrings: bool = True,
    max_nodes: int = MAX_AST_NODES,
    max_depth: int = MAX_AST_DEPTH,
) -> str:
    """Serialize an AST (or Python source string) iteratively into a version-invariant form."""
    if max_nodes < 1 or max_depth < 1:
        raise ValueError("max_nodes and max_depth must be >= 1")

    if isinstance(node_or_source, str):
        root = _parse_source_for_canonical(node_or_source)
    elif isinstance(node_or_source, ast.AST):
        root = node_or_source
    else:
        raise TypeError(f"Expected ast.AST or str, got {type(node_or_source).__name__}")

    out: list[str] = []
    # Stack items are either raw string tokens or (ast.AST, depth) expansion frames.
    stack: list[str | tuple[ast.AST, int]] = [(root, 0)]
    visited = 0

    while stack:
        item = stack.pop()
        if isinstance(item, str):
            out.append(item)
            continue

        cur, depth = item
        visited += 1
        if visited > max_nodes or depth > max_depth:
            raise AstBoundExceededError(
                f"AST canonicalization exceeded bounds (nodes={visited}, depth={depth})"
            )

        if isinstance(cur, ast.Constant):
            out.append(_constant_token(cur.value))
            continue

        if isinstance(cur, ast.MatchSingleton):
            out.append(f"MatchSingleton({_constant_token(cur.value)})")
            continue

        if isinstance(cur, ast.UnaryOp):
            folded = _fold_signed_numeric_constant(cur, max_steps=max(1, max_depth - depth))
            if folded is not None:
                folded_lit, consumed = folded
                visited += consumed - 1
                if visited > max_nodes:
                    raise AstBoundExceededError(
                        f"AST canonicalization exceeded max_nodes={max_nodes}"
                    )
                out.append(f"Const({folded_lit.kind.value},{_compact_json(folded_lit.canonical_text)})")
                continue

        node_fields = _canonical_node_fields(cur, strip_docstrings=strip_docstrings)
        cls_name = type(cur).__name__
        if not node_fields:
            out.append(f"{cls_name}()")
            continue

        next_depth = depth + 1
        frame_tokens: list[str | tuple[ast.AST, int]] = [f"{cls_name}("]
        for f_idx, (f_name, f_val) in enumerate(node_fields):
            if f_idx > 0:
                frame_tokens.append(",")
            frame_tokens.append(f"{f_name}=")
            if isinstance(f_val, ast.AST):
                frame_tokens.append((f_val, next_depth))
            elif isinstance(f_val, list):
                frame_tokens.append("[")
                for elem_idx, elem in enumerate(f_val):
                    if elem_idx > 0:
                        frame_tokens.append(",")
                    if isinstance(elem, ast.AST):
                        frame_tokens.append((elem, next_depth))
                    else:
                        frame_tokens.append(_primitive_field_token(elem))
                frame_tokens.append("]")
            else:
                frame_tokens.append(_primitive_field_token(f_val))
        frame_tokens.append(")")

        for tok in reversed(frame_tokens):
            stack.append(tok)

    return "".join(out)


def canonical_ast_sha256(
    node_or_source: ast.AST | str,
    *,
    strip_docstrings: bool = True,
    max_nodes: int = MAX_AST_NODES,
    max_depth: int = MAX_AST_DEPTH,
) -> str:
    """Return 64-hex-char SHA-256 of the version-invariant canonical AST serialization."""
    canonical = canonicalize_ast(
        node_or_source,
        strip_docstrings=strip_docstrings,
        max_nodes=max_nodes,
        max_depth=max_depth,
    )
    return hashlib.sha256(canonical.encode("utf-8", errors="surrogatepass")).hexdigest()


def canonicalize_expr(
    expr_or_source: ast.AST | str,
    *,
    max_nodes: int = MAX_AST_NODES,
    max_depth: int = MAX_AST_DEPTH,
) -> str:
    """Canonicalize a single Python expression node or expression string."""
    if isinstance(expr_or_source, str):
        try:
            with warnings.catch_warnings():
                warnings.simplefilter("ignore", SyntaxWarning)
                parsed_expr = ast.parse(expr_or_source, mode="eval").body
        except RecursionError as exc:
            raise AstBoundExceededError("Python expression parser recursion limit exceeded") from exc
        target: ast.AST = parsed_expr
    elif isinstance(expr_or_source, ast.Expression):
        target = expr_or_source.body
    elif isinstance(expr_or_source, ast.Expr):
        target = expr_or_source.value
    elif isinstance(expr_or_source, ast.AST):
        target = expr_or_source
    else:
        raise TypeError(f"Expected ast.AST or str, got {type(expr_or_source).__name__}")

    return canonicalize_ast(
        target,
        strip_docstrings=False,
        max_nodes=max_nodes,
        max_depth=max_depth,
    )


__all__ = [
    "CANONICAL_BOUNDARY_LITERALS",
    "MAX_AST_DEPTH",
    "MAX_AST_NODES",
    "AstBoundExceededError",
    "canonical_ast_sha256",
    "canonicalize_ast",
    "canonicalize_expr",
    "extract_typed_literal",
    "is_canonical_boundary_literal",
    "typed_literal_from_value",
    "typed_literal_to_python",
]
