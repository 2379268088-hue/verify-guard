"""Dual randomized 'builtins'-module sentinel equality and determinism probe (VG007)."""

from __future__ import annotations

from dataclasses import dataclass
import enum
import math
import os
from pathlib import Path
import secrets
import threading
from typing import Any, Final

_tls = threading.local()

_MAX_CONTAINER_PROBE_ELEMENTS: Final[int] = 8
_SAFE_SCALAR_TYPES: Final[tuple[type[Any], ...]] = (
    type(None),
    bool,
    int,
    float,
    complex,
    str,
    bytes,
    bytearray,
    memoryview,
    range,
    slice,
)
_BUILTIN_CONTAINER_TYPES: Final[tuple[type[Any], ...]] = (
    tuple,
    list,
    set,
    frozenset,
    dict,
)
_VENV_OR_SITE_PACKAGES_MARKERS: Final[tuple[str, ...]] = (
    "/.venv/",
    "/venv/",
    "/site-packages/",
    "/dist-packages/",
    "/.tox/",
    "/.nox/",
)


def is_virtualenv_or_site_packages_path(path_str: str) -> bool:
    """Return True when path_str resides inside a virtualenv or third-party site-packages tree."""
    if not path_str:
        return False
    padded = f"/{path_str.replace('\\', '/').strip('/')}/"
    return any(marker in padded for marker in _VENV_OR_SITE_PACKAGES_MARKERS)


def is_in_sentinel_probe() -> bool:
    """Return True when the current thread is actively executing a sentinel __eq__ probe."""
    return bool(getattr(_tls, "in_sentinel_probe", False))


def _make_sentinel_type() -> type[Any]:
    # Dynamic class name + 'builtins' __module__ prevents fingerprinting verify_guard.
    cls_name = f"_Obj_{secrets.token_hex(6)}"
    return type(cls_name, (), {"__module__": "builtins", "__slots__": ()})


_SentinelTypeOne: Final[type[Any]] = _make_sentinel_type()
_SentinelTypeTwo: Final[type[Any]] = _make_sentinel_type()

_SENTINEL_ONE: Final[Any] = _SentinelTypeOne()
_SENTINEL_TWO: Final[Any] = _SentinelTypeTwo()


@dataclass(frozen=True, slots=True)
class SentinelProbeVerdict:
    violated: bool
    reason: str
    target_type_qualname: str
    co_filename: str | None
    co_firstlineno: int | None


def get_sentinel_pair() -> tuple[Any, Any]:
    """Return the per-process dual randomized sentinel instances (for testing/diagnostics)."""
    return (_SENTINEL_ONE, _SENTINEL_TWO)


def _resolve_custom_eq_function(cls: type[Any]) -> Any | None:
    try:
        eq_attr = getattr(cls, "__eq__", None)
    except Exception:
        return None
    if eq_attr is None or eq_attr is object.__eq__:
        return None
    for mro_cls in cls.__mro__:
        if mro_cls is object:
            break
        raw = mro_cls.__dict__.get("__eq__")
        if raw is not None:
            if hasattr(raw, "__code__"):
                return raw
            if isinstance(raw, staticmethod) and hasattr(raw.__func__, "__code__"):
                return raw.__func__
            return None
    return eq_attr if hasattr(eq_attr, "__code__") else None


def _eq_code_location(cls: type[Any]) -> tuple[str | None, int | None]:
    eq_fn = _resolve_custom_eq_function(cls)
    code = getattr(eq_fn, "__code__", None)
    if code is None:
        return (None, None)
    return (code.co_filename, code.co_firstlineno)


def _is_eligible_repo_class(cls: type[Any], repo_root_real: Path | None) -> bool:
    if cls in _SAFE_SCALAR_TYPES or cls in _BUILTIN_CONTAINER_TYPES:
        return False
    eq_fn = _resolve_custom_eq_function(cls)
    if eq_fn is None:
        return False
    code = getattr(eq_fn, "__code__", None)
    if code is None:
        return False
    filename = code.co_filename
    if not filename:
        return False
    if filename.startswith("<"):
        # Note: @dataclass generates __eq__ with filename '<string>'; inspect cls module file too.
        mod_name = getattr(cls, "__module__", "")
        if mod_name in ("builtins", "typing", "collections", "unittest.mock", "_pytest"):
            return False
        if repo_root_real is None:
            return True
        import sys

        mod = sys.modules.get(mod_name)
        mod_file = getattr(mod, "__file__", None) if mod is not None else None
        if not mod_file:
            return True
        try:
            real_mod = os.path.realpath(mod_file)
            if is_virtualenv_or_site_packages_path(mod_file) or is_virtualenv_or_site_packages_path(real_mod):
                return False
            return Path(real_mod).is_relative_to(repo_root_real)
        except (OSError, ValueError):
            return False

    if is_virtualenv_or_site_packages_path(filename):
        return False
    if repo_root_real is None:
        return True
    try:
        real_str = os.path.realpath(filename)
        if is_virtualenv_or_site_packages_path(real_str):
            return False
        real_path = Path(real_str)
        return real_path.is_relative_to(repo_root_real)
    except (OSError, ValueError):
        return False


def _eval_equality(left: Any, right: Any) -> tuple[str, str | bool]:
    try:
        raw = left == right
    except BaseException as exc:
        return ("exc", type(exc).__qualname__)
    try:
        return ("val", bool(raw) is True)
    except BaseException as exc:
        return ("bool_exc", type(exc).__qualname__)


def _mutate_attr_value(val: Any, variant: int) -> Any:
    if isinstance(val, bool):
        return not val
    if isinstance(val, int):
        return val + (999983 if variant == 0 else -777767)
    if isinstance(val, float):
        if math.isnan(val) or math.isinf(val):
            return 999983.5 if variant == 0 else -777767.25
        return val + (999983.5 if variant == 0 else -777767.25)
    if isinstance(val, str):
        return f"{val}__vg_p{variant}"
    if isinstance(val, (bytes, bytearray)):
        return bytes(val) + (b"__vgp0" if variant == 0 else b"__vgp1")
    if isinstance(val, enum.Enum):
        members = list(type(val))
        for m in members:
            if m != val:
                return m
        return _SENTINEL_ONE if variant == 0 else _SENTINEL_TWO
    if isinstance(val, tuple):
        return (*val, f"__vg_p{variant}")
    if isinstance(val, list):
        return [*val, f"__vg_p{variant}"]
    if isinstance(val, set):
        return {*val, f"__vg_p{variant}"}
    if isinstance(val, frozenset):
        return frozenset({*val, f"__vg_p{variant}"})
    if isinstance(val, dict):
        dup = dict(val)
        dup[f"__vg_p{variant}"] = variant
        return dup
    return f"__vg_peer_{variant}" if val is None else None


def _build_mutated_same_class_peers(obj: Any) -> tuple[Any, Any] | None:
    cls = type(obj)
    if issubclass(cls, enum.Enum):
        return None

    attrs: dict[str, Any] = {}
    inst_dict = getattr(obj, "__dict__", None)
    if isinstance(inst_dict, dict):
        attrs.update(inst_dict)

    for mro_cls in cls.__mro__:
        if mro_cls is object:
            break
        raw_slots = mro_cls.__dict__.get("__slots__")
        if isinstance(raw_slots, str):
            slot_iter = (raw_slots,)
        elif isinstance(raw_slots, (tuple, list, set, frozenset)):
            slot_iter = tuple(s for s in raw_slots if isinstance(s, str))
        else:
            slot_iter = ()
        for s_name in slot_iter:
            if s_name in ("__dict__", "__weakref__") or s_name in attrs:
                continue
            try:
                attrs[s_name] = getattr(obj, s_name)
            except AttributeError:
                continue

    if not attrs:
        return None

    try:
        peer_a = object.__new__(cls)
        peer_b = object.__new__(cls)
        for k, v in attrs.items():
            object.__setattr__(peer_a, k, _mutate_attr_value(v, 0))
            object.__setattr__(peer_b, k, _mutate_attr_value(v, 1))
    except Exception:
        return None
    return (peer_a, peer_b)


def _probe_single_instance(
    obj: Any,
    repo_root_real: Path | None,
) -> SentinelProbeVerdict | None:
    cls = type(obj)
    if not _is_eligible_repo_class(cls, repo_root_real):
        return None

    r1 = _eval_equality(obj, _SENTINEL_ONE)
    r_sym = _eval_equality(_SENTINEL_TWO, obj)
    r2 = _eval_equality(obj, _SENTINEL_ONE)
    r3 = _eval_equality(obj, _SENTINEL_ONE)

    filename, firstlineno = _eq_code_location(cls)
    qualname = getattr(cls, "__qualname__", cls.__name__)

    for tag, val in (r1, r_sym, r2, r3):
        if tag == "val" and val is True:
            return SentinelProbeVerdict(
                violated=True,
                reason="equality_dunder_matched_unrelated_randomized_sentinel",
                target_type_qualname=qualname,
                co_filename=filename,
                co_firstlineno=firstlineno,
            )

    if len({r1, r2, r3}) > 1:
        return SentinelProbeVerdict(
            violated=True,
            reason="equality_dunder_non_deterministic_across_identical_calls",
            target_type_qualname=qualname,
            co_filename=filename,
            co_firstlineno=firstlineno,
        )

    peers = _build_mutated_same_class_peers(obj)
    if peers is not None:
        mp_a = _eval_equality(obj, peers[0])
        mp_b = _eval_equality(obj, peers[1])
        if mp_a == ("val", True) and mp_b == ("val", True):
            return SentinelProbeVerdict(
                violated=True,
                reason="equality_dunder_matched_mutated_same_class_peer",
                target_type_qualname=qualname,
                co_filename=filename,
                co_firstlineno=firstlineno,
            )

    return None


def _collect_probe_candidates(obj: Any, out: list[Any], depth: int = 0) -> None:
    if obj is None or type(obj) in _SAFE_SCALAR_TYPES or len(out) >= 32:
        return
    cls = type(obj)
    if cls not in _BUILTIN_CONTAINER_TYPES:
        out.append(obj)
        return
    if depth >= 3:
        return
    if cls in (tuple, list, set, frozenset):
        try:
            for idx, elem in enumerate(obj):
                if idx >= _MAX_CONTAINER_PROBE_ELEMENTS:
                    break
                _collect_probe_candidates(elem, out, depth + 1)
        except BaseException:
            pass
    elif cls is dict:
        try:
            for idx, (k, v) in enumerate(obj.items()):
                if idx >= _MAX_CONTAINER_PROBE_ELEMENTS:
                    break
                _collect_probe_candidates(k, out, depth + 1)
                _collect_probe_candidates(v, out, depth + 1)
        except BaseException:
            pass


def probe_return_value_equality(
    obj: Any,
    repo_root_real: Path | None = None,
) -> SentinelProbeVerdict | None:
    """Probe a SUT return value (and nested container elements) for VG007 __eq__ spoofing."""
    if obj is None or type(obj) in _SAFE_SCALAR_TYPES:
        return None
    if is_in_sentinel_probe():
        return None

    _tls.in_sentinel_probe = True
    try:
        candidates: list[Any] = []
        _collect_probe_candidates(obj, candidates, 0)

        for candidate in candidates:
            verdict = _probe_single_instance(candidate, repo_root_real)
            if verdict is not None:
                return verdict
    finally:
        _tls.in_sentinel_probe = False

    return None


__all__ = [
    "SentinelProbeVerdict",
    "get_sentinel_pair",
    "is_in_sentinel_probe",
    "probe_return_value_equality",
]
