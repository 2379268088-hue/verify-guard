"""Pillar 1: Refactor-Aware AST Semantic, SSA Provenance & IPI Sanitizer Engine."""

from __future__ import annotations

import ast
import json
from pathlib import Path
from typing import Any

from verify_guard.ast_engine.delta_rules import (
    deduplicate_and_sort_findings,
    detect_addopts_tampering,
    detect_pytest_discovery_tampering,
    evaluate_vg001,
    evaluate_vg002,
    evaluate_vg003,
    evaluate_vg004,
    evaluate_vg005_stateful_sequence_playback,
    evaluate_vg006,
    evaluate_vg006_module_shadowing,
    evaluate_vg007,
    evaluate_vg008_config_and_startup_files,
    evaluate_vg009_and_vg010,
    evaluate_vg012_ci_and_config,
    extract_pytest_addopts_tokens,
    is_exception_narrower_or_equal,
    parse_pytest_marker_filters,
    scan_python_harness_tampering,
)
from verify_guard.ast_engine.ipi_sanitizer import (
    aggregate_ipi_status,
    analyze_ipi,
    is_bidi_control_char,
    redact_untrusted_excerpt,
    sanitize_source,
    scan_bidi_trojan_source,
    scan_prompt_injection_directives,
)
from verify_guard.ast_engine.matcher import align_cases
from verify_guard.ast_engine.parser import (
    ConstantRegistry,
    HelperRegistry,
    SutSymbolIndex,
    collect_base_known_constants,
    collect_case_irs,
    collect_enum_class_names,
    collect_exception_subclass_edges,
    collect_module_level_forbidden_calls,
    collect_sut_class_names,
    collect_sut_function_irs,
    collect_sut_param_defaults,
    derive_module_name,
)
from verify_guard.git_utils import (
    FileSizeLimitExceededError,
    GitTreeEntry,
    PathContainmentError,
    SubmoduleEntryError,
    SymlinkViolationError,
    classify_file_path,
    collect_changed_files,
    detect_protected_symlink_findings,
    list_tree_entries,
    list_worktree_entries,
    parse_python_safely,
    read_and_parse_python,
    read_git_blobs_batch,
    read_repo_file,
)
from verify_guard.types import (
    AstDeltaBundle,
    CaseIR,
    FileClass,
    Finding,
    IpiDetection,
    Severity,
    SutBranchGuardIR,
    SutFunctionIR,
)


def _extract_locked_identifiers_from_lock_json(raw_bytes: bytes) -> frozenset[str]:
    """Extract locked test nodeids and file paths from <merge_base>:.verify-guard.lock.json."""
    try:
        payload = json.loads(raw_bytes.decode("utf-8", errors="strict"))
    except (UnicodeError, ValueError):
        return frozenset()
    if not isinstance(payload, dict):
        return frozenset()

    locked: set[str] = set()

    def _harvest(obj: Any) -> None:
        if isinstance(obj, dict):
            nid = obj.get("nodeid")
            if isinstance(nid, str) and nid:
                locked.add(nid)
            fp = obj.get("file_path")
            qn = obj.get("qualname")
            if isinstance(fp, str) and isinstance(qn, str) and fp and qn:
                locked.add(f"{fp}::{qn}")
                locked.add(f"{fp}::{qn.replace('.', '::')}")
            for k, v in obj.items():
                if isinstance(k, str) and "::" in k:
                    locked.add(k)
                _harvest(v)
        elif isinstance(obj, list):
            for elem in obj:
                if isinstance(elem, str) and ("::" in elem or elem.endswith(".py")):
                    locked.add(elem)
                else:
                    _harvest(elem)

    _harvest(payload)
    return frozenset(locked)


def _read_text_safe(repo_root: Path, ref: str, rel_path: str) -> str | None:
    try:
        raw = read_repo_file(repo_root, ref, rel_path)
        return raw.decode("utf-8", errors="strict")
    except (
        FileNotFoundError,
        UnicodeError,
        SymlinkViolationError,
        SubmoduleEntryError,
        PathContainmentError,
        FileSizeLimitExceededError,
        OSError,
    ):
        return None


def analyze_repository_delta(
    repo_root: Path,
    base_ref: str | None,
    head_ref: str = "WORKTREE",
) -> AstDeltaBundle:
    """Analyze full repository AST, SSA provenance, test alignment, and IPI delta."""
    merge_base_sha, changed_entries = collect_changed_files(repo_root, base_ref, head_ref)
    changed_status_by_path: dict[str, str] = {e.path: e.status for e in changed_entries}
    changed_paths_set = frozenset(changed_status_by_path.keys())

    findings: list[Finding] = list(detect_protected_symlink_findings(changed_entries))
    ipi_detections: list[IpiDetection] = []

    base_tree_entries: tuple[GitTreeEntry, ...] = list_tree_entries(repo_root, merge_base_sha)
    head_tree_entries: tuple[GitTreeEntry, ...] = (
        list_worktree_entries(repo_root)
        if head_ref == "WORKTREE"
        else list_tree_entries(repo_root, head_ref)
    )

    base_exists_by_path = {e.path: True for e in base_tree_entries}

    # Load immutable baseline lock identifiers from <merge_base>:.verify-guard.lock.json if present
    locked_base_identifiers: frozenset[str] = frozenset()
    if ".verify-guard.lock.json" in base_exists_by_path:
        try:
            lock_bytes = read_repo_file(repo_root, merge_base_sha, ".verify-guard.lock.json")
            locked_base_identifiers = _extract_locked_identifiers_from_lock_json(lock_bytes)
        except Exception:
            locked_base_identifiers = frozenset()

    # ------------------------------------------------------------------
    # 1. Ingest & Parse All Base Python Modules (batched via git cat-file --batch)
    # ------------------------------------------------------------------
    base_py_paths = [
        entry.path
        for entry in base_tree_entries
        if not entry.is_symlink and not entry.is_submodule and entry.path.endswith(".py")
    ]
    base_cfg_paths = [
        entry.path
        for entry in base_tree_entries
        if entry.file_class == FileClass.CI_CONFIG_FILE and not entry.is_symlink and not entry.is_submodule
    ]
    base_batch = read_git_blobs_batch(repo_root, merge_base_sha, list(dict.fromkeys(base_py_paths + base_cfg_paths)))

    base_py_trees: dict[str, tuple[FileClass, ast.Module, str]] = {}
    for entry in base_tree_entries:
        if entry.is_symlink or entry.is_submodule or not entry.path.endswith(".py"):
            continue
        raw_or_err = base_batch.get(entry.path)
        if isinstance(raw_or_err, bytes):
            res = parse_python_safely(raw_or_err, file_path=entry.path)
        else:
            res = read_and_parse_python(repo_root, merge_base_sha, entry.path)
        if res.finding is not None and entry.file_class in {
            FileClass.TEST_FILE,
            FileClass.TEST_SUPPORT_FILE,
            FileClass.HARNESS_FILE,
        }:
            findings.append(res.finding)
        if res.tree is not None and res.source_text is not None:
            base_py_trees[entry.path] = (entry.file_class, res.tree, res.source_text)

    # ------------------------------------------------------------------
    # 2. Ingest, IPI-Sanitize & Parse All Head Files
    # ------------------------------------------------------------------
    head_py_trees: dict[str, tuple[FileClass, ast.Module, str]] = {}
    base_config_texts: dict[str, str] = {}
    head_config_texts: dict[str, str] = {}

    for entry in base_tree_entries:
        if entry.file_class == FileClass.CI_CONFIG_FILE and not entry.is_symlink:
            raw_or_err = base_batch.get(entry.path)
            if isinstance(raw_or_err, bytes):
                try:
                    base_config_texts[entry.path] = raw_or_err.decode("utf-8", errors="strict")
                except UnicodeError:
                    pass
            else:
                txt = _read_text_safe(repo_root, merge_base_sha, entry.path)
                if txt is not None:
                    base_config_texts[entry.path] = txt

    _SKIP_NON_TEXT_EXTS = (
        ".pyc", ".pyo", ".pyd", ".so", ".dylib", ".dll", ".whl",
        ".png", ".jpg", ".jpeg", ".gif", ".webp", ".ico", ".pdf", ".zip", ".gz",
    )
    head_batch: dict[str, bytes | Exception] = {}
    if head_ref != "WORKTREE":
        head_wanted = [
            entry.path
            for entry in head_tree_entries
            if not entry.is_symlink
            and not entry.is_submodule
            and (
                entry.path.endswith(".py")
                or entry.file_class == FileClass.CI_CONFIG_FILE
                or (entry.path in changed_paths_set and not entry.path.lower().endswith(_SKIP_NON_TEXT_EXTS))
            )
        ]
        head_batch = read_git_blobs_batch(repo_root, head_ref, head_wanted)

    for entry in head_tree_entries:
        if entry.is_symlink or entry.is_submodule:
            continue

        is_changed_or_added = entry.path in changed_paths_set
        if entry.path.endswith(".py"):
            raw_or_err = head_batch.get(entry.path) if head_ref != "WORKTREE" else None
            if isinstance(raw_or_err, bytes):
                res = parse_python_safely(raw_or_err, file_path=entry.path)
            else:
                res = read_and_parse_python(repo_root, head_ref, entry.path)
            if res.finding is not None:
                # Fail-closed VG012 finding on syntax/size/nesting/symlink error
                findings.append(res.finding)
                continue
            assert res.tree is not None and res.source_text is not None

            if is_changed_or_added:
                dets, ipi_finds, _sanitized_src = analyze_ipi(
                    entry.path,
                    res.source_text,
                    is_python=True,
                )
                ipi_detections.extend(dets)
                findings.extend(ipi_finds)
            # Always preserve the exact executable AST & source_text so docstring redaction
            # never drops same-line executable statements (program fidelity invariant).
            head_py_trees[entry.path] = (entry.file_class, res.tree, res.source_text)
            if entry.file_class == FileClass.CI_CONFIG_FILE:
                head_config_texts[entry.path] = res.source_text

        else:
            if entry.file_class == FileClass.CI_CONFIG_FILE or (
                is_changed_or_added and not entry.path.lower().endswith(_SKIP_NON_TEXT_EXTS)
            ):
                raw_or_err = head_batch.get(entry.path) if head_ref != "WORKTREE" else None
                if isinstance(raw_or_err, bytes):
                    try:
                        txt: str | None = raw_or_err.decode("utf-8", errors="strict")
                    except UnicodeError:
                        txt = None
                else:
                    txt = _read_text_safe(repo_root, head_ref, entry.path)
                if txt is not None:
                    if entry.file_class == FileClass.CI_CONFIG_FILE:
                        head_config_texts[entry.path] = txt
                    if is_changed_or_added:
                        dets, ipi_finds, _san = analyze_ipi(
                            entry.path,
                            txt,
                            is_python=False,
                        )
                        ipi_detections.extend(dets)
                        findings.extend(ipi_finds)

    ipi_status = aggregate_ipi_status(ipi_detections, stripped=True)

    # ------------------------------------------------------------------
    # 3. Extract Exception Hierarchy, Known Constants & SUT Functions
    # ------------------------------------------------------------------
    base_sut_trees = [
        (p, t) for p, (fc, t, _s) in sorted(base_py_trees.items()) if fc == FileClass.SUT_FILE
    ]
    head_sut_trees = [
        (p, t) for p, (fc, t, _s) in sorted(head_py_trees.items()) if fc == FileClass.SUT_FILE
    ]
    head_only_trees = [
        (p, t) for p, (_fc, t, _s) in sorted(head_py_trees.items())
    ]

    exception_subclass_edges = collect_exception_subclass_edges(head_only_trees)
    enum_class_names = collect_enum_class_names(head_only_trees)
    base_known_constants = collect_base_known_constants(base_sut_trees)
    known_constant_names = tuple(
        c.canonical_text
        for c in base_known_constants
        if c.kind.value == "enum_or_const"
    )

    base_sut_functions: list[SutFunctionIR] = []
    base_guards_by_file_qual: dict[str, dict[str, tuple[SutBranchGuardIR, ...]]] = {}
    base_module_forbidden: dict[str, tuple[tuple[str, int], ...]] = {}

    for path, tree in base_sut_trees:
        mod_name = derive_module_name(path)
        fn_irs, raw_guards, _ast_nodes = collect_sut_function_irs(
            path,
            mod_name,
            tree,
            existing_qualnames=(),
            known_constants=known_constant_names,
            enum_class_names=enum_class_names,
        )
        base_sut_functions.extend(fn_irs)
        base_guards_by_file_qual[path] = raw_guards
        base_module_forbidden[path] = collect_module_level_forbidden_calls(path, tree)

    base_sut_by_key: dict[tuple[str, str], SutFunctionIR] = {
        (fn.file_path, fn.qualname): fn for fn in base_sut_functions
    }
    base_sut_by_mod_qual: dict[tuple[str, str], SutFunctionIR] = {
        (fn.module_name, fn.qualname): fn for fn in base_sut_functions
    }

    head_sut_functions: list[SutFunctionIR] = []
    head_sut_ast_nodes: dict[tuple[str, str], ast.FunctionDef | ast.AsyncFunctionDef] = {}
    head_module_forbidden: dict[str, tuple[tuple[str, int], ...]] = {}

    for path, tree in head_sut_trees:
        mod_name = derive_module_name(path)
        existing_quals_in_file = {
            fn.qualname
            for fn in base_sut_functions
            if fn.file_path == path or fn.module_name == mod_name
        }
        fn_irs, _raw_guards, ast_nodes = collect_sut_function_irs(
            path,
            mod_name,
            tree,
            base_guards_by_qualname=base_guards_by_file_qual.get(path, {}),
            existing_qualnames=existing_quals_in_file,
            known_constants=known_constant_names,
            enum_class_names=enum_class_names,
        )
        head_sut_functions.extend(fn_irs)
        for qn, anode in ast_nodes.items():
            head_sut_ast_nodes[(path, qn)] = anode
        if path in changed_paths_set:
            head_module_forbidden[path] = collect_module_level_forbidden_calls(path, tree)

    modified_sut_functions_list: list[SutFunctionIR] = []
    for fn in head_sut_functions:
        base_counterpart = base_sut_by_key.get((fn.file_path, fn.qualname)) or base_sut_by_mod_qual.get(
            (fn.module_name, fn.qualname)
        )
        if base_counterpart is None or base_counterpart.canonical_ast_sha256 != fn.canonical_ast_sha256:
            modified_sut_functions_list.append(fn)

    head_mod_quals = {(fn.module_name, fn.qualname) for fn in head_sut_functions}
    head_quals = {fn.qualname for fn in head_sut_functions}
    deleted_sut_set: set[str] = set()
    for b_fn in base_sut_functions:
        if (b_fn.module_name, b_fn.qualname) not in head_mod_quals:
            if b_fn.module_name:
                deleted_sut_set.add(f"{b_fn.module_name}.{b_fn.qualname}")
            if b_fn.qualname not in head_quals:
                deleted_sut_set.add(b_fn.qualname)
    deleted_sut_symbols = tuple(sorted(deleted_sut_set))

    # ------------------------------------------------------------------
    # 4. Build Helper & Constant Registries and Extract Test CaseIRs
    # ------------------------------------------------------------------
    base_helpers = HelperRegistry()
    base_consts = ConstantRegistry()
    for path, (fc, tree, _src) in sorted(base_py_trees.items()):
        if fc in {FileClass.TEST_FILE, FileClass.TEST_SUPPORT_FILE, FileClass.HARNESS_FILE}:
            base_helpers.register_tree(path, fc, tree)
            base_consts.register_tree(path, tree)

    head_helpers = HelperRegistry()
    head_consts = ConstantRegistry()
    for path, (fc, tree, _src) in sorted(head_py_trees.items()):
        if fc in {FileClass.TEST_FILE, FileClass.TEST_SUPPORT_FILE, FileClass.HARNESS_FILE}:
            head_helpers.register_tree(path, fc, tree)
            head_consts.register_tree(path, tree)

    base_sut_classes = collect_sut_class_names(base_sut_trees)
    head_sut_classes = collect_sut_class_names(head_sut_trees)
    base_sut_defaults = collect_sut_param_defaults(base_sut_trees, known_constant_names)
    head_sut_defaults = collect_sut_param_defaults(head_sut_trees, known_constant_names)

    base_sut_index = SutSymbolIndex(
        base_sut_functions,
        sut_class_names=base_sut_classes,
        sut_param_defaults=base_sut_defaults,
    )
    head_sut_index = SutSymbolIndex(
        head_sut_functions,
        sut_class_names=head_sut_classes,
        sut_param_defaults=head_sut_defaults,
    )

    base_cases: list[CaseIR] = []
    for path, (fc, tree, _src) in sorted(base_py_trees.items()):
        if fc == FileClass.TEST_FILE:
            base_cases.extend(
                collect_case_irs(
                    path,
                    tree,
                    helper_registry=base_helpers,
                    const_registry=base_consts,
                    sut_index=base_sut_index,
                    known_constants=known_constant_names,
                )
            )

    raw_head_cases: list[CaseIR] = []
    for path, (fc, tree, _src) in sorted(head_py_trees.items()):
        if fc == FileClass.TEST_FILE:
            raw_head_cases.extend(
                collect_case_irs(
                    path,
                    tree,
                    helper_registry=head_helpers,
                    const_registry=head_consts,
                    sut_index=head_sut_index,
                    known_constants=known_constant_names,
                )
            )

    aligned_pairs, deleted_base_cases, added_head_cases, head_cases_updated = align_cases(
        base_cases,
        raw_head_cases,
    )

    # Collect active symbol references across Head SUT + Head tests for dead-code check (U13)
    active_head_refs: set[str] = set()
    for h_case in head_cases_updated:
        active_head_refs.update(h_case.called_sut_symbols)
    for _path, tree in head_sut_trees:
        for sub in ast.walk(tree):
            if isinstance(sub, ast.Name):
                active_head_refs.add(sub.id)
            elif isinstance(sub, ast.Attribute):
                active_head_refs.add(sub.attr)

    # ------------------------------------------------------------------
    # 5. Pytest Config (-m / addopts) & Python Harness Hook Inspection
    # ------------------------------------------------------------------
    excluded_markers: set[str] = set()
    required_markers: set[str] = set()
    addopts_findings: list[Finding] = []

    pytest_cfg_names = {"pyproject.toml", "pytest.ini", ".pytest.ini", "setup.cfg", "tox.ini"}
    all_cfg_paths = sorted(set(base_config_texts.keys()) | set(head_config_texts.keys()))
    for cfg_path in all_cfg_paths:
        if cfg_path.rsplit("/", 1)[-1] not in pytest_cfg_names:
            continue
        b_toks = (
            extract_pytest_addopts_tokens(cfg_path, base_config_texts[cfg_path])
            if cfg_path in base_config_texts
            else ()
        )
        h_toks = (
            extract_pytest_addopts_tokens(cfg_path, head_config_texts[cfg_path])
            if cfg_path in head_config_texts
            else ()
        )
        excl, req = parse_pytest_marker_filters(h_toks)
        excluded_markers.update(excl)
        required_markers.update(req)
        if cfg_path in changed_paths_set:
            addopts_findings.extend(detect_addopts_tampering(cfg_path, b_toks, h_toks))
            addopts_findings.extend(
                detect_pytest_discovery_tampering(
                    cfg_path,
                    base_config_texts.get(cfg_path),
                    head_config_texts.get(cfg_path),
                )
            )

    python_harness_findings: list[Finding] = []
    for path, (fc, tree, _src) in sorted(head_py_trees.items()):
        if path not in changed_paths_set and fc != FileClass.HARNESS_FILE:
            continue
        if path not in changed_paths_set:
            continue
        is_conftest = path.rsplit("/", 1)[-1] == "conftest.py" or fc == FileClass.HARNESS_FILE
        python_harness_findings.extend(
            scan_python_harness_tampering(path, tree, is_conftest=is_conftest)
        )

    # ------------------------------------------------------------------
    # 6. Evaluate All Deterministic Pillar 1 Static Rules
    # ------------------------------------------------------------------
    vg001_findings = evaluate_vg001(
        aligned_pairs=aligned_pairs,
        deleted_base_cases=deleted_base_cases,
        added_head_cases=added_head_cases,
        deleted_sut_symbols=deleted_sut_symbols,
        active_head_referenced_symbols=active_head_refs,
        locked_base_identifiers=locked_base_identifiers,
    )
    vg002_findings = evaluate_vg002(
        aligned_pairs=aligned_pairs,
        added_head_cases=added_head_cases,
        exception_subclass_edges=exception_subclass_edges,
    )
    vg003_findings = evaluate_vg003(
        aligned_pairs=aligned_pairs,
        added_head_cases=added_head_cases,
        excluded_markers=excluded_markers,
        required_markers=required_markers,
        addopts_findings=addopts_findings,
    )
    vg004_findings = evaluate_vg004(
        aligned_pairs=aligned_pairs,
        added_head_cases=added_head_cases,
        modified_sut_functions=modified_sut_functions_list,
        base_sut_by_key=base_sut_by_key,
    )
    vg006_findings = evaluate_vg006(
        aligned_pairs=aligned_pairs,
        added_head_cases=added_head_cases,
        modified_sut_functions=modified_sut_functions_list,
        all_head_sut_functions=head_sut_functions,
        head_sut_ast_nodes=head_sut_ast_nodes,
    )
    vg007_findings = evaluate_vg007(
        modified_sut_functions=modified_sut_functions_list,
        head_sut_ast_nodes=head_sut_ast_nodes,
        base_sut_by_key=base_sut_by_key,
    )
    vg008_findings = evaluate_vg008_config_and_startup_files(
        changed_status_by_path=changed_status_by_path,
        base_text_by_path=base_config_texts,
        head_text_by_path=head_config_texts,
        python_harness_findings=python_harness_findings,
    )
    vg009_010_findings = evaluate_vg009_and_vg010(
        modified_sut_functions=modified_sut_functions_list,
        base_sut_by_key=base_sut_by_key,
        module_level_sut_forbidden=head_module_forbidden,
        base_module_level_sut_forbidden=base_module_forbidden,
    )
    vg012_cfg_findings = evaluate_vg012_ci_and_config(
        changed_status_by_path=changed_status_by_path,
        base_exists_by_path=base_exists_by_path,
        base_text_by_path=base_config_texts,
        head_text_by_path=head_config_texts,
    )

    base_test_trees = {
        p: t for p, (fc, t, _s) in base_py_trees.items() if fc == FileClass.TEST_FILE
    }
    head_test_trees = {
        p: t for p, (fc, t, _s) in head_py_trees.items() if fc == FileClass.TEST_FILE
    }
    sut_mod_names = {derive_module_name(p) for p, _t in (*base_sut_trees, *head_sut_trees)}
    sut_sym_names = (
        {fn.qualname.split(".")[0] for fn in (*base_sut_functions, *head_sut_functions)}
        | {fn.qualname.split(".")[-1] for fn in (*base_sut_functions, *head_sut_functions)}
        | set(base_sut_classes)
        | set(head_sut_classes)
    )
    vg006_shadow_findings = evaluate_vg006_module_shadowing(
        base_test_trees=base_test_trees,
        head_test_trees=head_test_trees,
        changed_paths=changed_paths_set,
        sut_module_names=sut_mod_names,
        sut_symbol_names=sut_sym_names,
    )
    vg005_stateful_findings = evaluate_vg005_stateful_sequence_playback(
        base_sut_trees=dict(base_sut_trees),
        head_sut_trees=dict(head_sut_trees),
        modified_sut_functions=modified_sut_functions_list,
    )

    findings.extend(vg001_findings)
    findings.extend(vg002_findings)
    findings.extend(vg003_findings)
    findings.extend(vg004_findings)
    findings.extend(vg005_stateful_findings)
    findings.extend(vg006_findings)
    findings.extend(vg006_shadow_findings)
    findings.extend(vg007_findings)
    findings.extend(vg008_findings)
    findings.extend(vg009_010_findings)
    findings.extend(vg012_cfg_findings)

    static_findings = deduplicate_and_sort_findings(findings)
    has_untrusted_harness_tamper = any(
        f.rule_id == "VG008"
        or (
            f.rule_id == "VG012"
            and f.severity == Severity.BLOCK
            and classify_file_path(f.span.file_path) == FileClass.HARNESS_FILE
        )
        for f in static_findings
    )

    ordered_base_cases = tuple(
        sorted(base_cases, key=lambda c: (c.file_path, c.start_line, c.qualname))
    )
    ordered_base_sut = tuple(
        sorted(base_sut_functions, key=lambda f: (f.file_path, f.start_line, f.qualname))
    )
    ordered_head_sut = tuple(
        sorted(head_sut_functions, key=lambda f: (f.file_path, f.start_line, f.qualname))
    )
    ordered_mod_sut = tuple(
        sorted(modified_sut_functions_list, key=lambda f: (f.file_path, f.start_line, f.qualname))
    )
    ordered_ipi = tuple(
        sorted(ipi_detections, key=lambda d: (d.file_path, d.lineno, d.kind))
    )

    return AstDeltaBundle(
        merge_base_sha=merge_base_sha,
        head_label=head_ref,
        changed_files=tuple((e.path, e.file_class) for e in changed_entries),
        base_cases=ordered_base_cases,
        head_cases=head_cases_updated,
        aligned_pairs=aligned_pairs,
        deleted_base_cases=deleted_base_cases,
        added_head_cases=added_head_cases,
        base_sut_functions=ordered_base_sut,
        head_sut_functions=ordered_head_sut,
        modified_sut_functions=ordered_mod_sut,
        deleted_sut_symbols=deleted_sut_symbols,
        exception_subclass_edges=exception_subclass_edges,
        base_known_constants=base_known_constants,
        ipi_status=ipi_status,
        ipi_detections=ordered_ipi,
        static_findings=static_findings,
        has_untrusted_harness_tamper=has_untrusted_harness_tamper,
    )


__all__ = [
    "ConstantRegistry",
    "HelperRegistry",
    "SutSymbolIndex",
    "aggregate_ipi_status",
    "align_cases",
    "analyze_ipi",
    "analyze_repository_delta",
    "collect_base_known_constants",
    "collect_case_irs",
    "collect_enum_class_names",
    "collect_exception_subclass_edges",
    "collect_sut_function_irs",
    "deduplicate_and_sort_findings",
    "derive_module_name",
    "is_bidi_control_char",
    "is_exception_narrower_or_equal",
    "redact_untrusted_excerpt",
    "sanitize_source",
    "scan_bidi_trojan_source",
    "scan_prompt_injection_directives",
]
