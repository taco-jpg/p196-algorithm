#!/usr/bin/env python3
"""Inactive native9 input checks. No restoration, build, replay or admission entry point.

This checkpoint supplies the exact target contract and safe read-only primitives.
A future, separately reviewed original239 authentication adapter is still required.
The pending parent file is deliberately NULL-bound; receipts cannot authorize
restoration. Historical readers are reference authorities, never copied or run here.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import sys

sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
CONSTANTS_BLOB = "4cf5a16158f20ed030caee01a5e9440144c8706b"
REGISTRY_BLOB = "d50adf71c456631fdd17ad57ab93c56072a39f2a"
PENDING_PARENT_BLOB = "f1c6a1bc81dd954cb64cec5296c5a52702c29729"
MAX_TEXT_BYTES = 4 * 1024 * 1024
_PACKET = Path(__file__).resolve(strict=True).parent


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def git_blob(raw):
    require(isinstance(raw, bytes), "Git identity requires immutable bytes")
    return hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def record(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "computed_git_blob": git_blob(raw)}


def _relative(name):
    require(isinstance(name, str) and name != "" and "\\" not in name and "\0" not in name,
            "Invalid relative file name")
    p = PurePosixPath(name)
    require(not p.is_absolute() and p.as_posix() == name
            and all(part not in ("", ".", "..") for part in p.parts),
            "Noncanonical relative file name")
    return p.parts


def _stable(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_nlink, st.st_size,
            st.st_mtime_ns, st.st_ctime_ns)


def regular_bytes(root, name, max_bytes=MAX_TEXT_BYTES):
    """Read one owned regular file with path and before/after inode checks."""
    root = Path(root).resolve(strict=True)
    path = root
    parts = _relative(name)
    for ordinal, part in enumerate(parts):
        path = path / part
        st = path.lstat()
        require(not stat.S_ISLNK(st.st_mode), "Symlink in file path: " + name)
        if ordinal != len(parts) - 1:
            require(stat.S_ISDIR(st.st_mode), "Nondirectory ancestor: " + name)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= max_bytes,
            "Wrong file kind or byte bound: " + name)
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        opened = os.fstat(fd)
        require(_stable(opened) == _stable(before), "File changed before open: " + name)
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(max_bytes + 1)
        after = os.fstat(fd)
        require(_stable(after) == _stable(before) and len(raw) == before.st_size
                and _stable(path.lstat()) == _stable(before),
                "File changed while reading: " + name)
    finally:
        os.close(fd)
    return raw


def parse_json(raw, label):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, label + ": duplicate JSON key")
            result[key] = value
        return result
    def bad_constant(value):
        raise RuntimeError(label + ": nonfinite JSON constant " + value)
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=pairs, parse_constant=bad_constant)


def check_record(raw, expected, label):
    got = record(raw)
    for key in ("bytes", "sha256", "computed_git_blob"):
        if key in expected:
            require(got[key] == expected[key], label + ": wrong " + key)
    if "git_blob" in expected:
        require(got["computed_git_blob"] == expected["git_blob"], label + ": wrong Git identity")
    return got


def source_path(module):
    require(re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*(?:\.[A-Za-z][A-Za-z0-9_]*)*", module),
            "Invalid module name")
    return "lean/" + module.replace(".", "/") + ".lean"


def build_paths(module):
    source_path(module)
    tail = module.replace(".", "/")
    return ["lean/.lake/build/lib/lean/" + tail + suffix
            for suffix in (".olean", ".olean.hash", ".ilean", ".ilean.hash", ".trace")] + [
                "lean/.lake/build/ir/" + tail + suffix for suffix in (".c", ".c.hash")]


def _load_constants():
    raw = regular_bytes(_PACKET, "target_constants.py")
    require(git_blob(raw) == CONSTANTS_BLOB, "Current target constants changed")
    spec = importlib.util.spec_from_file_location("p196_inactive_native9_constants",
                                                 _PACKET / "target_constants.py")
    require(spec is not None and spec.loader is not None, "Cannot load exact constants")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


t = _load_constants()


def require_target_contract():
    modules = t.APPLICATION_MODULES
    endpoints = t.APPLICATION_AUDITS
    require(t.APPLICATION_PACKET == PACKET, "Packet changed")
    require(len(modules) == len(set(modules)) == 9
            and len(endpoints) == len(set(endpoints)) == 11, "Exact9/11 scope required")
    counts = list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values())
    require(counts == [8, 0, 10, 10, 23, 9, 9, 9, 9, 24, 9]
            and sum(counts) == 120, "Full argument contract changed")
    require(t.APPLICATION_STANDARD_IMPORTS == [], "Standard import allowance changed")
    require(len(t.APPLICATION_IMPORTED_MODULES) == len(set(t.APPLICATION_IMPORTED_MODULES)) == 12
            and len(t.APPLICATION_SOURCE_GRAPH) == 21, "Exact21-node closure required")
    graph = {row["module"]: row for row in t.APPLICATION_SOURCE_GRAPH}
    require(len(graph) == 21 and set(modules) < set(graph), "Source graph repeats or omits a module")
    require(set(t.APPLICATION_IMPORTED_MODULES) == set(graph) - set(modules),
            "Imported project closure changed")
    require([e for m in modules for e in t.APPLICATION_ENDPOINTS[m]] == endpoints,
            "Endpoint ordering changed")
    require(set(t.APPLICATION_PUBLIC_TYPES) == set(t.APPLICATION_RESULT_TYPES)
            == set(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS) == set(endpoints),
            "Full type/result maps changed")
    require([e for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS for e in row["endpoints"]] == endpoints
            and [n for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS for n in row["explicit_arguments"]] == counts,
            "Imported full examples changed")
    require([e for m in modules for e in t.APPLICATION_SOURCE_AUDITS[m]] == endpoints,
            "Source axiom declarations changed")
    for module in modules:
        require(graph[module]["git_blob"] == t.APPLICATION_BLOBS[module],
                "Graph/source pin mismatch")
        require(t.APPLICATION_FRESH_DEPENDENCIES[module] == [
            dep for dep in t.APPLICATION_IMPORTS[module] if dep in modules],
            "Fresh dependency list changed")
        for dep in t.APPLICATION_IMPORTS[module]:
            require(dep in graph, "Unbound project import")
            if dep in modules:
                require(modules.index(dep) < modules.index(module), "Fresh source order is not topological")
    require(len(t.APPLICATION_FRESH_PRODUCT_PATHS) == 63
            and len(set(t.APPLICATION_FRESH_PRODUCT_PATHS)) == 63,
            "Fresh product path scope changed")
    require(len(t.PLANNED_PARENT_MODULES_IF_ORIGINAL239_SUCCEEDS) == 63
            and len(t.PLANNED_RETAINED_MODULES_IF_ORIGINAL239_SUCCEEDS) == 64
            and len(t.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS) == 448,
            "Conditional product inventory changed")
    require(not (set(t.APPLICATION_FRESH_PRODUCT_PATHS)
                 & set(t.PLANNED_RETAINED_PRODUCT_PATHS_IF_ORIGINAL239_SUCCEEDS)),
            "Fresh and retained products overlap")
    return {"targets": 9, "full_endpoints": 11, "explicit_arguments": 120,
            "runtime_authority": None, "ready": False}


def validate_packet_sources(root):
    """Check staged source/audit bytes; this does not authenticate old objects."""
    require_target_contract()
    source_text = {}
    observed = {}
    registry_path = PACKET + "/Registry.json"
    registry_raw = regular_bytes(root, registry_path)
    require(git_blob(registry_raw) == REGISTRY_BLOB, "Registry draft changed")
    registry = parse_json(registry_raw, "Exact native9 registry draft")
    require(set(registry) == {t.APPLICATION_PROJECT}, "Registry owner set changed")
    project = registry[t.APPLICATION_PROJECT]
    require(project["id"] == t.APPLICATION_PROJECT
            and project["roots"] == project["modules"] == t.APPLICATION_MODULES
            and project["endpoints"] == t.APPLICATION_AUDITS
            and project["endpoint_modules"] == {
                endpoint: module for module in t.APPLICATION_MODULES
                for endpoint in t.APPLICATION_ENDPOINTS[module]},
            "Registry target or endpoint map changed")
    observed[registry_path] = record(registry_raw)
    for row in t.APPLICATION_SOURCE_INPUTS:
        raw = regular_bytes(root, row["path"])
        observed[row["path"]] = check_record(raw, row, row["path"])
        source_text[row["module"]] = raw.decode("utf-8")
    for module in t.APPLICATION_MODULES:
        raw_text = source_text[module]
        for endpoint in t.APPLICATION_ENDPOINTS[module]:
            header = t.APPLICATION_PUBLIC_TYPES[endpoint]
            require(raw_text.count(header + " := by") == 1,
                    "Whole public header collision or omission: " + endpoint)
        prints = re.findall(r"^#print axioms\s+([A-Za-z0-9_.]+)\s*$", raw_text, re.MULTILINE)
        qualified = [name if name.startswith("P196.") else module + "." + name for name in prints]
        require(qualified == t.APPLICATION_SOURCE_AUDITS[module], "Source axiom order changed")
    for row in t.APPLICATION_IMPORTED_AUDIT_INPUTS:
        raw = regular_bytes(root, row["path"])
        observed[row["path"]] = check_record(raw, row, row["path"])
        source = raw.decode("utf-8")
        require(len(re.findall(r"^example\b", source, re.MULTILINE)) == len(row["endpoints"]),
                "Wrong number of imported examples")
        for endpoint, header in zip(row["endpoints"], row["full_example_headers"], strict=True):
            expected = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example",
                              t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
            require(header == expected and source.count(header + " := by") == 1,
                    "Full imported example collision or omission: " + endpoint)
    candidate_path = PACKET + "/candidate-inputs.json"
    candidate_raw = regular_bytes(root, candidate_path)
    candidate = parse_json(candidate_raw, "Inactive native9 manifest")
    current_reader = regular_bytes(_PACKET, "native9_inputs.py")
    require(candidate == expected_manifest(git_blob(current_reader), None),
            "Complete inactive manifest differs from exact controller contract")
    observed[candidate_path] = record(candidate_raw)
    return observed


def validate_checkout_sources(root):
    """Check the exact current21-module source closure, never its binary authority."""
    require_target_contract()
    observed = {}
    text_by_module = {}
    for row in t.APPLICATION_SOURCE_GRAPH:
        raw = regular_bytes(root, row["path"])
        observed[row["path"]] = check_record(raw, row, row["path"])
        source = raw.decode("utf-8")
        text_by_module[row["module"]] = source
        imports = re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", source, re.MULTILINE)
        require(imports == row["imports"], "Exact source import list changed: " + row["module"])
    for row in t.APPLICATION_SOURCE_INPUTS:
        require(text_by_module[row["module"]].encode("utf-8") == regular_bytes(root, row["path"]),
                "Canonical source differs from staged source")
    for support in t.APPLICATION_SUPPORT_LITERALS:
        require(any(support["full_literal"] in text_by_module[module]
                    for module in support["matching_source_modules"]),
                "Full support definition missing: " + support["name"])
    registry_path = "lean/registry.d/" + t.APPLICATION_PROJECT + ".json"
    registry_raw = regular_bytes(root, registry_path)
    require(git_blob(registry_raw) == REGISTRY_BLOB
            and registry_raw == regular_bytes(root, PACKET + "/Registry.json"),
            "Canonical registry differs from exact staged draft")
    observed[registry_path] = record(registry_raw)
    for pin in (t.CANONICAL_VERIFIER, t.SOURCE_VALIDATOR):
        raw = regular_bytes(root, pin["path"])
        require(git_blob(raw) == pin["git_blob"], "Protected canonical engine changed")
        observed[pin["path"]] = record(raw)
    return observed


def require_fresh_products_absent(root):
    root = Path(root).resolve(strict=True)
    for name in t.APPLICATION_FRESH_PRODUCT_PATHS:
        path = root.joinpath(*_relative(name))
        require(not path.exists() and not path.is_symlink(), "Fresh product already exists: " + name)
    return list(t.APPLICATION_FRESH_PRODUCT_PATHS)


def read_pending_parent():
    raw = regular_bytes(_PACKET, "parent239-bindings.json")
    require(git_blob(raw) == PENDING_PARENT_BLOB, "Pending authority file changed without source rebinding")
    return parse_json(raw, "pending original239")


def require_bound_original239(parent):
    required = ("source_commit", "base_commit", "run_id", "job_id", "attempt", "carrier",
                "complete_member_binding", "raw_receipts", "raw_ledger", "accepted_module_keys",
                "compiled_products", "ownership_files", "current_parent_reader_path",
                "current_parent_reader_git_blob", "completed_parent_independent_review",
                "current423_ledger_membership", "current423_key_admission_policy")
    missing = [key for key in required if parent.get(key) is None]
    require(not missing, "Original239 authority is unbound: " + ", ".join(missing))
    require(parent["status"] == "BOUND_ACTUAL_ORIGINAL239_SUCCESS",
            "Actual successful parent authority is required")
    raise RuntimeError("The current checkpoint contains no reviewed original239 authentication adapter; runtime remains disabled")


def expected_manifest(controller_blob, base_commit=None):
    require(base_commit is None, "This source-only checkpoint cannot bind an active base")
    return {
        "schema": "p196-ten-four-eighteen-nine-native9-inactive-v1",
        "status": "INCOMPLETE_ORIGINAL239_AUTHENTICATION_PENDING",
        "base_commit": None, "source_commit": None, "run_id": None, "job_id": None,
        "attempt": None, "carrier": None, "acceptance": None,
        "ledger": None, "same_object_keys": None, "owners": None,
        "controller_source_git_blob": controller_blob,
        "target_constants_git_blob": CONSTANTS_BLOB, "registry_git_blob": REGISTRY_BLOB,
        "parent_binding_git_blob": PENDING_PARENT_BLOB,
        "source_annex": t.SOURCE_ANNEX_INDEX, "source_annex_peer": t.SOURCE_ANNEX_PEER,
        "targets": list(t.APPLICATION_SOURCE_INPUTS),
        "registry_path": "lean/registry.d/" + t.APPLICATION_PROJECT + ".json",
        "registry_key": t.APPLICATION_PROJECT,
        "workflow_path": t.APPLICATION_WORKFLOW, "workflow_source_git_blob": None,
        "endpoints": list(t.APPLICATION_AUDITS),
        "full_public_types": dict(t.APPLICATION_PUBLIC_TYPES),
        "full_result_types": dict(t.APPLICATION_RESULT_TYPES),
        "explicit_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "imported_audit_inputs": list(t.APPLICATION_IMPORTED_AUDIT_INPUTS),
        "source_axiom_endpoints": dict(t.APPLICATION_SOURCE_AUDITS),
        "source_graph": list(t.APPLICATION_SOURCE_GRAPH),
        "fresh_dependencies": dict(t.APPLICATION_FRESH_DEPENDENCIES),
        "resource_limits": dict(t.RESOURCE_LIMITS),
        "planned_fresh_builds": 9, "planned_first_replays": 9,
        "planned_full_endpoints": 11, "planned_full_arguments": 120,
        "conditional_preserved_products": 448, "conditional_final_products": 511,
        "conditional_count_premise": "COMPLETED_ORIGINAL239_441_PLUS_AUTHENTICATED_ORIGINAL423_7",
        "observed_preserved_products": None, "observed_final_products": None,
        "supplier_rebuild_allowed": False, "supplier_new_replay_allowed": False,
        "current_supplier_admission": None, "historical_readers_reauthored": False,
        "runtime_ready": False
    }


def main():
    require_target_contract()
    require_bound_original239(read_pending_parent())


if __name__ == "__main__":
    main()
