#!/usr/bin/env python3
"""Inactive next9 read-only source contract and guarded input primitives.
No parent object is accepted, installed, compiled, replayed or acquired here.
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
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/source35-correlated-zero-prefix-nine-source-native"
CONSTANTS_BLOB = "3bb430cdb7e663421da741247bdf694b163f7bea"
REGISTRY_BLOB = "019b1f96b13ce4671b88523ecc26ab6ddb6d2f0a"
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
    spec = importlib.util.spec_from_file_location("p196_correlated_zero_prefix_nine_constants",
                                                 _PACKET / "target_constants.py")
    require(spec is not None and spec.loader is not None, "Cannot load exact constants")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


t = _load_constants()


def require_target_contract():
    modules, endpoints = t.APPLICATION_MODULES, t.APPLICATION_AUDITS
    require(t.APPLICATION_PACKET == PACKET, "Next9 packet changed")
    require(len(modules) == len(set(modules)) == 9
            and len(endpoints) == len(set(endpoints)) == 10,
            "Exactly9 new modules and10 complete endpoints are required")
    counts = [t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e] for e in endpoints]
    require(counts == [10, 9, 13, 24, 13, 24, 13, 11, 13, 13]
            and sum(counts) == 143, "Complete143-argument scope changed")
    parents = t.EXPECTED_PARENT_MODULES
    require(len(parents) == len(set(parents)) == 37
            and not set(parents) & set(modules),
            "Expected successful parent37/new9 partition changed")
    graph = {row["module"]: row for row in t.APPLICATION_SOURCE_GRAPH}
    require(len(graph) == len(t.APPLICATION_SOURCE_GRAPH) == 46
            and set(graph) == set(parents) | set(modules),
            "Complete46-source custody graph changed")
    require(len(t.APPLICATION_COMPILE_CLOSURE) == len(set(t.APPLICATION_COMPILE_CLOSURE)) == 39
            and len(t.APPLICATION_IMPORTED_MODULES) == len(set(t.APPLICATION_IMPORTED_MODULES)) == 30
            and set(t.APPLICATION_COMPILE_CLOSURE) == set(modules) | set(t.APPLICATION_IMPORTED_MODULES)
            and set(t.APPLICATION_IMPORTED_MODULES) <= set(parents),
            "The39-source mathematical closure must stay separate from46-source custody")
    require(t.APPLICATION_STANDARD_IMPORTS == []
            and [e for m in modules for e in t.APPLICATION_ENDPOINTS[m]] == endpoints,
            "Full endpoint/import ordering changed")
    require(set(t.APPLICATION_PUBLIC_TYPES) == set(t.APPLICATION_RESULT_TYPES)
            == set(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS) == set(t.APPLICATION_SOURCE_DELIMITERS)
            == set(t.APPLICATION_AUDIT_DELIMITERS) == set(endpoints)
            and all(t.APPLICATION_SOURCE_DELIMITERS[e] == t.APPLICATION_AUDIT_DELIMITERS[e] == ":= by"
                    and isinstance(t.APPLICATION_PUBLIC_TYPES[e], str)
                    and len(t.APPLICATION_PUBLIC_TYPES[e]) > 20
                    and isinstance(t.APPLICATION_RESULT_TYPES[e], str)
                    and t.APPLICATION_RESULT_TYPES[e] != ""
                    for e in endpoints), "Complete public statement maps changed")
    require(len(t.APPLICATION_SOURCE_INPUTS) == len(t.APPLICATION_IMPORTED_AUDIT_INPUTS) == 9
            and [r["module"] for r in t.APPLICATION_SOURCE_INPUTS] == modules
            and [r["module"] for r in t.APPLICATION_IMPORTED_AUDIT_INPUTS] == modules
            and [e for r in t.APPLICATION_IMPORTED_AUDIT_INPUTS for e in r["endpoints"]] == endpoints
            and [n for r in t.APPLICATION_IMPORTED_AUDIT_INPUTS for n in r["explicit_arguments"]] == counts
            and [e for m in modules for e in t.APPLICATION_SOURCE_AUDITS[m]] == endpoints,
            "Full nine-file audit/source interface changed")
    for module in t.APPLICATION_COMPILE_CLOSURE:
        for dep in graph[module]["imports"]:
            if dep == "Std":
                require(module == t.FOUNDATION, "Unexpected standard import")
            else:
                require(dep in t.APPLICATION_COMPILE_CLOSURE
                        and t.APPLICATION_COMPILE_CLOSURE.index(dep)
                            < t.APPLICATION_COMPILE_CLOSURE.index(module),
                        "A project import is absent or not topological")
    for module in modules:
        require(graph[module]["git_blob"] == t.APPLICATION_BLOBS[module]
                and graph[module]["imports"] == t.APPLICATION_IMPORTS[module]
                and t.APPLICATION_FRESH_DEPENDENCIES[module] ==
                    [d for d in t.APPLICATION_IMPORTS[module] if d in modules],
                "Fresh module source/dependency map changed")
    require(set(t.EXPECTED_PARENT_SOURCE_PINS) == set(parents),
            "Expected parent source map is incomplete")
    for module, pin in t.EXPECTED_PARENT_SOURCE_PINS.items():
        require(graph[module]["git_blob"] == pin["git_blob"]
                and graph[module]["bytes"] == pin["bytes"]
                and graph[module]["path"] == pin["path"] == source_path(module),
                "Conditional parent source identity differs")
    require(t.EXPECTED_PARENT_PRODUCTS == [p for m in parents for p in build_paths(m)]
            and len(set(t.EXPECTED_PARENT_PRODUCTS)) == 259
            and t.APPLICATION_FRESH_PRODUCT_PATHS == [p for m in modules for p in build_paths(m)]
            and len(set(t.APPLICATION_FRESH_PRODUCT_PATHS)) == 63
            and not set(t.EXPECTED_PARENT_PRODUCTS) & set(t.APPLICATION_FRESH_PRODUCT_PATHS)
            and t.EXPECTED_FINAL_PRODUCT_PATHS ==
                [*t.EXPECTED_PARENT_PRODUCTS, *t.APPLICATION_FRESH_PRODUCT_PATHS]
            and len(set(t.EXPECTED_FINAL_PRODUCT_PATHS)) == 322,
            "Expected259 retained/63 new/322 final products changed")
    require(len(t.APPLICATION_SUPPORT_LITERALS) == 12
            and all(isinstance(r["full_literal"], str) and r["full_literal"]
                    and len(r["matching_source_modules"]) == 1
                    for r in t.APPLICATION_SUPPORT_LITERALS),
            "A full support definition is missing")
    require(len(t.EXPECTED_PARENT_OWNER_PINS) == 7
            and len(t.SOURCE_PEER_INDEXES) == 5
            and t.SOURCE_ASSEMBLY_INDEX == "f968d8276f33f3b24c5d2714b9e5c46087d7cb08"
            and t.SOURCE_ASSEMBLY_PEER == "b5e1cc24cf991ddc2987d5bb337967eb0c4a7835",
            "Frozen source-inventory correspondence changed")
    require(t.PARENT_ACCEPTANCE_STATUS == "UNBOUND_REQUIRE_ACTUAL_SUCCESSFUL_RECOVERY_OUTPUT"
            and t.PARENT_ACCEPTED_KEYS is None and t.PARENT_GENUINE_LEDGER is None
            and t.PARENT_PRODUCT_RECORDS is None
            and t.FOUNDATION_LEDGER_KEY_MUST_REMAIN_ABSENT is True,
            "The source contract must not manufacture future accepted-object authority")
    require(t.RESOURCE_LIMITS == {
        "restore_wall_seconds": 300, "native_wall_seconds": 1800,
        "native_cpu_seconds": 1800, "virtual_memory_kib": 8388608,
        "imported_audit_wall_seconds": 900, "audit_file_wall_seconds": 60,
        "lean_num_threads": 1}, "Established native resource limits changed")
    return {**t.SCOPE, "parent_authority": None, "ready": False}


def validate_packet_sources(root):
    """Check staged source/audit bytes; this does not authenticate old objects."""
    require_target_contract()
    source_text = {}
    observed = {}
    registry_path = PACKET + "/Registry.json"
    registry_raw = regular_bytes(root, registry_path)
    require(git_blob(registry_raw) == REGISTRY_BLOB, "Registry draft changed")
    registry = parse_json(registry_raw, "Exact-nine registry draft")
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
            require(raw_text.count(header + t.APPLICATION_SOURCE_DELIMITERS[endpoint]) == 1,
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
        for endpoint, header, delimiter in zip(row["endpoints"], row["full_example_headers"],
                                               row["proof_delimiters"], strict=True):
            expected = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example",
                              t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
            require(header == expected and delimiter == t.APPLICATION_AUDIT_DELIMITERS[endpoint]
                    and source.count(header + delimiter) == 1,
                    "Full imported example collision or omission: " + endpoint)
    return observed


def validate_checkout_sources(root):
    """Check all46 source identities;39 form the mathematical closure."""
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



if __name__ == "__main__":
    raise RuntimeError("Read-only next9 source library; no parent acceptance is supplied")
