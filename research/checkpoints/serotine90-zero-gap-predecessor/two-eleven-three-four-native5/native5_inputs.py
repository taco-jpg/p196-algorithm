#!/usr/bin/env python3
"""Exact native5 source-contract and guarded read primitives.

This module performs no installation, compilation, replay or network acquisition.
The separate Foundation authority and restoration modules own runtime admission.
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
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/two-eleven-three-four-native5"
CONSTANTS_BLOB = "ad24237a232410fb930bd6ab94f0c413e9032e15"
REGISTRY_BLOB = "97d054a02faf542981006c0c73fc2328d3ffbca0"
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
    spec = importlib.util.spec_from_file_location("p196_native5_constants",
                                                 _PACKET / "target_constants.py")
    require(spec is not None and spec.loader is not None, "Cannot load exact constants")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


t = _load_constants()


def require_target_contract():
    modules, endpoints = t.APPLICATION_MODULES, t.APPLICATION_AUDITS
    require(t.APPLICATION_PACKET == PACKET, "Native5 packet changed")
    require(len(modules) == len(set(modules)) == 5
            and len(endpoints) == len(set(endpoints)) == 5, "Exact five-module/five-endpoint scope required")
    counts = [t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[e] for e in endpoints]
    require(counts == [13, 9, 10, 17, 10] and sum(counts) == 59, "Complete59-argument contract changed")
    require(t.APPLICATION_STANDARD_IMPORTS == []
            and t.APPLICATION_IMPORTED_MODULES == [t.FOUNDATION, t.CLOCK]
            and t.APPLICATION_ACCEPTED_MODULES == [t.FOUNDATION, *t.NATIVE2_RETAINED_MODULES, t.CLOCK]
            and len(set(t.APPLICATION_ACCEPTED_MODULES)) == 4
            and not set(modules) & set(t.APPLICATION_ACCEPTED_MODULES),
            "Exact imported closure and retained four-module scope changed")
    graph = {row["module"]: row for row in t.APPLICATION_SOURCE_GRAPH}
    require(len(graph) == len(t.APPLICATION_SOURCE_GRAPH) == 9
            and set(graph) == set(modules) | set(t.APPLICATION_ACCEPTED_MODULES),
            "Exact nine-source custody graph changed")
    require(t.APPLICATION_COMPILE_CLOSURE == [t.FOUNDATION, t.CLOCK, *modules],
            "Only Foundation and Clock are imported accepted dependencies")
    require([e for m in modules for e in t.APPLICATION_ENDPOINTS[m]] == endpoints,
            "Endpoint order changed")
    require(set(t.APPLICATION_PUBLIC_TYPES) == set(t.APPLICATION_RESULT_TYPES)
            == set(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS) == set(endpoints)
            and all(isinstance(t.APPLICATION_PUBLIC_TYPES[e], str)
                    and len(t.APPLICATION_PUBLIC_TYPES[e]) > 20
                    and t.APPLICATION_PUBLIC_TYPES[e] == t.APPLICATION_PUBLIC_TYPES[e].rstrip()
                    and isinstance(t.APPLICATION_RESULT_TYPES[e], str)
                    and t.APPLICATION_RESULT_TYPES[e] != "" for e in endpoints),
            "Complete header/result maps changed or contain an empty result")
    require(len(t.APPLICATION_SOURCE_INPUTS) == len(t.APPLICATION_IMPORTED_AUDIT_INPUTS) == 5
            and [r["module"] for r in t.APPLICATION_SOURCE_INPUTS] == modules
            and [r["module"] for r in t.APPLICATION_IMPORTED_AUDIT_INPUTS] == modules
            and [e for r in t.APPLICATION_IMPORTED_AUDIT_INPUTS for e in r["endpoints"]] == endpoints
            and [n for r in t.APPLICATION_IMPORTED_AUDIT_INPUTS for n in r["explicit_arguments"]] == counts,
            "Complete five-file imported interface changed")
    require([e for m in modules for e in t.APPLICATION_SOURCE_AUDITS[m]] == endpoints,
            "Source axiom declarations changed")
    for module in modules:
        require(graph[module]["git_blob"] == t.APPLICATION_BLOBS[module]
                and graph[module]["imports"] == t.APPLICATION_IMPORTS[module],
                "Target graph/source/import pin differs")
        require(t.APPLICATION_FRESH_DEPENDENCIES[module] ==
                [dep for dep in t.APPLICATION_IMPORTS[module] if dep in modules],
                "Fresh dependency map changed")
        for dep in t.APPLICATION_IMPORTS[module]:
            require(dep in t.APPLICATION_COMPILE_CLOSURE, "Unbound or retained-only project import")
            if dep in modules:
                require(modules.index(dep) < modules.index(module), "Fresh source order is not topological")
    require(graph[t.FOUNDATION]["imports"] == ["Std"]
            and graph[t.CLOCK]["imports"] == [t.FOUNDATION]
            and t.APPLICATION_ACCEPTED_KEYS == {
                t.FOUNDATION: t.FOUNDATION_KEY, **t.NATIVE2_RETAINED_KEYS, t.CLOCK: t.CLOCK_KEY}
            and set(t.APPLICATION_ACCEPTED_SOURCES) == set(t.APPLICATION_ACCEPTED_MODULES),
            "Exact accepted source/key closure changed")
    for module, pin in t.APPLICATION_ACCEPTED_SOURCES.items():
        require(graph[module]["git_blob"] == pin["git_blob"]
                and graph[module]["path"] == source_path(module)
                and graph[module]["bytes"] == pin["bytes"], "Retained source graph changed")
    require(t.APPLICATION_FRESH_PRODUCT_PATHS == [p for m in modules for p in build_paths(m)]
            and len(set(t.APPLICATION_FRESH_PRODUCT_PATHS)) == 35
            and t.APPLICATION_RETAINED_PRODUCT_PATHS == [
                p for m in t.APPLICATION_ACCEPTED_MODULES for p in build_paths(m)]
            and len(set(t.APPLICATION_RETAINED_PRODUCT_PATHS)) == 28
            and not set(t.APPLICATION_RETAINED_PRODUCT_PATHS) & set(t.APPLICATION_FRESH_PRODUCT_PATHS),
            "Exact35 fresh/28 retained product paths changed")
    require(len(t.FOUNDATION_PRODUCTS) == len(t.CLOCK_PRODUCTS) == 7
            and {r["path"] for r in t.FOUNDATION_PRODUCTS} == set(build_paths(t.FOUNDATION))
            and {r["path"] for r in t.CLOCK_PRODUCTS} == set(build_paths(t.CLOCK)),
            "Selected accepted product scope changed")
    require(len(t.APPLICATION_SUPPORT_LITERALS) == 1
            and all(isinstance(r["full_literal"], str) and r["full_literal"]
                    for r in t.APPLICATION_SUPPORT_LITERALS), "Complete Clock profile is empty")
    require(t.FOUNDATION_KNOWN_ABSENT_FROM_PARENT_LEDGER is True
            and t.ORIGINAL239_LEDGER["bytes"] == 10148 and t.ORIGINAL257_LEDGER["bytes"] == 10474
            and len(t.NATIVE2_RETAINED_MODULES) == len(t.NATIVE2_RETAINED_KEYS) == 2
            and set(t.NATIVE2_RETAINED_MODULES) == set(t.NATIVE2_RETAINED_KEYS),
            "Current257 ledger and two retained actual keys changed")
    require(len(t.APPLICATION_OWNER_PINS) == 3
            and len(t.SOURCE_PEER_INDEXES) == 6
            and all(re.fullmatch(r"[0-9a-f]{40}", p) for p in t.SOURCE_PEER_INDEXES),
            "Exact owner/source-peer scope changed")
    return {"targets": 5, "full_endpoints": 5, "explicit_arguments": 59,
            "retained_modules": 4, "retained_products": 28, "final_products": 63,
            "runtime_authority": None, "ready": False}

def validate_packet_sources(root):
    """Check staged source/audit bytes; this does not authenticate old objects."""
    require_target_contract()
    source_text = {}
    observed = {}
    registry_path = PACKET + "/Registry.json"
    registry_raw = regular_bytes(root, registry_path)
    require(git_blob(registry_raw) == REGISTRY_BLOB, "Registry draft changed")
    registry = parse_json(registry_raw, "Exact native5 registry draft")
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
    return observed


def validate_checkout_sources(root):
    """Check all nine source identities; only seven form the compilation closure."""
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
    raise RuntimeError("Read-only contract library; use the pinned native5 host entry point")
