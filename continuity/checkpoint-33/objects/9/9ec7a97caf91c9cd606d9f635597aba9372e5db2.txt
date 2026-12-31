#!/usr/bin/env python3
"""Lossless bounded representation of the complete final FULL source binding.

This codec does not validate or weaken native acceptance. It only removes repeated
directory strings and derives duplicate selected maps from the complete tracked
tuples. The expanded binding must pass the unchanged full source contract.
"""
from __future__ import annotations
import hashlib
import json
import re

SCHEMA = "p196.full.lossless-complete-binding.v1"
MAX_WIRE = 16 * 1024 * 1024
MAX_EXPANDED = 64 * 1024 * 1024
MAX_FILES = 131072
MAX_NATIVE = 16384
MAX_MODULES = 8192
MAX_FILE_BYTES = 128 * 1024 * 1024
MAPS = ("tracked_inventory", "native_inputs", "mathematical_inputs", "source_modules_sha256")
SOURCE_KEYS = set(MAPS) | {"tracked_fingerprint_sha256", "mathematical_fingerprint_sha256",
                          "native_fingerprint_sha256", "registry_sha256", "toolchain", "counts"}
WIRE_KEYS = {"schema", "binding_metadata", "source_metadata", "directories", "tracked_rows",
             "native_indices", "mathematical_indices", "module_indices", "expanded_identity"}


def need(value, code):
    if not value:
        raise ValueError(code)


def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "CODEC_DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _value: (_ for _ in ()).throw(ValueError("CODEC_NONFINITE_JSON")))


def encoded(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                       allow_nan=False) + "\n").encode("ascii")


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def safe_path(value, directory=False):
    need(type(value) is str, "CODEC_PATH_TYPE")
    if directory and value == "":
        return value
    need(value and not value.startswith("/") and not any(c in value for c in "\0\r\n\\")
         and all(p not in ("", ".", "..") for p in value.split("/")), "CODEC_UNSAFE_PATH")
    return value


def tuple_value(value):
    need(type(value) is dict and set(value) == {"mode", "blob", "bytes", "sha256"},
         "CODEC_TRACKED_TUPLE_DOMAIN")
    need(value["mode"] in ("100644", "100755", "120000") and type(value["bytes"]) is int
         and 0 <= value["bytes"] <= MAX_FILE_BYTES
         and type(value["blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["blob"])
         and type(value["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]),
         "CODEC_TRACKED_TUPLE_VALUE")
    return value


def _encode(binding):
    need(type(binding) is dict and type(binding.get("source")) is dict, "CODEC_BINDING_DOMAIN")
    source = binding["source"]
    need(set(source) == SOURCE_KEYS, "CODEC_SOURCE_DOMAIN")
    need(all(type(source[name]) is dict for name in MAPS), "CODEC_COMPLETE_MAPS_REQUIRED")
    tracked, native, mathematical, modules = (source[name] for name in MAPS)
    need(0 < len(tracked) <= MAX_FILES and 0 < len(native) <= MAX_NATIVE
         and 0 < len(mathematical) <= MAX_NATIVE and 0 < len(modules) <= MAX_MODULES,
         "CODEC_COMPLETE_MAP_BOUNDS")
    names = sorted(tracked)
    for name in names:
        safe_path(name)
        tuple_value(tracked[name])
    directories = sorted({name.rsplit("/", 1)[0] if "/" in name else "" for name in names})
    directory_index = {name: i for i, name in enumerate(directories)}
    name_index = {name: i for i, name in enumerate(names)}
    rows = []
    for name in names:
        directory, leaf = name.rsplit("/", 1) if "/" in name else ("", name)
        value = tracked[name]
        rows.append([directory_index[directory], leaf, value["mode"], value["blob"],
                     value["bytes"], value["sha256"]])
    need(all(name in tracked and value == tracked[name] for name, value in native.items()),
         "CODEC_NATIVE_IS_EXACT_TRACKED_SUBSET")
    need(all(name in native and value == native[name]["blob"] for name, value in mathematical.items()),
         "CODEC_MATH_IS_EXACT_NATIVE_SUBSET")
    module_indices = []
    for module in sorted(modules):
        need(type(module) is str and module.startswith("P196."), "CODEC_MODULE_NAME")
        path = "lean/" + module.replace(".", "/") + ".lean"
        need(path in mathematical and modules[module] == tracked[path]["sha256"],
             "CODEC_MODULE_IS_EXACT_SOURCE")
        module_indices.append(name_index[path])
    expanded = encoded(binding)
    need(len(expanded) <= MAX_EXPANDED, "CODEC_EXPANDED_BOUND")
    value = {
        "schema": SCHEMA,
        "binding_metadata": {k: v for k, v in binding.items() if k != "source"},
        "source_metadata": {k: v for k, v in source.items() if k not in MAPS},
        "directories": directories, "tracked_rows": rows,
        "native_indices": [name_index[name] for name in sorted(native)],
        "mathematical_indices": [name_index[name] for name in sorted(mathematical)],
        "module_indices": module_indices, "expanded_identity": identity(expanded),
    }
    raw = encoded(value)
    need(len(raw) <= MAX_WIRE, "CODEC_WIRE_BOUND")
    return raw


def encode(binding):
    raw = _encode(binding)
    need(decode(raw) == binding, "CODEC_COMPLETE_ROUNDTRIP")
    return raw


def decode(raw):
    need(type(raw) is bytes and 0 < len(raw) <= MAX_WIRE, "CODEC_WIRE_BOUND")
    wire = parse(raw)
    need(type(wire) is dict and set(wire) == WIRE_KEYS and wire["schema"] == SCHEMA,
         "CODEC_WIRE_DOMAIN")
    need(type(wire["binding_metadata"]) is dict and "source" not in wire["binding_metadata"]
         and type(wire["source_metadata"]) is dict
         and set(wire["source_metadata"]) == SOURCE_KEYS - set(MAPS), "CODEC_METADATA_DOMAIN")
    directories, rows = wire["directories"], wire["tracked_rows"]
    need(type(directories) is list and 0 < len(directories) <= MAX_FILES
         and all(type(d) is str for d in directories)
         and directories == sorted(set(directories)), "CODEC_DIRECTORY_DOMAIN")
    for directory in directories:
        safe_path(directory, True)
    need(type(rows) is list and 0 < len(rows) <= MAX_FILES, "CODEC_TRACKED_ROW_DOMAIN")
    tracked, names, used_directories = {}, [], set()
    for row in rows:
        need(type(row) is list and len(row) == 6 and type(row[0]) is int
             and 0 <= row[0] < len(directories) and type(row[1]) is str
             and row[1] and "/" not in row[1], "CODEC_TRACKED_ROW")
        directory = directories[row[0]]
        name = directory + "/" + row[1] if directory else row[1]
        safe_path(name)
        need(name not in tracked, "CODEC_DUPLICATE_PATH")
        value = tuple_value({"mode": row[2], "blob": row[3], "bytes": row[4], "sha256": row[5]})
        tracked[name] = value
        names.append(name)
        used_directories.add(row[0])
    need(names == sorted(names) and used_directories == set(range(len(directories))),
         "CODEC_CANONICAL_PATH_DOMAIN")

    def indices(field, maximum, sorted_names=True):
        values = wire[field]
        need(type(values) is list and 0 < len(values) <= maximum
             and all(type(i) is int and 0 <= i < len(names) for i in values)
             and len(values) == len(set(values)), "CODEC_INDEX_DOMAIN_" + field)
        if sorted_names:
            need(values == sorted(values), "CODEC_INDEX_ORDER_" + field)
        return values

    native_i = indices("native_indices", MAX_NATIVE)
    math_i = indices("mathematical_indices", MAX_NATIVE)
    module_i = indices("module_indices", MAX_MODULES, False)
    need(set(math_i) <= set(native_i) and set(module_i) <= set(math_i), "CODEC_SELECTED_SUBSETS")
    modules = {}
    for i in module_i:
        path = names[i]
        need(path.startswith("lean/P196/") and path.endswith(".lean"), "CODEC_MODULE_PATH")
        module = path[5:-5].replace("/", ".")
        need(module not in modules, "CODEC_DUPLICATE_MODULE")
        modules[module] = tracked[path]["sha256"]
    need(list(modules) == sorted(modules), "CODEC_MODULE_ORDER")
    source = dict(wire["source_metadata"])
    source.update(tracked_inventory=tracked,
                  native_inputs={names[i]: dict(tracked[names[i]]) for i in native_i},
                  mathematical_inputs={names[i]: tracked[names[i]]["blob"] for i in math_i},
                  source_modules_sha256=modules)
    binding = dict(wire["binding_metadata"])
    binding["source"] = source
    expanded = encoded(binding)
    need(len(expanded) <= MAX_EXPANDED and identity(expanded) == wire["expanded_identity"],
         "CODEC_COMPLETE_EXPANDED_IDENTITY")
    need(_encode(binding) == raw, "CODEC_EXACT_CANONICAL_WIRE")
    return binding
