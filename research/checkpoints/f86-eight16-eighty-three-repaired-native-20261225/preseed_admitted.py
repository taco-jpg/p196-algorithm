#!/usr/bin/env python3
"""DATA-only preseed of exactly four already admitted source/object pairs."""
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

sys.dont_write_bytecode = True


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)


def relative(value):
    need(isinstance(value, str) and value and "\0" not in value and "\\" not in value,
         "Invalid relative path")
    path = Path(value)
    need(not path.is_absolute() and ".." not in path.parts and path.as_posix() == value,
         "Noncanonical relative path")
    return path


def unlinked(path):
    need(path.is_absolute(), "Absolute physical path required")
    for ancestor in (path, *path.parents):
        need(not ancestor.is_symlink(), "Linked path component")


def exact_bytes(path, spec):
    unlinked(path)
    need(path.is_file() and stat.S_ISREG(path.lstat().st_mode)
         and path.stat().st_size == spec["bytes"], "Exact regular payload size required")
    with path.open("rb") as stream:
        raw = stream.read(spec["bytes"] + 1)
    need(len(raw) == spec["bytes"]
         and hashlib.sha256(raw).hexdigest() == spec["sha256"]
         and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
             spec["git_blob"],
         "Exact saved original payload identity differs")
    return raw


def main():
    need(len(sys.argv) == 3, "Usage: preseed_admitted.py PACKET NEW_PROVIDER_CACHE")
    packet = Path(sys.argv[1]).absolute()
    cache = Path(sys.argv[2]).absolute()
    unlinked(packet)
    unlinked(cache)
    need(packet.resolve(strict=True) == packet and cache.resolve(strict=True) == cache,
         "Canonical packet/cache roots required")
    need(cache.name == "r64-eight16-eighty-three-repaired-native-cache"
         and not (packet == cache or packet in cache.parents or cache in packet.parents),
         "Exact separate cache root required")
    pins = read_json(packet / "gate_pins.json")
    need(pins.get("schema") == "p196-r64-eight16-eighty-three-repaired-native-v1"
         and pins.get("enabled") is True
         and pins.get("new_scope") ==
             {"accepted_inputs": 47, "new_modules": 1, "new_endpoints": 1, "native_stages": 3},
         "Current enabled exact native gate required")
    for name in ("preseed_admitted.py", "CACHE_ADMITTED_TRANSPORT.json", "accepted_imports.json"):
        path = packet / name
        unlinked(path)
        need(path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == pins["files"][name],
             "Pinned DATA transport input differs")
    contract = read_json(packet / "CACHE_ADMITTED_TRANSPORT.json")
    manifest = read_json(packet / "accepted_imports.json")
    items = contract["files"]
    need(contract["cache_basename"] == cache.name
         and contract["final_payload_count_before_restoration"] == 10
         and len(items) == 8 and len(manifest["imports"]) == 47,
         "Exact four-source/four-object DATA scope differs")
    payloads = cache / "payloads"
    unlinked(payloads)
    need(payloads.is_dir() and {p.name for p in cache.iterdir()} == {"payloads"},
         "Only the existing original49 payload directory may precede this preseed")
    prior = [manifest["imports"][42][role] for role in ("source", "object")]
    prior_names = {p["sha256"] for p in prior}
    need(contract["required_existing_original49_payloads"] == [p["sha256"] for p in prior]
         and {p.name for p in payloads.iterdir()} == prior_names,
         "Exact original49 source/object preseed is required first")
    for spec in prior:
        exact_bytes(payloads / spec["sha256"], spec)
        need(stat.S_IMODE((payloads / spec["sha256"]).stat().st_mode) == 0o444,
             "Existing original49 cache mode changed")
    expected_pairs = [(index, role) for index in (43, 44, 45, 46) for role in ("source", "object")]
    need([(row["manifest_index"], row["role"]) for row in items] == expected_pairs,
         "Selected original chain inputs or ordering differs")
    expected_names = prior_names | {row["provider"]["sha256"] for row in items}
    need(len(expected_names) == 10, "Duplicate source/object payload identity")
    results = []
    for row in items:
        index, role, spec = row["manifest_index"], row["role"], row["provider"]
        module = manifest["imports"][index]
        need(module["module"] == row["module"] and module[role] == spec
             and spec["kind"] == "repository_file"
             and spec["repository"] == "taco-jpg/p196-algorithm"
             and spec["commit"] == ("dc35b894cbbb99870949752c55fdc5855e2e2752" if index == 46
                                    else "f5d120363c63386ff6cb3a8e4213c277a262995e")
             and spec["original_mode"] == 420,
             "Original admitted provider descriptor differs")
        name = relative(row["packet_file"])
        expected_name = ("original84/selected_originals/" + spec["path"].split("/selected_originals/", 1)[1]
                         if index == 46 else "original46/admission/original_recovery/original/" +
                         spec["path"].split("/original/", 1)[1])
        need(row["packet_file"] == expected_name
             and pins["files"][row["packet_file"]] == spec["sha256"],
             "Payload is not the exact pinned saved original")
        raw = exact_bytes(packet / name, spec)
        target = payloads / spec["sha256"]
        need(not target.exists() and not target.is_symlink(), "Refusing existing new cache entry")
        flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
        fd = os.open(target, flags, 0o444)
        with os.fdopen(fd, "wb") as output:
            os.fchmod(output.fileno(), 0o444)
            need(output.write(raw) == len(raw), "Incomplete exclusive DATA cache write")
            output.flush()
            os.fsync(output.fileno())
        need(exact_bytes(target, spec) == raw
             and stat.S_IMODE(target.lstat().st_mode) == 0o444,
             "Saved original cache readback differs")
        results.append({"module": row["module"], "role": role,
                        "manifest_index": index, "provider": spec,
                        "cache_relative": "payloads/" + spec["sha256"], "mode": 292})
    need({p.name for p in payloads.iterdir()} == expected_names,
         "Extra or missing cache payload after original chain preseed")
    print(json.dumps({"schema": 1, "status": "passed", "scope": "FOUR_ACCEPTED_ORIGINAL_PAIRS_DATA_ONLY",
                      "files": results, "original_provider_requests": 0, "accepted_source_compiles": 0,
                      "accepted_object_replays": 0, "native_processes": 0}, sort_keys=True), flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        print(json.dumps({"schema": 1, "status": "failed", "error_type": type(exc).__name__,
                          "message": str(exc), "partial_files": "Preserved without overwrite, unlink or retry",
                          "native_processes": 0, "original_provider_requests": 0}, sort_keys=True), flush=True)
        raise
