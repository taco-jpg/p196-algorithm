#!/usr/bin/env python3
"""Bounded immutable transport for same-policy build progress.

This transport never invokes Lean, changes a Git ref, requests an artifact,
asserts a cache hit, or admits a native run. Its private restore requires a
separately pinned Root DATA record and still grants no native-input authority.
"""
from __future__ import annotations
import argparse
import datetime
import gzip
import hashlib
import importlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import stat
import struct
import sys
import time
import zlib

SCHEMA = "p196.durable-strong-build-progress"
MAGIC = b"P196-STRONG-BUILD-SNAPSHOT-v1\n"
CHUNK = 1024 * 1024
PART_BYTES = 8 * 1024 * 1024
MAX_PARTS = 256
MAX_COMPRESSED = PART_BYTES * MAX_PARTS
MAX_MANIFEST = 32 * 1024 * 1024
MAX_INDEX = 2 * 1024 * 1024
MAX_FILE = 2 * 1024 * 1024 * 1024
MAX_CACHE_TOTAL = 64 * 1024 * 1024 * 1024
MAX_ANNEX_TOTAL = 256 * 1024 * 1024
MAX_FILES = 65536
MAX_ENTRIES = MAX_FILES + 128
MAX_WIRE = MAX_CACHE_TOTAL + MAX_ANNEX_TOTAL + MAX_MANIFEST + 1024
MAX_WALL = 330
MAX_PREPARATION = 20 * 60
POLICY_ID = "lean419-j1-stack65536-asyncfalse-warningerror-v1"
CANDIDATE = {"commit": "b283d2db20630113f53ca5f8ceff7d8212218480",
             "tree": "4efae2793ddcbb93993fda3933a239dbdb728546"}
MARKER = "p196-final-source-cache.json"
RUNTIME = "p196-runtime-binding.json"
LEDGER = "kernel-replay-ok.json"
CONTROL_NAMES = {
    "final_full_gate.py", "report_validation.py", "prepare_runtime.py",
    "run_phase.py", "vendor/check_composed_evidence.py",
    "vendor/registry_fragments.py", "workflow.yml.in",
    "compiler_policy_transition.py", "test_compiler_policy_transition.py",
    "literal_audit_validation.py", "compilation_progress.py",
    "cache_metadata_preflight.py", "binding_codec.py", "native_domain.json",
    "test_current_full.py",
}
NATIVE_CONTROL_BYTES = {
    "binding_codec.py": {
        "bytes": 8873,
        "sha256": "5fa67ae1863f19fa9d49ac75af9bd46f58e6a520d235689d6de29da4e85fdf4e"
    },
    "cache_metadata_preflight.py": {
        "bytes": 11120,
        "sha256": "4a097c0e9345935619902ea78010ae87e6a4ef96f8b0573db945b578d16f1fa3"
    },
    "compilation_progress.py": {
        "bytes": 68276,
        "sha256": "818f4451386fe938d78c23f837c9bdc8dc51cbc690974f96f7ed596238bba1c2"
    },
    "compiler_policy_transition.py": {
        "bytes": 29692,
        "sha256": "407488d7b605ff00f62bc6b88ae59c71010eb16caca1966d1214ed9e40f30c19"
    },
    "final_full_gate.py": {
        "bytes": 37038,
        "sha256": "1f05ea81e3e69db18fbaedcb04e5806a5450895f1c8035217ba52ff3edac3686"
    },
    "literal_audit_validation.py": {
        "bytes": 20821,
        "sha256": "e4df806a36be608319c2a5478768d52f0c92c899a6f227db4c1f16f17809173e"
    },
    "native_domain.json": {
        "bytes": 1894450,
        "sha256": "4aff5f0292a8dc33ea6711d51e8f307865365d1a8df73a4a47bea857e96016e4"
    },
    "prepare_runtime.py": {
        "bytes": 24753,
        "sha256": "0868f3219c216da01360ea8836208ead5ac986c441d016e96983e1831f7eeacb"
    },
    "report_validation.py": {
        "bytes": 31541,
        "sha256": "d6aab9cb12b1e9bc93b9b1744b7eac5ada3c5b4cf0c91b30d3d4dda26b83c780"
    },
    "run_phase.py": {
        "bytes": 15750,
        "sha256": "87f90ad3fa09aa6d90e3b57fa0aa1e10e6a5b61d9e4386c0ae96eb83f1c3ce98"
    },
    "test_compiler_policy_transition.py": {
        "bytes": 81363,
        "sha256": "1d50235be704902d9b9f8f3d183e2865fb5a967eb22276f07bcbf25456047bb7"
    },
    "test_current_full.py": {
        "bytes": 46982,
        "sha256": "a3529ab0ffc48581ab30e9a81d94057e3cdf8c08f2a55456b6f262ed44d93250"
    },
    "vendor/check_composed_evidence.py": {
        "bytes": 178720,
        "sha256": "ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2"
    },
    "vendor/registry_fragments.py": {
        "bytes": 3107,
        "sha256": "16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790"
    },
    "workflow.yml.in": {
        "bytes": 39183,
        "sha256": "e19f23338b58d9d2c6420e944cf6a4fd8cd57b8c3ede649d8f5f006e320f0b6b"
    }
}
STRONG_POLICY = {
    "checker_argv_prefix": [],
    "competing_thread_options": "rejected-before-native",
    "compiler_argv_prefix": [
        "-j1",
        "-s65536",
        "-DElab.async=false",
        "-DwarningAsError=true"
    ],
    "policy_id": "lean419-j1-stack65536-asyncfalse-warningerror-v1",
    "runtime_preparer_sha256": "0868f3219c216da01360ea8836208ead5ac986c441d016e96983e1831f7eeacb",
    "schema_version": 1,
    "wrapper_template_sha256": "08454aab36bac8edca53237c2445413ca06c93b008578b5501f85e46f7fae445"
}
EVIDENCE_REQUIRED = (
    "job-started.json", "source-before.json",
    "runtime/runtime-preparation.json", "canonical-verification.json",
    "cache-save-guard.json", "cache-save-phase.json", "cache-source-check.json",
    "compiler-policy-tests-phase.json", "current-full-tests-phase.json",
    "durable-progress-tests-phase.json", "durable-progress-tests.json",
    "durable-progress-preflight.json",
)
EVIDENCE_OPTIONAL = ("final-verification.json", "final-full-gate.json",
                     "literal-audits-before.json", "literal-audits-after.json")
LIMITS = {
    "part_bytes": PART_BYTES, "max_parts": MAX_PARTS,
    "compressed_bytes": MAX_COMPRESSED, "manifest_bytes": MAX_MANIFEST,
    "index_bytes": MAX_INDEX, "cache_file_bytes": MAX_FILE,
    "cache_total_bytes": MAX_CACHE_TOTAL, "annex_total_bytes": MAX_ANNEX_TOTAL,
    "cache_files": MAX_FILES, "entries": MAX_ENTRIES,
    "wall_seconds": MAX_WALL, "preparation_seconds": MAX_PREPARATION,
    "address_space_bytes": 4 * 1024 * 1024 * 1024,
    "cpu_seconds": 320, "file_descriptors": 96,
}
DEADLINE = None


def require(value, label):
    if not value:
        raise ValueError(label)


def tick():
    require(DEADLINE is None or time.monotonic() < DEADLINE, "TRANSPORT_WALL_BOUND")


def canonical(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":"),
                       ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")


def parse(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            require(key not in out, "DUPLICATE_JSON_KEY")
            out[key] = value
        return out
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _x: (_ for _ in ()).throw(ValueError("NONFINITE_JSON")))


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def pin(value, maximum=MAX_WIRE):
    require(type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 <= value["bytes"] <= maximum
            and type(value["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
            and type(value["git_blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
            "COMPLETE_EXACT_IDENTITY")
    return value


def stable(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid,
            value.st_gid, value.st_nlink, value.st_size,
            value.st_mtime_ns, value.st_ctime_ns)


def safe_path(value):
    require(type(value) is str and value and len(value.encode("utf-8")) <= 4096
            and "\\" not in value and not any(ord(c) < 32 for c in value),
            "BOUNDED_SAFE_PATH")
    p = PurePosixPath(value)
    require(not p.is_absolute() and ".." not in p.parts and p.as_posix() == value
            and all(x not in ("", ".") for x in p.parts), "CANONICAL_RELATIVE_PATH")
    return value


def parents_regular(path):
    require(all(x.is_dir() and not x.is_symlink() for x in Path(path).parents),
            "REGULAR_PARENTS")


def read_blocks(path, maximum, expected_stat=None):
    path = Path(path)
    parents_regular(path)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum,
            "BOUNDED_REGULAR_INPUT")
    require(expected_stat is None or stable(before) == expected_stat, "UNCHANGED_INPUT_BEFORE_OPEN")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    total = 0
    try:
        require(stable(os.fstat(fd)) == stable(before), "INPUT_CHANGED_ON_OPEN")
        while True:
            tick()
            block = os.read(fd, CHUNK)
            if not block:
                break
            total += len(block)
            require(total <= before.st_size and total <= maximum, "INPUT_GROWTH")
            yield block
        require(total == before.st_size and stable(os.fstat(fd)) == stable(before)
                == stable(path.lstat()), "COMPLETE_STABLE_INPUT")
    finally:
        os.close(fd)


def read_file(path, maximum):
    return b"".join(read_blocks(path, maximum))


def hash_file(path, maximum, expected_stat=None):
    before = Path(path).lstat()
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    n = 0
    for block in read_blocks(path, maximum, expected_stat):
        n += len(block)
        sha.update(block)
        git.update(block)
    return {"bytes": n, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def write_new(path, raw, mode=0o600):
    path = Path(path)
    parents_regular(path)
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, mode)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    finally:
        os.close(fd)
    require(read_file(path, max(len(raw), 1)) == raw, "WHOLE_WRITE_READBACK")
    return identity(raw)


def permission(value):
    require(type(value) is str and re.fullmatch(r"0o[0-7]{1,3}", value)
            and oct(int(value, 8)) == value, "EXACT_NONPRIVILEGED_MODE")
    return int(value, 8)


def census_stats(cache):
    cache = Path(cache)
    parents_regular(cache)
    require(cache.is_dir() and not cache.is_symlink(), "REGULAR_CACHE")
    allowed = {"build", MARKER, RUNTIME, LEDGER}
    require({x.name for x in cache.iterdir()} <= allowed, "CACHE_ROOT_DOMAIN")
    require((cache / "build").is_dir() and not (cache / "build").is_symlink(), "BUILD_DIRECTORY")
    files, directories = {}, {}
    total = 0
    for directory, children, names in os.walk(cache / "build", followlinks=False):
        tick()
        directory = Path(directory)
        rel = safe_path(directory.relative_to(cache).as_posix())
        st = directory.lstat()
        require(stat.S_ISDIR(st.st_mode) and not directory.is_symlink(), "REGULAR_CACHE_DIRECTORY")
        permission(oct(stat.S_IMODE(st.st_mode)))
        directories[rel] = stable(st)
        require(len(directories) <= MAX_FILES, "DIRECTORY_COUNT")
        for name in children:
            child = directory / name
            require(stat.S_ISDIR(child.lstat().st_mode) and not child.is_symlink(), "NO_LINKED_DIRECTORY")
        for name in names:
            path = directory / name
            rel = safe_path(path.relative_to(cache).as_posix())
            st = path.lstat()
            require(stat.S_ISREG(st.st_mode) and 0 <= st.st_size <= MAX_FILE, "REGULAR_CACHE_FILE")
            permission(oct(stat.S_IMODE(st.st_mode)))
            files[rel] = stable(st)
            total += st.st_size
            require(len(files) <= MAX_FILES and total <= MAX_CACHE_TOTAL, "COMPLETE_CACHE_BOUND")
    for name in (RUNTIME, LEDGER, MARKER):
        path = cache / name
        if path.exists() or path.is_symlink():
            st = path.lstat()
            require(stat.S_ISREG(st.st_mode) and st.st_size <= 16 * 1024 * 1024, "REGULAR_CACHE_METADATA")
            permission(oct(stat.S_IMODE(st.st_mode)))
            files[name] = stable(st)
    require(RUNTIME in files and MARKER in files, "COMPLETE_SOURCE_RUNTIME_MARKER")
    require(len(files) <= MAX_FILES + 1, "CACHE_WITH_MARKER_COUNT")
    return files, directories


class PartWriter:
    def __init__(self, output):
        self.output = Path(output)
        self.buffer = bytearray()
        self.parts = []
        self.whole = hashlib.sha256()
        self.total = 0
        self.closed = False

    def tell(self):
        return self.total

    def write(self, raw):
        require(not self.closed, "WRITER_CLOSED")
        tick()
        raw = memoryview(raw)
        self.whole.update(raw)
        self.total += len(raw)
        require(self.total <= MAX_COMPRESSED, "COMPRESSED_TOTAL_BOUND")
        at = 0
        while at < len(raw):
            n = min(PART_BYTES - len(self.buffer), len(raw) - at)
            self.buffer.extend(raw[at:at+n])
            at += n
            if len(self.buffer) == PART_BYTES:
                self.emit()
        return len(raw)

    def emit(self):
        require(self.buffer and len(self.parts) < MAX_PARTS, "PART_COUNT_BOUND")
        name = "build-progress.part-%04d.bin" % len(self.parts)
        raw = bytes(self.buffer)
        self.buffer.clear()
        observed = write_new(self.output / name, raw)
        self.parts.append({"name": name, **observed})

    def flush(self):
        return None

    def finish(self):
        require(not self.closed, "WRITER_ALREADY_FINISHED")
        if self.buffer:
            self.emit()
        self.closed = True
        require(self.parts, "NONEMPTY_COMPRESSED_STREAM")
        return {"bytes": self.total, "sha256": self.whole.hexdigest(), "parts": self.parts}


def validate_manifest(value):
    require(type(value) is dict and set(value) == {
        "schema", "status", "producer", "candidate", "binding", "native_controls",
        "compiler_policy", "runtime_key", "cache_source", "cache_census",
        "directory_modes", "entries", "limits", "fresh_replays_required",
        "accepted_unchanged_required", "literal_audits_required",
        "inherited_replay_acceptance", "native_acceptance"}, "MANIFEST_EXACT_FIELDS")
    require(value["schema"] == SCHEMA + ".manifest.v1"
            and value["status"] == "BUILD_PROGRESS_ONLY"
            and value["candidate"] == CANDIDATE and value["limits"] == LIMITS
            and value["fresh_replays_required"] == 7492
            and value["accepted_unchanged_required"] == 0
            and value["literal_audits_required"] == 5
            and value["inherited_replay_acceptance"] is False
            and value["native_acceptance"] is False, "STRONG_PROGRESS_ACCEPTANCE_BOUNDARY")
    pin(value["binding"], 16 * 1024 * 1024)
    policy = value["compiler_policy"]
    require(type(policy) is dict and policy.get("policy_id") == POLICY_ID
            and policy.get("compiler_argv_prefix") == ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true"]
            and policy.get("checker_argv_prefix") == []
            and policy.get("competing_thread_options") == "rejected-before-native", "STRONG_POLICY_LITERAL")
    require(type(value["native_controls"]) is dict and value["native_controls"] == NATIVE_CONTROL_BYTES,
            "EXACT_FIFTEEN_NATIVE_CONTROLS")
    require(policy == STRONG_POLICY, "WHOLE_LITERAL_COMPILER_POLICY")
    for entry in value["native_controls"].values():
        require(type(entry) is dict and set(entry) == {"bytes", "sha256"}
                and type(entry["bytes"]) is int and 0 < entry["bytes"] <= 2 * 1024 * 1024
                and re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]), "CONTROL_IDENTITY")
    producer = value["producer"]
    require(type(producer) is dict and producer.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
            and producer.get("GITHUB_RUN_ATTEMPT") == "1"
            and re.fullmatch(r"[1-9][0-9]*", producer.get("GITHUB_RUN_ID", ""))
            and re.fullmatch(r"[0-9a-f]{40}", producer.get("GITHUB_SHA", "")), "EXACT_PRODUCER")
    entries = value["entries"]
    require(type(entries) is list and 0 < len(entries) <= MAX_ENTRIES, "ENTRY_COUNT")
    paths = [entry.get("path") for entry in entries]
    require(all(type(x) is str for x in paths) and paths == sorted(set(paths)), "UNIQUE_ORDERED_ENTRIES")
    cache_entries, annex_total, cache_total = {}, 0, 0
    for entry in entries:
        require(type(entry) is dict and set(entry) == {"path", "bytes", "sha256", "mode"}, "ENTRY_FIELDS")
        path = safe_path(entry["path"])
        permission(entry["mode"])
        require(type(entry["bytes"]) is int and 0 <= entry["bytes"] <= MAX_FILE
                and type(entry["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", entry["sha256"]), "ENTRY_IDENTITY")
        if path.startswith("cache/"):
            rel = path[6:]
            require(rel.startswith("build/") or rel in (RUNTIME, LEDGER, MARKER), "CACHE_ENTRY_CLASS")
            cache_entries[rel] = {k: entry[k] for k in ("bytes", "sha256", "mode")}
            cache_total += entry["bytes"]
        else:
            require(path.startswith("evidence/") or path.startswith("controls/"), "ANNEX_ENTRY_CLASS")
            require(entry["bytes"] <= 64 * 1024 * 1024, "ANNEX_FILE_BOUND")
            annex_total += entry["bytes"]
    require(cache_total <= MAX_CACHE_TOTAL + 16 * 1024 * 1024
            and annex_total <= MAX_ANNEX_TOTAL, "UNCOMPRESSED_CLASS_BOUNDS")
    census = value["cache_census"]
    require(type(census) is dict and set(census) == {"files", "directories"}
            and type(census["files"]) is dict and type(census["directories"]) is list
            and len(census["files"]) <= MAX_FILES
            and len(census["directories"]) <= MAX_FILES, "COMPLETE_CACHE_CENSUS")
    require(MARKER in cache_entries and RUNTIME in cache_entries
            and {k: v for k, v in cache_entries.items() if k != MARKER} == census["files"],
            "EVERY_CACHE_FILE_ACCOUNTED")
    directories = census["directories"]
    require(directories == sorted(set(directories)) and "build" in directories
            and set(value["directory_modes"]) == set(directories)
            and not (set(census["files"]) & set(directories)), "EXACT_DIRECTORY_DOMAIN")
    for directory in directories:
        safe_path(directory)
        require(directory == "build" or directory.startswith("build/"), "BUILD_DIRECTORY_CLASS")
        permission(value["directory_modes"][directory])
        if directory != "build":
            require(PurePosixPath(directory).parent.as_posix() in value["directory_modes"], "COMPLETE_DIRECTORY_PARENTS")
    for name in census["files"]:
        if name.startswith("build/"):
            require(PurePosixPath(name).parent.as_posix() in value["directory_modes"], "FILE_PARENT_PRESENT")
    by_path = {x["path"]: x for x in entries}
    binding_entry = by_path.get("evidence/final-binding.json", {})
    require({k: binding_entry.get(k) for k in ("bytes", "sha256")} ==
            {k: value["binding"][k] for k in ("bytes", "sha256")}, "BINDING_MEMBER_IDENTITY")
    for name, expected in value["native_controls"].items():
        entry = by_path.get("controls/" + name, {})
        require({k: entry.get(k) for k in ("bytes", "sha256")} == expected, "CONTROL_MEMBER_IDENTITY")
    required = {"cache/" + MARKER, "cache/" + RUNTIME,
                "evidence/final-binding.json", "evidence/compiler-policy-authorization.json"}
    required |= {"controls/" + x for x in CONTROL_NAMES}
    required |= {"evidence/" + x for x in EVIDENCE_REQUIRED}
    require(required <= set(paths), "COMPLETE_PROVENANCE_RECORDS")
    require(set(paths) - set(cache_entries_path for cache_entries_path in paths if cache_entries_path.startswith("cache/"))
            <= required | {"evidence/" + x for x in EVIDENCE_OPTIONAL}, "NO_UNDECLARED_ANNEX")
    return value


def archive_write(output, manifest, sources, source_stats):
    output = Path(output)
    require(not output.exists() and not output.is_symlink(), "CREATION_ONLY_ARCHIVE")
    parents_regular(output)
    validate_manifest(manifest)
    require(set(sources) == {x["path"] for x in manifest["entries"]}
            and set(source_stats) == set(sources), "COMPLETE_ARCHIVE_SOURCE_DOMAIN")
    raw_manifest = canonical(manifest)
    require(len(raw_manifest) <= MAX_MANIFEST, "MANIFEST_BOUND")
    output.mkdir(mode=0o700)
    writer = PartWriter(output)
    uncompressed = hashlib.sha256()
    count = 0
    with gzip.GzipFile(fileobj=writer, mode="wb", compresslevel=1, mtime=0, filename="") as zipped:
        def emit(raw):
            nonlocal count
            count += len(raw)
            require(count <= MAX_WIRE, "UNCOMPRESSED_STREAM_BOUND")
            uncompressed.update(raw)
            zipped.write(raw)
        emit(MAGIC + struct.pack(">Q", len(raw_manifest)) + raw_manifest)
        for entry in manifest["entries"]:
            tick()
            sha, n = hashlib.sha256(), 0
            for block in read_blocks(sources[entry["path"]], MAX_FILE, source_stats[entry["path"]]):
                sha.update(block)
                n += len(block)
                emit(block)
            require(n == entry["bytes"] and sha.hexdigest() == entry["sha256"], "ARCHIVED_FILE_IDENTITY")
            require(oct(stat.S_IMODE(Path(sources[entry["path"]]).lstat().st_mode)) == entry["mode"],
                    "ARCHIVED_FILE_MODE")
    compressed = writer.finish()
    require(all(stable(Path(sources[p]).lstat()) == source_stats[p] for p in sources), "ALL_SOURCE_FILES_STILL_EXACT")
    index = {
        "schema": SCHEMA + ".index.v1", "status": "COMPLETE_AUTHENTICATED_BUILD_TRANSPORT",
        "manifest": identity(raw_manifest), "producer": manifest["producer"],
        "candidate": manifest["candidate"], "binding": manifest["binding"],
        "stream": {"bytes": count, "sha256": uncompressed.hexdigest()},
        "compressed": {"bytes": compressed["bytes"], "sha256": compressed["sha256"]},
        "parts": compressed["parts"], "file_count": len(manifest["entries"]),
        "limits": LIMITS, "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    raw_index = canonical(index)
    require(len(raw_index) <= MAX_INDEX, "INDEX_BOUND")
    # The caller must recheck the original directory population before sealing.
    return index, raw_index


def validate_index(value):
    require(type(value) is dict and set(value) == {
        "schema", "status", "manifest", "producer", "candidate", "binding",
        "stream", "compressed", "parts", "file_count", "limits",
        "inherited_replay_acceptance", "native_acceptance"}, "INDEX_EXACT_FIELDS")
    require(value["schema"] == SCHEMA + ".index.v1"
            and value["status"] == "COMPLETE_AUTHENTICATED_BUILD_TRANSPORT"
            and value["candidate"] == CANDIDATE and value["limits"] == LIMITS
            and value["inherited_replay_acceptance"] is False
            and value["native_acceptance"] is False, "INDEX_ACCEPTANCE_BOUNDARY")
    pin(value["manifest"], MAX_MANIFEST)
    pin(value["binding"], 16 * 1024 * 1024)
    require(type(value["file_count"]) is int and 0 < value["file_count"] <= MAX_ENTRIES, "INDEX_FILE_COUNT")
    for name, maximum in (("stream", MAX_WIRE), ("compressed", MAX_COMPRESSED)):
        x = value[name]
        require(type(x) is dict and set(x) == {"bytes", "sha256"}
                and type(x["bytes"]) is int and 0 < x["bytes"] <= maximum
                and type(x["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", x["sha256"]),
                "INDEX_STREAM_IDENTITY")
    parts = value["parts"]
    require(type(parts) is list and 0 < len(parts) <= MAX_PARTS, "FINITE_PART_DOMAIN")
    total = 0
    for i, part in enumerate(parts):
        require(type(part) is dict and set(part) == {"name", "bytes", "sha256", "git_blob"}
                and part["name"] == "build-progress.part-%04d.bin" % i, "EXACT_ORDERED_PART_NAME")
        pin({k: part[k] for k in ("bytes", "sha256", "git_blob")}, PART_BYTES)
        require(0 < part["bytes"] <= PART_BYTES
                and (i == len(parts) - 1 or part["bytes"] == PART_BYTES), "EXACT_PART_BOUNDARY")
        total += part["bytes"]
    require(total == value["compressed"]["bytes"], "PART_TOTAL_EQUALS_WHOLE")
    return value


def part_blocks(directory, index):
    directory = Path(directory)
    require(directory.is_dir() and not directory.is_symlink(), "REGULAR_ARCHIVE_DIRECTORY")
    expected = {p["name"] for p in index["parts"]} | {"build-progress.index.json"}
    require({x.name for x in directory.iterdir()} == expected, "NO_MISSING_OR_EXTRA_ARCHIVE_FILES")
    full, total = hashlib.sha256(), 0
    for part in index["parts"]:
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(part["bytes"]).encode() + b"\0")
        size = 0
        for block in read_blocks(directory / part["name"], PART_BYTES):
            size += len(block)
            sha.update(block)
            git.update(block)
            full.update(block)
            total += len(block)
            yield block
        require({"bytes": size, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()} ==
                {k: part[k] for k in ("bytes", "sha256", "git_blob")}, "COMPLETE_PART_IDENTITY")
    require({"bytes": total, "sha256": full.hexdigest()} == index["compressed"], "COMPLETE_COMPRESSED_IDENTITY")


def inflated_blocks(directory, index):
    codec = zlib.decompressobj(31)
    count, sha, ended = 0, hashlib.sha256(), False
    for block in part_blocks(directory, index):
        require(not ended, "NO_TRAILING_GZIP_BYTES_OR_MEMBERS")
        pending = block
        while pending:
            tick()
            out = codec.decompress(pending, CHUNK)
            pending = codec.unconsumed_tail
            count += len(out)
            require(count <= index["stream"]["bytes"] and count <= MAX_WIRE, "INFLATION_BOUND")
            sha.update(out)
            if out:
                yield out
            if codec.eof:
                require(not codec.unused_data and not pending, "SINGLE_EXACT_GZIP_MEMBER")
                ended = True
                break
    require(ended and codec.eof and not codec.unused_data
            and {"bytes": count, "sha256": sha.hexdigest()} == index["stream"],
            "COMPLETE_GZIP_CRC_AND_STREAM")


class StreamReader:
    def __init__(self, blocks):
        self.blocks = iter(blocks)
        self.buffer = b""
        self.ended = False

    def read(self, n):
        require(type(n) is int and 0 <= n <= MAX_MANIFEST, "BOUNDED_STREAM_READ")
        chunks, remaining = [], n
        while remaining:
            if not self.buffer:
                if self.ended:
                    break
                try:
                    self.buffer = next(self.blocks)
                except StopIteration:
                    self.ended = True
                    break
            take = min(len(self.buffer), remaining)
            chunks.append(self.buffer[:take])
            self.buffer = self.buffer[take:]
            remaining -= take
        return b"".join(chunks)

    def exact(self, n):
        raw = self.read(n)
        require(len(raw) == n, "COMPLETE_FRAME_BYTES")
        return raw


def validate_data(data, expected, index_pin, index):
    pin(expected, MAX_INDEX)
    require(type(data) is dict and data.get("schema") == SCHEMA + ".Root-DATA.v1"
            and data.get("status") == "ROOT_ACCEPTED_COMPLETE_BUILD_TRANSPORT_ONLY"
            and data.get("executor") == "879"
            and data.get("snapshot_index") == index_pin
            and data.get("snapshot_manifest") == index["manifest"]
            and data.get("producer") == index["producer"]
            and data.get("candidate") == index["candidate"]
            and data.get("binding") == index["binding"]
            and data.get("complete_archive_and_part_custody") is True
            and data.get("complete_member_census") is True
            and data.get("inherited_replay_acceptance") is False
            and data.get("native_acceptance") is False
            and data.get("native_input_admission") == "SEPARATE_TYPED_CONSUMER_REQUIRED",
            "GENUINE_TYPED_ROOT_DATA_JOIN")
    artifact = data.get("artifact")
    require(type(artifact) is dict and set(artifact) == {"id", "name", "run_id", "attempt", "archive", "file_count"}
            and type(artifact["id"]) is int and artifact["id"] > 0
            and artifact["name"] == "p196-strong-build-progress-" + index["producer"]["GITHUB_RUN_ID"] + "-1"
            and type(artifact["run_id"]) is int
            and str(artifact["run_id"]) == index["producer"]["GITHUB_RUN_ID"]
            and type(artifact["attempt"]) is int and artifact["attempt"] == 1
            and artifact["file_count"] == len(index["parts"]) + 1, "EXACT_ORIGINAL_SNAPSHOT_ARTIFACT")
    archive = artifact["archive"]
    require(type(archive) is dict and set(archive) == {"bytes", "sha256"}
            and type(archive["bytes"]) is int and 0 < archive["bytes"] <= MAX_COMPRESSED + 16 * 1024 * 1024
            and type(archive["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", archive["sha256"]),
            "BOUNDED_WHOLE_ARTIFACT_CUSTODY")
    for name in ("source_adoption", "actual_custody", "producer_terminal", "producer_authority"):
        pin(data.get(name))
    return data


def validate_cases(value):
    require(type(value) is dict and value.get("schema") == SCHEMA + ".owned-tests.v1"
            and value.get("status") == "PASS" and value.get("expected") == 32
            and value.get("run") == 32 and value.get("failed") == 0
            and value.get("exact_case_domain") is True
            and value.get("network_requests") == 0
            and value.get("original_artifact_requests") == 0
            and value.get("native_execution") is False
            and value.get("native_acceptance") is False, "ACTUAL_ALL_32_TRANSPORT_CASES")
    cases = value.get("cases")
    require(type(cases) is list and len(cases) == 32
            and all(type(x) is dict and set(x) == {"name", "status"} and x["status"] == "PASS"
                    and re.fullmatch(r"test[0-9]{2}_[a-z0-9_]+", x["name"]) for x in cases)
            and sorted(int(x["name"][4:6]) for x in cases) == list(range(1, 33)),
            "COMPLETE_OWNED_CASE_DOMAIN")
    return value


def private_output(path):
    path = Path(path)
    require(path.is_absolute() and not path.exists() and not path.is_symlink(), "NEW_PRIVATE_RESTORE")
    parents_regular(path)
    runner = Path(os.environ["RUNNER_TEMP"]).resolve()
    workspace = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    require(path.parent.resolve().is_relative_to(runner)
            and not path.parent.resolve().is_relative_to(workspace), "RESTORE_OUTSIDE_CANDIDATE")
    path.mkdir(mode=0o700)
    (path / "build-progress").mkdir(mode=0o700)
    (path / "preserved").mkdir(mode=0o700)
    return path


def install_file(output, entry):
    path = entry["path"]
    if path.startswith("cache/build/"):
        target = output / "build-progress" / path[6:]
    else:
        target = output / "preserved" / path
    target.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
    parents_regular(target)
    fd = os.open(target, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    return target, fd


def archive_read(directory, data_raw, expected_data, output=None):
    directory = Path(directory)
    raw_index = read_file(directory / "build-progress.index.json", MAX_INDEX)
    index = validate_index(parse(raw_index))
    require(canonical(index) == raw_index, "CANONICAL_INDEX_BYTES")
    data = parse(data_raw)
    require(identity(data_raw) == expected_data, "WHOLE_ROOT_DATA_BYTES")
    validate_data(data, expected_data, identity(raw_index), index)
    stream = StreamReader(inflated_blocks(directory, index))
    require(stream.exact(len(MAGIC)) == MAGIC, "EXACT_FRAME_MAGIC")
    length = struct.unpack(">Q", stream.exact(8))[0]
    require(0 < length <= MAX_MANIFEST and length == index["manifest"]["bytes"], "EXACT_MANIFEST_LENGTH")
    raw_manifest = stream.exact(length)
    require(identity(raw_manifest) == index["manifest"], "WHOLE_MANIFEST_IDENTITY")
    manifest = validate_manifest(parse(raw_manifest))
    require(canonical(manifest) == raw_manifest
            and manifest["producer"] == index["producer"]
            and manifest["candidate"] == index["candidate"]
            and manifest["binding"] == index["binding"]
            and len(manifest["entries"]) == index["file_count"], "MANIFEST_INDEX_JOIN")
    require(data.get("native_controls") == manifest["native_controls"]
            and data.get("compiler_policy") == manifest["compiler_policy"]
            and data.get("runtime_key") == manifest["runtime_key"]
            and data.get("cache_source") == manifest["cache_source"], "DATA_SOURCE_RUNTIME_JOIN")
    output = private_output(output) if output is not None else None
    retained, observed = {}, []
    for entry in manifest["entries"]:
        tick()
        target, fd = install_file(output, entry) if output is not None else (None, None)
        sha, count, chunks = hashlib.sha256(), 0, []
        keep = entry["path"] in ("cache/" + MARKER, "cache/" + RUNTIME,
                                 "evidence/source-before.json", "evidence/cache-save-guard.json",
                                 "evidence/runtime/runtime-preparation.json",
                                 "evidence/final-binding.json",
                                 "evidence/compiler-policy-authorization.json",
                                 "evidence/canonical-verification.json",
                                 "evidence/durable-progress-tests.json")
        try:
            while count < entry["bytes"]:
                block = stream.exact(min(CHUNK, entry["bytes"] - count))
                count += len(block)
                sha.update(block)
                if keep:
                    require(count <= 16 * 1024 * 1024, "RETAINED_JSON_BOUND")
                    chunks.append(block)
                if fd is not None:
                    at = 0
                    while at < len(block):
                        n = os.write(fd, block[at:])
                        require(n > 0, "COMPLETE_RESTORE_WRITE")
                        at += n
            require(count == entry["bytes"] and sha.hexdigest() == entry["sha256"], "EXACT_MEMBER_BYTES")
            if fd is not None:
                os.fsync(fd)
                require(hash_file(target, MAX_FILE)["sha256"] == entry["sha256"]
                        and target.lstat().st_size == entry["bytes"], "RESTORE_WHOLE_READBACK")
                os.fchmod(fd, permission(entry["mode"]))
                os.fsync(fd)
        finally:
            if fd is not None:
                os.close(fd)
        if keep:
            retained[entry["path"]] = b"".join(chunks)
        if target is not None:
            require(target.lstat().st_size == entry["bytes"]
                    and oct(stat.S_IMODE(target.lstat().st_mode)) == entry["mode"], "RESTORE_EXACT_MODE")
        observed.append({"path": entry["path"], "bytes": count, "sha256": sha.hexdigest()})
    require(stream.read(1) == b"" and stream.ended, "NO_TRAILING_UNCOMPRESSED_CONTENT")
    marker = parse(retained["cache/" + MARKER])
    require(type(marker) is dict and set(marker) == {"schema_version", "source", "runtime", "contents", "native_acceptance"}
            and marker["schema_version"] == 1
            and marker["source"] == manifest["cache_source"]
            and marker["runtime"] == manifest["runtime_key"]
            and marker["contents"] == manifest["cache_census"]
            and marker["native_acceptance"] == "not-asserted; inspect original full report and final receipt",
            "SOURCE_RUNTIME_MARKER_CENSUS_JOIN")
    wire_raw = retained["evidence/final-binding.json"]
    require(identity(wire_raw) == manifest["binding"], "WHOLE_NATIVE_BINDING_MEMBER")
    wire = parse(wire_raw)
    metadata = wire.get("binding_metadata", {})
    execution = metadata.get("compiler_policy_execution", {})
    require(wire.get("schema") == "p196.full.lossless-complete-binding.v1"
            and metadata.get("candidate_commit") == CANDIDATE["commit"]
            and metadata.get("candidate_tree") == CANDIDATE["tree"]
            and metadata.get("control_files") == manifest["native_controls"]
            and metadata.get("runtime_contract", {}).get("compiler_policy") == manifest["compiler_policy"]
            and execution.get("mode") == "fresh-project-cache"
            and execution.get("cache_restore_allowed") is False
            and execution.get("cache_fallback_allowed") is False
            and execution.get("fresh_official_replays_required") == 7492
            and execution.get("accepted_unchanged_count_required") == 0
            and wire.get("source_metadata", {}).get("counts", {}).get("active_modules") == 7492,
            "EXACT_FRESH_BINDING_METADATA_JOIN")
    auth_raw = retained["evidence/compiler-policy-authorization.json"]
    auth = parse(auth_raw)
    require(identity(auth_raw) == data.get("producer_authority")
            and auth.get("schema") == "p196.full-fresh.main-execution-authorization.v1"
            and auth.get("status") == "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT"
            and auth.get("executor") == "879"
            and auth.get("binding") == manifest["binding"]
            and auth.get("candidate") == manifest["candidate"]
            and auth.get("compiler_policy") == manifest["compiler_policy"]
            and auth.get("native_acceptance") is False
            and auth.get("cache_restore_allowed") is False
            and auth.get("cache_fallback_allowed") is False, "COMPLETE_PRODUCER_AUTHORITY_JOIN")
    native = parse(retained["evidence/canonical-verification.json"])
    require(native.get("phase") == "canonical-verification"
            and native.get("status") in ("passed", "failed", "timed-out", "interrupted", "incomplete-descendants", "runner-failed")
            and type(native.get("returncode")) is int and native.get("finished_at")
            and native.get("timeout_seconds") == 18480
            and all(native.get("run", {}).get(k) == v for k, v in manifest["producer"].items()),
            "SAME_JOB_NATIVE_ATTEMPT_PRESERVED")
    validate_cases(parse(retained["evidence/durable-progress-tests.json"]))
    runtime = parse(retained["evidence/runtime/runtime-preparation.json"])
    before = parse(retained["evidence/source-before.json"])
    guard = parse(retained["evidence/cache-save-guard.json"])
    require(runtime.get("status") == "tools-prepared"
            and runtime.get("compiler_policy") == manifest["compiler_policy"]
            and parse(retained["cache/" + RUNTIME]) == runtime["replay_cache"]["expected"]
            and before.get("cache_source") == manifest["cache_source"]
            and before.get("runtime") == manifest["runtime_key"]
            and before.get("provider_context") == manifest["producer"]
            and guard.get("status") == "source-bound-progress-preserved"
            and guard.get("marker") == {k: identity(retained["cache/" + MARKER])[k] for k in ("bytes", "sha256")}
            and guard.get("native_acceptance") == "not-asserted", "COMPLETE_PRODUCER_RECORD_JOINS")
    if output is not None:
        for directory in sorted(manifest["directory_modes"], key=lambda p: (-p.count("/"), p)):
            path = output / "build-progress" / directory
            path.mkdir(parents=True, exist_ok=True, mode=0o700)
            parents_regular(path)
            os.chmod(path, permission(manifest["directory_modes"][directory]), follow_symlinks=False)
        require({x.name for x in (output / "build-progress").iterdir()} == {"build"}, "ONLY_BUILD_PROGRESS_EXPOSED")
        require(not any((output / "build-progress" / x).exists() for x in (MARKER, RUNTIME, LEDGER)),
                "NO_INHERITED_REPLAY_METADATA")
    receipt = {
        "schema": SCHEMA + ".restored.v1", "status": "AUTHENTICATED_PRIVATE_BUILD_ONLY",
        "Root_DATA": expected_data, "artifact": data["artifact"], "snapshot_index": identity(raw_index),
        "snapshot_manifest": index["manifest"], "candidate": manifest["candidate"],
        "binding": manifest["binding"], "producer": manifest["producer"],
        "member_count": len(observed), "member_bytes": sum(x["bytes"] for x in observed),
        "observed_members": observed, "runtime_key": manifest["runtime_key"],
        "compiler_policy": manifest["compiler_policy"],
        "preserved_metadata": [x for x in (MARKER, RUNTIME, LEDGER)
                               if "cache/" + x in {e["path"] for e in manifest["entries"]}],
        "fresh_replays_required": 7492, "accepted_unchanged_required": 0,
        "literal_audits_required": 5, "native_input_admission": "SEPARATE_TYPED_CONSUMER_REQUIRED",
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    if output is not None:
        write_new(output / "restore-receipt.json", canonical(receipt))
        write_new(output / "Root-DATA.json", data_raw)
        write_new(output / "snapshot-manifest.json", raw_manifest)
        write_new(output / "snapshot-index.json", raw_index)
    return receipt


def authenticate_control(package, binding_path):
    package = Path(package).resolve()
    binding_raw = read_file(binding_path, 16 * 1024 * 1024)
    require(identity(binding_raw)["sha256"] == os.environ.get("P196_FINAL_BINDING_SHA256"), "ROOT_BOUND_WIRE")
    wire = parse(binding_raw)
    controls = wire.get("binding_metadata", {}).get("control_files")
    require(type(controls) is dict and controls == NATIVE_CONTROL_BYTES, "BOUND_NATIVE_CONTROL_DOMAIN")
    for name, expected in controls.items():
        raw = read_file(package / name, 2 * 1024 * 1024)
        require({k: identity(raw)[k] for k in ("bytes", "sha256")} == expected, "BOUND_NATIVE_CONTROL_BYTES")
    sys.path.insert(0, str(package))
    policy = importlib.import_module("compiler_policy_transition")
    binding, binding_pin, auth_pin = policy.authorize(binding_path)
    auth_raw = read_file(package / "compiler-policy-authorization.json", 65536)
    require(identity(auth_raw) == auth_pin, "COMPLETE_CURRENT_ROOT_AUTHORITY")
    auth = parse(auth_raw)
    require(binding["compiler_policy_execution"]["mode"] == "fresh-project-cache"
            and binding["compiler_policy_execution"]["cache_restore_allowed"] is False
            and binding["compiler_policy_execution"]["cache_fallback_allowed"] is False
            and binding["compiler_policy_execution"]["fresh_official_replays_required"] == 7492
            and binding["compiler_policy_execution"]["accepted_unchanged_count_required"] == 0
            and {"commit": binding["candidate_commit"], "tree": binding["candidate_tree"]} == CANDIDATE,
            "EXPLICIT_FRESH_STRONG_PRODUCER_ONLY")
    declaration = auth.get("durable_progress_transport")
    require(type(declaration) is dict and set(declaration) == {
        "schema", "status", "helper", "tests", "source_adoption", "limits",
        "artifact_name_prefix", "native_controls_unchanged", "cache_fallback_allowed",
        "native_input_admission", "native_acceptance"}, "EXPLICIT_DURABLE_ROOT_GRANT")
    require(declaration["schema"] == SCHEMA + ".producer-grant.v1"
            and declaration["status"] == "ROOT_AUTHORIZED_DURABLE_FRESH_BUILD_PRESERVATION"
            and declaration["limits"] == LIMITS
            and declaration["artifact_name_prefix"] == "p196-strong-build-progress-"
            and declaration["native_controls_unchanged"] is True
            and declaration["cache_fallback_allowed"] is False
            and declaration["native_input_admission"] == "SEPARATE_TYPED_CONSUMER_REQUIRED"
            and declaration["native_acceptance"] is False, "DURABLE_GRANT_BOUNDARY")
    pin(declaration["source_adoption"])
    require(declaration["source_adoption"] == auth.get("root_source_approval"), "SAME_CURRENT_ROOT_SOURCE_ADOPTION")
    require(identity(read_file(Path(__file__), 256 * 1024)) == declaration["helper"]
            and identity(read_file(package / "test_durable_build_progress.py", 256 * 1024)) == declaration["tests"],
            "WHOLE_TRANSPORT_SOURCE_BOUND")
    return importlib.import_module("final_full_gate"), importlib.import_module("compilation_progress"), binding, binding_pin, auth_pin, declaration


def preflight(package, root, binding_path, evidence):
    gate, progress, binding, binding_pin, auth_pin, declaration = authenticate_control(package, binding_path)
    evidence = Path(evidence).resolve()
    require(evidence.is_relative_to(Path(os.environ["RUNNER_TEMP"]).resolve())
            and not evidence.is_relative_to(Path(root).resolve()), "EXTERNAL_EVIDENCE")
    raw = read_file(evidence / "job-started.json", MAX_INDEX)
    value = parse(raw)
    require(value.get("status") == "initialized-before-checkout"
            and value.get("native_verification") == "not-run"
            and value.get("main_updated") is False, "ORIGINAL_CURRENT_START_RECEIPT")
    for name in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                 "GITHUB_JOB", "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE", "P196_FINAL_BINDING_SHA256"):
        require(value.get(name) == os.environ.get(name) and value.get(name), "CURRENT_JOB_TIMING_JOIN")
    started = datetime.datetime.fromisoformat(value["recorded_at"])
    current = datetime.datetime.now(datetime.timezone.utc)
    require(started.tzinfo is not None and 0 <= (current - started).total_seconds() <= MAX_PREPARATION,
            "DURABLE_TAIL_BUDGET_RESERVED_BEFORE_NATIVE")
    require(not (evidence / "canonical-verification.json").exists(), "NATIVE_NOT_YET_STARTED")
    receipt = {
        "schema": SCHEMA + ".preflight.v1", "status": "FRESH_DURABLE_TAIL_RESERVED",
        "binding": binding_pin, "authority": auth_pin, "transport": declaration,
        "job_started": identity(raw), "recorded_at": current.isoformat(),
        "observed_preparation_seconds": (current - started).total_seconds(),
        "native_phase_seconds": 18480, "job_minutes": 360,
        "native_step_minutes": 310, "bounded_post_native_minutes": 28,
        "initialization_overhead_reserved_minutes": 2,
        "native_acceptance": False,
    }
    write_new(evidence / "durable-progress-preflight.json", canonical(receipt))
    return receipt


def pack(package, root, binding_path, evidence, output):
    gate, progress, binding, binding_pin, auth_pin, declaration = authenticate_control(package, binding_path)
    root, evidence, output = Path(root).resolve(), Path(evidence).resolve(), Path(output)
    runner = Path(os.environ["RUNNER_TEMP"]).resolve()
    require(output.is_absolute() and output.parent.resolve().is_relative_to(runner)
            and not output.parent.resolve().is_relative_to(root)
            and evidence.is_relative_to(runner) and not evidence.is_relative_to(root), "OWNED_EXTERNAL_TRANSPORT")
    cache = root / "lean/.lake"
    before = parse(read_file(evidence / "source-before.json", MAX_INDEX))
    runtime_key, runtime = gate.runtime_identity(evidence / "runtime/runtime-preparation.json", binding)
    gate.check_environment(binding, runtime)
    require(before.get("source") == gate.assert_source(root, binding)
            and before.get("runtime") == runtime_key
            and before.get("provider_context") == gate.provider_context()
            and before.get("cache_source") == gate.cache_source(binding, binding_path),
            "COMPLETE_CURRENT_SOURCE_RUNTIME_PROVIDER")
    native = parse(read_file(evidence / "canonical-verification.json", MAX_INDEX))
    require(native.get("phase") == "canonical-verification"
            and native.get("status") in ("passed", "failed", "timed-out", "interrupted", "incomplete-descendants", "runner-failed")
            and type(native.get("returncode")) is int and native.get("finished_at")
            and native.get("timeout_seconds") == 18480
            and all(native.get("run", {}).get(k) == v for k, v in gate.provider_context().items()),
            "TERMINAL_SAME_JOB_NATIVE_ATTEMPT")
    guard = parse(read_file(evidence / "cache-save-guard.json", MAX_INDEX))
    guard_phase = parse(read_file(evidence / "cache-save-phase.json", MAX_INDEX))
    require(guard.get("status") == "source-bound-progress-preserved"
            and guard.get("native_acceptance") == "not-asserted"
            and guard_phase.get("status") == "passed" and guard_phase.get("returncode") == 0,
            "ACTUAL_EXISTING_CACHE_SAVE_GUARD")
    pre = parse(read_file(evidence / "durable-progress-preflight.json", MAX_INDEX))
    require(pre.get("status") == "FRESH_DURABLE_TAIL_RESERVED"
            and pre.get("binding") == binding_pin and pre.get("authority") == auth_pin
            and pre.get("transport") == declaration, "ACTUAL_CURRENT_DURABLE_PREFLIGHT")
    for name in ("compiler-policy-tests-phase.json", "current-full-tests-phase.json", "durable-progress-tests-phase.json"):
        test = parse(read_file(evidence / name, MAX_INDEX))
        require(test.get("status") == "passed" and test.get("returncode") == 0
                and all(test.get("run", {}).get(k) == v for k, v in gate.provider_context().items()),
                "CURRENT_ACTUAL_OWNED_TESTS_REQUIRED")
    validate_cases(parse(read_file(evidence / "durable-progress-tests.json", MAX_INDEX)))
    marker_raw = read_file(cache / MARKER, 16 * 1024 * 1024)
    marker = parse(marker_raw)
    require(guard.get("marker") == {k: identity(marker_raw)[k] for k in ("bytes", "sha256")}
            and marker.get("source") == gate.cache_source(binding, binding_path)
            and marker.get("runtime") == runtime_key
            and marker.get("native_acceptance") == "not-asserted; inspect original full report and final receipt",
            "EXACT_CURRENT_SAVE_MARKER")
    census = progress.cache_census(cache)
    require(marker.get("contents") == census, "ACTUAL_COMPLETE_CACHE_CENSUS")
    cache_files, cache_dirs = census_stats(cache)
    sources = {"cache/" + rel: cache / rel for rel in cache_files}
    for name in EVIDENCE_REQUIRED:
        sources["evidence/" + name] = evidence / name
    for name in EVIDENCE_OPTIONAL:
        path = evidence / name
        if path.exists() or path.is_symlink():
            sources["evidence/" + name] = path
    sources["evidence/final-binding.json"] = Path(binding_path)
    sources["evidence/compiler-policy-authorization.json"] = Path(package) / "compiler-policy-authorization.json"
    for name in CONTROL_NAMES:
        sources["controls/" + name] = Path(package) / name
    entries, stats = [], {}
    for name in sorted(sources):
        path = sources[name]
        st = path.lstat()
        maximum = MAX_FILE if name.startswith("cache/build/") else 64 * 1024 * 1024
        info = hash_file(path, maximum)
        stats[name] = stable(st)
        require(stable(path.lstat()) == stats[name], "STABLE_SOURCE_ENTRY")
        entries.append({"path": name, "bytes": info["bytes"], "sha256": info["sha256"],
                        "mode": oct(stat.S_IMODE(st.st_mode))})
    manifest = {
        "schema": SCHEMA + ".manifest.v1", "status": "BUILD_PROGRESS_ONLY",
        "producer": gate.provider_context(), "candidate": CANDIDATE,
        "binding": binding_pin, "native_controls": binding["control_files"],
        "compiler_policy": binding["runtime_contract"]["compiler_policy"],
        "runtime_key": runtime_key, "cache_source": marker["source"], "cache_census": census,
        "directory_modes": {name: oct(stat.S_IMODE(value[2])) for name, value in sorted(cache_dirs.items())},
        "entries": entries, "limits": LIMITS, "fresh_replays_required": 7492,
        "accepted_unchanged_required": 0, "literal_audits_required": 5,
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    index, raw_index = archive_write(output, manifest, sources, stats)
    require(census_stats(cache) == (cache_files, cache_dirs), "ALL_CACHE_PATHS_FILES_MODES_UNCHANGED")
    index_pin = write_new(output / "build-progress.index.json", raw_index)
    receipt = {
        "schema": SCHEMA + ".capture.v1", "status": "COMPLETE_DURABLE_BUILD_CAPTURE",
        "snapshot_index": index_pin, "snapshot_manifest": index["manifest"],
        "parts": index["parts"], "compressed": index["compressed"],
        "member_count": len(entries), "member_bytes": sum(x["bytes"] for x in entries),
        "producer": gate.provider_context(), "candidate": CANDIDATE,
        "binding": binding_pin, "authority": auth_pin,
        "native_attempt_status": native["status"], "native_attempt_returncode": native["returncode"],
        "artifact_name": "p196-strong-build-progress-" + os.environ["GITHUB_RUN_ID"] + "-1",
        "native_input_admission": "SEPARATE_TYPED_CONSUMER_REQUIRED",
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    write_new(evidence / "durable-progress-capture.json", canonical(receipt))
    return receipt


def limits():
    global DEADLINE
    DEADLINE = time.monotonic() + MAX_WALL
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"], LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"], LIMITS["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_NOFILE, (LIMITS["file_descriptors"], LIMITS["file_descriptors"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (MAX_FILE, MAX_FILE))
    signal.signal(signal.SIGALRM, lambda _s, _f: (_ for _ in ()).throw(TimeoutError("TRANSPORT_WALL_BOUND")))
    signal.setitimer(signal.ITIMER_REAL, MAX_WALL)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("preflight", "pack", "verify", "restore-private"))
    parser.add_argument("--package", type=Path)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--binding", type=Path)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--archive", type=Path)
    parser.add_argument("--root-data", type=Path)
    parser.add_argument("--root-data-pin")
    args = parser.parse_args()
    limits()
    if args.mode in ("preflight", "pack"):
        require(all((args.package, args.root, args.binding, args.evidence)), "PRODUCER_ARGUMENTS")
        if args.mode == "preflight":
            result = preflight(args.package, args.root, args.binding, args.evidence)
        else:
            require(args.output is not None, "PACK_OUTPUT")
            result = pack(args.package, args.root, args.binding, args.evidence, args.output)
    else:
        require(args.archive is not None and args.root_data is not None and args.root_data_pin, "TYPED_DATA_ARGUMENTS")
        expected = pin(parse(args.root_data_pin), MAX_INDEX)
        require(args.mode == "verify" or args.output is not None, "PRIVATE_RESTORE_OUTPUT")
        result = archive_read(args.archive, read_file(args.root_data, MAX_INDEX), expected,
                              args.output if args.mode == "restore-private" else None)
    print(json.dumps({"schema": SCHEMA + ".execution.v1", "mode": args.mode,
                      "status": result["status"], "result": identity(canonical(result)),
                      "native_acceptance": False}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
