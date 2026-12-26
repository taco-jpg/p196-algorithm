#!/usr/bin/env python3
"""Whole successful-parent byte authentication; this module grants no acceptance.

The complete outer ZIP remains the custody object. Its retained285 ZIP is
streamed into a temporary seekable file only to read the exact historical
baseline ledger; no historical semantic controller is loaded or executed.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import tempfile
from types import SimpleNamespace
import zipfile

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
GUARD_BLOB = "6b66cc08cacf1db4ee2585f93821a1585f7520d7"
_path = _PACKET / "future_parent_guard.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode("ascii") + b"\0" + _raw).hexdigest() == GUARD_BLOB
_loader = importlib.util.spec_from_file_location("next9_parent_byte_guard", _path)
assert _loader is not None and _loader.loader is not None
g = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(g)
c, t, SPEC = g.c, g.t, g.SPEC
require, regular_bytes, record = c.require, c.regular_bytes, c.record
parse_json, require_spec = c.parse_json, g.require_bound_parent
_ROOT = Path.cwd().resolve(strict=True)
require(_PACKET == _ROOT / t.APPLICATION_PACKET, "Parent byte reader is outside its exact packet")
CHUNK = 1024 * 1024
ARCHIVE_LIMITS = {"individual_small_member_bytes": 32 * 1024 * 1024,
                  "small_members_total_bytes": 256 * 1024 * 1024}
BASELINE_VIEW_PATH = "historical-baseline/original279-kernel-replay-ok.json"


def owned_file_write(root, name, raw):
    require(isinstance(raw, bytes), "Owned write requires bytes")
    root = Path(root).resolve(strict=True)
    parts = c._relative(name)
    path = root
    for part in parts[:-1]:
        path = path / part
        if not path.exists():
            path.mkdir()
        require(path.is_dir() and not path.is_symlink(), "Owned write ancestor is redirected")
    path = path / parts[-1]
    require(not path.exists() and not path.is_symlink(), "Owned write destination already exists")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
    finally:
        os.close(fd)
    require(regular_bytes(root, name, len(raw)) == raw, "Owned write differs")
    return record(raw)


def write_receipt(path, payload):
    path = Path(path)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    require(path.parent.resolve(strict=True) == tmp
            and re.fullmatch(r"[A-Za-z0-9_.-]+\.json", path.name),
            "Receipt escaped its owned runtime directory")
    require(not path.is_symlink()
            and (not path.exists() or path.is_file()), "Receipt target is redirected")
    raw = (json.dumps(payload, indent=2, sort_keys=True) + "\n").encode("utf-8")
    partial = path.with_name(path.name + ".tmp")
    owned_file_write(tmp, partial.name, raw)
    os.replace(partial, path)
    require(regular_bytes(tmp, path.name, len(raw)) == raw, "Atomic receipt differs")
    return record(raw)


f = SimpleNamespace(write_receipt=write_receipt, _owned_file_write=owned_file_write)


def runtime_paths():
    require_spec()
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    result = {name: tmp / value for name, value in SPEC["runtime"].items()}
    require(set(result) == {"zip_name", "view_name", "binding_name",
                            "download_name", "selection_name"}
            and len(set(result.values())) == 5
            and all(path.parent == tmp for path in result.values()),
            "Parent runtime paths collide or escape")
    return result


def archive_identity(path, remaining=None):
    pin = require_spec()["artifact"]
    path = Path(path)
    require(path.absolute() == runtime_paths()["zip_name"], "Parent archive escaped its owned path")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete parent archive is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    size = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Parent changed before hashing")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                size += len(block)
                require(size <= pin["bytes"], "Parent length overflow")
                sha.update(block)
                git.update(block)
        require(size == pin["bytes"] and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "Parent changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete parent SHA256 differs")
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def zip_members(z, expected_count):
    rows = z.infolist()
    require(len(rows) == expected_count, "Parent ZIP member count differs")
    members, folded = {}, set()
    for info in rows:
        name = info.filename
        c._relative(name)
        require(not info.is_dir() and name not in members and name.casefold() not in folded
                and not info.flag_bits & 1
                and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                "Parent has a duplicate, redirected, encrypted or unsupported member")
        require(info.file_size >= 0, "Negative ZIP member length")
        members[name] = info
        folded.add(name.casefold())
    return members


def read_small_member(z, info, expected, remaining):
    require(type(expected["bytes"]) is int
            and 0 <= expected["bytes"] <= ARCHIVE_LIMITS["individual_small_member_bytes"]
            and info.file_size == expected["bytes"], "Small member size differs")
    raw = bytearray()
    with z.open(info, "r") as stream:
        while True:
            remaining()
            block = stream.read(CHUNK)
            if not block:
                break
            raw.extend(block)
            require(len(raw) <= expected["bytes"], "Small member expands past its exact limit")
    raw = bytes(raw)
    c.check_record(raw, expected, "Parent member " + info.filename)
    return raw


def stream_inner_member(z, info, expected, remaining, sink):
    require(info.file_size == expected["bytes"], "Inner285 member length differs")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
    size = 0
    with z.open(info, "r") as stream:
        while True:
            remaining()
            block = stream.read(CHUNK)
            if not block:
                break
            size += len(block)
            require(size <= expected["bytes"], "Inner285 length overflow")
            sha.update(block)
            git.update(block)
            sink.write(block)
    got = {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
    require(got == expected, "Complete retained285 bytes differ")
    return got


def validate_binding(raw, historical_spec):
    p = require_spec()
    c.check_record(raw, p["binding"], "Exact successful parent binding")
    b = parse_json(raw, "Successful parent complete member binding")
    shape = SPEC["expected_receipt_shapes"]["binding"]
    require(set(b) == set(shape["keys"]) and b["schema"] == shape["schema"],
            "Parent binding complete field set or schema differs")
    files = b["files"]
    require(isinstance(files, dict) and len(files) == p["payload_files"]
            and b["copied_files"] == len(files), "Parent member count differs")
    for name, pin in files.items():
        c._relative(name)
        g.require_byte_record(pin, "Bound parent member " + name)
    native2 = {
        "P196.Actual196NongrowthAdjacency.ZeroGapActualTenThirteenFourteenEighteenFourIncomingExclusion":
            "1c3d2832908a43e51fe1a51b82d16af97ed29dba6f8d07bb10faf69bad2e61bf",
        "P196.Actual196NongrowthAdjacency.ZeroGapTenThirteenFourteenEighteenFourIncomingExclusion":
            "6093f09e423266fa9554a0d4d842fcc11b4388113771de01ea8a7a761eebd2f2",
    }
    require(b["source_commit"] == p["source_commit"]
            and str(b["run_id"]) == str(p["run_id"]) and str(b["run_attempt"]) == "1"
            and b["missing"] == b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original285_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original285_artifact"] == historical_spec["parent"]["artifact"]
            and b["retained_original279_record"] == SPEC["retained_inner"]["nested_record"]
            and b["retained_original279_member_in_original285"] == SPEC["retained_inner"]["nested_member"]
            and b["preserved_original_zip"] == SPEC["retained_inner"]["member"]
            and b["loose_duplicate_inner_archives_preserved"] is False
            and b["selected_raw_views_separately_preserved"] == []
            and b["old_original_provider_acquisitions"] == b["original279_acquisitions"]
                == b["separate_capsule_acquisitions"] == b["historical_semantic_controller_calls"]
                == b["failed285_products_admitted"] == b["synthetic_ledger_entries"] == 0
            and b["original285_acquisitions"] == b["current_parent_acquisitions"]
                == b["current_parent_acquisition_upper_bound"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["retained_products"] == 105 and b["compiled_only_restored_products"] == 147
            and b["protected_before_products"] == 252 and b["fresh_products"] == 154
            and b["fresh_build_products"] == 7 and b["final_products_if_native_succeeds"] == 259
            and b["genuine_baseline_ledger"] == SPEC["expected_producer"]["original279_pre_first_ledger"]
            and b["foundation_key_must_remain_absent"] is True
            and b["retained_native2_keys"] == native2
            and all(t.HISTORICAL_ACCEPTED15_KEYS.get(m) == key for m, key in native2.items())
            and b["compiled_cache_status_before_native"] == "COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False,
            "Parent complete custody/source/accounting fields differ")
    inner = g.require_byte_record(files[SPEC["retained_inner"]["member"]], "Retained whole285")
    known_inner = SPEC["retained_inner"]["record"]
    require(inner["bytes"] == known_inner["bytes"] and inner["sha256"] == known_inner["sha256"]
            and (known_inner["computed_git_blob"] is None
                 or inner["computed_git_blob"] == known_inner["computed_git_blob"]),
            "Retained285 exact byte identity differs")
    require(BASELINE_VIEW_PATH not in files, "Local baseline alias collides with a real outer member")
    for name, pin in SPEC["expected_producer"]["fixed_runtime_files"].items():
        require(files.get(name) == pin, "Pinned producer runtime source differs: " + name)
    for module, pin in t.EXPECTED_PARENT_SOURCE_PINS.items():
        name = pin["path"]
        require(name == "lean/" + module.replace(".", "/") + ".lean"
                and name in files and files[name]["computed_git_blob"] == pin["git_blob"]
                and files[name]["bytes"] == pin["bytes"],
                "A retained canonical source differs: " + module)
    for owner in t.EXPECTED_PARENT_OWNER_PINS:
        name = owner["path"]
        require(name in files and files[name]["computed_git_blob"] == owner["git_blob"],
                "A complete retained registry owner differs: " + name)
    for role in SPEC["raw_members"]:
        g.bound_role_record(b, role)
    require(set(t.EXPECTED_PARENT_PRODUCTS) <= set(files),
            "A required complete accepted product is missing")
    return b


def baseline_from_inner(sink, historical_spec, remaining):
    sink.flush()
    sink.seek(0)
    p = historical_spec["parent"]
    with zipfile.ZipFile(sink, "r") as z:
        members = zip_members(z, p["zip_files"])
        binding_raw = read_small_member(z, members["artifact-bindings.json"], p["binding"], remaining)
        binding = parse_json(binding_raw, "Exact archived285 member binding")
        require(binding["schema"] == p["binding_schema"]
                and binding["source_commit"] == p["source_commit"]
                and str(binding["run_id"]) == str(p["run_id"])
                and str(binding["run_attempt"]) == "1"
                and binding["copied_files"] == p["payload_files"]
                and len(binding["files"]) == p["payload_files"]
                and binding["missing"] == p["missing"] and binding["custody_errors"] == []
                and binding["unverified_diagnostic_files"] == {}
                and binding["unverified_diagnostic_count"] == 0
                and set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                "Retained285 exact bound member context differs")
        pin = SPEC["expected_producer"]["original279_pre_first_ledger"]
        require(binding["files"][t.LEDGER] == pin,
                "Historical genuine baseline ledger has a different binding")
        raw = read_small_member(z, members[t.LEDGER], pin, remaining)
    return raw, {"raw_ledger": record(raw), "original285_binding": record(binding_raw),
                 "source_member": t.LEDGER, "raw_view_alias": BASELINE_VIEW_PATH,
                 "whole_inner_bytes_authenticated_before_read": True,
                 "historical_semantic_controller_calls": 0}


def inspect_carrier(remaining, materialize=False):
    p = require_spec()
    paths = runtime_paths()
    archive, view = paths["zip_name"], paths["view_name"]
    identity = archive_identity(archive, remaining)
    before = archive.lstat()
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Parent raw view already exists")
        view.mkdir()
    else:
        require(view.is_dir() and not view.is_symlink(), "Parent raw view is absent")
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Parent changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as source, zipfile.ZipFile(source, "r") as z:
            members = zip_members(z, p["zip_files"])
            historical_path = SPEC["expected_producer"]["packet"] + "/original285-spec.json"
            historical_pin = SPEC["expected_producer"]["fixed_runtime_files"][historical_path]
            historical_raw = read_small_member(z, members[historical_path], historical_pin, remaining)
            historical_spec = parse_json(historical_raw, "Pinned archived285 source specification")
            require(historical_spec["repository"] == SPEC["repository"]
                    and historical_spec["retained_inner"]["record"] == SPEC["retained_inner"]["nested_record"],
                    "Archived285 source specification context differs")
            binding_raw = read_small_member(z, members["artifact-bindings.json"], p["binding"], remaining)
            binding = validate_binding(binding_raw, historical_spec)
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Complete parent ZIP names differ from its authenticated binding")
            inner_name = SPEC["retained_inner"]["member"]
            total_small = sum(pin["bytes"] for name, pin in binding["files"].items()
                              if name != inner_name)
            require(total_small <= ARCHIVE_LIMITS["small_members_total_bytes"],
                    "Parent small-member aggregate exceeds its explicit limit")
            for name, expected in binding["files"].items():
                require(members[name].file_size == expected["bytes"], "Bound member length differs")
            for name in sorted(set(binding["files"]) - {inner_name}):
                remaining()
                raw = read_small_member(z, members[name], binding["files"][name], remaining)
                if materialize:
                    owned_file_write(view, name, raw)
                else:
                    require(regular_bytes(view, name, len(raw)) == raw,
                            "Preserved parent raw member differs: " + name)
            tmp_root = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
            with tempfile.TemporaryFile(mode="w+b", prefix="next9-baseline-read-", dir=tmp_root) as sink:
                inner = stream_inner_member(z, members[inner_name],
                                            binding["files"][inner_name], remaining, sink)
                baseline_raw, baseline_record = baseline_from_inner(sink, historical_spec, remaining)
            if materialize:
                owned_file_write(view, "artifact-bindings.json", binding_raw)
                owned_file_write(view, BASELINE_VIEW_PATH, baseline_raw)
                owned_file_write(paths["binding_name"].parent, paths["binding_name"].name, binding_raw)
            else:
                require(regular_bytes(view, "artifact-bindings.json") == binding_raw
                        and regular_bytes(view, BASELINE_VIEW_PATH) == baseline_raw
                        and regular_bytes(paths["binding_name"].parent, paths["binding_name"].name) == binding_raw,
                        "Preserved parent binding or raw historical ledger differs")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before),
                "Parent archive changed during complete inspection")
    finally:
        os.close(fd)
    wanted = set(binding["files"]) - {SPEC["retained_inner"]["member"]}
    wanted |= {"artifact-bindings.json", BASELINE_VIEW_PATH}
    actual = set()
    for item in view.rglob("*"):
        require(not item.is_symlink(), "Parent raw view is redirected")
        if item.is_file():
            actual.add(item.relative_to(view).as_posix())
        else:
            require(item.is_dir(), "Special raw-view entry")
    require(actual == wanted and len(actual) == p["payload_files"] + 1,
            "Parent raw view contains missing or extra files")
    return {"view": view, "binding": binding, "historical_spec": historical_spec,
            "baseline_raw": baseline_raw, "transport": {
        "archive": identity, "binding": record(binding_raw),
        "payload_files": p["payload_files"], "zip_files": p["zip_files"],
        "raw_view_files": len(actual),
        "all_member_names_sizes_and_raw_identities_authenticated": True,
        "retained_inner_member": SPEC["retained_inner"]["member"],
        "retained_inner_record": inner,
        "temporary_inner_materialization_only_for_raw_baseline": True,
        "temporary_inner_closed_before_return": True,
        "baseline": baseline_record,
        "complete_parent_retained": True,
        "old_provider_acquisitions": 0,
        "historical_semantic_controller_calls": 0}}


if __name__ == "__main__":
    raise RuntimeError("Archive byte authentication library only; no live acceptance token")
