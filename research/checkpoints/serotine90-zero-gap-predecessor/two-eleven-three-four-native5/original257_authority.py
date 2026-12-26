#!/usr/bin/env python3
"""Fresh native5 authority from one complete original257 and its retained255/251/239.
Read-only authentication returns live bytes. No receipt flag authorizes installation.
Historical readers are imported byte-exact; no old controller or provider is invoked.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import time
import zipfile

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
INPUTS_BLOB = "a65e9a450287491aec36f49ed0a95618532d4011"
SPEC_BLOB = "7d6ef9aeac1ce61e18869c9aaa4cb8f732f416bc"
LEGACY_READER_BLOB = "a06a853c0efc08b9a97f3786cac9adcb4314afe6"
_bootstrap = _PACKET / "native5_inputs.py"
assert _bootstrap.is_file() and not _bootstrap.is_symlink()
_raw = _bootstrap.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode() + b"\0" + _raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("native5_authority_inputs", _PACKET / "native5_inputs.py")
assert _loader is not None and _loader.loader is not None
c = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(c)
t, require = c.t, c.require
SPEC_RAW = c.regular_bytes(_PACKET, "original257-spec.json")
require(c.git_blob(SPEC_RAW) == SPEC_BLOB, "Exact original257 specification changed")
SPEC = c.parse_json(SPEC_RAW, "Original257 native5 authority specification")
for _name, _pin in SPEC["legacy_sources"].items():
    c.check_record(c.regular_bytes(_PACKET, _name), _pin, _name)
_legacy_path = _PACKET / "legacy_native2/fetch_original255.py"
require(c.git_blob(c.regular_bytes(_PACKET, "legacy_native2/fetch_original255.py"))
        == LEGACY_READER_BLOB, "Immutable original255 reader changed")
_loader = importlib.util.spec_from_file_location("native5_immutable_original255_reader", _legacy_path)
require(_loader is not None and _loader.loader is not None, "Cannot load immutable original reader")
legacy = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(legacy)
old_a, old_c, old_t, old_f = legacy.a, legacy.c, legacy.t, legacy.original251
CHUNK = 1024 * 1024
MAX_RAW = 32 * 1024 * 1024
_LIVE_AUTHORITY = object()

CARRIER263_BLOB = "3db1b55d168cccda8af2e490fa0eec60d6a7efa3"
CARRIER263_RAW = c.regular_bytes(_PACKET, "original263-carrier-spec.json")
require(c.git_blob(CARRIER263_RAW) == CARRIER263_BLOB, "Exact original263 carrier specification changed")
CARRIER263 = c.parse_json(CARRIER263_RAW, "Original263 transport and unchanged257 authority")

def require_spec():
    c.require_target_contract()
    legacy.require_carrier_spec()
    p = SPEC["parent"]
    require(SPEC["schema"] == "p196-native5-original257-retained28-authority-v1"
            and SPEC["repository"] == "taco-jpg/p196-algorithm", "Native5 authority schema differs")
    require(p["source_commit"] == "a5fa58692cafa02bcfcfb319c3ac948f7f37d6a4"
            and p["base_commit"] == "56d85cbdcc0996d0f8292c7be9ee035c3b363093"
            and p["run_id"] == 51960791595 and p["job_id"] == 160653351296
            and p["run_attempt"] == 1, "Exact actual257 identity differs")
    art = p["artifact"]
    require(art["id"] == 17917555409 and art["bytes"] == 1910172905
            and art["sha256"] == "380dc451901e27ad1f1e08780624bf78a848c10734a3913d97a658467fe32f21"
            and art["api_url"] == "https://api.github.com/repos/" + SPEC["repository"]
                + "/actions/artifacts/" + str(art["id"])
            and art["archive_download_url"] == art["api_url"] + "/zip",
            "Sole current257 endpoint or whole archive identity differs")
    old_a._identity_pin(p["binding"], "Current257 raw binding", full=True)
    require(p["expected_payloads"] == 97 and p["expected_total_files"] == 98
            and p["expected_missing"] == p["custody_errors"] == [],
            "Complete successful257 inventory changed")
    require(SPEC["archive_chain"][0]["member"] == "original/original255.zip"
            and SPEC["archive_chain"][0]["artifact"] == legacy.CARRIER["parent"]["artifact"]
            and SPEC["archive_chain"][0]["binding"] == legacy.CARRIER["parent"]["binding"]
            and SPEC["archive_chain"][1]["member"] == "original/original251.zip"
            and SPEC["archive_chain"][1]["artifact"] == legacy.SPEC["parent"]["artifact"]
            and SPEC["archive_chain"][1]["binding"] == legacy.SPEC["parent"]["binding"]
            and SPEC["original239_prefix"] == legacy.SPEC["original239_prefix"],
            "Immutable local255/251/239 chain differs")
    require(SPEC["runtime"]["retained255_zip_name"] == legacy.CARRIER["runtime"]["zip_name"]
            and SPEC["runtime"]["retained251_zip_name"] == legacy.SPEC["runtime"]["zip_name"]
            and SPEC["runtime"]["foundation_view_name"] == legacy.SPEC["runtime"]["view_name"],
            "Historical owned selection paths changed")
    require(SPEC["scope"] == {
        "retained_modules": 4, "retained_products": 28, "genuine_ledger_bytes": 10474,
        "installed_files_including_ledger": 29, "actual_imported_accepted_modules": 2,
        "fresh_modules": 5, "new_builds": 5, "first_replays": 5, "full_endpoints": 5,
        "explicit_arguments": 59, "fresh_products": 35, "final_products": 63},
        "Exact native5 scope differs")
    require(SPEC["clock"]["module"] == t.CLOCK and SPEC["clock"]["source"] == t.CLOCK_SOURCE
            and SPEC["clock"]["products"] == t.CLOCK_PRODUCTS
            and SPEC["clock"]["key"] == t.CLOCK_KEY
            and SPEC["original257"]["new_module_keys"] == t.NATIVE2_RETAINED_KEYS
            and SPEC["original257"]["known_raw_receipts"][t.LEDGER] == t.ORIGINAL257_LEDGER
            and SPEC["current_native5"]["ready"] is False,
            "Selected Clock/current257 source/key/ledger scope changed")
    require(SPEC["limits"] == {
        "download_wall_seconds": 300, "restore_wall_seconds": 300, "after_wall_seconds": 300,
        "collector_wall_seconds": 300, "compiler_timeout_seconds": 30,
        "individual_small_member_bytes": 33554432, "outer_small_members_total_bytes": 268435456,
        "clock_selected_total_bytes": 4194304, "chunk_bytes": CHUNK},
        "Bounded current intake limits changed")
    return p


def runtime_paths():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    return {key: tmp / value for key, value in SPEC["runtime"].items()}


def archive_identity(path, remaining=None):
    """Hash the complete owned original257 before selecting any member."""
    path = Path(path)
    pin = require_spec()["artifact"]
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete original257 ZIP is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "257 changed before hashing")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                count += len(block)
                require(count <= pin["bytes"], "257 exceeds exact size")
                sha.update(block)
                git.update(block)
        require(count == pin["bytes"] and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "257 changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete original257 SHA256 differs")
    return {"bytes": count, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def zip_members(z, expected_count, remaining):
    infos = z.infolist()
    require(len(infos) <= expected_count * 2, "ZIP entry bound exceeded")
    seen, directories, members = set(), set(), {}
    for info in infos:
        remaining()
        require(info.orig_filename == info.filename and "\0" not in info.filename
                and "\\" not in info.filename and not info.flag_bits & 1,
                "Ambiguous or encrypted ZIP member")
        name = info.filename[:-1] if info.is_dir() else info.filename
        c._relative(name)
        require(name not in seen, "Duplicate ZIP member")
        seen.add(name)
        mode = (info.external_attr >> 16) & 0o170000
        require(mode in (0, stat.S_IFDIR if info.is_dir() else stat.S_IFREG),
                "Symlink or special ZIP member")
        if info.is_dir():
            require(info.file_size == 0, "Directory ZIP member contains data")
            directories.add(name)
        else:
            require(info.file_size >= 0 and info.compress_size >= 0, "Invalid ZIP length")
            members[name] = info
    require(len(members) == expected_count and not set(members) & directories
            and all(any(n.startswith(d + "/") for n in members) for d in directories),
            "Complete case-sensitive ZIP inventory differs")
    for name in members:
        parts = name.split("/")
        require(all("/".join(parts[:i]) not in members for i in range(1, len(parts))),
                "ZIP file/ancestor collision")
    return members


def validate_outer_binding(raw):
    p = require_spec()
    c.check_record(raw, p["binding"], "Exact current257 raw binding")
    b = c.parse_json(raw, "Complete original257 binding")
    files = old_a._binding_file_records(b, "Original257", 97)
    require(b["schema"] == p["binding_schema"] and b["source_commit"] == p["source_commit"]
            and str(b["run_id"]) == str(p["run_id"])
            and str(b["run_attempt"]) == str(p["run_attempt"])
            and b["copied_files"] == len(files) == 97
            and b["missing"] == b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original255_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original255_artifact"] == legacy.CARRIER["parent"]["artifact"]
            and b["retained_original251_artifact"] == legacy.SPEC["parent"]["artifact"]
            and b["retained_original251_member_in_outer"] == "original/original251.zip"
            and b["preserved_original_zip"] == "original/original255.zip"
            and b["selected_original239_view"] == "selected-foundation/"
            and b["selected_evidence_source_prefix"] == SPEC["original239_prefix"]
            and b["selected_evidence_archive_chain"] ==
                ["original/original255.zip", "original/original251.zip"]
            and b["old_original_provider_acquisitions"] == b["original251_provider_acquisitions"]
                == b["separate_capsule_acquisitions"] == 0
            and b["current_parent_acquisitions"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["current_parent_acquisition_upper_bound"] == 1
            and b["retained_products"] == 7 and b["fresh_products"] == 14
            and b["final_products_if_native_succeeds"] == 21
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False, "Original257 custody/accounting differs")
    nested = files["original/original255.zip"]
    require(old_a._identity_pin(nested, "257 retained255") ==
            old_a._identity_pin(SPEC["archive_chain"][0]["exact_record"], "Pinned255"),
            "Complete nested255 identity differs")
    return b


def read_small_member(z, members, name, pin, remaining):
    require(name in members and members[name].file_size == pin["bytes"]
            and 0 <= pin["bytes"] <= MAX_RAW, "Bounded raw member missing or oversized: " + name)
    chunks, count = [], 0
    with z.open(members[name], "r") as stream:
        while True:
            remaining()
            block = stream.read(min(CHUNK, pin["bytes"] - count + 1))
            if not block:
                break
            count += len(block)
            require(count <= pin["bytes"], "Raw member exceeds exact length: " + name)
            chunks.append(block)
    raw = b"".join(chunks)
    require(len(raw) == pin["bytes"], "Raw member length differs: " + name)
    c.check_record(raw, pin, name)
    return raw


def extract_nested(z, info, path, pin, remaining):
    path = Path(path)
    partial = path.with_name(path.name + ".partial")
    require(not path.exists() and not path.is_symlink()
            and not partial.exists() and not partial.is_symlink(), "Owned nested archive already exists")
    fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(pin["bytes"]).encode("ascii") + b"\0")
    count = 0
    try:
        with z.open(info, "r") as source, os.fdopen(fd, "wb", closefd=False) as destination:
            while True:
                remaining()
                block = source.read(CHUNK)
                if not block:
                    break
                count += len(block)
                require(count <= pin["bytes"], "Nested archive exceeds exact size")
                destination.write(block)
                sha.update(block)
                git.update(block)
            destination.flush()
            os.fsync(destination.fileno())
    finally:
        os.close(fd)
    identity = {"bytes": count, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
    require(old_a._identity_pin(identity, "Extracted255") ==
            old_a._identity_pin(pin, "Bound255"), "Complete extracted255 identity differs")
    partial.replace(path)
    return identity


def inspect_original257(archive, remaining, materialize=False):
    """Authenticate all98 original files, retaining the whole ZIP and exact small view."""
    paths = runtime_paths()
    archive = Path(archive)
    require(archive.absolute() == paths["zip_name"], "Original257 archive escaped its owned path")
    identity = archive_identity(archive, remaining)
    before = archive.lstat()
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    data = {}
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "257 changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            members = zip_members(z, 98, remaining)
            data["artifact-bindings.json"] = read_small_member(
                z, members, "artifact-bindings.json", SPEC["parent"]["binding"], remaining)
            binding = validate_outer_binding(data["artifact-bindings.json"])
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Complete257 binding/member set differs")
            for name, pin in binding["files"].items():
                require(members[name].file_size == pin["bytes"], "257 member size differs: " + name)
            small = set(binding["files"]) - {"original/original255.zip"}
            require(len(small) == 96
                    and sum(binding["files"][name]["bytes"] for name in small)
                        <= SPEC["limits"]["outer_small_members_total_bytes"],
                    "Complete257 small-member scope exceeds its cap")
            for name in sorted(small):
                data[name] = read_small_member(z, members, name, binding["files"][name], remaining)
            nested_pin = binding["files"]["original/original255.zip"]
            if materialize:
                nested = extract_nested(z, members["original/original255.zip"],
                                        paths["retained255_zip_name"], nested_pin, remaining)
            else:
                nested = legacy.carrier_archive_identity(paths["retained255_zip_name"], remaining)
                require(old_a._identity_pin(nested, "Live255") ==
                        old_a._identity_pin(nested_pin, "Bound255"), "Live nested255 differs")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "257 changed during inspection")
    finally:
        os.close(fd)
    view = paths["view_name"]
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Original257 raw view already exists")
        view.mkdir()
        for name, raw in data.items():
            remaining()
            old_f._owned_file_write(view, name, raw)
        old_f._owned_file_write(archive.parent, paths["binding_name"].name, data["artifact-bindings.json"])
    else:
        require(view.is_dir() and not view.is_symlink(), "Original257 raw view is absent")
        for name, raw in data.items():
            remaining()
            require(c.regular_bytes(view, name, len(raw)) == raw, "Preserved original257 raw member differs")
        require(c.regular_bytes(archive.parent, paths["binding_name"].name)
                == data["artifact-bindings.json"], "Saved original257 binding differs")
    actual = set()
    for path in view.rglob("*"):
        require(not path.is_symlink(), "Redirected original257 view")
        if path.is_file():
            actual.add(path.relative_to(view).as_posix())
        else:
            require(path.is_dir(), "Special original257 view member")
    require(actual == set(data) and len(data) == 97, "Original257 selected raw view has extras or omissions")
    return {"data": data, "binding": binding, "transport": {
        "archive": identity, "binding": c.record(data["artifact-bindings.json"]),
        "archive_payload_files": 97, "archive_total_files": 98, "raw_view_files": 97,
        "retained_original255_archive": nested, "retained_original255_member": "original/original255.zip",
        "all98_file_names_sizes_and_raw_identities_authenticated": True,
        "complete_outer_archive_retained": True, "old_provider_acquisitions": 0}}


def read_clock_members(retained251, foundation, remaining, materialize=False):
    """Select only Clock's seven products, source and owner from exact nested239."""
    paths = runtime_paths()
    path = Path(retained251)
    require(path.absolute() == paths["retained251_zip_name"], "Retained251 escaped owned path")
    outer_raw = foundation["selected_data"]["authority/carrier-binding.json"]
    old_raw = foundation["selected_data"]["authority/original239-binding.json"]
    outer, old = old_a.validate_bindings(outer_raw, old_raw)
    names = [r["path"] for r in t.CLOCK_PRODUCTS] + [
        t.CLOCK_SOURCE["path"], SPEC["clock"]["owner"]["path"]]
    require(len(names) == len(set(names)) == 9, "Exact nine Clock raw members required")
    records = {}
    for name in names:
        pin = old["files"][name]
        require(old_a._identity_pin(pin, name) ==
                old_a._identity_pin(outer["files"][SPEC["original239_prefix"] + name], name),
                "Clock raw member differs between authenticated251 and239 bindings")
        require(0 <= pin["bytes"] <= MAX_RAW, "Clock member exceeds raw cap")
        records[name] = pin
    require(sum(p["bytes"] for p in records.values()) <= SPEC["limits"]["clock_selected_total_bytes"],
            "Clock selected view exceeds bounded raw scope")
    before = path.lstat()
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    data = {}
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "251 changed before Clock read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            members = zip_members(z, 22994, remaining)
            require(set(members) == set(outer["files"]) | {"artifact-bindings.json"},
                    "Complete251 ZIP inventory differs before Clock selection")
            for name, pin in outer["files"].items():
                require(members[name].file_size == pin["bytes"], "251 bound member size differs")
            for name in names:
                data[name] = read_small_member(z, members, SPEC["original239_prefix"] + name,
                                              records[name], remaining)
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "251 changed while selecting Clock")
    finally:
        os.close(fd)
    view = paths["clock_view_name"]
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Clock input view already exists")
        view.mkdir()
        for name, raw in data.items():
            old_f._owned_file_write(view, name, raw)
    else:
        require(view.is_dir() and not view.is_symlink(), "Clock input view is absent")
        for name, raw in data.items():
            require(c.regular_bytes(view, name, len(raw)) == raw, "Preserved Clock raw view differs")
    actual = set()
    for item in view.rglob("*"):
        require(not item.is_symlink(), "Clock selected view is redirected")
        if item.is_file():
            actual.add(item.relative_to(view).as_posix())
        else:
            require(item.is_dir(), "Special Clock raw member")
    require(actual == set(names), "Clock raw view has extra or missing members")
    return data


def validate_historical_fingerprint(pin, raw, label):
    require(set(pin) == {"bytes", "sha256", "device", "inode", "size", "mtime_ns", "ctime_ns"}
            and all(type(pin[k]) is int for k in ("bytes", "device", "inode", "size", "mtime_ns", "ctime_ns"))
            and pin["bytes"] == pin["size"] == len(raw)
            and pin["sha256"] == hashlib.sha256(raw).hexdigest(),
            label + ": historical fingerprint does not describe the actual bytes")
    return pin


def historical_compiler_records(data):
    result = {}
    runtime = old_t.APPLICATION_RUNTIME
    for phase in SPEC["original257"]["compiler_phases"]:
        stem = runtime + "-compiler-" + phase
        raw, stdout, stderr = data[stem + ".json"], data[stem + ".stdout"], data[stem + ".stderr"]
        row = c.parse_json(raw, "Original257 strict compiler observation")
        require(row["schema"] == "p196-native2-compiler-observation-v1"
                and row["status"] == "EXACT_COMPILER_VERSION_PASSED"
                and row["source_commit"] == SPEC["parent"]["source_commit"]
                and row["phase"] == phase and row["command"] == ["lake", "env", "lean", "--version"]
                and row["cwd"] == SPEC["original257"]["historical_root"] + "/lean"
                and row["timeout_seconds"] == 30 and row["returncode"] == 0
                and row["timed_out"] is False and row["stderr_used_for_version"] is False
                and row["expected_version"] == t.COMPILER_VERSION
                and row["stdout"] == {"path": stem + ".stdout", "record": c.record(stdout)}
                and row["stderr"] == {"path": stem + ".stderr", "record": c.record(stderr)}
                and row["acceptance_claimed"] is False
                and stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION,
                "Actual257 strict compiler streams/returncode/source differ")
        result[phase] = {"receipt": c.record(raw), "stdout": c.record(stdout),
                         "stderr": c.record(stderr), "returncode": 0, "timeout_seconds": 30}
    return result


def historical_acquisition(data, foundation, transport, compiler):
    runtime = old_t.APPLICATION_RUNTIME
    download_raw = data[runtime + "-original255-download.json"]
    selection_raw = data[runtime + "-selected-inputs.json"]
    download = c.parse_json(download_raw, "Original257 actual255 acquisition")
    selection = c.parse_json(selection_raw, "Original257 actual251 selection")
    require(download["schema"] == "p196-native2-original255-download-v1"
            and download["status"] == "COMPLETE255_RETAINED251_AND_FIFTEEN_RAW_MEMBERS_AUTHENTICATED"
            and download["source_commit"] == SPEC["parent"]["source_commit"]
            and download["parent"] == legacy.CARRIER["parent"]
            and download["archive"] == transport["archive"] and download["transport"] == transport
            and download["compiler_before_acquisition"] == compiler
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == 1
            and download["original251_provider_acquisitions"] == download["old_provider_acquisitions"]
                == download["fresh_provider_metadata_request_count"] == 0
            and download["selection"] == c.record(selection_raw)
            and download["acceptance_claimed"] is False and 0 <= download["elapsed_seconds"] <= 300,
            "Original257 sole255 intake record differs")
    raw251 = foundation["selected_data"]["authority/carrier-binding.json"]
    binding251 = c.parse_json(raw251, "Authenticated original251 binding")
    prior = {
        "archive": transport["retained_original251_archive"], "archive_total_files": 22994,
        "archive_declared_uncompressed_bytes": len(raw251) + sum(
            pin["bytes"] for pin in binding251["files"].values()),
        "all_unselected_payloads_inflated_or_rehashed": False, "complete_archive_retained": True,
        "original239_binding": foundation["records"]["authority/original239-binding.json"],
        "carrier_binding": foundation["records"]["authority/carrier-binding.json"],
        "exact_original239_prefix": SPEC["original239_prefix"], "files": foundation["records"],
        "source_member_map": foundation["compact_authority"]["source_member_map"],
    }
    require(selection["schema"] == "p196-native2-original255-retained251-selected-view-v1"
            and selection["status"] == "COMPLETE255_AND_RETAINED251_AUTHENTICATED_FIFTEEN_RAW_MEMBERS_SELECTED"
            and selection["source_commit"] == SPEC["parent"]["source_commit"]
            and selection["actual_carrier"] == legacy.CARRIER["parent"]
            and selection["transport"] == transport and selection["original251_selection"] == prior
            and selection["files"] == foundation["records"]
            and selection["source_member_map"] == foundation["compact_authority"]["source_member_map"]
            and selection["original251_provider_acquisitions"] == selection["old_original_provider_acquisitions"]
                == selection["separate_capsule_acquisitions"] == 0
            and selection["current_parent_acquisitions"] == 1
            and selection["accepted_input_compilations"] == selection["accepted_input_replays"]
                == selection["ledger_entries_synthesized"] == selection["source_overwrites"] == 0
            and selection["acceptance_claimed"] is False,
            "Original257 complete selected raw input record differs")
    return {"archive": transport["archive"],
            "retained_original251_archive": transport["retained_original251_archive"],
            "outer255_binding": transport["binding"],
            "download_receipt": c.record(download_raw), "selection_receipt": c.record(selection_raw),
            "compiler_before_acquisition": compiler,
            "current_parent_acquisitions": 1, "original251_provider_acquisitions": 0,
            "old_original_provider_acquisitions": 0, "separate_capsule_acquisitions": 0}


def authenticate_clock(root, data, foundation):
    """Read actual239 FIRST/full-audit evidence; its older record schema stays literal."""
    root = Path(root).resolve(strict=True)
    raw = data[t.CLOCK_SOURCE["path"]]
    c.check_record(raw, t.CLOCK_SOURCE, "Accepted Clock source")
    require(raw == c.regular_bytes(root, t.CLOCK_SOURCE["path"]), "Current accepted Clock source differs")
    owner = SPEC["clock"]["owner"]
    owner_raw = data[owner["path"]]
    require(c.git_blob(owner_raw) == owner["git_blob"]
            and owner_raw == c.regular_bytes(root, owner["path"]), "Original/current Clock owner differs")
    project = c.parse_json(owner_raw, "Original239 Clock owner")[owner["project"]]
    require(t.CLOCK in project["modules"] and t.CLOCK in project["roots"], "Clock ownership changed")
    products = {r["path"]: data[r["path"]] for r in t.CLOCK_PRODUCTS}
    for pin in t.CLOCK_PRODUCTS:
        c.check_record(products[pin["path"]], pin, pin["path"])
    require(len(products) == 7 and sum(map(len, products.values())) == 994860,
            "Exact accepted Clock seven products differ")
    stem = "lean/.lake/build/lib/lean/" + t.CLOCK.replace(".", "/")
    key = hashlib.sha256(t.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]
                         + products[stem + ".trace"]).hexdigest()
    require(key == t.CLOCK_KEY and foundation["ledger"].get(t.CLOCK) == key,
            "Clock original accepted object key or genuine239 ledger entry differs")
    expected = SPEC["clock"]["acceptance_authority"]
    report = c.parse_json(foundation["selected_data"]["authority/original239-verification.json"],
                          "Original239 accepted Clock report")
    replay = old_a._complete_report(report, "Original239 Clock authority")
    require(replay["accepted_module_keys"].get(t.CLOCK) == key
            and report["source_modules_sha256"][t.CLOCK] == t.CLOCK_SOURCE["sha256"],
            "Original239 does not accept these exact Clock source/object bytes")
    project_audit = report["endpoint_audits"][owner["project"]]
    for endpoint in expected["canonical_endpoint_audits"]["requested"]:
        require(endpoint in project_audit["requested"]
                and project_audit["observed_axioms"][endpoint] ==
                    expected["canonical_endpoint_audits"]["observed_axioms"][endpoint],
                "Complete original Clock source axiom endpoint differs")
    full = c.parse_json(foundation["selected_data"]["authority/original239-full-imported-audits.json"],
                        "Original239 complete imported Clock statements")
    inputs = [r for r in full["inputs"] if r["module"] == t.CLOCK]
    results = [r for r in full["results"] if r["module"] == t.CLOCK]
    require(inputs == [expected["full_imported_input"]]
            and results == [expected["full_imported_result"]]
            and results[0]["returncode"] == 0
            and results[0]["explicit_arguments"] == [6, 11],
            "Exact historical Clock imported result differs")
    before, after = full["all441_product_fingerprints_before"], full["all441_product_fingerprints_after"]
    preserved = {}
    for name, value in products.items():
        require(before[name] == after[name], "Clock changed in its historical239 audit epoch")
        preserved[name] = validate_historical_fingerprint(before[name], value, name)
    return {"products": products, "key": key, "records": {n: c.record(b) for n, b in data.items()},
            "authority": {"scope": "EXACT_ACCEPTED_CLOCK_FROM_ORIGINAL239",
                "source": c.record(raw), "owner": c.record(owner_raw), "key": key,
                "original239_ledger_entry": key, "source_axioms": expected["canonical_endpoint_audits"],
                "full_imported_input": inputs[0], "full_imported_result": results[0],
                "historical_seven_fingerprints": preserved,
                "historical_stats_are_not_current_installation_stats": True,
                "accepted_compilations": 0, "accepted_replays": 0}}


def reconstruct_original_receipts(data, authority, intake, canonical, compiler_captures):
    """Literal original c15 after/acceptance constructors in the original257 epoch."""
    import copy
    record = c.record
    root = Path(SPEC["original257"]["historical_root"])
    regular_bytes = lambda unused_root, name: data[name]
    APPLICATION_MODULES = old_t.APPLICATION_MODULES
    APPLICATION_AUDITS = old_t.APPLICATION_AUDITS
    APPLICATION_BLOBS = old_t.APPLICATION_BLOBS
    APPLICATION_EXPLICIT_ARGUMENT_COUNTS = old_t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
    APPLICATION_PUBLIC_TYPES = old_t.APPLICATION_PUBLIC_TYPES
    APPLICATION_RESULT_TYPES = old_t.APPLICATION_RESULT_TYPES
    APPLICATION_FRESH_PRODUCT_PATHS = old_t.APPLICATION_FRESH_PRODUCT_PATHS
    AFTER_SCHEMA = "p196-native2-final21-preservation-v1"
    ACCEPTANCE_SCHEMA = "p196-native2-two-first-six-full-acceptance-v1"
    runtime = old_t.APPLICATION_RUNTIME
    manifest_raw = data[old_t.APPLICATION_PACKET + "/candidate-inputs.json"]
    manifest = c.parse_json(manifest_raw, "Original257 bound manifest")
    intake_raw = data[runtime + "-intake.json"]
    full_raw = data[runtime + "-full-imported-audits.json"]
    old_after = {name: canonical["final_fingerprints"][name]
                 for name in intake["installed_dependency_fingerprints"]}
    after_pin = record(data[runtime + "-after.json"])
    after = {
        "schema": AFTER_SCHEMA, "status": "ALL7_RETAINED_PRODUCTS_PRESERVED_FINAL21_VERIFIED",
        "compiler_observations": compiler_captures,
        "source_commit": SPEC["parent"]["source_commit"], "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "intake": record(intake_raw),
        "original_foundation_authority": authority["compact_authority"],
        "archive": intake["acquisition"]["archive"],
        "complete_parent_archive_present_and_authenticated": True,
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "separate_capsule_acquisitions": 0,
        "genuine_original239_ledger": record(authority["ledger_raw"]),
        "current_ledger": record(canonical["ledger_raw"]),
        "foundation_key_present_in_current_ledger": False,
        "new_module_keys": canonical["keys"],
        "all7_product_fingerprints_before": intake["installed_dependency_fingerprints"],
        "all7_product_fingerprints_after": old_after,
        "all21_product_fingerprints_after": canonical["final_fingerprints"],
        "protected_sources": intake["protected_sources"],
        "canonical_report": record(canonical["report_raw"]),
        "canonical_log": record(canonical["log_raw"]),
        "full_imported_audits": record(full_raw),
        "unexpected_original_compilations": canonical["unexpected_original_compilations"],
        "observed_new_compilation_modules": canonical["observed_new_compilation_modules"],
        "build_authority": canonical["build_authority"],
        "displayed_build_log_may_be_truncated": True,
        "retained_modules": 1, "retained_products": 7, "final_products": 21,
        "new_builds": 2, "new_first_replays": 2, "full_source_endpoints": 6,
        "full_imported_examples": 6, "explicit_arguments": 51,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0,
    }
    result = {
        "schema": ACCEPTANCE_SCHEMA, "status": "TWO_FIRST_AND_SIX_FULL_STATEMENTS_ACCEPTED",
        "compiler_observations": compiler_captures,
        "source_commit": SPEC["parent"]["source_commit"], "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "intake": record(intake_raw), "after": after_pin,
        "canonical_report": record(canonical["report_raw"]), "canonical_log": record(canonical["log_raw"]),
        "full_imported_audits": record(full_raw),
        "target_modules": list(APPLICATION_MODULES), "target_source_blobs": copy.deepcopy(APPLICATION_BLOBS),
        "accepted_module_keys": canonical["keys"], "full_source_endpoints": canonical["audit"],
        "explicit_endpoint_argument_counts": copy.deepcopy(APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "complete_source_public_types": copy.deepcopy(APPLICATION_PUBLIC_TYPES),
        "public_result_types": copy.deepcopy(APPLICATION_RESULT_TYPES),
        "original_foundation_authority": authority["compact_authority"],
        "accepted_foundation_key": authority["key"],
        "genuine_original239_ledger": record(authority["ledger_raw"]),
        "current_ledger": record(canonical["ledger_raw"]),
        "foundation_key_present_in_current_ledger": False,
        "fresh_product_records": {name: record(regular_bytes(root, name))
                                  for name in APPLICATION_FRESH_PRODUCT_PATHS},
        "all21_product_fingerprints": canonical["final_fingerprints"],
        "all7_old_bytes_and_stat_fingerprints_unchanged": True,
        "all21_unchanged_across_full_imported_examples": True,
        "new_builds": 2, "first_same_object_replays": 2,
        "full_source_audits": 6, "full_imported_examples": 6, "explicit_arguments": 51,
        "old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0,
        "archive": intake["acquisition"]["archive"],
        "complete_parent_archive_present_and_authenticated": True,
        "complete_parent_archive_retention_required_in_artifact": True,
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "separate_capsule_acquisitions": 0,
        "evidence_scope": (
            "One previously accepted Foundation object is admitted through exact original239 "
            "member records in the complete original251 ZIP retained inside authenticated255. "
            "No251 provider request is repeated. Its seven products and source "
            "match the independently accepted92af replay key. The original239 raw ledger is "
            "preserved before native and gains exactly two actual current FIRST keys. Foundation's "
            "known absent ledger entry remains absent. This is not a new63-module historical "
            "acceptance audit and requires no successful251 or255 fresh-native result."),
        "mathematical_scope": (
            "The two unchanged sources prove their exact six supplied-row and actual-orbit "
            "incoming exclusions. Their complete premises are retained; no general P196 resolution "
            "or occurrence of a local control is asserted."),
    }
    return after, result


def original257_intake(root, data, foundation, transport255, compiler):
    old, runtime = SPEC["original257"], old_t.APPLICATION_RUNTIME
    for name, pin in old["fixed_source_files"].items():
        c.check_record(data[name], pin, "Original257 fixed source " + name)
    for name, pin in old["known_raw_receipts"].items():
        c.check_record(data[name], pin, "Original257 known raw receipt " + name)
    manifest_raw = data[old["packet"] + "/candidate-inputs.json"]
    manifest = c.parse_json(manifest_raw, "Complete original257 bound manifest")
    require(manifest == old["expected_manifest"], "Original257 complete manifest differs")
    for name, raw in foundation["selected_data"].items():
        require(data["selected-foundation/" + name] == raw,
                "Original257 selected Foundation input differs from retained251")
    for module in old["retained_modules"]:
        name = c.source_path(module)
        require(data[name] == c.regular_bytes(root, name), "Current retained source differs: " + module)
    for owner in t.APPLICATION_OWNER_PINS[:2]:
        raw = data[owner["path"]]
        require(c.git_blob(raw) == owner["git_blob"] and raw == c.regular_bytes(root, owner["path"]),
                "Accepted257 current owner differs")
        parsed = c.parse_json(raw, "Original257 retained registry")
        entry = parsed["projects"][owner["project"]] if owner["central"] else parsed[owner["project"]]
        require(all(m in entry["modules"] and m in entry["roots"] for m in owner["modules"]),
                "Original257 retained ownership differs")
    for name, digest in t.CONTROL_PINS.items():
        require(hashlib.sha256(data[name]).hexdigest() == digest
                and data[name] == c.regular_bytes(root, name), "Accepted257 canonical control differs")
    acquisition = historical_acquisition(data, foundation, transport255, compiler["before-acquisition"])
    intake_raw = data[runtime + "-intake.json"]
    intake = c.parse_json(intake_raw, "Original257 seven-product before intake")
    require(intake["schema"] == "p196-native2-seven-original-products-intake-v1"
            and intake["status"] == "EXACT_ACCEPTED_FOUNDATION_SEVEN_PRODUCTS_READY"
            and intake["source_commit"] == SPEC["parent"]["source_commit"]
            and intake["base_commit"] == SPEC["parent"]["base_commit"]
            and intake["manifest"] == c.record(manifest_raw) and intake["acquisition"] == acquisition,
            "Original257 source/base/manifest/intake identity differs")
    require(intake["target_modules"] == old_t.APPLICATION_MODULES
            and intake["requested_full_audits"] == old["endpoints"]
            and intake["explicit_argument_counts"] == old["explicit_argument_counts"]
            and intake["full_public_types"] == old["public_types"]
            and intake["full_result_types"] == old["result_types"],
            "Original257 complete type/audit contract differs")
    require(intake["original_foundation_authority"] == foundation["compact_authority"]
            and intake["accepted_module_keys"] == {t.FOUNDATION: foundation["key"]}
            and intake["installed_original_product_records"] ==
                {n: c.record(b) for n, b in foundation["products"].items()}
            and intake["genuine_original239_ledger"] == c.record(foundation["ledger_raw"])
            and intake["foundation_key_present_in_genuine_ledger"] is False,
            "Original257 prior Foundation authority differs")
    installed = {**foundation["products"], t.LEDGER: foundation["ledger_raw"]}
    require(set(intake["destinations"]) == set(installed), "Original257 installation scope differs")
    for name, raw in installed.items():
        require(intake["destinations"][name]["record"] == c.record(raw)
                and type(intake["destinations"][name]["newly_installed"]) is bool,
                "Original257 measured destination differs")
    require(intake["fresh_products_absent"] == old_t.APPLICATION_FRESH_PRODUCT_PATHS
            and intake["retained_modules"] == 1 and intake["retained_products"] == 7
            and intake["installed_files_including_ledger"] == 8
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and intake["compiler_version_observation"] == t.COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler["before-installation"]
            and 0 <= intake["elapsed_seconds"] <= 300,
            "Original257 before scope, limits or compiler differs")
    protected = intake["protected_sources"]
    require(isinstance(protected["files"], dict)
            and isinstance(protected["absent_instruction_files"], list)
            and len(set(protected["absent_instruction_files"])) == len(protected["absent_instruction_files"]),
            "Original257 protection inventory is malformed")
    for name, pin in protected["files"].items():
        c.check_record(data[name], pin, "Original257 protected source " + name)
    for name in protected["absent_instruction_files"]:
        c._relative(name)
        require(name.endswith("AGENTS.md") and name not in data, "Original257 absent instruction changed")
    require(set(old["fixed_source_files"]) - {old["packet"] + "/workflow.yml"}
            <= set(protected["files"]), "An original257 fixed source lacks its protected receipt")
    before7 = intake["installed_dependency_fingerprints"]
    require(set(before7) == set(foundation["products"]), "Original257 before7 product set differs")
    for name, raw in foundation["products"].items():
        require(data[name] == raw, "Original257 retained Foundation product differs")
        validate_historical_fingerprint(before7[name], raw, name)
    preparation = c.parse_json(data[runtime + "-preparation.json"], "Original257 preparation")
    require(preparation["schema"] == "p196-native2-preparation-v1"
            and preparation["status"] == "COMPLETE_SEVEN_PRODUCT_RESTORATION_WITH_GENUINE_LEDGER"
            and preparation["source_commit"] == SPEC["parent"]["source_commit"]
            and preparation["base_commit"] == SPEC["parent"]["base_commit"]
            and preparation["manifest"] == c.record(manifest_raw)
            and preparation["intake"] == c.record(intake_raw)
            and preparation["original_foundation_authority"] == foundation["compact_authority"]
            and preparation["acquisition"] == acquisition
            and preparation["protected_sources"] == protected
            and preparation["install_records"] == {n: c.record(b) for n, b in installed.items()}
            and preparation["fresh_products_absent"] == old_t.APPLICATION_FRESH_PRODUCT_PATHS
            and preparation["accepted_input_compilations"] == preparation["accepted_input_replays"]
                == preparation["ledger_entries_synthesized"] == preparation["source_overwrites"] == 0
            and preparation["acceptance_claimed"] is False and 0 <= preparation["elapsed_seconds"] <= 300,
            "Original257 complete preparation differs")
    return intake


def original257_canonical(data, foundation, intake):
    old, runtime = SPEC["original257"], old_t.APPLICATION_RUNTIME
    report_raw, log_raw = data[runtime + "-verification.json"], data[runtime + "-verification.log"]
    report = c.parse_json(report_raw, "Original257 full canonical report")
    replay = old_a._complete_report(report, "Original257")
    require(report["source_commit"] == SPEC["parent"]["source_commit"]
            and report["base"] == SPEC["parent"]["base_commit"] and report["mode"] == "changed"
            and report["requested_build_modules"] == sorted(old_t.APPLICATION_MODULES)
            and report["requested_audit_projects"] == [old["project"]]
            and report["phases"]["build"]["selected_module_count"] == 2
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 6
            and report["kernel_replay_batch_size"] == 1
            and report["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
            and report["verification_support_sha256"] ==
                {"lean_source.py": t.CONTROL_PINS["tools/lean_source.py"]}
            and report["allowed_axioms"] == sorted(t.AXIOMS),
            "Original257 complete canonical engine/scope differs")
    source_hashes = report["source_modules_sha256"]
    for module in old["retained_modules"]:
        require(source_hashes[module] == hashlib.sha256(data[c.source_path(module)]).hexdigest(),
                "Original257 accepted source/report binding differs")
    tree = hashlib.sha256(json.dumps({"modules": source_hashes, "registry": report["registry_sha256"],
                                     "toolchain": report["toolchain"]}, sort_keys=True).encode()).hexdigest()
    require(report["source_tree_sha256"] == tree, "Original257 full source-tree digest differs")
    products = {name: data[name] for name in old["retained_product_paths"]}
    require(len(products) == 21, "Original257 complete product set is not21")
    keys = {}
    for module in old_t.APPLICATION_MODULES:
        stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
        keys[module] = hashlib.sha256(t.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]
                                      + products[stem + ".trace"]).hexdigest()
    require(keys == old["new_module_keys"]
            and replay["module_count"] == replay["requested_replay_count"] == 2
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == keys,
            "Original257 two actual FIRST object keys differ")
    require(set(report["endpoint_audits"]) == {old["project"]}, "Original257 extra endpoint project")
    audit = report["endpoint_audits"][old["project"]]
    require(audit["requested"] == old["endpoints"]
            and audit["observed_axioms"] == old["observed_axioms"], "Original257 full six source axioms differ")
    ledger_raw = data[t.LEDGER]
    ledger = c.parse_json(ledger_raw, "Genuine original257 ledger")
    require(not set(foundation["ledger"]) & set(old_t.APPLICATION_MODULES)
            and ledger == {**foundation["ledger"], **keys}
            and t.FOUNDATION not in ledger and ledger.get(t.CLOCK) == t.CLOCK_KEY
            and not set(t.APPLICATION_MODULES) & set(ledger),
            "Original257 ledger does not preserve239 plus exactly its two actual FIRST keys")
    full_raw = data[runtime + "-full-imported-audits.json"]
    full = c.parse_json(full_raw, "Original257 six complete imported statements")
    require(full["schema"] == "p196-ten-thirteen-fourteen-eighteen-native2-full-imported-audits-v1"
            and full["status"] == "ALL_SIX_FULL_IMPORTED_EXAMPLES_PASSED"
            and full["source_commit"] == SPEC["parent"]["source_commit"]
            and full["inputs"] == old["imported_inputs"] and full["full_example_count"] == 6
            and full["accepted_input_compilations"] == full["kernel_replay_invocations"] == 0
            and full["ledger_before"] == full["ledger_after"] == c.record(ledger_raw),
            "Original257 full imported scope or genuine ledger differs")
    before21, final21 = full["all21_product_fingerprints_before"], full["all21_product_fingerprints_after"]
    require(before21 == final21 and set(final21) == set(products), "Original257 final21 stat epoch changed")
    for name, raw in products.items():
        validate_historical_fingerprint(final21[name], raw, name)
    before7 = intake["installed_dependency_fingerprints"]
    require({name: final21[name] for name in before7} == before7,
            "Original257 seven old products changed across its native/audit phases")
    require(full["results"] == old["imported_results"], "Original257 measured imported rows differ")
    work = runtime + "-full-imported-audits/"
    expected_work = {work + "Audit" + str(i) + ext for i in range(2) for ext in (".lean", ".log")}
    require({name for name in data if name.startswith(work)} == expected_work,
            "Original257 imported work inventory differs")
    for ordinal, (row, expected) in enumerate(zip(full["results"], old["imported_inputs"], strict=True)):
        source, log = data[expected["path"]], data[work + "Audit" + str(ordinal) + ".log"]
        require(data[work + "Audit" + str(ordinal) + ".lean"] == source
                and row["source"] == c.record(source) and row["log"] == c.record(log)
                and row["returncode"] == 0 and row["timeout"] is False
                and row["command"] == ["lake", "env", "lean", SPEC["original257"]["historical_tmp"]
                    + "/" + work + "Audit" + str(ordinal) + ".lean"]
                and row["source_git_blob"] == expected["git_blob"]
                and row["endpoints"] == expected["endpoints"]
                and row["explicit_arguments"] == expected["explicit_arguments"],
                "Original257 exact imported source/command/result differs")
        cleanup = row["cleanup"]
        require(cleanup["parent_reaped"] is True and cleanup["group_absent"] is True
                and cleanup["output_pipe_complete"] is True
                and not cleanup.get("unexpected_residual_group", False)
                and type(cleanup["pid"]) is int and cleanup["pid"] > 0
                and cleanup["pgid"] == cleanup["pid"], "Original257 imported group remained")
    log_text = log_raw.decode("utf-8", errors="strict")
    built = [line for line in log_text.splitlines() if "Built " in line or "Building " in line]
    def mentions(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line) is not None
    unexpected = [line for line in built if mentions(line, t.FOUNDATION)]
    require(not unexpected and "ALL CHECKS PASSED" in log_text
            and "[kernel replay] 2 module(s); 0 unchanged since lean4checker last accepted them; 2 to re-check" in log_text,
            "Original257 canonical/FIRST completion or old-source reuse differs")
    return products, {
        "report_raw": report_raw, "report": report, "log_raw": log_raw, "audit": audit,
        "keys": keys, "ledger_raw": ledger_raw, "ledger": ledger, "final_fingerprints": final21,
        "unexpected_original_compilations": unexpected,
        "observed_new_compilation_modules": [
            m for m in old_t.APPLICATION_MODULES if any(mentions(line, m) for line in built)],
        "build_authority": "ALL14_FRESH_PRODUCTS_ABSENT_BEFORE_AND_PRESENT_AFTER_SUCCESSFUL_CANONICAL_BUILD",
        "displayed_build_log_may_be_truncated": True,
    }


def authenticate_original257(root, data, foundation, transport255):
    compiler = historical_compiler_records(data)
    intake = original257_intake(root, data, foundation, transport255, compiler)
    products, canonical = original257_canonical(data, foundation, intake)
    expected_after, expected_acceptance = reconstruct_original_receipts(
        data, foundation, intake, canonical, compiler)
    runtime = old_t.APPLICATION_RUNTIME
    after_raw, acceptance_raw = data[runtime + "-after.json"], data[runtime + "-acceptance.json"]
    require(c.parse_json(after_raw, "Complete original257 after") == expected_after
            and c.parse_json(acceptance_raw, "Complete original257 acceptance") == expected_acceptance,
            "Complete original257 after/acceptance reconstruction differs")
    return {"products": products, "ledger_raw": canonical["ledger_raw"], "ledger": canonical["ledger"],
            "keys": canonical["keys"], "authority": {
                "scope": "ORIGINAL257_EXACT_ACCEPTED_THREE_MODULES_21_PRODUCTS",
                "source_commit": SPEC["parent"]["source_commit"], "base_commit": SPEC["parent"]["base_commit"],
                "manifest": c.record(data[old_t.APPLICATION_PACKET + "/candidate-inputs.json"]),
                "intake": c.record(data[runtime + "-intake.json"]),
                "after": c.record(after_raw), "acceptance": c.record(acceptance_raw),
                "canonical_report": c.record(canonical["report_raw"]), "canonical_log": c.record(canonical["log_raw"]),
                "full_imported_audits": c.record(data[runtime + "-full-imported-audits.json"]),
                "compiler_observations": compiler, "actual_native2_keys": canonical["keys"],
                "genuine_current257_ledger": c.record(canonical["ledger_raw"]),
                "genuine_original239_ledger": c.record(foundation["ledger_raw"]),
                "historical_final21_fingerprints": canonical["final_fingerprints"],
                "historical_stats_are_not_current_installation_stats": True,
                "complete_raw_receipt_constructors_equal": True,
                "accepted_compilations": 0, "accepted_replays": 0}}


def prepare_raw_views(root, archive, remaining):
    """DATA-only materialization; this return does not authorize installation."""
    root = Path(root).resolve(strict=True)
    paths = runtime_paths()
    outer = inspect_original257(archive, remaining, materialize=True)
    transport255 = legacy.retained_transport(paths["retained255_zip_name"],
        paths["retained251_zip_name"], remaining, materialize=True)
    prior = old_f.select_raw_members(paths["retained251_zip_name"], paths["foundation_view_name"], remaining)
    foundation = old_a.authenticate_foundation(root, paths["foundation_view_name"])
    clock_data = read_clock_members(paths["retained251_zip_name"], foundation, remaining, materialize=True)
    remaining()
    return {"schema": "p196-native5-original257-raw-selection-v1",
            "status": "COMPLETE257_AND_LOCAL255_251_239_RAW_VIEWS_AUTHENTICATED",
            "source_commit": os.environ["GITHUB_SHA"], "parent": SPEC["parent"],
            "outer257": outer["transport"], "retained255": transport255,
            "foundation_raw_records": foundation["records"],
            "foundation_binding_derived_records": foundation["resolved_member_records"],
            "clock_raw_records": {n: c.record(b) for n, b in clock_data.items()},
            "legacy251_selection_archive": prior["archive"],
            "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
            "separate_capsule_acquisitions": 0, "accepted_input_compilations": 0,
            "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
            "acceptance_claimed": False}


def authenticate_inputs(root, remaining):
    """Fresh complete live admission of original25721 plus original239Clock7."""
    require_spec()
    root = Path(root).resolve(strict=True)
    paths = runtime_paths()
    outer = inspect_original257(paths["zip_name"], remaining, materialize=False)
    transport255 = legacy.retained_transport(paths["retained255_zip_name"],
        paths["retained251_zip_name"], remaining, materialize=False)
    foundation = old_a.authenticate_foundation(root, paths["foundation_view_name"])
    clock_data = read_clock_members(paths["retained251_zip_name"], foundation, remaining, materialize=False)
    clock = authenticate_clock(root, clock_data, foundation)
    parent = authenticate_original257(root, outer["data"], foundation, transport255)
    require(not set(parent["products"]) & set(clock["products"]), "Retained native2/Clock product overlap")
    products = {**parent["products"], **clock["products"]}
    keys = {t.FOUNDATION: foundation["key"], **parent["keys"], t.CLOCK: clock["key"]}
    require(set(products) == set(t.APPLICATION_RETAINED_PRODUCT_PATHS) and len(products) == 28
            and keys == t.APPLICATION_ACCEPTED_KEYS and len(keys) == 4,
            "Exact four retained modules/28 products differ")
    c.check_record(parent["ledger_raw"], t.ORIGINAL257_LEDGER, "Genuine current257 raw ledger")
    require(len(parent["ledger_raw"]) == 10474
            and t.FOUNDATION not in parent["ledger"]
            and all(parent["ledger"].get(m) == k for m, k in t.NATIVE2_RETAINED_KEYS.items())
            and parent["ledger"].get(t.CLOCK) == t.CLOCK_KEY,
            "Current257 ledger lost its two accepted FIRST keys or Clock key")
    remaining()
    summary = {"scope": "EXACT_ORIGINAL257_21_PLUS_ORIGINAL239_CLOCK7",
               "original257": parent["authority"], "clock": clock["authority"],
               "foundation": foundation["compact_authority"], "outer257": outer["transport"],
               "retained255": transport255, "accepted_module_keys": keys,
               "genuine_current257_ledger": c.record(parent["ledger_raw"]),
               "retained_product_records": {n: c.record(b) for n, b in products.items()},
               "retained_modules": 4, "retained_products": 28,
               "current_original239_ledger_replacement_forbidden": True,
               "accepted_compilations": 0, "accepted_replays": 0, "synthetic_ledger_entries": 0}
    return {"_live_authority": _LIVE_AUTHORITY, "products": products, "keys": keys,
            "ledger_raw": parent["ledger_raw"], "ledger": parent["ledger"],
            "summary": summary, "outer257": outer["transport"], "retained255": transport255,
            "foundation_records": foundation["records"],
            "foundation_resolved_records": foundation["resolved_member_records"],
            "clock_records": clock["records"]}


def require_live_authority(authority):
    require(isinstance(authority, dict) and authority.get("_live_authority") is _LIVE_AUTHORITY
            and set(authority["products"]) == set(t.APPLICATION_RETAINED_PRODUCT_PATHS)
            and authority["keys"] == t.APPLICATION_ACCEPTED_KEYS,
            "Only a complete in-process live authority can authorize installation")
    return authority


def require_current_carrier():
    retained = require_spec()
    p = CARRIER263["parent"]
    require(CARRIER263["schema"] == "p196-native5-original263-retained257-carrier-v1"
            and CARRIER263["repository"] == SPEC["repository"]
            and p["source_commit"] == "8dfdeaf96b54bbb6af66b111e756378774b11cba"
            and p["run_id"] == 51968590676 and p["job_id"] == 160678017165
            and p["run_attempt"] == 1 and p["terminal_conclusion"] == "failure",
            "Exact failed263 physical-carrier identity differs")
    art = p["artifact"]
    require(art["id"] == 17920396111 and art["bytes"] == 2044551331
            and art["sha256"] == "49a6371fe4b864dcec8b6e6526792b93f234397464492d63a940f7f971d9007d"
            and art["api_url"] == "https://api.github.com/repos/" + SPEC["repository"]
                + "/actions/artifacts/" + str(art["id"])
            and art["archive_download_url"] == art["api_url"] + "/zip",
            "Sole new263 endpoint or complete archive identity differs")
    old_a._identity_pin(p["binding"], "Original263 exact raw binding", full=True)
    require(p["expected_payloads"] == 239 and p["expected_total_files"] == 240
            and len(p["expected_missing"]) == len(set(p["expected_missing"])) == 40
            and p["custody_errors"] == [], "Original263 exact inventory differs")
    donor = CARRIER263["retained257"]
    require(donor["member"] == "original/original257.zip" and donor["parent"] == retained
            and donor["historical_authority_spec_git_blob"] == SPEC_BLOB
            and donor["exact_record"] == {
                "bytes": 1910172905,
                "sha256": "380dc451901e27ad1f1e08780624bf78a848c10734a3913d97a658467fe32f21",
                "computed_git_blob": "53864ac71dba9cba4a3c2ee6ce50a71583f76b23"},
            "Unchanged inner257 authority chain differs")
    failed = CARRIER263["historical_failed_fresh_scope"]
    require(failed["source_commit"] == p["source_commit"]
            and failed["complete_fresh_sets"] == 0 and failed["reusable_fresh_products"] == []
            and failed["fresh_product_paths"] == t.APPLICATION_FRESH_PRODUCT_PATHS
            and failed["rejected_partial_products"] == [
                c.build_paths(t.APPLICATION_MODULES[0])[2]]
            and set(failed["missing_fresh_products"]) ==
                set(t.APPLICATION_FRESH_PRODUCT_PATHS) - set(failed["rejected_partial_products"])
            and len(failed["missing_fresh_products"]) == 34
            and len(failed["missing_later_receipts"]) == 6
            and p["expected_missing"] == sorted(
                failed["missing_fresh_products"] + failed["missing_later_receipts"]),
            "Failed263 fresh partial/absence partition changed")
    require(CARRIER263["scope"] == SPEC["scope"] and CARRIER263["limits"] == SPEC["limits"]
            and CARRIER263["custody"]["current_baseline_ledger"] == t.ORIGINAL257_LEDGER
            and CARRIER263["current_native5"]["ready"] is False
            and CARRIER263["selected_repair"]["current_source"] ==
                t.APPLICATION_BLOBS[t.APPLICATION_MODULES[0]]
            and CARRIER263["selected_repair"]["current_source"] ==
                "679145c7099c9b240474804fc64104377522ada9",
            "Carrier-only continuation changed mathematical or retained scope")
    return p


def current_carrier_paths():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    paths = {key: tmp / value for key, value in CARRIER263["runtime"].items()}
    require(set(paths) == {"zip_name", "view_name", "binding_name", "download_receipt"}
            and all(path.parent == tmp for path in paths.values())
            and len(set(paths.values())) == 4
            and not set(paths.values()) & set(runtime_paths().values()),
            "Current263 and retained257 owned paths collide")
    return paths


def current_archive_identity(path, remaining=None):
    """Hash the complete owned current263 archive; no failed product becomes an input."""
    path = Path(path)
    pin = require_current_carrier()["artifact"]
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete original263 ZIP is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "263 changed before hashing")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                count += len(block)
                require(count <= pin["bytes"], "263 exceeds its exact size")
                sha.update(block)
                git.update(block)
        require(count == pin["bytes"] and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "263 changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete original263 SHA256 differs")
    return {"bytes": count, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def validate_current_binding(raw):
    p = require_current_carrier()
    c.check_record(raw, p["binding"], "Exact original263 raw binding")
    b = c.parse_json(raw, "Complete failed263 binding")
    files = old_a._binding_file_records(b, "Original263", 239)
    require(b["schema"] == p["binding_schema"] and b["source_commit"] == p["source_commit"]
            and str(b["run_id"]) == str(p["run_id"])
            and str(b["run_attempt"]) == str(p["run_attempt"])
            and b["copied_files"] == len(files) == 239
            and b["missing"] == p["expected_missing"] and b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original257_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original257_artifact"] == SPEC["parent"]["artifact"]
            and b["retained_original_archive_chain"] == SPEC["archive_chain"]
            and b["preserved_original_zip"] == "original/original257.zip"
            and b["selected_raw_views"] ==
                ["original257-raw/", "selected-foundation/", "selected-clock/"]
            and b["selected_original239_prefix_in_251"] == SPEC["original239_prefix"]
            and b["old_original_provider_acquisitions"] == b["separate_capsule_acquisitions"] == 0
            and b["current_parent_acquisitions"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["current_parent_acquisition_upper_bound"] == 1
            and b["retained_products"] == 28 and b["fresh_products"] == 35
            and b["final_products_if_native_succeeds"] == 63
            and b["genuine_baseline_ledger"] == t.ORIGINAL257_LEDGER
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False,
            "Original263 complete custody/accounting changed")
    require(not set(p["expected_missing"]) & set(files)
            and set(t.APPLICATION_FRESH_PRODUCT_PATHS) & set(files) ==
                set(CARRIER263["historical_failed_fresh_scope"]["rejected_partial_products"]),
            "Original263 failed partial must remain the only fresh diagnostic")
    require(old_a._identity_pin(files["original/original257.zip"], "Bound nested257") ==
            old_a._identity_pin(CARRIER263["retained257"]["exact_record"], "Pinned inner257"),
            "Complete retained257 ZIP identity differs")
    return b


def inspect_current_carrier(archive, remaining, materialize=False):
    """Authenticate all240 files; only the exact inner257 enters old input authentication."""
    paths, old_paths = current_carrier_paths(), runtime_paths()
    archive = Path(archive)
    require(archive.absolute() == paths["zip_name"], "Original263 archive escaped its owned path")
    identity = current_archive_identity(archive, remaining)
    before = archive.lstat()
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    data = {}
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "263 changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            members = zip_members(z, 240, remaining)
            data["artifact-bindings.json"] = read_small_member(
                z, members, "artifact-bindings.json", CARRIER263["parent"]["binding"], remaining)
            binding = validate_current_binding(data["artifact-bindings.json"])
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Complete263 binding/member set differs")
            for name, pin in binding["files"].items():
                require(members[name].file_size == pin["bytes"], "263 member size differs: " + name)
            small = set(binding["files"]) - {"original/original257.zip"}
            require(len(small) == 238
                    and sum(binding["files"][name]["bytes"] for name in small) <=
                        SPEC["limits"]["outer_small_members_total_bytes"],
                    "Complete263 small-member scope exceeds unchanged cap")
            for name in sorted(small):
                data[name] = read_small_member(z, members, name, binding["files"][name], remaining)
            for name, pin in CARRIER263["historical_fixed_file_records"].items():
                c.check_record(data[name], pin, "Historical263 fixed source: " + name)
            for name, digest in CARRIER263["historical_control_sha256"].items():
                require(c.record(data[name])["sha256"] == digest,
                        "Historical263 protected control changed: " + name)
            manifest_name = t.APPLICATION_PACKET + "/candidate-inputs.json"
            manifest = c.parse_json(data[manifest_name], "Original263 bound manifest")
            require(isinstance(manifest["base_commit"], str)
                    and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]),
                    "Original263 immediate base is not bound")
            manifest["base_commit"] = None
            require(manifest == CARRIER263["historical_null_manifest"],
                    "Original263 source contract differs from its exact frozen template")
            for name, pin in CARRIER263["historical_known_raw_records"].items():
                c.check_record(data[name], pin, "Historical263 raw receipt: " + name)
            nested_pin = binding["files"]["original/original257.zip"]
            if materialize:
                nested = extract_nested(z, members["original/original257.zip"],
                                        old_paths["zip_name"], nested_pin, remaining)
            else:
                nested = archive_identity(old_paths["zip_name"], remaining)
                require(old_a._identity_pin(nested, "Live257") ==
                        old_a._identity_pin(nested_pin, "Bound257"), "Live retained257 differs")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "263 changed during inspection")
    finally:
        os.close(fd)
    view = paths["view_name"]
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Original263 raw view already exists")
        view.mkdir()
        for name, raw in data.items():
            remaining()
            old_f._owned_file_write(view, name, raw)
        old_f._owned_file_write(archive.parent, paths["binding_name"].name, data["artifact-bindings.json"])
    else:
        require(view.is_dir() and not view.is_symlink(), "Original263 raw view is absent")
        for name, raw in data.items():
            remaining()
            require(c.regular_bytes(view, name, len(raw)) == raw,
                    "Preserved original263 raw member differs: " + name)
        require(c.regular_bytes(archive.parent, paths["binding_name"].name) ==
                data["artifact-bindings.json"], "Saved original263 binding differs")
    actual = set()
    for path in view.rglob("*"):
        require(not path.is_symlink(), "Redirected original263 raw view")
        if path.is_file():
            actual.add(path.relative_to(view).as_posix())
        else:
            require(path.is_dir(), "Special original263 raw view member")
    require(actual == set(data) and len(data) == 239,
            "Original263 diagnostic view has extras or omissions")
    return {"data": data, "binding": binding, "transport": {
        "archive": identity, "binding": c.record(data["artifact-bindings.json"]),
        "archive_payload_files": 239, "archive_total_files": 240, "raw_view_files": 239,
        "retained_original257_archive": nested, "retained_original257_member": "original/original257.zip",
        "all240_file_names_sizes_and_raw_identities_authenticated": True,
        "complete_outer_archive_retained": True,
        "historical_failed_fresh_complete_sets": 0, "historical_failed_fresh_products_admitted": 0,
        "historical_missing": list(CARRIER263["parent"]["expected_missing"]),
        "historical_rejected_partial_products":
            list(CARRIER263["historical_failed_fresh_scope"]["rejected_partial_products"]),
        "old_provider_acquisitions": 0}}


def prepare_current_raw_views(root, archive, remaining):
    """DATA-only outer263 custody followed by the unchanged local257/255/251/239 view."""
    outer = inspect_current_carrier(archive, remaining, materialize=True)
    selection = prepare_raw_views(root, runtime_paths()["zip_name"], remaining)
    selection["schema"] = "p196-native5-original263-retained257-raw-selection-v1"
    selection["status"] = "COMPLETE263_AND_RETAINED257_255_251_239_RAW_VIEWS_AUTHENTICATED"
    selection["physical_parent"] = CARRIER263["parent"]
    selection["outer263"] = outer["transport"]
    return selection


def authenticate_current_inputs(root, remaining):
    """Fresh complete263 validation precedes every old live input-authority construction."""
    outer = inspect_current_carrier(current_carrier_paths()["zip_name"], remaining, materialize=False)
    authority = authenticate_inputs(root, remaining)
    require_live_authority(authority)
    require(authority["outer257"]["archive"] == outer["transport"]["retained_original257_archive"],
            "Fresh old authority is not attached to the actual outer263 retained257")
    authority["outer263"] = outer["transport"]
    authority["summary"]["physical_carrier263"] = outer["transport"]
    return authority



if __name__ == "__main__":
    raise RuntimeError("Read-only historical authority library; use the pinned native5 host")
