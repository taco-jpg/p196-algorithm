#!/usr/bin/env python3
"""Authenticate the complete successful279 parent and its105 accepted products.

Historical semantic controllers and proof executables are not invoked. The whole279
archive retains its exact inner273 archive; original stat epochs are compared only
with original receipts and are never used as the current installation epoch.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
from types import SimpleNamespace
import zipfile

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
INPUTS_BLOB = "46312771e7f279337d39cb422c712fb9e6918bb4"
SPEC_BLOB = "b4f0f47b992e18c52b7aa78f2aad3fee95bdafe8"
_path = _PACKET / "corridor_inputs.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode("ascii") + b"\0" + _raw).hexdigest() == INPUTS_BLOB
_loader = importlib.util.spec_from_file_location("source35_corridor22_parent_primitives", _path)
assert _loader is not None and _loader.loader is not None
c = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(c)
t, require = c.t, c.require
regular_bytes, record, git_blob, parse_json = c.regular_bytes, c.record, c.git_blob, c.parse_json
source_path, build_paths = c.source_path, c.build_paths
SPEC_RAW = regular_bytes(_PACKET, "original279-spec.json")
require(git_blob(SPEC_RAW) == SPEC_BLOB, "Exact original279 specification changed")
SPEC = parse_json(SPEC_RAW, "Successful original279 direct parent")
_ROOT = Path.cwd().resolve(strict=True)
require(_PACKET == _ROOT / t.APPLICATION_PACKET, "Parent reader escaped its current packet")
CHUNK = 1024 * 1024
_LIVE_AUTHORITY = object()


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


def require_spec():
    c.require_target_contract()
    p, h = SPEC["parent"], SPEC["historical"]
    require(SPEC["schema"] == "p196-source35-corridor22-original279-accepted-parent-v1"
            and SPEC["repository"] == "taco-jpg/p196-algorithm"
            and p["source_commit"] == "69a40c3935e0ca556c1e7d6407e83fa19c9e0f45"
            and p["base_commit"] == "8363215c1c713783884b378517fa77323b162d59"
            and p["run_id"] == 51988282296 and p["job_id"] == 160740341947
            and p["run_attempt"] == 1 and p["terminal_conclusion"] == "success",
            "Actual successful279 source/run identity changed")
    artifact = p["artifact"]
    require(artifact["id"] == 17928192626 and artifact["bytes"] == 2357792789
            and artifact["sha256"] == "1ddb4e7c31b9b2bf93f059c052b8a9ecf2d904658b52f6793182e7d1b99a9e04"
            and artifact["api_url"] == "https://api.github.com/repos/" + SPEC["repository"]
                + "/actions/artifacts/" + str(artifact["id"])
            and artifact["archive_download_url"] == artifact["api_url"] + "/zip"
            and p["payload_files"] == 255 and p["zip_files"] == 256
            and p["missing"] == p["custody_errors"] == [],
            "Actual successful279 archive or complete inventory changed")
    require(h["all_modules"] == t.APPLICATION_ACCEPTED_MODULES
            and h["accepted_keys"] == t.APPLICATION_ACCEPTED_KEYS
            and h["new_keys"] == t.ORIGINAL279_NEW_KEYS
            and h["modules"] == t.ORIGINAL279_NEW_MODULES
            and h["products"] == t.ORIGINAL279_PRODUCTS
            and h["genuine_ledger"] == t.ORIGINAL279_LEDGER
            and h["root_acceptance"] == "302d142cf6259a15500b69c0519dc42356ad54c5"
            and h["independent_acceptance"] == "1c35282286feac1da1c7ea3cbdfc0f50e5e6c32c"
            and h["independent_acceptance"] == t.ORIGINAL279_ROOT_CHECKS["independent_index"],
            "Exact accepted279 object/source/ledger scope changed")
    require(SPEC["retained_inner"]["member"] == "original/original273.zip"
            and SPEC["retained_inner"]["record"]["bytes"] == 2323165684
            and SPEC["retained_inner"]["record"]["sha256"] ==
                "8fa4b40cdc67a7ce0e6151d492cab932233dc42728c1166e0584730be2c21a5d"
            and SPEC["retained_inner"]["kept_inside_whole279"] is True
            and SPEC["retained_inner"]["separate_provider_intake"] is False
            and SPEC["retained_inner"]["historical_semantic_controller_reexecution"] is False,
            "Whole retained273 custody or direct-parent boundary changed")
    require(SPEC["limits"] == {
                "chunk_bytes": 1048576, "individual_small_member_bytes": 33554432,
                "small_members_total_bytes": 268435456,
                "download_wall_seconds": 300, "restore_wall_seconds": 300,
                "after_wall_seconds": 300, "collector_wall_seconds": 300,
                "provider_redirects": 5, "current_parent_acquisitions": 1,
                "old_provider_acquisitions": 0},
            "Parent intake/resource bounds changed")
    return p


def runtime_paths():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    result = {name: tmp / value for name, value in SPEC["runtime"].items()}
    require(set(result) == {"zip_name", "view_name", "binding_name",
                            "download_receipt", "selection_receipt"}
            and len(set(result.values())) == 5
            and all(path.parent == tmp for path in result.values()),
            "Original279 runtime paths collide or escape")
    return result


def archive_identity(path, remaining=None):
    pin = require_spec()["artifact"]
    path = Path(path)
    require(path.absolute() == runtime_paths()["zip_name"], "279 archive escaped its owned path")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete279 archive is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    size = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "279 changed before hashing")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                size += len(block)
                require(size <= pin["bytes"], "279 length overflow")
                sha.update(block)
                git.update(block)
        require(size == pin["bytes"] and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "279 changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete279 SHA256 differs")
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def validate_binding(raw):
    p = require_spec()
    c.check_record(raw, p["binding"], "Exact original279 binding")
    b = parse_json(raw, "Original279 complete member binding")
    require(set(b) == set(["schema","source_commit","run_id","run_attempt","files","copied_files","unverified_diagnostic_files","unverified_diagnostic_count","missing","custody_errors","original273_complete_zip_retained","all_nested_originals_retained_inside_unchanged_zip","original273_artifact","retained_original267_record","retained_original267_member_in_outer","retained_original263_record","retained_original263_member_in_original267","preserved_original_zip","loose_duplicate_original267_zip_preserved","selected_raw_views","selected_original239_prefix_in_251","old_original_provider_acquisitions","original267_provider_acquisitions","original273_acquisitions","current_parent_acquisitions","current_parent_acquisition_count_known","current_parent_acquisition_upper_bound","separate_capsule_acquisitions","retained_products","fresh_products","final_products_if_native_succeeds","genuine_baseline_ledger","five_two_existing_key_must_be_authenticated","synthetic_ledger_entries","native_acceptance_claimed_by_collector","raw_json_reserialized"]), "Original279 binding field set differs")
    files = b["files"]
    require(isinstance(files, dict) and len(files) == p["payload_files"]
            and b["copied_files"] == len(files), "Original279 member count differs")
    for name, pin in files.items():
        c._relative(name)
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "computed_git_blob"}
                and type(pin["bytes"]) is int and pin["bytes"] >= 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                and re.fullmatch(r"[0-9a-f]{40}", pin["computed_git_blob"]),
                "Original279 member record is malformed")
    require(b["schema"] == p["binding_schema"] and b["source_commit"] == p["source_commit"]
            and str(b["run_id"]) == str(p["run_id"]) and str(b["run_attempt"]) == "1"
            and b["missing"] == b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original273_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original273_artifact"] == SPEC["retained_inner"]["artifact"]
            and b["retained_original267_record"] == SPEC["retained_inner"]["retained267_record"]
            and b["retained_original267_member_in_outer"] == "original/original267.zip"
            and b["retained_original263_record"] == SPEC["retained_inner"]["retained263_record"]
            and b["retained_original263_member_in_original267"] == "original/original263.zip"
            and b["preserved_original_zip"] == SPEC["retained_inner"]["member"]
            and b["loose_duplicate_original267_zip_preserved"] is False
            and b["selected_raw_views"] == ["selected-five-two/"]
            and b["selected_original239_prefix_in_251"] == SPEC["retained_inner"]["original239_prefix"]
            and b["old_original_provider_acquisitions"] == b["original267_provider_acquisitions"]
                == b["separate_capsule_acquisitions"] == b["synthetic_ledger_entries"] == 0
            and b["original273_acquisitions"] == b["current_parent_acquisitions"]
                == b["current_parent_acquisition_upper_bound"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["retained_products"] == 70 and b["fresh_products"] == 35
            and b["final_products_if_native_succeeds"] == 105
            and b["genuine_baseline_ledger"] == t.ORIGINAL267_LEDGER
            and b["five_two_existing_key_must_be_authenticated"] == t.FIVE_TWO_KEY
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False,
            "Original279 custody, source, scope or acquisition accounting differs")
    require(files[SPEC["retained_inner"]["member"]] == SPEC["retained_inner"]["record"],
            "Original279 does not retain exact inner273 bytes")
    for name, pin in SPEC["historical"]["fixed_raw_records"].items():
        require(files[name] == pin, "Known original279 raw record differs: " + name)
    for name, pin in SPEC["historical"]["protected_sources"]["files"].items():
        require(files[name] == pin, "Known original279 source/control differs: " + name)
    for name in SPEC["historical"]["protected_sources"]["absent_instruction_files"]:
        require(name not in files, "A historically absent instruction file appeared")
    for name, pin in t.ORIGINAL279_PRODUCTS.items():
        require(files[name] == pin, "An accepted279 product binding differs: " + name)
    return b


def zip_members(z):
    rows = z.infolist()
    require(len(rows) == SPEC["parent"]["zip_files"], "Original279 ZIP member count differs")
    members, folded = {}, set()
    for info in rows:
        name = info.filename
        c._relative(name)
        require(not info.is_dir() and name not in members and name.casefold() not in folded
                and not info.flag_bits & 1
                and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                "Original279 has a duplicate, redirected, encrypted or unsupported member")
        require(info.file_size >= 0, "Negative ZIP member length")
        members[name] = info
        folded.add(name.casefold())
    return members


def read_small_member(z, info, expected, remaining):
    require(type(expected["bytes"]) is int
            and 0 <= expected["bytes"] <= SPEC["limits"]["individual_small_member_bytes"]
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
    c.check_record(raw, expected, "Original279 member " + info.filename)
    return raw


def stream_inner_member(z, info, expected, remaining):
    require(info.file_size == expected["bytes"], "Inner273 member length differs")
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
            require(size <= expected["bytes"], "Inner273 length overflow")
            sha.update(block)
            git.update(block)
    got = {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
    require(got == expected, "Complete retained273 bytes differ")
    return got


def inspect_carrier(remaining, materialize=False):
    paths = runtime_paths()
    archive, view = paths["zip_name"], paths["view_name"]
    identity = archive_identity(archive, remaining)
    before = archive.lstat()
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Original279 raw view already exists")
        view.mkdir()
    else:
        require(view.is_dir() and not view.is_symlink(), "Original279 raw view is absent")
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "279 changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as source, zipfile.ZipFile(source, "r") as z:
            members = zip_members(z)
            binding_raw = read_small_member(z, members["artifact-bindings.json"],
                                             SPEC["parent"]["binding"], remaining)
            binding = validate_binding(binding_raw)
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Original279 complete names differ from its authenticated binding")
            inner_name = SPEC["retained_inner"]["member"]
            total_small = sum(pin["bytes"] for name, pin in binding["files"].items()
                              if name != inner_name)
            require(total_small <= SPEC["limits"]["small_members_total_bytes"],
                    "Original279 small-member aggregate exceeds its explicit limit")
            for name, expected in binding["files"].items():
                require(members[name].file_size == expected["bytes"], "Bound member length differs")
            for name in sorted(set(binding["files"]) - {inner_name}):
                remaining()
                raw = read_small_member(z, members[name], binding["files"][name], remaining)
                if materialize:
                    owned_file_write(view, name, raw)
                else:
                    require(regular_bytes(view, name, len(raw)) == raw,
                            "Preserved original279 raw member differs: " + name)
            inner = stream_inner_member(z, members[inner_name],
                                        SPEC["retained_inner"]["record"], remaining)
            if materialize:
                owned_file_write(view, "artifact-bindings.json", binding_raw)
                owned_file_write(paths["binding_name"].parent, paths["binding_name"].name, binding_raw)
            else:
                require(regular_bytes(view, "artifact-bindings.json") == binding_raw
                        and regular_bytes(paths["binding_name"].parent, paths["binding_name"].name) == binding_raw,
                        "Preserved279 binding differs")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "279 changed during complete inspection")
    finally:
        os.close(fd)
    wanted = set(binding["files"]) - {SPEC["retained_inner"]["member"]} | {"artifact-bindings.json"}
    actual = set()
    for item in view.rglob("*"):
        require(not item.is_symlink(), "Original279 raw view is redirected")
        if item.is_file():
            actual.add(item.relative_to(view).as_posix())
        else:
            require(item.is_dir(), "Special raw-view entry")
    require(actual == wanted and len(actual) == 255,
            "Original279 raw view contains missing or extra files")
    return {"view": view, "binding": binding, "transport": {
        "archive": identity, "binding": record(binding_raw),
        "payload_files": 255, "zip_files": 256, "raw_view_files": 255,
        "all_member_names_sizes_and_raw_identities_authenticated": True,
        "retained_inner_member": SPEC["retained_inner"]["member"],
        "retained_inner_record": inner, "inner_archive_separately_materialized": False,
        "complete_original279_retained": True, "old_provider_acquisitions": 0}}


def historical_compiler_records(view):
    result, checkout = {}, None
    runtime = SPEC["historical"]["runtime"]
    for phase in ("before-acquisition", "before-installation", "after-native"):
        stem = runtime + "-compiler-" + phase
        raw, stdout, stderr = (regular_bytes(view, stem + extension)
                               for extension in (".json", ".stdout", ".stderr"))
        row = parse_json(raw, "Original279 strict compiler observation")
        require(row["schema"] == "p196-exact-nine-compiler-observation-v1"
                and row["status"] == "EXACT_COMPILER_VERSION_PASSED"
                and row["source_commit"] == SPEC["parent"]["source_commit"]
                and row["phase"] == phase and row["command"] == ["lake", "env", "lean", "--version"]
                and row["timeout_seconds"] == 30 and row["returncode"] == 0
                and row["timed_out"] is False and row["stderr_used_for_version"] is False
                and row["expected_version"] == t.COMPILER_VERSION
                and row["stdout"] == {"path": stem + ".stdout", "record": record(stdout)}
                and row["stderr"] == {"path": stem + ".stderr", "record": record(stderr)}
                and row["acceptance_claimed"] is False
                and stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION,
                "Original279 strict compiler source/streams/status differs")
        current_checkout = Path(row["cwd"])
        require(current_checkout.is_absolute() and current_checkout.name == "lean",
                "Original279 compiler directory is malformed")
        if checkout is None:
            checkout = current_checkout
        require(current_checkout == checkout, "Original279 compiler observations used different checkouts")
        result[phase] = {"receipt": record(raw), "stdout": record(stdout), "stderr": record(stderr),
                         "returncode": 0, "timeout_seconds": 30}
    require(result == SPEC["historical"]["compiler_observations"],
            "Original279 three complete strict compiler identities differ")
    return result


def module_key_from_products(products, module):
    stem = "lean/.lake/build/lib/lean/" + module.replace(".", "/")
    h = hashlib.sha256(t.TOOLCHAIN.encode("utf-8"))
    h.update(products[stem + ".olean"])
    h.update(products[stem + ".trace"])
    return h.hexdigest()


def validate_fingerprints(rows, products, label):
    require(isinstance(rows, dict) and set(rows) == set(products), label + ": wrong product set")
    for name, raw in products.items():
        row = rows[name]
        require(set(row) == {"bytes", "sha256", "device", "inode", "size", "mtime_ns", "ctime_ns"}
                and row["bytes"] == row["size"] == len(raw)
                and row["sha256"] == hashlib.sha256(raw).hexdigest()
                and all(type(row[key]) is int and row[key] >= 0
                        for key in ("bytes", "device", "inode", "size", "mtime_ns", "ctime_ns")),
                label + ": historical byte/stat record differs")
    return rows


def complete_report(report, label):
    require(isinstance(report, dict) and report["schema"] == 1
            and report["status"] == "passed" and report["errors"] == [],
            label + ": canonical result incomplete")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", label + ": phase incomplete")


def prepare_raw_views(root, remaining):
    require(Path(root).resolve(strict=True) == _ROOT, "Raw selection changed checkout")
    return inspect_carrier(remaining, materialize=True)


def validate_original279(view, binding, remaining):
    """Read exact original records; compare historical epochs without rewriting them."""
    h, p = SPEC["historical"], SPEC["parent"]
    runtime = h["runtime"]
    def read(name):
        remaining()
        expected = binding["files"][name]
        raw = regular_bytes(view, name, expected["bytes"])
        c.check_record(raw, expected, "Original279 raw " + name)
        return raw
    manifest_raw = read(h["packet"] + "/candidate-inputs.json")
    manifest = parse_json(manifest_raw, "Original279 bound manifest")
    require(record(manifest_raw) == h["manifest_record"] and manifest == h["manifest_data"]
            and manifest["base_commit"] == p["base_commit"]
            and manifest["restorer_source_git_blob"] == h["selected_core"],
            "Original279 exact bound manifest differs")
    for name in h["protected_sources"]["files"]:
        require(record(read(name)) == h["protected_sources"]["files"][name],
                "Original279 protected source/control bytes differ")
    report_raw = read(runtime + "-verification.json")
    log_raw = read(runtime + "-verification.log")
    intake_raw = read(runtime + "-intake.json")
    full_raw = read(runtime + "-full-imported-audits.json")
    after_raw = read(runtime + "-after.json")
    acceptance_raw = read(runtime + "-acceptance.json")
    report = parse_json(report_raw, "Original279 canonical report")
    intake = parse_json(intake_raw, "Original279 exact70-product intake")
    full = parse_json(full_raw, "Original279 full five imported statements")
    after = parse_json(after_raw, "Original279 preservation result")
    acceptance = parse_json(acceptance_raw, "Original279 accepted output")
    compiler = historical_compiler_records(view)
    products = {name: read(name) for name in t.APPLICATION_RETAINED_PRODUCT_PATHS}
    require(len(products) == 105
            and {name: record(raw) for name, raw in products.items()} == t.ORIGINAL279_PRODUCTS,
            "The accepted279 complete105 product bytes differ")
    keys = {module: module_key_from_products(products, module)
            for module in t.APPLICATION_ACCEPTED_MODULES}
    require(keys == t.APPLICATION_ACCEPTED_KEYS, "An accepted279 SAME-object key differs")
    ledger_raw = read(t.LEDGER)
    c.check_record(ledger_raw, t.ORIGINAL279_LEDGER, "Genuine original279 ledger")
    ledger = parse_json(ledger_raw, "Genuine original279 ledger")
    require(isinstance(ledger, dict) and t.FOUNDATION not in ledger
            and all(ledger.get(module) == key for module, key in keys.items()
                    if module != t.FOUNDATION)
            and not set(ledger) & set(t.APPLICATION_MODULES)
            and all(isinstance(key, str) and re.fullmatch(r"[0-9a-f]{64}", key)
                    for key in ledger.values()),
            "An accepted279 ledger key is absent, changed, synthesized or already fresh")
    for row in h["source_graph"]:
        raw = read(row["path"])
        c.check_record(raw, row, "Original279 selected source")
        require(re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", raw.decode("utf-8"), re.MULTILINE)
                    == row["imports"], "Original279 source imports differ")
        require(report["source_modules_sha256"][row["module"]] == hashlib.sha256(raw).hexdigest(),
                "Original279 canonical report lost its source identity")
    for row in h["source_inputs"]:
        require(read(row["path"]) == read(source_path(row["module"])),
                "Original279 canonical and staged source differ")
    for owner_pin in h["owner_pins"]:
        raw = read(owner_pin["path"])
        require(git_blob(raw) == owner_pin["git_blob"], "Original279 owner bytes differ")
        owner = parse_json(raw, "Original279 exact owner")
        entry = owner["projects"][owner_pin["project"]] if owner_pin["central"] else owner[owner_pin["project"]]
        require(set(owner_pin["modules"]) <= set(entry["modules"]), "Original279 owner scope differs")
        for module in entry["modules"]:
            name = source_path(module)
            require(name in h["protected_sources"]["files"]
                    and report["source_modules_sha256"][module] == hashlib.sha256(read(name)).hexdigest(),
                    "Original279 owner source closure is incomplete")
    for name, digest in t.CONTROL_PINS.items():
        require(hashlib.sha256(read(name)).hexdigest() == digest, "Original279 canonical control differs")
    complete_report(report, "Original279")
    require(report["source_commit"] == p["source_commit"] and report["base"] == p["base_commit"]
            and report["mode"] == "changed" and report["toolchain"] == t.TOOLCHAIN
            and report["compiler_version"] == t.COMPILER_VERSION
            and report["requested_build_modules"] == sorted(h["modules"])
            and report["requested_audit_projects"] == [h["project"]]
            and report["phases"]["build"]["selected_module_count"] == 5
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 5
            and report["phases"]["rules"]["errors"] == report["phases"]["axioms"]["errors"] == []
            and report["kernel_replay_batch_size"] == 1
            and report["allowed_axioms"] == sorted(t.AXIOMS),
            "Original279 exact native5 source/compiler/phase scope differs")
    require(report["verification_script_sha256"] == hashlib.sha256(read("tools/verify.py")).hexdigest()
            and report["verification_support_sha256"] ==
                {"lean_source.py": hashlib.sha256(read("tools/lean_source.py")).hexdigest()},
            "Original279 unchanged canonical engine or parser differs")
    tree = hashlib.sha256(json.dumps({
        "modules": report["source_modules_sha256"], "registry": report["registry_sha256"],
        "toolchain": report["toolchain"]}, sort_keys=True).encode()).hexdigest()
    require(tree == report["source_tree_sha256"], "Original279 source-tree digest is inconsistent")
    replay = report["phases"]["kernel_replay"]
    require(replay["status"] == "passed" and replay["errors"] == []
            and replay["module_count"] == replay["requested_replay_count"] == 5
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == h["new_keys"],
            "Original279 five actual FIRST keys differ")
    require(set(report["endpoint_audits"]) == {h["project"]}, "Original279 audited extra projects")
    source_audit = report["endpoint_audits"][h["project"]]
    require(source_audit["requested"] == h["endpoints"]
            and set(source_audit["observed_axioms"]) == set(h["endpoints"])
            and all(isinstance(value, list) and set(value) <= set(t.AXIOMS)
                    for value in source_audit["observed_axioms"].values()),
            "Original279 five complete source axiom audits differ")
    text = log_raw.decode("utf-8", errors="strict")
    require("ALL CHECKS PASSED" in text
            and "[kernel replay] 5 module(s); 0 unchanged since lean4checker last accepted them; 5 to re-check" in text,
            "Original279 canonical completion/FIRST text is absent")
    compiled_lines = [line for line in text.splitlines() if "Built " in line or "Building " in line]
    for module in h["retained_modules"]:
        require(not any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module)
                                  + r"(?![A-Za-z0-9_.])", line)
                        for line in compiled_lines), "Original279 compiled an accepted old module")
    old_paths = [name for module in h["retained_modules"] for name in build_paths(module)]
    old_products = {name: products[name] for name in old_paths}
    before70 = validate_fingerprints(intake["installed_dependency_fingerprints"],
                                     old_products, "Original279 before70 epoch")
    final105 = validate_fingerprints(acceptance["all105_product_fingerprints"],
                                    products, "Original279 after105 epoch")
    require(len(before70) == 70 and len(final105) == 105
            and {name: final105[name] for name in before70} == before70,
            "Original279 retained70 byte/stat epoch changed")
    require(intake["schema"] == "p196-exact-nine-70-original-products-intake-v1"
            and intake["status"] == "EXACT_ACCEPTED_TEN_MODULES_70_PRODUCTS_READY"
            and intake["source_commit"] == p["source_commit"] and intake["base_commit"] == p["base_commit"]
            and intake["manifest"] == record(manifest_raw)
            and intake["target_modules"] == h["modules"] and intake["requested_full_audits"] == h["endpoints"]
            and intake["explicit_argument_counts"] == h["argument_counts"]
            and intake["full_public_types"] == h["public_types"]
            and intake["full_result_types"] == h["result_types"]
            and intake["accepted_module_keys"] == h["retained_keys"]
            and intake["installed_original_product_records"] ==
                {name: record(raw) for name, raw in old_products.items()}
            and intake["genuine_original267_ledger"] == h["previous_genuine267_ledger"]
            and intake["retained_native2_keys"] == t.NATIVE2_RETAINED_KEYS
            and intake["foundation_key_present_in_genuine_ledger"] is False
            and intake["protected_sources"] == h["protected_sources"]
            and intake["compiler_version_observation"] == t.COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler["before-installation"]
            and intake["retained_modules"] == 10 and intake["retained_products"] == 70
            and intake["installed_files_including_ledger"] == 71
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and 0 <= intake["elapsed_seconds"] <= 300,
            "Original279 complete installation/source/public-type receipt differs")
    fresh_paths = [name for module in h["modules"] for name in build_paths(module)]
    require(len(fresh_paths) == 35 and intake["fresh_products_absent"] == fresh_paths
            and set(intake["destinations"]) == set(old_paths) | {t.LEDGER},
            "Original279 FIRST or prior installation path set differs")
    for name, row in intake["destinations"].items():
        expected = h["previous_genuine267_ledger"] if name == t.LEDGER else record(products[name])
        require(set(row) == {"record", "newly_installed"} and row["record"] == expected
                and type(row["newly_installed"]) is bool, "Original279 destination record differs")

    require(full["schema"] == "p196-exact-nine-five-source-full-imported-audits-v1"
            and full["status"] == "ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"
            and full["source_commit"] == p["source_commit"] and full["inputs"] == h["audit_inputs"]
            and full["full_example_count"] == 5
            and full["accepted_input_compilations"] == full["kernel_replay_invocations"] == 0
            and full["all105_product_fingerprints_before"]
                == full["all105_product_fingerprints_after"] == final105
            and full["ledger_before"] == full["ledger_after"] == record(ledger_raw)
            and len(full["results"]) == 5, "Original279 complete imported scope or final epoch differs")
    work_prefix = runtime + "-full-imported-audits/"
    expected_work = {work_prefix + "Audit" + str(j) + ext
                     for j in range(5) for ext in (".lean", ".log")}
    require({name for name in binding["files"] if name.startswith(work_prefix)} == expected_work,
            "Original279 imported work file set differs")
    for ordinal, (row, expected) in enumerate(zip(full["results"], h["audit_inputs"], strict=True)):
        source, log = read(expected["path"]), read(work_prefix + "Audit" + str(ordinal) + ".log")
        require(read(work_prefix + "Audit" + str(ordinal) + ".lean") == source
                and git_blob(source) == expected["git_blob"]
                and row["module"] == expected["module"] and row["source"] == record(source)
                and row["source_git_blob"] == expected["git_blob"]
                and row["endpoints"] == expected["endpoints"]
                and row["explicit_arguments"] == expected["explicit_arguments"]
                and row["command"] == h["audit_commands"][ordinal]
                and row["returncode"] == 0 and row["timeout"] is False
                and 0 <= row["elapsed_seconds"] <= 900 and row["log"] == record(log),
                "Original279 full imported command/source/result differs")
        require(len(re.findall(r"^example\b", source.decode("utf-8"), re.MULTILINE))
                    == len(expected["endpoints"]),
                "Original279 imported source is abbreviated")
        for header, delimiter in zip(expected["full_example_headers"],
                                      expected["proof_delimiters"], strict=True):
            require(source.decode("utf-8").count(header + delimiter) == 1,
                    "Original279 full imported header boundary differs")
        cleanup = row["cleanup"]
        require(cleanup["parent_reaped"] is True and cleanup["group_absent"] is True
                and cleanup["output_pipe_complete"] is True
                and not cleanup.get("unexpected_residual_group", False)
                and type(cleanup["pid"]) is int and cleanup["pid"] > 0
                and cleanup["pgid"] == cleanup["pid"],
                "Original279 imported process cleanup is incomplete")
    preparation_raw = read(runtime + "-preparation.json")
    preparation = parse_json(preparation_raw, "Original279 installation preparation")
    expected_preparation = {
        "schema": "p196-exact-nine-preparation-v1",
        "status": "COMPLETE_70_PRODUCT_RESTORATION_WITH_GENUINE267_LEDGER",
        "source_commit": p["source_commit"], "base_commit": p["base_commit"],
        "manifest": record(manifest_raw), "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
        "source_overwrites": 0, "acceptance_claimed": False,
        "original_authority": intake["original_authority"], "acquisition": intake["acquisition"],
        "protected_sources": intake["protected_sources"],
        "install_records": {**{name: record(raw) for name, raw in old_products.items()},
                            t.LEDGER: h["previous_genuine267_ledger"]},
        "fresh_products_absent": fresh_paths, "intake": record(intake_raw),
        "elapsed_seconds": intake["elapsed_seconds"]}
    require(preparation == expected_preparation,
            "Original279 full preparation does not correspond to the actual installation")
    require(after["schema"] == "p196-exact-nine-final105-preservation-v1"
            and after["status"] == "ALL70_RETAINED_PRODUCTS_PRESERVED_FINAL105_VERIFIED"
            and after["source_commit"] == p["source_commit"] and after["base_commit"] == p["base_commit"]
            and after["manifest"] == record(manifest_raw) and after["intake"] == record(intake_raw)
            and after["original_authority"] == intake["original_authority"]
            and after["compiler_observations"] == compiler
            and after["archive"] == intake["acquisition"]["archive"] == SPEC["retained_inner"]["record"]
            and after["genuine_original267_ledger"] == h["previous_genuine267_ledger"]
            and after["current_ledger"] == record(ledger_raw)
            and after["new_module_keys"] == h["new_keys"]
            and after["all70_product_fingerprints_before"]
                == after["all70_product_fingerprints_after"] == before70
            and after["all105_product_fingerprints_after"] == final105
            and after["protected_sources"] == intake["protected_sources"]
            and after["canonical_report"] == record(report_raw) and after["canonical_log"] == record(log_raw)
            and after["full_imported_audits"] == record(full_raw)
            and after["unexpected_original_compilations"] == []
            and after["build_authority"] ==
                "ALL35_FRESH_PRODUCTS_ABSENT_BEFORE_AND_PRESENT_AFTER_SUCCESSFUL_CANONICAL_BUILD"
            and after["displayed_build_log_may_be_truncated"] is True
            and after["retained_modules"] == 10 and after["retained_products"] == 70
            and after["final_products"] == 105
            and after["new_builds"] == after["new_first_replays"]
                == after["full_source_endpoints"] == after["full_imported_examples"] == 5
            and after["explicit_arguments"] == 53
            and after["accepted_input_compilations"] == after["accepted_input_replays"]
                == after["ledger_entries_synthesized"] == after["source_overwrites"] == 0
            and after["retained_native2_keys"] == t.NATIVE2_RETAINED_KEYS
            and after["foundation_key_present_in_current_ledger"] is False,
            "Original279 complete70-before/105-after correspondence differs")
    require(acceptance["schema"] == "p196-exact-nine-five-first-five-full-acceptance-v1"
            and acceptance["status"] == "FIVE_FIRST_AND_FIVE_FULL_STATEMENTS_ACCEPTED"
            and acceptance["source_commit"] == p["source_commit"]
            and acceptance["base_commit"] == p["base_commit"]
            and acceptance["manifest"] == record(manifest_raw)
            and acceptance["intake"] == record(intake_raw) and acceptance["after"] == record(after_raw)
            and acceptance["canonical_report"] == record(report_raw)
            and acceptance["canonical_log"] == record(log_raw)
            and acceptance["full_imported_audits"] == record(full_raw)
            and acceptance["compiler_observations"] == compiler
            and acceptance["target_modules"] == h["modules"]
            and acceptance["target_source_blobs"] ==
                {row["module"]: row["git_blob"] for row in h["source_inputs"]}
            and acceptance["accepted_module_keys"] == h["new_keys"]
            and acceptance["retained_accepted_keys"] == h["retained_keys"]
            and acceptance["full_source_endpoints"] == source_audit
            and acceptance["explicit_endpoint_argument_counts"] == h["argument_counts"]
            and acceptance["complete_source_public_types"] == h["public_types"]
            and acceptance["public_result_types"] == h["result_types"]
            and acceptance["original_authority"] == intake["original_authority"]
            and acceptance["genuine_original267_ledger"] == h["previous_genuine267_ledger"]
            and acceptance["current_ledger"] == record(ledger_raw)
            and acceptance["retained_native2_keys"] == t.NATIVE2_RETAINED_KEYS
            and acceptance["foundation_key_present_in_current_ledger"] is False
            and acceptance["fresh_product_records"] ==
                {name: record(products[name]) for name in fresh_paths}
            and acceptance["all70_old_bytes_and_stat_fingerprints_unchanged"] is True
            and acceptance["all105_unchanged_across_full_imported_examples"] is True
            and acceptance["new_builds"] == acceptance["first_same_object_replays"]
                == acceptance["full_source_audits"] == acceptance["full_imported_examples"] == 5
            and acceptance["explicit_arguments"] == 53
            and acceptance["old_source_compilations"] == acceptance["old_kernel_replays"]
                == acceptance["synthetic_ledger_entries"] == 0,
            "Original279 complete accepted output differs from its raw native evidence")
    for result in (after, acceptance):
        require(result["complete_parent_archive_present_and_authenticated"] is True
                and result["old_original_provider_acquisitions"]
                    == result["original267_provider_acquisitions"]
                    == result["separate_capsule_acquisitions"] == 0
                and result["current_parent_acquisitions"] == result["original273_acquisitions"] == 1,
                "Original279 historical custody/acquisition accounting differs")
    require(acceptance["complete_parent_archive_retention_required_in_artifact"] is True,
            "Original279 did not require complete inner custody")
    return {"products": products, "keys": keys, "ledger_raw": ledger_raw, "ledger": ledger,
            "records": {"manifest": record(manifest_raw), "preparation": record(preparation_raw),
                        "intake": record(intake_raw), "canonical": record(report_raw),
                        "canonical_log": record(log_raw), "full_imported": record(full_raw),
                        "after": record(after_raw), "acceptance": record(acceptance_raw)},
            "compiler_observations": compiler, "historical_before70": before70,
            "historical_final105": final105}


def authenticate_inputs(root, remaining):
    require(Path(root).resolve(strict=True) == _ROOT, "Parent admission changed checkout")
    observed = inspect_carrier(remaining, materialize=False)
    raw = validate_original279(observed["view"], observed["binding"], remaining)
    summary = {
        "schema": "p196-corridor22-authenticated-original279-output-v1",
        "source_commit": SPEC["parent"]["source_commit"],
        "base_commit": SPEC["parent"]["base_commit"],
        "run_id": SPEC["parent"]["run_id"], "job_id": SPEC["parent"]["job_id"],
        "root_acceptance": SPEC["historical"]["root_acceptance"],
        "independent_acceptance": SPEC["historical"]["independent_acceptance"],
        "outer279": observed["transport"], "raw_records": raw["records"],
        "compiler_observations": raw["compiler_observations"],
        "retained_modules": list(t.APPLICATION_ACCEPTED_MODULES), "retained_products": 105,
        "accepted_module_keys": raw["keys"], "product_records": t.ORIGINAL279_PRODUCTS,
        "genuine_original279_ledger": record(raw["ledger_raw"]),
        "foundation_key_present_in_ledger": False,
        "original70_before_105_after_correspondence_verified": True,
        "historical_stats_are_not_current_installation_stats": True,
        "accepted_compilations": 0, "accepted_replays": 0,
        "historical_semantic_controller_calls": 0, "old_provider_acquisitions": 0,
        "synthetic_ledger_entries": 0}
    result = {"_token": _LIVE_AUTHORITY, **raw, "summary": summary,
              "outer279": observed["transport"], "view": observed["view"]}
    return result


def require_live_authority(authority):
    require(isinstance(authority, dict) and authority.get("_token") is _LIVE_AUTHORITY
            and set(authority["products"]) == set(t.APPLICATION_RETAINED_PRODUCT_PATHS)
            and authority["keys"] == t.APPLICATION_ACCEPTED_KEYS
            and isinstance(authority["ledger_raw"], bytes)
            and record(authority["ledger_raw"]) == t.ORIGINAL279_LEDGER,
            "Restoration requires the complete current live279 authentication")


if __name__ == "__main__":
    raise RuntimeError("Read-only parent authority; use the pinned corridor22 host")
