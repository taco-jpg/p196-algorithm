#!/usr/bin/env python3
"""Authenticate one failed285 carrier and its complete successful279 parent.

The21 successful compiler caches are not accepted proofs. The failed source's
partial product is never installed. All22 FIRST replays remain mandatory.
"""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import sys
import zipfile

sys.dont_write_bytecode = True
_PACKET = Path(__file__).resolve(strict=True).parent
PARENT_BLOB = "4cda97337d38213786ef5ecea50df937a8d02644"
SPEC_BLOB = "fab7616b8d010504afbe8e67e44915d95465dc6e"
_path = _PACKET / "original279_authority.py"
assert _path.is_file() and not _path.is_symlink()
_raw = _path.read_bytes()
assert hashlib.sha1(b"blob " + str(len(_raw)).encode("ascii") + b"\0" + _raw).hexdigest() == PARENT_BLOB
_loader = importlib.util.spec_from_file_location("corridor22_retained_accepted279", _path)
assert _loader is not None and _loader.loader is not None
p = importlib.util.module_from_spec(_loader)
_loader.loader.exec_module(p)
c, t, require = p.c, p.t, p.require
regular_bytes, record, git_blob, parse_json = c.regular_bytes, c.record, c.git_blob, c.parse_json
source_path, build_paths = c.source_path, c.build_paths
owned_file_write, write_receipt, f = p.owned_file_write, p.write_receipt, p.f
SPEC_RAW = regular_bytes(_PACKET, "original285-spec.json")
require(git_blob(SPEC_RAW) == SPEC_BLOB, "Exact285 specification changed")
SPEC = parse_json(SPEC_RAW, "Original285 compiled-cache carrier")
_ROOT = Path.cwd().resolve(strict=True)
require(_PACKET == _ROOT / t.APPLICATION_PACKET, "285 reader escaped its packet")
CHUNK = 1024 * 1024
_LIVE_AUTHORITY = object()


def require_spec():
    old = p.require_spec()
    parent, h = SPEC["parent"], SPEC["historical"]
    require(SPEC["schema"] == "p196-corridor22-original285-compiled-cache-carrier-v1"
            and SPEC["repository"] == "taco-jpg/p196-algorithm"
            and parent["source_commit"] == "b36eb89c0e307a72a113fda418a4e5722a0d23ed"
            and parent["base_commit"] == "19efdc558725ef265f5e2a63e03f96a36b866a4c"
            and parent["source_tree"] == "d41d4990286ef0cf898d26245ccda6cfa5585f5f"
            and parent["run_id"] == 51995312297 and parent["job_id"] == 160762692899
            and parent["run_attempt"] == 1 and parent["terminal_conclusion"] == "failure",
            "Exact failed285 source/run identity differs")
    a = parent["artifact"]
    require(a["id"] == 17930293016 and a["bytes"] == 2432071468
            and a["sha256"] == "d3e8b62cb02ce8c6cecf1626da5f1c1b2dedef1a9aada7427dfe825f2bd3e352"
            and a["api_url"] == "https://api.github.com/repos/" + SPEC["repository"]
                + "/actions/artifacts/17930293016"
            and a["archive_download_url"] == a["api_url"] + "/zip"
            and parent["payload_files"] == 401 and parent["zip_files"] == 402
            and len(parent["missing"]) == 12 and parent["custody_errors"] == [],
            "Exact285 carrier identity or partial-output scope differs")
    require(SPEC["retained_inner"]["member"] == "original/original279.zip"
            and SPEC["retained_inner"]["artifact"] == old["artifact"]
            and SPEC["retained_inner"]["record"]["bytes"] == old["artifact"]["bytes"]
            and SPEC["retained_inner"]["record"]["sha256"] == old["artifact"]["sha256"]
            and SPEC["retained_inner"]["extract_to_unchanged_owned279_path"] is True
            and SPEC["retained_inner"]["separate_provider_acquisitions"] == 0
            and SPEC["retained_inner"]["kept_inside_whole285"] is True,
            "Exact retained279 route or no-reacquisition boundary differs")
    require(h["modules"] == t.APPLICATION_MODULES
            and h["cache_modules"] == t.APPLICATION_COMPILE_CACHE_MODULES
            and h["failed_module"] == t.APPLICATION_NEW_BUILD_MODULES[0]
            and h["failed_source"] == "22264a3314a5dc9af5a1a1e6137de5bf03ea936d"
            and h["cache_product_count"] == 147
            and h["cache_status"] == "COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"
            and h["genuine_ledger"] == t.ORIGINAL279_LEDGER
            and h["retained_accepted_keys"] == t.APPLICATION_ACCEPTED_KEYS
            and h["fresh_products_absent_before"] == t.APPLICATION_FRESH_PRODUCT_PATHS
            and SPEC["current_scope"] == t.CACHE_REUSE_SCOPE,
            "Accepted105, compiled-only147 or pending22 scope differs")
    require(SPEC["limits"] == p.SPEC["limits"]
            and SPEC["compiler_observation"] == p.SPEC["compiler_observation"],
            "Inherited resource or strict compiler contract differs")
    return parent


def runtime_paths():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    result = {key: tmp / value for key, value in SPEC["runtime"].items()}
    require(set(result) == {"zip_name", "view_name", "binding_name",
                            "download_receipt", "selection_receipt"}
            and len(set(result.values())) == 5 and all(v.parent == tmp for v in result.values()),
            "285 runtime paths collide or escape")
    old = p.runtime_paths()
    require(not {result[k] for k in ("zip_name", "view_name", "binding_name")} &
                {old[k] for k in ("zip_name", "view_name", "binding_name")},
            "Outer285 and retained279 views collide")
    return result


def archive_identity(path, remaining=None):
    pin = require_spec()["artifact"]
    path = Path(path)
    require(path.absolute() == runtime_paths()["zip_name"], "285 archive escaped its owned path")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete285 archive is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    size = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "285 changed before hashing")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                size += len(block)
                require(size <= pin["bytes"], "285 length overflow")
                sha.update(block)
                git.update(block)
        require(size == pin["bytes"] and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "285 changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete285 SHA256 differs")
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def validate_binding(raw):
    parent = require_spec()
    c.check_record(raw, parent["binding"], "Complete original285 binding")
    b = parse_json(raw, "Original285 complete member binding")
    expected_fields = {
        "schema", "source_commit", "run_id", "run_attempt", "files", "copied_files",
        "unverified_diagnostic_files", "unverified_diagnostic_count", "missing", "custody_errors",
        "original279_complete_zip_retained", "all_nested_originals_retained_inside_unchanged_zip",
        "original279_artifact", "retained_original273_record", "retained_original273_member_in_original279",
        "preserved_original_zip", "loose_duplicate_inner_archives_preserved",
        "selected_raw_views_separately_preserved", "old_original_provider_acquisitions",
        "original279_acquisitions", "current_parent_acquisitions", "current_parent_acquisition_count_known",
        "current_parent_acquisition_upper_bound", "separate_capsule_acquisitions",
        "historical_semantic_controller_calls", "retained_products", "fresh_products",
        "final_products_if_native_succeeds", "genuine_baseline_ledger",
        "foundation_key_must_remain_absent", "retained_native2_keys", "synthetic_ledger_entries",
        "native_acceptance_claimed_by_collector", "raw_json_reserialized",
    }
    require(set(b) == expected_fields, "Original285 binding schema differs")
    files = b["files"]
    require(isinstance(files, dict) and len(files) == b["copied_files"] == 401,
            "Original285 bound member count differs")
    for name, pin in files.items():
        c._relative(name)
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "computed_git_blob"}
                and type(pin["bytes"]) is int and pin["bytes"] >= 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"])
                and re.fullmatch(r"[0-9a-f]{40}", pin["computed_git_blob"]),
                "Malformed original285 member identity")
    require(b["schema"] == parent["binding_schema"] and b["source_commit"] == parent["source_commit"]
            and str(b["run_id"]) == str(parent["run_id"]) and str(b["run_attempt"]) == "1"
            and b["missing"] == parent["missing"] and b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original279_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original279_artifact"] == p.SPEC["parent"]["artifact"]
            and b["retained_original273_record"] == p.SPEC["retained_inner"]["record"]
            and b["retained_original273_member_in_original279"] == p.SPEC["retained_inner"]["member"]
            and b["preserved_original_zip"] == SPEC["retained_inner"]["member"]
            and b["loose_duplicate_inner_archives_preserved"] is False
            and b["selected_raw_views_separately_preserved"] == []
            and b["old_original_provider_acquisitions"] == b["separate_capsule_acquisitions"]
                == b["historical_semantic_controller_calls"] == b["synthetic_ledger_entries"] == 0
            and b["original279_acquisitions"] == b["current_parent_acquisitions"]
                == b["current_parent_acquisition_upper_bound"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["retained_products"] == 105 and b["fresh_products"] == 154
            and b["final_products_if_native_succeeds"] == 259
            and b["genuine_baseline_ledger"] == t.ORIGINAL279_LEDGER
            and b["foundation_key_must_remain_absent"] is True
            and b["retained_native2_keys"] == t.NATIVE2_RETAINED_KEYS
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False,
            "Original285 source/custody/failure accounting differs")
    require(not set(b["missing"]) & set(files)
            and set(t.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS) <= set(files)
            and set(t.APPLICATION_RETAINED_PRODUCT_PATHS) <= set(files)
            and SPEC["historical"]["failed_partial_product"] in files
            and set(t.APPLICATION_NEW_BUILD_PRODUCT_PATHS) & set(files)
                == {SPEC["historical"]["failed_partial_product"]},
            "Complete21 cache partition or rejected failed-product boundary differs")
    return b


def zip_members(z):
    rows = z.infolist()
    require(len(rows) == SPEC["parent"]["zip_files"], "Original285 ZIP member count differs")
    members, folded = {}, set()
    for info in rows:
        name = info.filename
        c._relative(name)
        require(not info.is_dir() and name not in members and name.casefold() not in folded
                and not info.flag_bits & 1
                and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                and stat.S_IFMT(info.external_attr >> 16) in (0, stat.S_IFREG),
                "Original285 has a duplicate, redirected, encrypted or unsupported member")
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
    c.check_record(raw, expected, "Original285 member " + info.filename)
    return raw


def stream_inner_member(z, info, expected, remaining, materialize):
    require(info.file_size == expected["bytes"], "Complete inner279 length differs")
    target = p.runtime_paths()["zip_name"]
    partial = target.with_name(target.name + ".partial")
    if materialize:
        require(not target.exists() and not target.is_symlink()
                and not partial.exists() and not partial.is_symlink(),
                "Retained279 extraction path already exists")
        fd = os.open(partial, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    else:
        require(target.is_file() and not target.is_symlink(), "Retained whole279 is absent")
        fd = None
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
    size = 0
    try:
        with z.open(info, "r") as stream:
            while True:
                remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                size += len(block)
                require(size <= expected["bytes"], "Retained279 expands past its exact length")
                sha.update(block)
                git.update(block)
                if fd is not None:
                    offset = 0
                    while offset < len(block):
                        written = os.write(fd, block[offset:])
                        require(written > 0, "Short retained279 write")
                        offset += written
        got = {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}
        require(got == expected, "Complete retained279 bytes differ")
        if fd is not None:
            os.fsync(fd)
    finally:
        if fd is not None:
            os.close(fd)
    if materialize:
        partial.replace(target)
        require(target.lstat().st_size == expected["bytes"] and not target.is_symlink(),
                "Retained279 extraction size changed")
    return got


def inspect_carrier(remaining, materialize=False):
    paths = runtime_paths()
    archive, view = paths["zip_name"], paths["view_name"]
    identity = archive_identity(archive, remaining)
    before = archive.lstat()
    if materialize:
        require(not view.exists() and not view.is_symlink(), "Original285 raw view already exists")
        view.mkdir()
    else:
        require(view.is_dir() and not view.is_symlink(), "Original285 raw view is absent")
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "285 changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as source, zipfile.ZipFile(source, "r") as z:
            members = zip_members(z)
            binding_raw = read_small_member(z, members["artifact-bindings.json"],
                                             SPEC["parent"]["binding"], remaining)
            binding = validate_binding(binding_raw)
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Original285 complete names differ from its authenticated binding")
            inner_name = SPEC["retained_inner"]["member"]
            total_small = sum(pin["bytes"] for name, pin in binding["files"].items()
                              if name != inner_name)
            require(total_small <= SPEC["limits"]["small_members_total_bytes"],
                    "Original285 small-member aggregate exceeds its explicit limit")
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
                                        SPEC["retained_inner"]["record"], remaining, materialize)
            if materialize:
                owned_file_write(view, "artifact-bindings.json", binding_raw)
                owned_file_write(paths["binding_name"].parent, paths["binding_name"].name, binding_raw)
            else:
                require(regular_bytes(view, "artifact-bindings.json") == binding_raw
                        and regular_bytes(paths["binding_name"].parent, paths["binding_name"].name) == binding_raw,
                        "Preserved285 binding differs")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "285 changed during complete inspection")
    finally:
        os.close(fd)
    wanted = set(binding["files"]) - {SPEC["retained_inner"]["member"]} | {"artifact-bindings.json"}
    actual = set()
    for item in view.rglob("*"):
        require(not item.is_symlink(), "Original285 raw view is redirected")
        if item.is_file():
            actual.add(item.relative_to(view).as_posix())
        else:
            require(item.is_dir(), "Special raw-view entry")
    require(actual == wanted and len(actual) == 401,
            "Original285 raw view contains missing or extra files")
    return {"view": view, "binding": binding, "transport": {
        "archive": identity, "binding": record(binding_raw),
        "payload_files": 401, "zip_files": 402, "raw_view_files": 401,
        "all_member_names_sizes_and_raw_identities_authenticated": True,
        "retained_inner_member": SPEC["retained_inner"]["member"],
        "retained_inner_record": inner, "inner_archive_materialized_only_for_local_read": True,
        "complete_original285_retained": True, "old_provider_acquisitions": 0}}


def historical_compiler_records(view):
    h, parent = SPEC["historical"], SPEC["parent"]
    result, checkout = {}, None
    for phase in ("before-acquisition", "before-installation"):
        stem = h["runtime"] + "-compiler-" + phase
        raw, stdout, stderr = (regular_bytes(view, stem + suffix)
                              for suffix in (".json", ".stdout", ".stderr"))
        row = parse_json(raw, "Original285 strict compiler observation")
        require(row["schema"] == "p196-corridor22-compiler-observation-v1"
                and row["status"] == "EXACT_COMPILER_VERSION_PASSED"
                and row["source_commit"] == parent["source_commit"]
                and row["phase"] == phase and row["command"] == ["lake", "env", "lean", "--version"]
                and row["timeout_seconds"] == 30 and row["returncode"] == 0
                and row["timed_out"] is False and row["stderr_used_for_version"] is False
                and row["expected_version"] == t.COMPILER_VERSION
                and row["stdout"] == {"path": stem + ".stdout", "record": record(stdout)}
                and row["stderr"] == {"path": stem + ".stderr", "record": record(stderr)}
                and row["acceptance_claimed"] is False
                and stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION,
                "Original285 compiler bytes or exact version differs")
        current = Path(row["cwd"])
        require(current.is_absolute() and current.name == "lean", "Original285 compiler cwd malformed")
        if checkout is None:
            checkout = current
        require(current == checkout, "Original285 compiler phases used different checkouts")
        result[phase] = {"receipt": record(raw), "stdout": record(stdout), "stderr": record(stderr),
                         "returncode": 0, "timeout_seconds": 30}
    require(result == h["compiler_observations"], "Original285 two compiler identities differ")
    return result


def prepare_raw_views(root, remaining):
    require(Path(root).resolve(strict=True) == _ROOT, "285 selection changed checkout")
    observed = inspect_carrier(remaining, materialize=True)
    old = p.prepare_raw_views(root, remaining)
    observed["retained279_transport"] = old["transport"]
    return observed


def validate_original285(view, binding, accepted, remaining):
    p.require_live_authority(accepted)
    h, parent = SPEC["historical"], SPEC["parent"]
    runtime = h["runtime"]
    def read(name):
        remaining()
        require(name in binding["files"], "Original285 required member absent: " + name)
        expected = binding["files"][name]
        raw = regular_bytes(view, name, expected["bytes"])
        c.check_record(raw, expected, "Original285 raw " + name)
        return raw
    manifest_raw = read(h["packet"] + "/candidate-inputs.json")
    c.check_record(manifest_raw, h["manifest_record"], "Original285 exact bound manifest")
    manifest = parse_json(manifest_raw, "Original285 historical bound manifest")
    require(manifest["base_commit"] == parent["base_commit"]
            and manifest["restorer_source_git_blob"] == h["core_blob"]
            and manifest["helper_blobs"] == h["helper_blobs"]
            and manifest["targets"] == h["source_inputs"]
            and manifest["registry_key"] == h["project"]
            and manifest["endpoints"] == t.APPLICATION_AUDITS
            and manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and manifest["audit_public_types"] == t.APPLICATION_PUBLIC_TYPES
            and manifest["audit_result_types"] == t.APPLICATION_RESULT_TYPES
            and manifest["current_acquisition_carrier"] == p.SPEC["parent"],
            "Original285 target/type/accepted-parent source binding differs")
    for name, pin in h["protected_sources"]["files"].items():
        c.check_record(read(name), pin, "Original285 protected source/control")
    for name in h["protected_sources"]["absent_instruction_files"]:
        require(name not in binding["files"], "Historically absent instruction file appeared")
    for name, pin in h["helper_blobs"].items():
        require(git_blob(read(h["packet"] + "/" + name)) == pin,
                "Original285 selected helper differs")
    require(git_blob(read(h["packet"] + "/restore_inputs.py")) == h["core_blob"]
            and git_blob(read(h["packet"] + "/target_constants.py")) == h["constants_blob"]
            and git_blob(read("lean/registry.d/" + h["project"] + ".json")) == h["registry_blob"],
            "Original285 CORE/constants/owner binding differs")
    report_raw = read(runtime + "-verification.json")
    intake_raw = read(runtime + "-intake.json")
    c.check_record(report_raw, h["canonical_report"], "Complete original285 canonical report")
    c.check_record(intake_raw, h["intake"], "Complete original285 intake")
    report, intake = parse_json(report_raw, "Original285 canonical report"), parse_json(intake_raw, "Original285105 intake")
    require(report["status"] == "failed" and report["errors"] == ["lake build failed"]
            and set(report["phases"]) == {"rules", "build"}
            and report["phases"]["rules"] == {"status": "passed", "errors": []}
            and report["phases"]["build"]["status"] == "failed"
            and report["phases"]["build"]["returncode"] == 1
            and report["source_commit"] == parent["source_commit"] and report["base"] == parent["base_commit"]
            and report["mode"] == "changed"
            and report["requested_build_modules"] == sorted(h["modules"])
            and report["requested_audit_projects"] == [h["project"]]
            and report["compiler_version"] == t.COMPILER_VERSION and report["toolchain"] == t.TOOLCHAIN
            and report["kernel_replay_batch_size"] == 1 and report["allowed_axioms"] == sorted(t.AXIOMS),
            "Original285 actual failed-build/source/compiler scope differs")
    diagnostic = report["phases"]["build"]["diagnostic_tail"]
    require("ZeroGapActualSource35NextGrowingOutput.lean:247:4: unknown identifier "
            "'NormalizationBridge.outer_large_overflow'" in diagnostic
            and "error: Lean exited with code 1" in diagnostic,
            "Original285 observed failed leaf differs")
    for name, digest in t.CONTROL_PINS.items():
        require(hashlib.sha256(read(name)).hexdigest() == digest, "Original285 canonical control differs")
    require(report["verification_script_sha256"] == hashlib.sha256(read("tools/verify.py")).hexdigest()
            and report["verification_support_sha256"] ==
                {"lean_source.py": hashlib.sha256(read("tools/lean_source.py")).hexdigest()},
            "Original285 canonical verifier/parser binding differs")
    tree = hashlib.sha256(json.dumps({
        "modules": report["source_modules_sha256"], "registry": report["registry_sha256"],
        "toolchain": report["toolchain"]}, sort_keys=True).encode()).hexdigest()
    require(tree == report["source_tree_sha256"], "Original285 source-tree digest differs")
    current_graph = {r["module"]: r for r in t.APPLICATION_SOURCE_GRAPH}
    for row in h["source_graph"]:
        raw = read(row["path"])
        c.check_record(raw, row, "Original285 complete source identity")
        require(report["source_modules_sha256"][row["module"]] == hashlib.sha256(raw).hexdigest()
                and re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$", raw.decode("utf-8"), re.MULTILINE)
                    == row["imports"], "Original285 source/import/report binding differs")
        current = current_graph[row["module"]]
        if row["module"] != h["failed_module"]:
            require(current == row, "An admitted source changed after285")
        else:
            require(row["git_blob"] == h["failed_source"]
                    and current["git_blob"] == SPEC["source_repair"]["selected"]
                    and current["imports"] == row["imports"], "Failed source repair scope differs")
    for row in h["source_inputs"]:
        require(read(row["path"]) == read(source_path(row["module"])),
                "Original285 staged/canonical source mismatch")
    for row in h["audit_inputs"]:
        c.check_record(read(row["path"]), row, "Original285 unchanged full imported statement")
    compiler = historical_compiler_records(view)
    ledger_raw = read(t.LEDGER)
    require(ledger_raw == accepted["ledger_raw"] and record(ledger_raw) == t.ORIGINAL279_LEDGER,
            "Failed285 mutated the genuine accepted279 ledger")
    for name, raw in accepted["products"].items():
        require(read(name) == raw, "Original285 retained accepted product bytes differ")
    before105 = p.validate_fingerprints(intake["installed_dependency_fingerprints"],
                                        accepted["products"], "Original285 historical105 epoch")
    require(intake["schema"] == "p196-corridor22-105-original-products-intake-v1"
            and intake["status"] == "EXACT_ACCEPTED_FIFTEEN_MODULES_105_PRODUCTS_READY"
            and intake["source_commit"] == parent["source_commit"]
            and intake["base_commit"] == parent["base_commit"] and intake["manifest"] == record(manifest_raw)
            and intake["target_modules"] == h["modules"] and intake["requested_full_audits"] == t.APPLICATION_AUDITS
            and intake["explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and intake["full_public_types"] == t.APPLICATION_PUBLIC_TYPES
            and intake["full_result_types"] == t.APPLICATION_RESULT_TYPES
            and intake["original_authority"] == accepted["summary"]
            and intake["accepted_module_keys"] == accepted["keys"]
            and intake["installed_original_product_records"] ==
                {name: record(raw) for name, raw in accepted["products"].items()}
            and intake["genuine_original279_ledger"] == record(ledger_raw)
            and intake["retained_native2_keys"] == t.NATIVE2_RETAINED_KEYS
            and intake["foundation_key_present_in_genuine_ledger"] is False
            and intake["fresh_products_absent"] == h["fresh_products_absent_before"]
            and intake["protected_sources"] == h["protected_sources"]
            and intake["compiler_version_observation"] == t.COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler["before-installation"]
            and intake["retained_modules"] == 15 and intake["retained_products"] == 105
            and intake["installed_files_including_ledger"] == 106
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and 0 <= intake["elapsed_seconds"] <= 300,
            "Original285 complete105-product prebuild evidence differs")
    require(set(intake["destinations"]) == set(accepted["products"]) | {t.LEDGER},
            "Original285 original installation scope differs")
    for name, row in intake["destinations"].items():
        raw = ledger_raw if name == t.LEDGER else accepted["products"][name]
        require(set(row) == {"record", "newly_installed"} and row["record"] == record(raw)
                and type(row["newly_installed"]) is bool, "Original285 installation row differs")
    download_raw = read(runtime + "-download.json")
    selection_raw = read(runtime + "-selected-inputs.json")
    download, selection = parse_json(download_raw, "Original285 sole279 intake"), parse_json(selection_raw, "Original285279 raw view")
    expected_selection = {
        "schema": "p196-corridor22-original279-raw-selection-v1",
        "status": "COMPLETE_ORIGINAL279_MEMBER_VIEW_AUTHENTICATED",
        "source_commit": parent["source_commit"],
        "raw_view": p.SPEC["runtime"]["view_name"],
        "outer279": accepted["outer279"], "current_parent_acquisitions": 1,
        "old_provider_acquisitions": 0, "historical_semantic_controller_calls": 0,
        "acceptance_claimed": False}
    require(selection == expected_selection
            and download["schema"] == "p196-corridor22-original279-download-v1"
            and download["status"] == "COMPLETE279_AND_RETAINED273_BYTES_AUTHENTICATED"
            and download["source_commit"] == parent["source_commit"]
            and download["parent"] == p.SPEC["parent"]
            and download["archive"] == accepted["outer279"]["archive"]
            and download["outer279"] == accepted["outer279"]
            and download["compiler_before_acquisition"] == compiler["before-acquisition"]
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == download["original279_acquisitions"] == 1
            and download["old_provider_acquisitions"] == download["fresh_provider_metadata_request_count"]
                == download["separate_capsule_acquisitions"] == download["accepted_input_compilations"]
                == download["accepted_input_replays"] == download["ledger_entries_synthesized"]
                == download["historical_semantic_controller_calls"] == 0
            and download["selection"] == record(selection_raw)
            and download["acceptance_claimed"] is False and 0 <= download["elapsed_seconds"] <= 300,
            "Original285 full historical279 intake accounting differs")
    provider_raw = read(h["packet"] + "/original279-provider.json")
    require(download["saved_provider_records"] == {"provider": record(provider_raw)}
            and git_blob(provider_raw) == h["helper_blobs"]["original279-provider.json"],
            "Original285 saved provider source differs")
    acquisition = {"archive": accepted["outer279"]["archive"], "outer279": accepted["outer279"],
        "download_receipt": record(download_raw), "selection_receipt": record(selection_raw),
        "compiler_before_acquisition": compiler["before-acquisition"],
        "current_parent_acquisitions": 1, "original279_acquisitions": 1,
        "old_original_provider_acquisitions": 0, "separate_capsule_acquisitions": 0,
        "historical_semantic_controller_calls": 0}
    require(intake["acquisition"] == acquisition, "Original285 intake acquisition projection differs")
    preparation_raw = read(runtime + "-preparation.json")
    expected_preparation = {
        "schema": "p196-corridor22-preparation-v1",
        "status": "COMPLETE_105_PRODUCT_RESTORATION_WITH_GENUINE279_LEDGER",
        "source_commit": parent["source_commit"], "base_commit": parent["base_commit"],
        "manifest": record(manifest_raw), "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
        "source_overwrites": 0, "acceptance_claimed": False,
        "original_authority": accepted["summary"], "acquisition": acquisition,
        "protected_sources": h["protected_sources"],
        "install_records": {**{name: record(raw) for name, raw in accepted["products"].items()},
                            t.LEDGER: record(ledger_raw)},
        "fresh_products_absent": h["fresh_products_absent_before"],
        "intake": record(intake_raw), "elapsed_seconds": intake["elapsed_seconds"]}
    require(parse_json(preparation_raw, "Original285 full preparation") == expected_preparation,
            "Original285 complete105 preparation does not match actual intake")
    cache_products = {name: read(name) for name in t.APPLICATION_COMPILE_CACHE_PRODUCT_PATHS}
    require(len(cache_products) == 147 and not set(cache_products) & set(t.APPLICATION_NEW_BUILD_PRODUCT_PATHS),
            "A failed leaf product entered the compiled-only selection")
    cache_keys, trace_records = {}, {}
    for module in h["cache_modules"]:
        names = build_paths(module)
        require(len(names) == 7 and set(names) <= set(cache_products)
                and all(len(cache_products[name]) > 0 for name in names),
                "A compiled-only set is incomplete or empty")
        trace_name = "lean/.lake/build/lib/lean/" + module.replace(".", "/") + ".trace"
        trace = parse_json(cache_products[trace_name], "Authenticated original285 compiler trace")
        require(isinstance(trace, dict) and len(trace) > 0,
                "Original285 compiler trace is not a complete JSON object")
        # No schema fields are invented. Exact trace bytes are bound by the complete
        # carrier, original source/toolchain, and unchanged dependency product bytes.
        pending = [trace]
        while pending:
            item = pending.pop()
            if isinstance(item, dict):
                require(item.get("level") not in ("error", "fatal"),
                        "A compiled-only trace contains a failure")
                pending.extend(item.values())
            elif isinstance(item, list):
                pending.extend(item)
            elif isinstance(item, str):
                require("sorryAx" not in item and "error: Lean exited with code" not in item,
                        "A compiled-only trace contains failed proof output")
        for name in names:
            if name.endswith(".hash"):
                raw = cache_products[name]
                require(len(raw) <= 128 and raw.decode("ascii", errors="strict").strip() != "",
                        "A compiled-only output hash record is malformed")
        cache_keys[module] = p.module_key_from_products(cache_products, module)
        trace_records[module] = record(cache_products[trace_name])
        require(module not in accepted["ledger"]
                and all(dep == "Std" or dep in set(t.APPLICATION_ACCEPTED_MODULES) | set(h["cache_modules"])
                        for dep in current_graph[module]["imports"]),
                "Compiled-only cache was accepted or has an unbound dependency")
    require(len(cache_keys) == 21 and set(cache_keys) == set(h["cache_modules"]),
            "Wrong pending SAME-object cache-key scope")
    return {"products": cache_products, "keys": cache_keys, "trace_records": trace_records,
            "records": {"manifest": record(manifest_raw), "canonical": record(report_raw),
                        "intake": record(intake_raw), "preparation": record(preparation_raw),
                        "download": record(download_raw), "selection": record(selection_raw)},
            "compiler_observations": compiler, "historical_before105": before105,
            "status": "COMPILE_CACHE_ONLY_NO_KERNEL_REPLAY_OR_FULL_AUDIT"}


def authenticate_inputs(root, remaining):
    require(Path(root).resolve(strict=True) == _ROOT, "285 admission changed checkout")
    observed = inspect_carrier(remaining, materialize=False)
    accepted = p.authenticate_inputs(root, remaining)
    p.require_live_authority(accepted)
    cache = validate_original285(observed["view"], observed["binding"], accepted, remaining)
    products = {**accepted["products"], **cache["products"]}
    require(len(products) == 252 and set(products) == set(t.APPLICATION_PROTECTED_PRODUCT_PATHS),
            "Accepted105 plus compiled-only147 partition differs")
    summary = {
        "schema": "p196-corridor22-authenticated285-compiled21-retained279-v1",
        "source_commit": SPEC["parent"]["source_commit"], "base_commit": SPEC["parent"]["base_commit"],
        "run_id": SPEC["parent"]["run_id"], "job_id": SPEC["parent"]["job_id"],
        "outer285": observed["transport"], "accepted279_authority": accepted["summary"],
        "original285_raw_records": cache["records"],
        "original285_compiler_observations": cache["compiler_observations"],
        "accepted_modules": 15, "accepted_products": 105,
        "accepted_module_keys": accepted["keys"],
        "compiled_only_modules": list(t.APPLICATION_COMPILE_CACHE_MODULES),
        "compiled_only_products": 147, "compiled_only_module_keys": cache["keys"],
        "compiled_only_trace_records": cache["trace_records"],
        "compiled_only_status": cache["status"],
        "protected_product_records": {name: record(raw) for name, raw in products.items()},
        "genuine_original279_ledger": record(accepted["ledger_raw"]),
        "foundation_key_present_in_ledger": False, "pending_first_replays": 22,
        "pending_full_imported_examples": 24, "failed_products_admitted": 0,
        "historical_stat_epochs_are_not_current_installation_stats": True,
        "accepted_compilations": 0, "accepted_replays": 0,
        "historical_semantic_controller_calls": 0, "old_provider_acquisitions": 0,
        "synthetic_ledger_entries": 0, "fresh_acceptance_claimed": False}
    return {"_token": _LIVE_AUTHORITY, "_accepted_live": accepted,
            "products": products, "keys": accepted["keys"],
            "cache_keys": cache["keys"], "cache_trace_records": cache["trace_records"],
            "ledger_raw": accepted["ledger_raw"], "ledger": accepted["ledger"],
            "summary": summary, "outer285": observed["transport"],
            "outer279": accepted["outer279"], "view": observed["view"]}


def require_live_authority(authority):
    require(isinstance(authority, dict) and authority.get("_token") is _LIVE_AUTHORITY,
            "Restoration requires the complete live285 authentication")
    p.require_live_authority(authority["_accepted_live"])
    require(set(authority["products"]) == set(t.APPLICATION_PROTECTED_PRODUCT_PATHS)
            and len(authority["products"]) == 252
            and authority["keys"] == t.APPLICATION_ACCEPTED_KEYS
            and set(authority["cache_keys"]) == set(t.APPLICATION_COMPILE_CACHE_MODULES)
            and authority["ledger_raw"] == authority["_accepted_live"]["ledger_raw"]
            and record(authority["ledger_raw"]) == t.ORIGINAL279_LEDGER
            and not set(authority["ledger"]) & set(t.APPLICATION_MODULES),
            "Accepted105/compiled-only147/genuine-ledger live authority differs")


if __name__ == "__main__":
    raise RuntimeError("Read-only285 input authority; use the pinned corridor22 recovery host")
