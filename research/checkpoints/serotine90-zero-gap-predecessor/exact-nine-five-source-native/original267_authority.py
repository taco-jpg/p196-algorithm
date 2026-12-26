#!/usr/bin/env python3
"""Read-only complete267 custody, original native5 acceptance, and nested239 FiveTwoG.

Every installation authority is constructed from the complete live raw carrier.
Historical controllers are imported only for pinned read primitives and immutable
definitions; their main/install/native functions are never invoked.
"""
import copy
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
INPUTS_BLOB = "d560bb52ebc6e6e7824bd1f8b976f836fa0b12c4"
SPEC_BLOB = "ce23dbc0a38552249fb150dc6846a45df19d118b"


def _load_exact(root, name, pin, namespace):
    path = Path(root).joinpath(*name.split("/"))
    assert path.is_file() and not path.is_symlink()
    raw = path.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == pin
    loader = importlib.util.spec_from_file_location(namespace, path)
    assert loader is not None and loader.loader is not None
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    return module


c = _load_exact(_PACKET, "exact_nine_inputs.py", INPUTS_BLOB, "exact_nine267_primitives")
n, require = c.t, c.require
SPEC_RAW = c.regular_bytes(_PACKET, "original267-spec.json")
require(c.git_blob(SPEC_RAW) == SPEC_BLOB, "Exact original267 specification changed")
SPEC = c.parse_json(SPEC_RAW, "Complete original267 authority specification")
_ROOT = Path.cwd().resolve(strict=True)
require(_PACKET == _ROOT / n.APPLICATION_PACKET, "Current authority is outside the pinned packet")
for _name, _pin in SPEC["historical"]["helper_pins"].items():
    require(c.git_blob(c.regular_bytes(_ROOT, _name)) == _pin,
            "Immutable historical authority helper changed: " + _name)
h = _load_exact(_ROOT, SPEC["historical"]["packet"] + "/restore_inputs.py",
                SPEC["historical"]["core_git_blob"], "exact_nine_frozen_original267_core")
a, t, f = h.a, h.t, h.f
for _name in dir(t):
    if _name.isupper():
        globals()[_name] = getattr(t, _name)
require(h.INPUTS_BLOB == "a65e9a450287491aec36f49ed0a95618532d4011"
        and h.HELPER_BLOBS["original257_authority.py"] == SPEC["historical"]["authority_git_blob"],
        "Historical CORE/reader lineage changed")
record, git_blob, parse_json = c.record, c.git_blob, c.parse_json
regular_bytes = h.regular_bytes
source_path, build_paths = c.source_path, c.build_paths
AXIOMS = set(t.AXIOMS)
INTAKE_SCHEMA, APPLICATION_SUCCESS = h.INTAKE_SCHEMA, h.APPLICATION_SUCCESS
CHUNK = SPEC["limits"]["chunk_bytes"]
_LIVE_AUTHORITY = object()


def require_spec():
    p, s = SPEC["parent"], SPEC["historical"]
    require(SPEC["schema"] == "p196-exact-nine-original267-input-authority-v1"
            and p["source_commit"] == "33095983e81afc144fb31f8e02edbfb55d9c4154"
            and p["run_id"] == 51973228699 and p["job_id"] == 160692674355
            and p["run_attempt"] == 1 and p["artifact"]["id"] == 17922041228
            and p["payload_files"] == 531 and p["zip_files"] == 532
            and p["expected_missing"] == []
            and s["accepted_module_keys"] == {
                **t.APPLICATION_ACCEPTED_KEYS, **n.ORIGINAL267_NEW_KEYS}
            and s["current_ledger"] == n.ORIGINAL267_LEDGER
            and s["genuine_original257_ledger"] == t.ORIGINAL257_LEDGER
            and list(n.APPLICATION_ACCEPTED_MODULES) == [*n.ORIGINAL267_MODULES, n.FIVE_TWO]
            and set(n.ORIGINAL267_MODULES) == set(s["accepted_module_keys"])
            and SPEC["five_two"]["key"] == n.FIVE_TWO_KEY
            and SPEC["five_two"]["current267_ledger_membership_must_be_measured"] is True
            and SPEC["five_two"]["ledger_entry_synthesis_allowed"] is False
            and SPEC["limits"]["individual_small_member_bytes"] == 32 * 1024 * 1024
            and all(SPEC["limits"][key] == 300 for key in (
                "download_wall_seconds", "restore_wall_seconds",
                "after_wall_seconds", "collector_wall_seconds")),
            "Exact267/63 plus nested FiveTwoG/7 scope changed")
    a.require_current_carrier()
    return p


def runtime_paths():
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    result = {key: tmp / value for key, value in SPEC["runtime"].items()}
    require(len(set(result.values())) == len(result)
            and all(path.parent == tmp for path in result.values()),
            "Current267 runtime path is not an exact owned sibling")
    return result


def archive_identity(path, remaining=None):
    pin = require_spec()["artifact"]
    path = Path(path)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not stat.S_ISLNK(before.st_mode)
            and before.st_size == pin["bytes"], "Complete267 ZIP is absent")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode("ascii") + b"\0")
    size = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "267 changed before open")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                if remaining is not None:
                    remaining()
                block = stream.read(CHUNK)
                if not block:
                    break
                size += len(block)
                require(size <= pin["bytes"], "267 exceeds its exact length")
                sha.update(block)
                git.update(block)
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before)
                and size == pin["bytes"], "267 changed while hashing")
    finally:
        os.close(fd)
    require(sha.hexdigest() == pin["sha256"], "Complete267 SHA256 differs")
    return {"bytes": size, "sha256": sha.hexdigest(), "computed_git_blob": git.hexdigest()}


def validate_binding(raw):
    p = require_spec()
    c.check_record(raw, p["binding"], "Original267 binding")
    b = parse_json(raw, "Complete original267 member authority")
    files = a.old_a._binding_file_records(b, "Original267", 531)
    require(b["schema"] == p["binding_schema"] and b["source_commit"] == p["source_commit"]
            and str(b["run_id"]) == str(p["run_id"])
            and str(b["run_attempt"]) == "1"
            and b["copied_files"] == len(files) == 531
            and b["missing"] == b["custody_errors"] == []
            and b["unverified_diagnostic_files"] == {} and b["unverified_diagnostic_count"] == 0
            and b["original263_complete_zip_retained"] is True
            and b["all_nested_originals_retained_inside_unchanged_zip"] is True
            and b["original263_artifact"] == a.CARRIER263["parent"]["artifact"]
            and b["retained_original257_artifact"] == a.SPEC["parent"]["artifact"]
            and b["retained_original257_member_in_outer"] == "original/original257.zip"
            and b["retained_original_archive_chain"] == a.SPEC["archive_chain"]
            and b["preserved_original_zip"] == "original/original263.zip"
            and b["selected_raw_views"] ==
                ["original263-raw/", "original257-raw/", "selected-foundation/", "selected-clock/"]
            and b["selected_original239_prefix_in_251"] == a.SPEC["original239_prefix"]
            and b["old_original_provider_acquisitions"] == b["separate_capsule_acquisitions"] == 0
            and b["current_parent_acquisitions"] == 1
            and b["current_parent_acquisition_count_known"] is True
            and b["current_parent_acquisition_upper_bound"] == 1
            and b["retained_products"] == 28 and b["fresh_products"] == 35
            and b["final_products_if_native_succeeds"] == 63
            and b["genuine_baseline_ledger"] == t.ORIGINAL257_LEDGER
            and b["failed263_complete_fresh_sets_reused"] == b["failed263_partial_products_admitted"] == 0
            and b["native_acceptance_claimed_by_collector"] is False
            and b["raw_json_reserialized"] is False,
            "Original267 complete custody or historical accounting differs")
    require(files["original/original263.zip"] == SPEC["historical"]["retained_original263_record"],
            "Bound retained263 is not the exact spent original")
    for name, pin in SPEC["historical"]["raw_known_records"].items():
        require(files[name] == pin, "Known267 raw receipt binding changed: " + name)
    return b


def inspect_carrier(archive, remaining, materialize=False):
    """Verify every raw member; retain all small members and the exact nested263 ZIP."""
    paths = runtime_paths()
    archive = Path(archive)
    require(archive.absolute() == paths["zip_name"], "267 escaped its exact owned path")
    identity = archive_identity(archive, remaining)
    before = archive.lstat()
    view = paths["view_name"]
    if materialize:
        require(not view.exists() and not view.is_symlink(), "267 raw view already exists")
        view.mkdir()
    else:
        require(view.is_dir() and not view.is_symlink(), "267 raw view is absent")
    fd = os.open(archive, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "267 changed before ZIP read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            members = a.zip_members(z, 532, remaining)
            binding_raw = a.read_small_member(z, members, "artifact-bindings.json",
                                              SPEC["parent"]["binding"], remaining)
            binding = validate_binding(binding_raw)
            require(set(members) == set(binding["files"]) | {"artifact-bindings.json"},
                    "Complete267 member names differ from the authenticated binding")
            for name, pin in binding["files"].items():
                require(members[name].file_size == pin["bytes"], "267 member length differs")
            nested_name = "original/original263.zip"
            for name in sorted(set(binding["files"]) - {nested_name}):
                remaining()
                pin = binding["files"][name]
                require(pin["bytes"] <= SPEC["limits"]["individual_small_member_bytes"],
                        "267 small member exceeds the explicit32MiB bound")
                # Only one small member is held at once; exact pinned bytes bound total work.
                raw = a.read_small_member(z, members, name, pin, remaining)
                if materialize:
                    f._owned_file_write(view, name, raw)
                else:
                    require(regular_bytes(view, name, len(raw)) == raw,
                            "Preserved267 raw member differs: " + name)
            nested_path = a.current_carrier_paths()["zip_name"]
            if materialize:
                nested = a.extract_nested(z, members[nested_name], nested_path,
                                          binding["files"][nested_name], remaining)
            else:
                # Hash the nested member itself as well as the owned retained ZIP.
                nested = a.current_archive_identity(nested_path, remaining)
                require(nested == binding["files"][nested_name], "Retained263 bytes differ")
                sha, git, size = hashlib.sha256(), hashlib.sha1(
                    b"blob " + str(nested["bytes"]).encode("ascii") + b"\0"), 0
                with z.open(members[nested_name]) as raw_stream:
                    while True:
                        remaining()
                        block = raw_stream.read(CHUNK)
                        if not block:
                            break
                        size += len(block)
                        require(size <= nested["bytes"], "Nested263 length overflow")
                        sha.update(block)
                        git.update(block)
                require({"bytes": size, "sha256": sha.hexdigest(),
                         "computed_git_blob": git.hexdigest()} == nested,
                        "The actual nested263 member differs from its retained ZIP")
            if materialize:
                f._owned_file_write(view, "artifact-bindings.json", binding_raw)
                f._owned_file_write(paths["binding_name"].parent, paths["binding_name"].name, binding_raw)
            else:
                require(regular_bytes(view, "artifact-bindings.json") == binding_raw
                        and regular_bytes(paths["binding_name"].parent, paths["binding_name"].name) == binding_raw,
                        "Saved267 binding differs")
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(archive.lstat()) == c._stable(before), "267 changed during complete inspection")
    finally:
        os.close(fd)
    wanted = (set(binding["files"]) - {"original/original263.zip"}) | {"artifact-bindings.json"}
    actual = set()
    for item in view.rglob("*"):
        require(not item.is_symlink(), "267 selected view is redirected")
        if item.is_file():
            actual.add(item.relative_to(view).as_posix())
        else:
            require(item.is_dir(), "Special267 raw view entry")
    require(actual == wanted and len(actual) == 531, "267 raw view contains an extra or missing member")
    return {"view": view, "binding": binding, "transport": {
        "archive": identity, "binding": record(binding_raw),
        "archive_payload_files": 531, "archive_total_files": 532, "raw_view_files": 531,
        "all532_names_sizes_and_raw_identities_authenticated": True,
        "retained_original263_archive": nested, "retained_original263_member": "original/original263.zip",
        "complete_outer_archive_retained": True, "old_provider_acquisitions": 0}}


def historical_compiler_records(view):
    result = {}
    runtime = t.APPLICATION_RUNTIME
    for phase in ("before-acquisition", "before-installation", "after-native"):
        stem = runtime + "-compiler-" + phase
        raw, stdout, stderr = (regular_bytes(view, stem + extension)
                               for extension in (".json", ".stdout", ".stderr"))
        row = c.parse_json(raw, "Original267 strict compiler observation")
        require(row["schema"] == "p196-native5-compiler-observation-v1"
                and row["status"] == "EXACT_COMPILER_VERSION_PASSED"
                and row["source_commit"] == SPEC["parent"]["source_commit"]
                and row["phase"] == phase and row["command"] == ["lake", "env", "lean", "--version"]
                and row["cwd"] == SPEC["historical"]["original_checkout"] + "/lean"
                and row["timeout_seconds"] == 30 and row["returncode"] == 0
                and row["timed_out"] is False and row["stderr_used_for_version"] is False
                and row["expected_version"] == t.COMPILER_VERSION
                and row["stdout"] == {"path": stem + ".stdout", "record": c.record(stdout)}
                and row["stderr"] == {"path": stem + ".stderr", "record": c.record(stderr)}
                and row["acceptance_claimed"] is False
                and stdout.decode("utf-8", errors="strict").strip() == t.COMPILER_VERSION,
                "Actual267 strict compiler streams/returncode/source differ")
        result[phase] = {"receipt": c.record(raw), "stdout": c.record(stdout),
                         "stderr": c.record(stderr), "returncode": 0, "timeout_seconds": 30}
    return result


def historical_acquisition(view, authority, compiler):
    """Check downstream accounting only after complete live input authentication."""
    a.require_live_authority(authority)
    paths = a.current_carrier_paths()
    old_paths = a.runtime_paths()
    download_raw = regular_bytes(view, paths["download_receipt"].name)
    selection_raw = regular_bytes(view, old_paths["selection_receipt"].name)
    download = parse_json(download_raw, "Actual single original263 download")
    selection = parse_json(selection_raw, "Actual263 and retained257 selected raw views")
    expected_selection = {
        "schema": "p196-native5-original263-retained257-raw-selection-v1",
        "status": "COMPLETE263_AND_RETAINED257_255_251_239_RAW_VIEWS_AUTHENTICATED",
        "source_commit": SPEC["parent"]["source_commit"], "parent": a.SPEC["parent"],
        "physical_parent": a.CARRIER263["parent"], "outer263": authority["outer263"],
        "outer257": authority["outer257"], "retained255": authority["retained255"],
        "foundation_raw_records": authority["foundation_records"],
        "foundation_binding_derived_records": authority["foundation_resolved_records"],
        "clock_raw_records": authority["clock_records"],
        "legacy251_selection_archive": authority["retained255"]["retained_original251_archive"],
        "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
        "separate_capsule_acquisitions": 0, "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
        "acceptance_claimed": False,
    }
    require(selection == expected_selection, "Selected raw view accounting differs from live bytes")
    require(download["schema"] == "p196-native5-original263-download-v1"
            and download["status"] == "COMPLETE263_AND_RETAINED257_255_251_239_RAW_VIEWS_AUTHENTICATED"
            and download["source_commit"] == SPEC["parent"]["source_commit"]
            and download["parent"] == a.CARRIER263["parent"]
            and download["saved_provider_records"] == h.g.saved_current_provider_records()
            and download["archive"] == authority["outer263"]["archive"]
            and download["outer263"] == authority["outer263"]
            and download["outer257"] == authority["outer257"]
            and download["retained255"] == authority["retained255"]
            and download["compiler_before_acquisition"] == compiler
            and download["archive_endpoint_request_count"] == download["archive_transfer_count"]
                == download["current_parent_acquisitions"] == 1
            and download["old_provider_acquisitions"] == download["fresh_provider_metadata_request_count"]
                == download["separate_capsule_acquisitions"] == download["accepted_input_compilations"]
                == download["accepted_input_replays"] == download["ledger_entries_synthesized"] == 0
            and download["selection"] == record(selection_raw)
            and download["acceptance_claimed"] is False and 0 <= download["elapsed_seconds"] <= 300,
            "Actual single263 intake or zero-reexecution accounting differs")
    return {"archive": authority["outer263"]["archive"], "outer263": authority["outer263"],
            "outer257": authority["outer257"],
            "retained255": authority["retained255"],
            "download_receipt": record(download_raw), "selection_receipt": record(selection_raw),
            "compiler_before_acquisition": compiler,
            "current_parent_acquisitions": 1, "old_original_provider_acquisitions": 0,
            "separate_capsule_acquisitions": 0}


def historical_intake(view, manifest_raw, manifest, authority, compiler):
    root, tmp = view, view
    a.require_live_authority(authority)
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-intake.json")
    intake = parse_json(raw, "Current native5 exact28-product intake")
    require(intake["schema"] == INTAKE_SCHEMA and intake["status"] == APPLICATION_SUCCESS
            and intake["source_commit"] == SPEC["parent"]["source_commit"]
            and intake["base_commit"] == manifest["base_commit"]
            and intake["manifest"] == record(manifest_raw)
            and intake["acquisition"] == historical_acquisition(view, authority, compiler["before-acquisition"]),
            "Current source/base/manifest/acquisition differs")
    require(intake["target_modules"] == APPLICATION_MODULES
            and intake["requested_full_audits"] == APPLICATION_AUDITS
            and intake["explicit_argument_counts"] == APPLICATION_EXPLICIT_ARGUMENT_COUNTS
            and intake["full_public_types"] == APPLICATION_PUBLIC_TYPES
            and intake["full_result_types"] == APPLICATION_RESULT_TYPES,
            "Current complete native5 type/audit scope differs")
    require(intake["original_authority"] == authority["summary"]
            and intake["accepted_module_keys"] == authority["keys"] == APPLICATION_ACCEPTED_KEYS
            and intake["installed_original_product_records"] == {
                name: record(data) for name, data in authority["products"].items()}
            and intake["genuine_original257_ledger"] == record(authority["ledger_raw"])
            and intake["retained_native2_keys"] == NATIVE2_RETAINED_KEYS
            and intake["foundation_key_present_in_genuine_ledger"] is False,
            "Current intake differs from newly authenticated full retained authority")
    install = {**authority["products"], LEDGER: authority["ledger_raw"]}
    require(set(intake["destinations"]) == set(install) and len(install) == 29,
            "Original installation scope differs")
    for name, data in install.items():
        row = intake["destinations"][name]
        require(set(row) == {"record", "newly_installed"}
                and row["record"] == record(data) and type(row["newly_installed"]) is bool,
                "An original destination record differs")
    require(intake["fresh_products_absent"] == APPLICATION_FRESH_PRODUCT_PATHS
            and intake["retained_modules"] == 4 and intake["retained_products"] == 28
            and intake["installed_files_including_ledger"] == 29
            and intake["accepted_input_compilations"] == intake["accepted_input_replays"]
                == intake["ledger_entries_synthesized"] == intake["source_overwrites"]
                == intake["historical_controller_calls"] == 0
            and intake["compiler_version_observation"] == COMPILER_VERSION
            and intake["compiler_observation_record"] == compiler["before-installation"]
            and 0 <= intake["elapsed_seconds"] <= 300, "Intake scope/limits differ")
    require(set(intake["installed_dependency_fingerprints"]) == set(authority["products"])
            and len(intake["installed_dependency_fingerprints"]) == 28,
            "Original267 before28 inventory differs")
    for name, value in authority["products"].items():
        a.validate_historical_fingerprint(intake["installed_dependency_fingerprints"][name], value, name)
    require({m: h.module_key(root, m) for m in APPLICATION_ACCEPTED_MODULES} == APPLICATION_ACCEPTED_KEYS,
            "An accepted SAME-object key changed")
    for name, data in authority["products"].items():
        require(regular_bytes(root, name) == data, "An original product changed: " + name)
    expected_preparation = {
        "schema": "p196-native5-preparation-v1",
        "status": "COMPLETE_28_PRODUCT_RESTORATION_WITH_GENUINE257_LEDGER",
        "source_commit": SPEC["parent"]["source_commit"], "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "accepted_input_compilations": 0,
        "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
        "source_overwrites": 0, "acceptance_claimed": False,
        "original_authority": authority["summary"], "acquisition": intake["acquisition"],
        "protected_sources": intake["protected_sources"],
        "install_records": {name: record(data) for name, data in install.items()},
        "fresh_products_absent": list(APPLICATION_FRESH_PRODUCT_PATHS),
        "intake": record(raw), "elapsed_seconds": intake["elapsed_seconds"],
    }
    preparation_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-preparation.json")
    require(parse_json(preparation_raw, "Complete current preparation") == expected_preparation,
            "Current preparation differs from its full measured installation")
    require(h.protect_sources(view) == intake["protected_sources"],
            "Original267 complete protected source/control inventory differs")
    return raw, intake


def historical_canonical(view, manifest, parent, historical_final):
    root, tmp = view, view
    report_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.json")
    log_raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-verification.log")
    report = parse_json(report_raw, "Current native5 canonical report")
    a.old_a._complete_report(report, "Current native5")
    require(report["schema"] == 1 and report["status"] == "passed" and report["errors"] == []
            and report["source_commit"] == SPEC["parent"]["source_commit"]
            and report["base"] == manifest["base_commit"] and report["mode"] == "changed"
            and report["toolchain"] == TOOLCHAIN
            and report["compiler_version"] == COMPILER_VERSION,
            "Current canonical source/base/compiler identity differs")
    require(report["requested_build_modules"] == sorted(APPLICATION_MODULES)
            and report["requested_audit_projects"] == [APPLICATION_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 5
            and report["phases"]["build"]["returncode"] == 0
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 5
            and report["kernel_replay_batch_size"] == 1,
            "Exact5-build/5-source-audit canonical scope differs")
    require(all(report["phases"][phase]["status"] == "passed"
                for phase in ("rules", "build", "kernel_replay", "axioms"))
            and report["phases"]["rules"]["errors"] == []
            and report["phases"]["axioms"]["errors"] == [],
            "A canonical phase is incomplete")
    require(report["verification_script_sha256"] ==
                hashlib.sha256(regular_bytes(root, "tools/verify.py")).hexdigest()
            and report["verification_support_sha256"] == {
                "lean_source.py": hashlib.sha256(regular_bytes(root, "tools/lean_source.py")).hexdigest()},
            "Canonical engine/parser bytes differ")
    require(report["allowed_axioms"] == sorted(AXIOMS), "Canonical axiom allowance changed")
    source_hashes = report["source_modules_sha256"]
    for module in [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES]:
        source = regular_bytes(root, source_path(module))
        require(source_hashes[module] == hashlib.sha256(source).hexdigest(),
                "Canonical report source binding differs: " + module)
    expected_tree = hashlib.sha256(json.dumps({
        "modules": source_hashes, "registry": report["registry_sha256"], "toolchain": report["toolchain"]
    }, sort_keys=True).encode()).hexdigest()
    require(report["source_tree_sha256"] == expected_tree, "Canonical source-tree record is inconsistent")
    keys = {m: h.module_key(root, m) for m in APPLICATION_MODULES}
    replay = report["phases"]["kernel_replay"]
    require(replay["status"] == "passed" and replay["errors"] == []
            and replay["module_count"] == replay["requested_replay_count"] == 5
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["batch_size"] == 1 and replay["accepted_module_keys"] == keys,
            "Exact five FIRST SAME-object replay keys were not accepted")
    require(set(report["endpoint_audits"]) == {APPLICATION_PROJECT},
            "An extra project audit is being claimed")
    audit = report["endpoint_audits"][APPLICATION_PROJECT]
    require(audit["requested"] == APPLICATION_AUDITS
            and set(audit["observed_axioms"]) == set(APPLICATION_AUDITS)
            and all(isinstance(value, list) and set(value) <= AXIOMS
                    for value in audit["observed_axioms"].values()),
            "The complete five source endpoints or their axioms differ")
    ledger_raw = regular_bytes(root, LEDGER)
    ledger = parse_json(ledger_raw, "Genuine parent ledger plus current FIRST keys")
    require(not set(parent["ledger"]) & set(APPLICATION_MODULES)
            and ledger == {**parent["ledger"], **keys},
            "Current ledger is not exactly current257 plus five actual FIRST keys")
    require(FOUNDATION not in parent["ledger"] and FOUNDATION not in ledger,
            "The absent accepted Foundation key was synthesized")
    require(all(ledger.get(module) == key for module, key in NATIVE2_RETAINED_KEYS.items())
            and ledger.get(CLOCK) == CLOCK_KEY,
            "The genuine current257 native2/Clock accepted keys were lost")
    text = log_raw.decode("utf-8", errors="strict")
    compiled_lines = [line for line in text.splitlines() if "Built " in line or "Building " in line]
    def mentions(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line) is not None
    unexpected = [line for line in compiled_lines
                  if any(mentions(line, m) for m in APPLICATION_ACCEPTED_MODULES)]
    require(unexpected == [], "An accepted old source was compiled")
    require("ALL CHECKS PASSED" in text
            and "[kernel replay] 5 module(s); 0 unchanged since lean4checker last accepted them; 5 to re-check" in text,
            "Current canonical completion/FIRST log is missing")
    final = historical_final
    wanted = {name for module in [*APPLICATION_ACCEPTED_MODULES, *APPLICATION_MODULES]
              for name in build_paths(module)}
    require(set(final) == wanted and len(final) == 63,
            "The original canonical final63 product inventory is incomplete")
    for name, pin in final.items():
        a.validate_historical_fingerprint(pin, regular_bytes(view, name), name)
    return {
        "report_raw": report_raw, "report": report, "log_raw": log_raw, "audit": audit,
        "keys": keys, "ledger_raw": ledger_raw, "ledger": ledger, "final_fingerprints": final,
        "unexpected_original_compilations": unexpected,
        "observed_new_compilation_modules": [
            m for m in APPLICATION_MODULES if any(mentions(line, m) for line in compiled_lines)],
        "build_authority": "ALL35_FRESH_PRODUCTS_ABSENT_BEFORE_AND_PRESENT_AFTER_SUCCESSFUL_CANONICAL_BUILD",
        "displayed_build_log_may_be_truncated": True,
    }


def historical_full_imported(view, canonical):
    root, tmp = view, view
    raw = regular_bytes(tmp, APPLICATION_RUNTIME + "-full-imported-audits.json")
    receipt = parse_json(raw, "All five full imported statements")
    require(receipt["schema"] == "p196-two-eleven-three-four-native5-full-imported-audits-v1"
            and receipt["status"] == "ALL_FIVE_FULL_IMPORTED_EXAMPLES_PASSED"
            and receipt["source_commit"] == SPEC["parent"]["source_commit"]
            and receipt["inputs"] == APPLICATION_IMPORTED_AUDIT_INPUTS
            and receipt["full_example_count"] == 5
            and receipt["accepted_input_compilations"] == receipt["kernel_replay_invocations"] == 0,
            "Full imported statement receipt scope/status differs")
    before, after = (receipt["all63_product_fingerprints_before"],
                     receipt["all63_product_fingerprints_after"])
    require(before == after == canonical["final_fingerprints"] and len(after) == 63,
            "A current63 product byte/stat fingerprint changed across full imported examples")
    require(receipt["ledger_before"] == receipt["ledger_after"] == record(canonical["ledger_raw"]),
            "Full imported examples changed the genuine canonical ledger")
    rows = receipt["results"]
    require(len(rows) == 5, "Five complete imported files required")
    work = tmp / (APPLICATION_RUNTIME + "-full-imported-audits")
    wanted = {name for i in range(5) for name in ("Audit" + str(i) + ".lean", "Audit" + str(i) + ".log")}
    require(work.is_dir() and not work.is_symlink()
            and {path.name for path in work.iterdir()} == wanted,
            "Imported work directory has missing or extra output files")
    for ordinal, (row, expected) in enumerate(zip(rows, APPLICATION_IMPORTED_AUDIT_INPUTS, strict=True)):
        source = regular_bytes(root, expected["path"])
        log = regular_bytes(work, "Audit" + str(ordinal) + ".log")
        require(regular_bytes(work, "Audit" + str(ordinal) + ".lean") == source
                and row["module"] == expected["module"] and row["source"] == record(source)
                and row["source_git_blob"] == expected["git_blob"]
                and row["endpoints"] == expected["endpoints"]
                and row["explicit_arguments"] == expected["explicit_arguments"]
                and row["command"] == ["lake", "env", "lean", str(Path(SPEC["historical"]["original_runner_temp"]) /
                    (APPLICATION_RUNTIME + "-full-imported-audits") / ("Audit" + str(ordinal) + ".lean"))]
                and row["returncode"] == 0 and row["timeout"] is False
                and 0 <= row["elapsed_seconds"] <= 900 and row["log"] == record(log),
                "Full imported command/source/result differs: " + expected["module"])
        cleanup = row["cleanup"]
        require(cleanup["parent_reaped"] is True and cleanup["group_absent"] is True
                and cleanup["output_pipe_complete"] is True
                and not cleanup.get("unexpected_residual_group", False),
                "An imported audit retained an owned child process")
        require(type(cleanup["pid"]) is int and cleanup["pid"] > 0
                and cleanup["pgid"] == cleanup["pid"], "Invalid imported process ownership record")
    return raw, receipt


def reconstruct_original_receipts(view, authority, intake_raw, intake, canonical, full_raw,
                                  manifest_raw, manifest, compiler_captures):
    """Complete original267 constructors, with only the source epoch rebound explicitly."""
    root = view
    AFTER_SCHEMA = h.AFTER_SCHEMA
    ACCEPTANCE_SCHEMA = h.ACCEPTANCE_SCHEMA
    old_after = {name: canonical["final_fingerprints"][name]
                 for name in intake["installed_dependency_fingerprints"]}
    require(old_after == intake["installed_dependency_fingerprints"] and len(old_after) == 28,
            "Original267 retained28 changed during its original native/imported epoch")
    after_pin = record(regular_bytes(view, APPLICATION_RUNTIME + "-after.json"))
    after = {
        "schema": AFTER_SCHEMA, "status": "ALL28_RETAINED_PRODUCTS_PRESERVED_FINAL63_VERIFIED",
        "compiler_observations": compiler_captures,
        "source_commit": SPEC["parent"]["source_commit"], "base_commit": manifest["base_commit"],
        "manifest": record(manifest_raw), "intake": record(intake_raw),
        "original_authority": authority["summary"], "archive": intake["acquisition"]["archive"],
        "complete_parent_archive_present_and_authenticated": True,
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "separate_capsule_acquisitions": 0,
        "genuine_original257_ledger": record(authority["ledger_raw"]),
        "current_ledger": record(canonical["ledger_raw"]),
        "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
        "foundation_key_present_in_current_ledger": False,
        "new_module_keys": canonical["keys"],
        "all28_product_fingerprints_before": intake["installed_dependency_fingerprints"],
        "all28_product_fingerprints_after": old_after,
        "all63_product_fingerprints_after": canonical["final_fingerprints"],
        "protected_sources": intake["protected_sources"],
        "canonical_report": record(canonical["report_raw"]),
        "canonical_log": record(canonical["log_raw"]),
        "full_imported_audits": record(full_raw),
        "unexpected_original_compilations": canonical["unexpected_original_compilations"],
        "observed_new_compilation_modules": canonical["observed_new_compilation_modules"],
        "build_authority": canonical["build_authority"],
        "displayed_build_log_may_be_truncated": True,
        "retained_modules": 4, "retained_products": 28, "final_products": 63,
        "new_builds": 5, "new_first_replays": 5, "full_source_endpoints": 5,
        "full_imported_examples": 5, "explicit_arguments": 59,
        "accepted_input_compilations": 0, "accepted_input_replays": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0,
    }

    result = {
        "schema": ACCEPTANCE_SCHEMA, "status": "FIVE_FIRST_AND_FIVE_FULL_STATEMENTS_ACCEPTED",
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
        "original_authority": authority["summary"],
        "retained_accepted_keys": authority["keys"],
        "genuine_original257_ledger": record(authority["ledger_raw"]),
        "current_ledger": record(canonical["ledger_raw"]),
        "retained_native2_keys": copy.deepcopy(NATIVE2_RETAINED_KEYS),
        "foundation_key_present_in_current_ledger": False,
        "fresh_product_records": {name: record(regular_bytes(root, name))
                                  for name in APPLICATION_FRESH_PRODUCT_PATHS},
        "all63_product_fingerprints": canonical["final_fingerprints"],
        "all28_old_bytes_and_stat_fingerprints_unchanged": True,
        "all63_unchanged_across_full_imported_examples": True,
        "new_builds": 5, "first_same_object_replays": 5,
        "full_source_audits": 5, "full_imported_examples": 5, "explicit_arguments": 59,
        "old_source_compilations": 0, "old_kernel_replays": 0, "synthetic_ledger_entries": 0,
        "archive": intake["acquisition"]["archive"],
        "complete_parent_archive_present_and_authenticated": True,
        "complete_parent_archive_retention_required_in_artifact": True,
        "old_original_provider_acquisitions": 0, "current_parent_acquisitions": 1,
        "separate_capsule_acquisitions": 0,
        "evidence_scope": (
            "One complete original263 archive retains exact inner257 and all historical originals. "
            "No failed263 product is admitted. Every original257 raw receipt is authenticated "
            "and its full acceptance/after constructors are reproduced. Seven additional Clock "
            "products are admitted from the exact nested239 raw member, key, source and "
            "full-imported authorities. Historical statistics remain historical; the current "
            "28-product installation receives a fresh measured byte/stat epoch. The untouched "
            "10474-byte current257 ledger retains both actual native2 FIRST keys and the Clock "
            "key, then gains exactly five actual current FIRST keys. Foundation's absent ledger "
            "entry remains absent. No old provider acquisition, accepted proof rebuild/replay, "
            "or synthetic key is permitted."),
        "mathematical_scope": (
            "Five unchanged supplied-row and actual-orbit modules prove their complete five "
            "conditional statements with all59 explicit arguments retained. The current gate "
            "does not assert a general P196 resolution or realization of a local control."),
    }

    require(parse_json(regular_bytes(view, APPLICATION_RUNTIME + "-after.json"),
                       "Original267 complete after receipt") == after,
            "Complete original267 after constructor differs")
    require(parse_json(regular_bytes(view, APPLICATION_RUNTIME + "-acceptance.json"),
                       "Original267 complete acceptance") == result,
            "Complete original267 acceptance constructor differs")
    return after, result



def read_five_two_members(foundation, remaining, materialize=False):
    """Read exactly seven products, their same source and original239 owner."""
    path = a.runtime_paths()["retained251_zip_name"]
    outer_raw = foundation["selected_data"]["authority/carrier-binding.json"]
    old_raw = foundation["selected_data"]["authority/original239-binding.json"]
    outer, old = a.old_a.validate_bindings(outer_raw, old_raw)
    names = [pin["path"] for pin in n.FIVE_TWO_PRODUCTS] + [
        n.FIVE_TWO_SOURCE["path"], n.FIVE_TWO_OWNER["path"]]
    require(len(names) == len(set(names)) == 9, "FiveTwoG raw member scope changed")
    pins = {}
    for name in names:
        pin = old["files"][name]
        require(a.old_a._identity_pin(pin, name) == a.old_a._identity_pin(
                    outer["files"][SPEC["five_two"]["original239_prefix"] + name], name)
                and 0 <= pin["bytes"] <= 32 * 1024 * 1024,
                "FiveTwoG member differs between complete251 and nested239")
        pins[name] = pin
    require(sum(pin["bytes"] for pin in pins.values()) == 175248,
            "Exact FiveTwoG source/owner/seven-product byte scope changed")
    before = path.lstat()
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    data = {}
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "251 changed before FiveTwoG read")
        with os.fdopen(fd, "rb", closefd=False) as stream, zipfile.ZipFile(stream, "r") as z:
            members = a.zip_members(z, 22994, remaining)
            require(set(members) == set(outer["files"]) | {"artifact-bindings.json"},
                    "Complete251 inventory changed before FiveTwoG selection")
            for name, pin in outer["files"].items():
                require(members[name].file_size == pin["bytes"], "251 bound member length changed")
            for name in names:
                data[name] = a.read_small_member(
                    z, members, SPEC["five_two"]["original239_prefix"] + name, pins[name], remaining)
        require(c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before), "251 changed during FiveTwoG read")
    finally:
        os.close(fd)
    view = runtime_paths()["five_two_view"]
    if materialize:
        require(not view.exists() and not view.is_symlink(), "FiveTwoG selected view already exists")
        view.mkdir()
        for name, raw in data.items():
            f._owned_file_write(view, name, raw)
    else:
        require(view.is_dir() and not view.is_symlink(), "FiveTwoG selected view is absent")
        for name, raw in data.items():
            require(regular_bytes(view, name, len(raw)) == raw, "FiveTwoG selected raw view differs")
    actual = set()
    for item in view.rglob("*"):
        require(not item.is_symlink(), "FiveTwoG raw view is redirected")
        if item.is_file():
            actual.add(item.relative_to(view).as_posix())
        else:
            require(item.is_dir(), "Special FiveTwoG selected entry")
    require(actual == set(names), "FiveTwoG view contains an extra or missing file")
    return data


def authenticate_five_two(root, data, foundation, parent):
    raw = data[n.FIVE_TWO_SOURCE["path"]]
    c.check_record(raw, n.FIVE_TWO_SOURCE, "Accepted FiveTwoG source")
    require(raw == regular_bytes(root, n.FIVE_TWO_SOURCE["path"])
            and re.findall(r"^import\s+([A-Za-z0-9_.]+)\s*$",
                           raw.decode("utf-8"), re.MULTILINE) == [n.FOUNDATION],
            "FiveTwoG actual source/import differs")
    owner_raw = data[n.FIVE_TWO_OWNER["path"]]
    require(git_blob(owner_raw) == n.FIVE_TWO_OWNER["git_blob"]
            and owner_raw == regular_bytes(root, n.FIVE_TWO_OWNER["path"]),
            "FiveTwoG original/current owner differs")
    project = parse_json(owner_raw, "Original239 FiveTwoG owner")[n.FIVE_TWO_OWNER["project"]]
    endpoint = n.FIVE_TWO + ".growing_five_two_impossible"
    require(n.FIVE_TWO in project["modules"] and n.FIVE_TWO in project["roots"]
            and endpoint in project["endpoints"] and project["endpoint_modules"][endpoint] == n.FIVE_TWO,
            "FiveTwoG exact public endpoint ownership changed")
    products = {pin["path"]: data[pin["path"]] for pin in n.FIVE_TWO_PRODUCTS}
    for pin in n.FIVE_TWO_PRODUCTS:
        c.check_record(products[pin["path"]], pin, pin["path"])
    require(len(products) == 7 and sum(map(len, products.values())) == 165282,
            "Exact FiveTwoG seven-product scope differs")
    stem = "lean/.lake/build/lib/lean/" + n.FIVE_TWO.replace(".", "/")
    key = hashlib.sha256(n.TOOLCHAIN.encode("utf-8") + products[stem + ".olean"]
                         + products[stem + ".trace"]).hexdigest()
    require(key == n.FIVE_TWO_KEY and foundation["ledger"].get(n.FIVE_TWO) == key
            and parent["ledger"].get(n.FIVE_TWO) == key,
            "FiveTwoG key must already exist in both genuine239 and current267 raw ledgers")
    context = parse_json(foundation["selected_data"]["authority/original239-verification.json"],
                         "Original239 retained FiveTwoG source context")
    replay = a.old_a._complete_report(context, "Original239 FiveTwoG context")
    require(context["source_modules_sha256"].get(n.FIVE_TWO) == n.FIVE_TWO_SOURCE["sha256"]
            and n.FIVE_TWO not in replay["accepted_module_keys"],
            "FiveTwoG source binding differs or a historical reuse is mislabeled as a239 FIRST")
    full = parse_json(foundation["selected_data"]["authority/original239-full-imported-audits.json"],
                      "Original239 preserved FiveTwoG products")
    require(full["status"] == "ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"
            and full["full_example_count"] == 29
            and full["ledger_before"] == full["ledger_after"]
            and a.old_a._identity_pin(full["ledger_before"], "Original239 FiveTwoG ledger preservation")
                == a.old_a._identity_pin(record(foundation["ledger_raw"]),
                                         "Genuine original239 FiveTwoG raw ledger"),
            "Original239 full preservation or genuine ledger identity differs")
    before, after = full["all441_product_fingerprints_before"], full["all441_product_fingerprints_after"]
    require(len(before) == len(after) == 441 and set(before) == set(after),
            "Original239441-product inventory differs")
    preserved = {}
    for name, value in products.items():
        require(before[name] == after[name], "FiveTwoG changed in its original239 audit epoch")
        preserved[name] = a.validate_historical_fingerprint(before[name], value, name)
    # The same Foundation bytes underlie the selected historical trace and current parent.
    for pin in n.FOUNDATION_PRODUCTS:
        name = pin["path"]
        require(parent["products"][name] == foundation["products"][name],
                "Current267 and original239 Foundation product differs")
        c.check_record(parent["products"][name], pin, "Same Foundation product")
    require(foundation["key"] == n.FOUNDATION_KEY
            and regular_bytes(root, "lean/lean-toolchain") ==
                foundation["selected_data"]["lean/lean-toolchain"]
            and foundation["selected_data"]["lean/lean-toolchain"].decode("utf-8").strip() == n.TOOLCHAIN,
            "FiveTwoG Foundation/toolchain compatibility differs")
    return {"products": products, "key": key,
            "authority": {"scope": "EXISTING_ACCEPTED_FIVE_TWO_GROWTH_FROM_NESTED239",
                "source": record(raw), "owner": record(owner_raw), "key": key,
                "original239_ledger_entry": key, "actual267_ledger_entry": key,
                "actual267_genuine_ledger": record(parent["ledger_raw"]),
                "original239_seven_preserved_fingerprints": preserved,
                "same_foundation_key": n.FOUNDATION_KEY,
                "same_foundation_product_records": {
                    name: record(value) for name, value in foundation["products"].items()},
                "raw_member_records": {name: record(value) for name, value in data.items()},
                "historical_stats_are_not_current_installation_stats": True,
                "new_original239_first_claimed": False,
                "accepted_compilations": 0, "accepted_replays": 0, "synthetic_ledger_entries": 0}}


def prepare_raw_views(root, archive, remaining):
    """DATA-only local views; no acceptance receipt authorizes installation."""
    outer = inspect_carrier(archive, remaining, materialize=True)
    local = a.prepare_current_raw_views(root, a.current_carrier_paths()["zip_name"], remaining)
    require(local["outer263"]["archive"] == outer["transport"]["retained_original263_archive"],
            "Old local263 view is detached from the actual267 carrier")
    foundation = a.old_a.authenticate_foundation(root, a.runtime_paths()["foundation_view_name"])
    selected = read_five_two_members(foundation, remaining, materialize=True)
    return {"schema": "p196-exact-nine-original267-raw-selection-v1",
            "status": "COMPLETE267_AND_RETAINED263_257_255_251_239_VIEWS_AUTHENTICATED",
            "source_commit": os.environ["GITHUB_SHA"], "parent": SPEC["parent"],
            "outer267": outer["transport"], "outer263": local["outer263"],
            "outer257": local["outer257"], "retained255": local["retained255"],
            "foundation_raw_records": foundation["records"],
            "foundation_binding_derived_records": foundation["resolved_member_records"],
            "clock_raw_records": local["clock_raw_records"],
            "five_two_raw_records": {name: record(raw) for name, raw in selected.items()},
            "current_parent_acquisitions": 1, "old_provider_acquisitions": 0,
            "separate_capsule_acquisitions": 0, "accepted_input_compilations": 0,
            "accepted_input_replays": 0, "ledger_entries_synthesized": 0,
            "acceptance_claimed": False}


def authenticate_original267(root, outer, old):
    view = outer["view"]
    require(old["outer263"]["archive"] == outer["transport"]["retained_original263_archive"],
            "Original267 prior authority is detached from its retained263 member")
    for name, pin in SPEC["historical"]["helper_pins"].items():
        require(git_blob(regular_bytes(view, name)) == pin, "Original267 helper bytes differ")
    require(git_blob(regular_bytes(view, SPEC["historical"]["workflow_path"])) ==
                SPEC["historical"]["workflow_git_blob"], "Original267 workflow changed")
    for name, pin in SPEC["historical"]["raw_known_records"].items():
        c.check_record(regular_bytes(view, name, pin["bytes"]), pin, "Pinned complete267 raw record")
    manifest_raw = regular_bytes(view, APPLICATION_PACKET + "/candidate-inputs.json")
    manifest = parse_json(manifest_raw, "Original267 complete bound manifest")
    require(manifest == h.expected_manifest(SPEC["historical"]["core_git_blob"],
                                           SPEC["parent"]["base_commit"]),
            "Complete original267 manifest differs from its unchanged controller")
    for module, pin in SPEC["historical"]["all_sources"].items():
        name = source_path(module)
        raw = regular_bytes(view, name)
        c.check_record(raw, pin, "Original267 accepted source")
        require(raw == regular_bytes(root, name), "Current accepted source differs from actual267")
    for owner in [*t.APPLICATION_OWNER_PINS, {
            "path": "lean/registry.d/" + t.APPLICATION_PROJECT + ".json",
            "git_blob": t.REGISTRY_BLOB, "project": t.APPLICATION_PROJECT,
            "modules": t.APPLICATION_MODULES, "central": False}]:
        raw = regular_bytes(view, owner["path"])
        require(git_blob(raw) == owner["git_blob"] and raw == regular_bytes(root, owner["path"]),
                "Original267/current accepted owner differs")
        parsed = parse_json(raw, "Original267 accepted registry")
        entry = parsed["projects"][owner["project"]] if owner["central"] else parsed[owner["project"]]
        require(set(owner["modules"]) <= set(entry["modules"])
                and set(owner["modules"]) <= set(entry["roots"]), "Original267 accepted roots changed")
    require(regular_bytes(view, "lean/lean-toolchain") == regular_bytes(root, "lean/lean-toolchain")
            and regular_bytes(view, "lean/lean-toolchain").decode("utf-8").strip() == TOOLCHAIN,
            "Original267/current toolchain differs")
    compiler = historical_compiler_records(view)
    intake_raw, intake = historical_intake(view, manifest_raw, manifest, old, compiler)
    full = parse_json(regular_bytes(view, APPLICATION_RUNTIME + "-full-imported-audits.json"),
                      "Complete original267 imported epoch")
    canonical = historical_canonical(view, manifest, old, full["all63_product_fingerprints_after"])
    full_raw, full = historical_full_imported(view, canonical)
    after, accepted = reconstruct_original_receipts(
        view, old, intake_raw, intake, canonical, full_raw, manifest_raw, manifest, compiler)
    require(canonical["keys"] == SPEC["historical"]["new_module_keys"]
            and record(canonical["ledger_raw"]) == n.ORIGINAL267_LEDGER,
            "Actual267 FIRST keys or11217-byte genuine ledger differ")
    products = {name: regular_bytes(view, name) for module in n.ORIGINAL267_MODULES
                for name in build_paths(module)}
    keys = {module: h.module_key(view, module) for module in n.ORIGINAL267_MODULES}
    require(len(products) == 63 and keys == SPEC["historical"]["accepted_module_keys"]
            and n.FOUNDATION not in canonical["ledger"]
            and all(canonical["ledger"].get(module) == key
                    for module, key in keys.items() if module != n.FOUNDATION),
            "Nine actual accepted SAME-object keys or genuine ledger entries differ")
    for name, value in old["products"].items():
        require(products[name] == value, "Original267 retained old product differs")
    for name, value in old["clock_records"].items():
        require(record(regular_bytes(view, "selected-clock/" + name)) == value,
                "Original267 selected Clock bytes differ from fresh historical validation")
    for name, value in old["foundation_records"].items():
        require(record(regular_bytes(view, "selected-foundation/" + name)) == value,
                "Original267 selected Foundation bytes differ from fresh historical validation")
    return {"products": products, "keys": keys, "ledger_raw": canonical["ledger_raw"],
            "ledger": canonical["ledger"], "authority": {
                "scope": "COMPLETE_ACTUAL267_NINE_ACCEPTED_MODULES_63_PRODUCTS",
                "source_commit": SPEC["parent"]["source_commit"],
                "run_id": SPEC["parent"]["run_id"], "job_id": SPEC["parent"]["job_id"],
                "manifest": record(manifest_raw), "intake": record(intake_raw),
                "after": record(regular_bytes(view, APPLICATION_RUNTIME + "-after.json")),
                "acceptance": record(regular_bytes(view, APPLICATION_RUNTIME + "-acceptance.json")),
                "canonical_report": record(canonical["report_raw"]),
                "canonical_log": record(canonical["log_raw"]), "full_imported": record(full_raw),
                "compiler_observations": compiler, "accepted_module_keys": keys,
                "genuine_current267_ledger": record(canonical["ledger_raw"]),
                "original267_full_after_constructor_equal": True,
                "original267_full_acceptance_constructor_equal": True,
                "original28_product_epoch_preserved": True, "original63_product_epoch_preserved": True,
                "original63_fingerprints": canonical["final_fingerprints"],
                "historical_stats_are_not_current_installation_stats": True,
                "prior_original_authority": old["summary"],
                "accepted_compilations": 0, "accepted_replays": 0, "synthetic_ledger_entries": 0}}


def authenticate_inputs(root, remaining):
    """Only this complete fresh live invocation can authorize the70-file restoration."""
    require_spec()
    root = Path(root).resolve(strict=True)
    outer = inspect_carrier(runtime_paths()["zip_name"], remaining, materialize=False)
    old = a.authenticate_current_inputs(root, remaining)
    a.require_live_authority(old)
    parent = authenticate_original267(root, outer, old)
    foundation = a.old_a.authenticate_foundation(root, a.runtime_paths()["foundation_view_name"])
    data = read_five_two_members(foundation, remaining, materialize=False)
    growth = authenticate_five_two(root, data, foundation, parent)
    require(not set(parent["products"]) & set(growth["products"]), "Accepted product scopes overlap")
    products = {**parent["products"], **growth["products"]}
    keys = {**parent["keys"], n.FIVE_TWO: growth["key"]}
    require(set(products) == set(n.APPLICATION_RETAINED_PRODUCT_PATHS) and len(products) == 70
            and keys == n.APPLICATION_ACCEPTED_KEYS and len(keys) == 10,
            "Exact ten accepted modules/seventy products differ")
    require(not set(parent["ledger"]) & set(n.APPLICATION_MODULES)
            and parent["ledger"].get(n.FIVE_TWO) == n.FIVE_TWO_KEY
            and n.FOUNDATION not in parent["ledger"],
            "Fresh-key absence, existing FiveTwoG key, or Foundation absence differs")
    remaining()
    summary = {"scope": "ACTUAL267_63_PLUS_EXISTING_NESTED239_FIVE_TWO7",
               "original267": parent["authority"], "five_two": growth["authority"],
               "outer267": outer["transport"], "accepted_module_keys": keys,
               "genuine_current267_ledger": record(parent["ledger_raw"]),
               "retained_product_records": {name: record(raw) for name, raw in products.items()},
               "retained_modules": 10, "retained_products": 70,
               "accepted_compilations": 0, "accepted_replays": 0, "synthetic_ledger_entries": 0}
    return {"_live_authority": _LIVE_AUTHORITY, "products": products, "keys": keys,
            "ledger_raw": parent["ledger_raw"], "ledger": parent["ledger"], "summary": summary,
            "outer267": outer["transport"], "outer263": old["outer263"],
            "outer257": old["outer257"], "retained255": old["retained255"],
            "foundation_records": old["foundation_records"],
            "foundation_resolved_records": old["foundation_resolved_records"],
            "clock_records": old["clock_records"],
            "five_two_records": {name: record(raw) for name, raw in data.items()}}


def require_live_authority(authority):
    require(isinstance(authority, dict) and authority.get("_live_authority") is _LIVE_AUTHORITY
            and set(authority["products"]) == set(n.APPLICATION_RETAINED_PRODUCT_PATHS)
            and len(authority["products"]) == 70 and authority["keys"] == n.APPLICATION_ACCEPTED_KEYS
            and record(authority["ledger_raw"]) == n.ORIGINAL267_LEDGER
            and authority["ledger"].get(n.FIVE_TWO) == n.FIVE_TWO_KEY,
            "Only the complete current live267 plus nested FiveTwoG authority may install")
    return authority


if __name__ == "__main__":
    raise RuntimeError("Read-only original267 authority; use the pinned exact-nine host")
