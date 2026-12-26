#!/usr/bin/env python3
"""Authenticate DATA226 and its exact220/213/194 lineage once before restoration.

This module installs nothing, runs no compiler, and creates no ledger key.
A live validated context supplies the current restorer. Later receipt checks
only recheck work already done and independently recompute current identities.
"""
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re

SPEC_PIN = "a6db82ad66c418d3b6fb3e939420161c1c5c8329"
_PACKET = Path(__file__).resolve(strict=True).parent
_spec_raw = (_PACKET / "original226-carrier-spec.json").read_bytes()
if hashlib.sha1(b"blob " + str(len(_spec_raw)).encode() + b"\0" + _spec_raw).hexdigest() != SPEC_PIN:
    raise RuntimeError("Original226/220 authority specification changed")
SPEC = json.loads(_spec_raw)
SPEC220 = {
    "packet": SPEC["historical_packet"], "runtime": SPEC["historical_runtime"],
    "source_commit": SPEC["original220"]["source_commit"],
    "base_commit": SPEC["original220"]["base_commit"],
    "fixed_files": SPEC["fixed220"],
    "source_blobs": {row["module"]: row["git_blob"] for row in SPEC["sources"]},
}
SELECTED = [row["module"] for row in SPEC["retained_product_sets"]]
PRODUCT_PINS = {name: pin for row in SPEC["retained_product_sets"]
                for name, pin in row["products"].items()}

def full_record(raw, c):
    return {**c.record(raw), "computed_git_blob": c.git_blob(raw)}

def require_current(c):
    c.require(c.__name__ != "__main__"
              and c.git_blob(Path(c.__file__).read_bytes()) == SPEC["current_core_git_blob"]
              and Path(c.__file__).resolve(strict=True).parent == _PACKET
              and c.APPLICATION_PACKET == SPEC["packet"]
              and c.APPLICATION_RUNTIME == SPEC["runtime"],
              "Current post220 wrapper identity or route differs")
    c._checked_local_helpers()
    c.require(c._LOCAL_HELPERS["targets"] == ("target_constants.py", SPEC["current_targets_git_blob"])
              and c.APPLICATION_BLOBS == SPEC220["source_blobs"]
              and len(c.APPLICATION_MODULES) == 13 and len(c.APPLICATION_AUDITS) == 20
              and sum(c.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 373
              and len(c.APPLICATION_ACCEPTED_MODULES) == 38
              and len(c.APPLICATION_IMPORTED_MODULES) == 29
              and len(c.APPLICATION_OWNER_PINS) == 23
              and len(SELECTED) == 5 and len(PRODUCT_PINS) == 35,
              "Current immutable source/API/custody scope differs")
    c.require_application_target_pins()

def load_historical(directory, filename, c):
    """Import only exact ordinary archived helpers; never their original main."""
    name = SPEC["historical_packet"] + "/" + filename
    raw = c.regular_bytes(directory, name)
    c.require(c.git_blob(raw) == SPEC["historical_helpers"][filename],
              "Historical220 helper changed: " + filename)
    if filename == "restore_inputs.py":
        for helper, pin in {
            "authority_centralone_restore.py": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
            "authority_actual1359_restore.py": "d42e22c4810cc75ebe89d204e182019a331dafa9",
            "admit_actual1359.py": "41abf702088991b589464ce82e07d11343171f6d",
            "target_constants.py": SPEC["historical_helpers"]["target_constants.py"],
        }.items():
            c.require(c.git_blob(c.regular_bytes(directory, SPEC["historical_packet"] + "/" + helper)) == pin,
                      "Historical220 local authority changed")
    if filename == "validate_carrier213.py":
        c.require(c.git_blob(c.regular_bytes(directory, SPEC["historical_packet"] + "/original213-carrier-spec.json"))
                  == SPEC["historical_helpers"]["original213-carrier-spec.json"],
                  "Historical213 carrier specification changed")
    path = c.safe_path(directory, name)
    loader = importlib.util.spec_from_file_location(
        "post220_immutable_" + filename.replace(".", "_"), path)
    c.require(loader is not None and loader.loader is not None, "Historical loader unavailable")
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    c.require(module.__name__ != "__main__", "Historical main execution forbidden")
    return module

def read_bound(directory, files, name, c):
    c.require(name in files, "Required original member is absent: " + name)
    raw = c.regular_bytes(directory, name)
    c.check_record(raw, files[name], "Bound original member: " + name)
    return raw

def stream_member(directory, name, identity, c):
    c.require(isinstance(name, str) and name == Path(name).as_posix()
              and not Path(name).is_absolute() and ".." not in Path(name).parts
              and "\\" not in name and "\0" not in name
              and isinstance(identity, dict) and set(identity) == {"bytes", "sha256"}
              and type(identity["bytes"]) is int and identity["bytes"] >= 0,
              "Noncanonical original bound member")
    path = c.safe_path(directory, name)
    c.require(path.is_file() and not path.is_symlink(), "Missing regular bound member")
    before = path.stat()
    digest, count = hashlib.sha256(), 0
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            count += len(chunk)
            c.require(count <= identity["bytes"], "Original member exceeds its bound")
            digest.update(chunk)
    after = path.stat()
    c.require((before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns)
              == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns, after.st_ctime_ns)
              and count == before.st_size == identity["bytes"] and digest.hexdigest() == identity["sha256"],
              "Original member bytes or filesystem identity changed: " + name)

def read_binding(directory, identity, producer, count, c, authenticate_members=False):
    raw = c.regular_bytes(directory, "artifact-bindings.json")
    c.require(full_record(raw, c) == identity, "Exact original raw binding differs")
    binding = c.parse_json(raw, "Exact original binding")
    files, missing = binding["files"], binding["missing"]
    c.require(binding["source_commit"] == producer["source_commit"]
              and str(binding["run_id"]) == str(producer["run_id"])
              and str(binding["run_attempt"]) == str(producer["run_attempt"])
              and isinstance(files, dict) and len(files) == count
              and "artifact-bindings.json" not in files
              and isinstance(missing, list) and missing == sorted(set(missing))
              and not (set(missing) & set(files)) and binding.get("custody_errors") == [],
              "Exact original inventory identity or completeness differs")
    if authenticate_members:
        for name, pin in sorted(files.items()):
            stream_member(directory, name, pin, c)
        disk = set()
        for path in directory.rglob("*"):
            c.require(not path.is_symlink(), "Original tree contains a symlink")
            if path.is_file():
                disk.add(path.relative_to(directory).as_posix())
            else:
                c.require(path.is_dir(), "Original tree contains a special member")
        c.require(disk == set(files) | {"artifact-bindings.json"}, "Unbound or absent original member")
    return binding, raw

def require_nested(parent_files, prefix, child_files, child_binding_raw, c):
    expected = {prefix + name: pin for name, pin in child_files.items()}
    expected[prefix + "artifact-bindings.json"] = c.record(child_binding_raw)
    c.require({name: pin for name, pin in parent_files.items() if name.startswith(prefix)} == expected,
              "A complete nested original archive was changed, omitted or duplicated")

def validate_download(root, temporary, c):
    raw = c.regular_bytes(temporary, SPEC["runtime"] + "-original226-download.json")
    meta_raw = c.regular_bytes(temporary, SPEC["runtime"] + "-original226-artifact-metadata.json")
    download, meta = c.parse_json(raw, "Current original226 extraction"), c.parse_json(meta_raw, "Current original226 provider metadata")
    p = SPEC["original226"]
    original = {k: p[k] for k in ("source_commit", "run_id", "job_id", "run_attempt", "artifact")}
    a = p["artifact"]
    c.require(download["schema"] == "p196-original226-authenticated-download-v1"
              and download["status"] == "EXACT_ORIGINAL226_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
              and download["source_commit"] == os.environ["GITHUB_SHA"]
              and download["original"] == original and download["archive_acquisitions"] == 1
              and download["member_bytes_rewritten"] == download["case_aliases_synthesized"] == 0
              and download["ledger_entries_synthesized"] == download["instruction_files_synthesized"] == 0
              and download["exact_case_sensitive_inventory"] is True
              and download["bound_payloads"] == 19527 and download["total_files"] == 19528
              and download["original_binding"] == SPEC["binding226"]
              and download["directory"] == SPEC["runtime"] + "-compiled226-donor"
              and download["archive"] == {"path": SPEC["runtime"] + "-original226.zip",
                                         "bytes": a["bytes"], "sha256": a["sha256"]}
              and download["artifact_metadata"] == full_record(meta_raw, c),
              "Single original226 ZIP acquisition/extraction differs")
    c.require(meta["id"] == a["id"] and meta["name"] == a["name"]
              and meta["size_in_bytes"] == a["bytes"] and meta["digest"] == "sha256:" + a["sha256"]
              and meta["expired"] is False and meta["workflow_run"]["id"] == p["run_id"]
              and meta["workflow_run"]["head_sha"] == p["source_commit"],
              "Actual original226 provider identity differs")
    return raw, meta_raw

def require_route_overlay(current, historical):
    """Only packet/runtime/imported-input locations and the target helper pin move."""
    c, old = current, historical
    c.require(c._legacy.__file__ != old._legacy.__file__, "Current and archived helpers must remain distinct")
    for name in (
        "APPLICATION_PROJECT", "APPLICATION_SUCCESS", "APPLICATION_MODULES", "APPLICATION_BLOBS",
        "APPLICATION_IMPORTS", "APPLICATION_ENDPOINTS", "APPLICATION_AUDITS", "APPLICATION_SOURCE_AUDITS",
        "APPLICATION_EXPLICIT_ARGUMENT_COUNTS", "APPLICATION_PUBLIC_TYPES", "APPLICATION_RESULT_TYPES",
        "APPLICATION_STANDARD_IMPORTS", "APPLICATION_FRESH_DEPENDENCIES",
        "APPLICATION_ACCEPTED_MODULES", "APPLICATION_ACCEPTED_KEYS", "APPLICATION_ACCEPTED_SOURCE_BLOBS",
        "APPLICATION_ACCEPTED_IMPORTS", "APPLICATION_IMPORTED_MODULES", "APPLICATION_IMPORTED_KEYS",
        "APPLICATION_MODULE_DONORS", "APPLICATION_ACCEPTANCE_AUTHORITIES", "APPLICATION_OWNER_PINS",
        "APPLICATION_OWNER_DONORS", "APPLICATION_SUPPORT_FILES", "APPLICATION_KNOWN_ABSENT_KEYS",
        "APPLICATION_SHARED_MODULES", "APPLICATION_SHARED_DONOR_TAGS",
        "APPLICATION_RETAINED_NOT_IMPORTED_MODULES", "APPLICATION_PROVENANCE_ONLY_MODULES",
        "PRODUCER_TAGS", "PRODUCERS", "CONTROLS", "CONTROL_PINS", "TOOLCHAIN", "LEDGER", "FOUNDATION", "AXIOMS",
    ):
        c.require(getattr(c, name) == getattr(old, name), "Preserved authority/source field changed: " + name)
    mapped = copy.deepcopy(old.APPLICATION_IMPORTED_AUDIT_INPUTS)
    for row in mapped:
        row["path"] = row["path"].replace(SPEC["historical_packet"], SPEC["packet"])
    c.require(c.APPLICATION_IMPORTED_AUDIT_INPUTS == mapped, "Imported-example route or full type changed")
    helpers = copy.deepcopy(old.APPLICATION_AUTHORITY_HELPERS)
    for row in helpers.values():
        row["path"] = row["path"].replace(SPEC["historical_packet"], SPEC["packet"])
        if row["git_blob"] == SPEC["historical_helpers"]["target_constants.py"]:
            row["git_blob"] = SPEC["current_targets_git_blob"]
    c.require(c.APPLICATION_AUTHORITY_HELPERS == helpers, "Historical authority-helper overlay changed")

def validate_original220_before(directory, files, root, carrier, admission, v, carrier_receipt,
                                intake, intake_raw, manifest_raw, c):
    read = lambda name: read_bound(directory, files, name, c)
    run = SPEC["historical_runtime"]
    download_raw = read(run + "-original213-download.json")
    metadata_raw = read(run + "-original213-artifact-metadata.json")
    download = c.parse_json(download_raw, "Original220 exact213 acquisition")
    metadata = c.parse_json(metadata_raw, "Original220 original213 metadata")
    p = carrier.SPEC213
    expected = {k: p[k] for k in ("source_commit", "run_id", "job_id", "run_attempt", "artifact")}
    a = p["artifact"]
    c.require(download["schema"] == "p196-original213-authenticated-download-v1"
              and download["status"] == "EXACT_ORIGINAL213_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
              and download["source_commit"] == SPEC["original220"]["source_commit"]
              and download["original"] == expected and download["archive_acquisitions"] == 1
              and download["bound_payloads"] == 18887 and download["total_files"] == 18888
              and download["original_binding"] == p["raw_receipt_pins"]["artifact-bindings.json"]
              and download["member_bytes_rewritten"] == download["case_aliases_synthesized"] == 0
              and download["ledger_entries_synthesized"] == download["instruction_files_synthesized"] == 0
              and download["exact_case_sensitive_inventory"] is True
              and download["artifact_metadata"] == full_record(metadata_raw, c)
              and download["archive"] == {"path": run + "-original213.zip", "bytes": a["bytes"], "sha256": a["sha256"]},
              "Original220 complete213 download receipt differs")
    c.require(metadata["id"] == a["id"] and metadata["name"] == a["name"]
              and metadata["size_in_bytes"] == a["bytes"] and metadata["digest"] == "sha256:" + a["sha256"]
              and metadata["expired"] is False and metadata["workflow_run"]["id"] == p["run_id"]
              and metadata["workflow_run"]["head_sha"] == p["source_commit"], "Original213 metadata differs")
    raw = read(run + "-compiled-prefix-intake.json")
    before = c.parse_json(raw, "Original220 actual before294")
    expected_helpers = {k: SPEC["historical_helpers"][k] for k in
                        ("restore_inputs.py", "admit_compiled194.py", "validate_carrier213.py")}
    expected_helpers["fetch_original213.py"] = SPEC["fixed220"][SPEC["historical_packet"] + "/fetch_original213.py"]
    c.require(before["schema"] == "p196-original213-carried194-four-compiled-continuation-intake-v1"
              and before["status"] == "FOUR_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_THIRTEEN_FIRST_REPLAYS_PENDING"
              and before["source_commit"] == SPEC["original220"]["source_commit"]
              and before["current_manifest"] == c.record(manifest_raw)
              and before["current_accepted_intake"] == c.record(intake_raw)
              and before["original_zip_authentication"] == c.record(download_raw)
              and before["immutable_helpers"] == expected_helpers
              and before["admission"] == v["receipt"] and before["original213_carrier"] == carrier_receipt
              and before["copy_plan_records"] == v["receipt"]["original_product_records"]
              and before["original_pending_module_keys"] == v["receipt"]["original_pending_module_keys"]
              and before["copied_products"] == 28
              and before["compiler_invocations"] == before["kernel_replay_invocations"] == 0
              and before["source_overwrites"] == before["ledger_entries_synthesized"] == 0,
              "Original220 before294 receipt differs")
    progress_raw = read(run + "-compiled-prefix-progress.json")
    c.require(full_record(progress_raw, c) == SPEC["raw220"][run + "-compiled-prefix-progress.json"]
              and before["copy_progress"] == c.record(progress_raw), "Original220 raw copy progress differs")
    progress = c.parse_json(progress_raw, "Original220 copy progress")
    c.require(progress["schema"] == "p196-original213-carried194-copy-progress-v1"
              and progress["status"] == "EXACT28_COPY_AND294_SNAPSHOT_COMPLETE"
              and progress["source_commit"] == SPEC["original220"]["source_commit"]
              and progress["carrier_run_id"] == 51904249085 and progress["compiled_origin_run_id"] == 51881813141
              and progress["expected_products"] == 28 and progress["acceptance_claimed"] is False
              and progress["copied_paths"] == list(v["selected_products"]), "Original220 real copy scope differs")
    snap = before["snapshot"]
    c.require(snap["schema"] == admission.SNAPSHOT_SCHEMA and snap["status"] == "EXACT294_FINGERPRINTS_BEFORE_NATIVE"
              and snap["current_source_commit"] == SPEC["original220"]["source_commit"]
              and snap["current_base_commit"] == SPEC["original220"]["base_commit"]
              and snap["current_manifest_record"] == c.record(manifest_raw)
              and snap["original_binding"] == v["receipt"]["original_binding"]
              and snap["original_pending_module_keys"] == v["receipt"]["original_pending_module_keys"]
              and snap["original_product_records"] == v["receipt"]["original_product_records"]
              and snap["accepted_product_fingerprints"] == intake["installed_dependency_fingerprints"]
              and set(snap["installed_pending_fingerprints"]) == set(v["selected_products"])
              and len(snap["installed_pending_fingerprints"]) == 28
              and snap["genuine_ledger"] == c.record(v["ledger_raw"])
              and snap["expected_final_new_modules"] == list(c.APPLICATION_MODULES)
              and snap["historical_original194_after294_claimed"] is False
              and snap["source_overwrites"] == snap["ledger_entries_synthesized"] == 0,
              "Original220 historical before294 snapshot differs")
    for name, fp in snap["installed_pending_fingerprints"].items():
        admission.check_original194_fingerprint(c, read(name), fp, name)
        c.require(read(name) == v["selected_products"][name], "Original194 product changed in220")
    c.require(set(intake["protected_checkout_files"]) <= set(snap["protected_checkout_files"])
              and snap["protected_absent_agents_files"] == intake["protected_absent_agents_files"],
              "Historical220 source protection was weakened")
    carrier.validate_protected213(snap["protected_checkout_files"], directory, files, root, c, "Original220 before294")
    baseline = c.record(v["ledger_raw"])
    c.require(before["before"] == {
        "status": "ORIGINAL294_PRESERVATION_PASSED_BEFORE", "preserved_accepted_products": 266,
        "preserved_compiled_pending_products": 28,
        "original_pending_module_keys": v["receipt"]["original_pending_module_keys"],
        "final_new_module_keys": {}, "final_product_records": {},
        "genuine_baseline_ledger": baseline, "current_ledger": baseline,
        "first_replay_and_full_audit_acceptance": "HOST_CANONICAL_REPORT_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0}, "Historical220 before result differs")
    return before, raw

def authenticate_original226(root, temporary, current):
    """The only entry that may supply a live restoration authority."""
    c = current
    require_current(c)
    root, temporary = Path(root).resolve(strict=True), Path(temporary).resolve(strict=True)
    download_raw, metadata_raw = validate_download(root, temporary, c)
    directory = temporary / (SPEC["runtime"] + "-compiled226-donor")
    outer, outer_raw = read_binding(directory, SPEC["binding226"], SPEC["original226"], 19527, c, True)
    c.require(outer["missing"] == [] and outer["original220"] == SPEC["original220"]
              and outer["original_view"] == SPEC["nested220_prefix"]
              and outer["mathematical_acceptance_claim"] is False, "DATA226 scope changed")
    for name, pin in SPEC["fixed226"].items():
        c.require(c.git_blob(read_bound(directory, outer["files"], name, c)) == pin,
                  "Original226 DATA source changed")
    data_raw = read_bound(directory, outer["files"], SPEC["data_receipt"]["path"], c)
    c.require(full_record(data_raw, c) == {k:v for k,v in SPEC["data_receipt"].items() if k != "path"},
              "Original226 DATA receipt identity differs")
    data = c.parse_json(data_raw, "Original226 completed DATA-only receipt")
    c.require(data["status"] == "ORIGINAL220_DATA_ONLY_VERIFIED_EXPORTED_AND_RETAINED"
              and data["selected_modules"] == 5 and data["selected_products"] == 35
              and data["custody_errors"] == [] and data["missing_current_evidence"] == []
              and data["mathematical_acceptance_claim"] is False, "Original226 DATA result differs")
    product_raw = read_bound(directory, outer["files"], SPEC["product_metadata"]["path"], c)
    c.require(full_record(product_raw, c) == {k:v for k,v in SPEC["product_metadata"].items() if k != "path"},
              "Exact original220 35-product metadata differs")
    product_meta = c.parse_json(product_raw, "Original220 authenticated product metadata")
    c.require(product_meta["original"] == SPEC["original220"] and product_meta["binding"] == SPEC["binding220"]
              and product_meta["selected_modules"] == SPEC["retained_product_sets"]
              and product_meta["product_count"] == 35 and product_meta["pending_keys_created"] == 0
              and product_meta["mathematical_acceptance_claim"] is False, "Original220 selected product metadata scope differs")
    d220 = directory / SPEC["nested220_prefix"]
    binding, binding_raw = read_binding(d220, SPEC["binding220"], SPEC["original220"], 19494, c)
    require_nested(outer["files"], SPEC["nested220_prefix"], binding["files"], binding_raw, c)
    files = binding["files"]
    for name, pin in SPEC["fixed220"].items():
        c.require(c.git_blob(read_bound(d220, files, name, c)) == pin, "Original220 fixed source differs: " + name)
    historical = load_historical(d220, "restore_inputs.py", c)
    admission = load_historical(d220, "admit_compiled194.py", c)
    carrier = load_historical(d220, "validate_carrier213.py", c)
    require_route_overlay(c, historical)
    d213 = d220 / SPEC["nested213_prefix"]
    carried = carrier.validate_carrier213(d213, root, admission, historical)
    t, v = carried["old"], carried["validated194"]
    b213_raw = c.regular_bytes(d213, "artifact-bindings.json")
    b213 = c.parse_json(b213_raw, "Already authenticated213 binding")
    require_nested(files, SPEC["nested213_prefix"], b213["files"], b213_raw, c)
    manifest_raw = read_bound(d220, files, SPEC["historical_packet"] + "/candidate-inputs.json", c)
    manifest = c.parse_json(manifest_raw, "Original220 bound manifest")
    c.require(c.git_blob(manifest_raw) == SPEC["original220_manifest_git_blob"]
              and manifest == historical.expected_manifest(
                  SPEC["historical_helpers"]["restore_inputs.py"], SPEC["original220"]["base_commit"]),
              "Original220 full bound manifest differs")
    intake, intake_raw, omissions = validate_original220_intake(
        d220, files, root, historical, admission, v, manifest, t, carrier)
    before, before_raw = validate_original220_before(
        d220, files, root, carrier, admission, v, carried["receipt"], intake, intake_raw, manifest_raw, c)
    report_name = SPEC["historical_runtime"] + "-verification.json"
    report_raw = read_bound(d220, files, report_name, c)
    c.require(full_record(report_raw, c) == SPEC["raw220"][report_name], "Original220 raw report differs")
    report = c.parse_json(report_raw, "Original220 incomplete report, no compiler diagnosis")
    c.require(report["schema"] == 1 and report["status"] == "incomplete"
              and report["source_commit"] == SPEC["original220"]["source_commit"]
              and report["base"] == SPEC["original220"]["base_commit"] and report["mode"] == "changed"
              and report["toolchain"] == c.TOOLCHAIN and set(report["allowed_axioms"]) == c.AXIOMS
              and report["verification_script_sha256"] == c.CONTROL_PINS["tools/verify.py"]
              and report["verification_support_sha256"]["lean_source.py"] == c.CONTROL_PINS["tools/lean_source.py"]
              and report["phases"] == {"rules": {"errors": [], "status": "passed"}}
              and report["errors"] == [] and not report.get("endpoint_audits"),
              "Original220 report is not the exact rules-only incomplete result")
    for module in c.APPLICATION_MODULES + c.APPLICATION_IMPORTED_MODULES:
        c.require(report["source_modules_sha256"][module] == c.sha(read_bound(d220, files, c.source_path(module), c)),
                  "Original220 canonical source binding differs")
    sources, products, keys = {}, {}, {}
    for row in SPEC["retained_product_sets"]:
        module = row["module"]
        raw = read_bound(d220, files, row["source_path"], c)
        c.require(full_record(raw, c) == row["source"] and c.git_blob(raw) == c.APPLICATION_BLOBS[module],
                  "Selected original220 source differs")
        sources[row["source_path"]] = raw
        c.require(set(row["products"]) == set(c.build_paths(module)), "Selected product path set differs")
        for name, pin in row["products"].items():
            data = read_bound(d220, files, name, c)
            c.require(full_record(data, c) == pin, "Selected original220 product differs: " + name)
            if name in v["selected_products"]:
                c.require(data == v["selected_products"][name], "A prior194 product changed in220")
            products[name] = data
        stem = c.object_stem(module)
        keys[module] = c.replay_key(products[stem + ".olean"], products[stem + ".trace"])
    all_products = {name for m in c.APPLICATION_MODULES for name in c.build_paths(m)}
    c.require(set(files) & all_products == set(products) and len(products) == 35
              and set(binding["missing"]) & all_products == all_products - set(products),
              "Original220 target inventory is not exactly five complete sets and56 absent products")
    for suffix in ("acceptance.json", "full-imported-audits.json", "compiled-prefix-after.json"):
        c.require(SPEC["historical_runtime"] + "-" + suffix not in files,
                  "Original220 unobserved acceptance or after receipt appeared")
    ledger_raw = read_bound(d220, files, c.LEDGER, c)
    c.require(ledger_raw == v["ledger_raw"] and full_record(ledger_raw, c) == SPEC["original_ledger"]
              and all(m not in v["ledger"] for m in c.APPLICATION_MODULES),
              "Original220 genuine6535 ledger changed")
    prior = {
        "schema": "p196-original226-carried220-five-compiled-validation-v1",
        "status": "EXACT226_220_213_194_INPUTS_AUTHENTICATED_NO_ACCEPTANCE",
        "original226": SPEC["original226"], "original226_binding": full_record(outer_raw, c),
        "original226_bound_payloads": 19527, "original220": SPEC["original220"],
        "original220_binding": full_record(binding_raw, c), "original220_bound_payloads": 19494,
        "original220_missing": binding["missing"], "original220_intake": c.record(intake_raw),
        "original220_before294": c.record(before_raw), "original220_report": full_record(report_raw, c),
        "original220_failure": {"status": "incomplete", "phases": report["phases"],
                                "failed_module": None, "compiler_location": None},
        "original213": carried["receipt"], "original194": v["receipt"],
        "selected_modules": SELECTED, "original_product_records": {n:c.record(raw) for n,raw in products.items()},
        "original_full_product_pins": PRODUCT_PINS, "original_pending_module_keys": keys,
        "selected_source_records": {n:c.record(raw) for n,raw in sources.items()},
        "accepted_product_records": {n:c.record(v["selected_old"][m][n])
                                      for m in c.APPLICATION_ACCEPTED_MODULES for n in c.build_paths(m)},
        "genuine_baseline_ledger": full_record(ledger_raw, c), "accepted_module_keys_added": {},
        "historical_original220_after294_claimed": False, "original220_instruction_omissions": omissions,
        "historical_validation_invocations": 1, "compiler_invocations": 0, "kernel_replay_invocations": 0,
        "ledger_entries_synthesized": 0, "source_overwrites": 0,
    }
    d194 = d213 / SPEC["nested194_prefix"]
    directories = {tag: d194 / admission.SPEC["view_prefixes"][tag] for tag in c.PRODUCER_TAGS}
    return {
        "live_context_token": c._LIVE_CONTEXT_TOKEN, "root": root, "temporary": temporary,
        "directories": directories, "receipt_path": temporary / (SPEC["runtime"] + "-intake.json"),
        "authorities": v["authorities"], "parser": v["parser"], "bundles": v["bundles"],
        "results": v["results"], "selected_old": v["selected_old"],
        "used_original_files": v["intake"]["used_original_files"],
        "selected_products": products, "ledger": v["ledger"], "ledger_raw": ledger_raw,
        "receipt": prior, "download_raw": download_raw, "metadata_raw": metadata_raw,
        "historical220_intake": intake, "historical220_intake_raw": intake_raw,
        "historical220_before": before, "historical220_before_raw": before_raw,
    }

def validate_original220_intake(directory, files, root, original, admission, validated, manifest, t, carrier):
    """Compare the entire original restoration projection with the nested authority."""
    read = lambda name: read_bound(directory, files, name, t)
    raw = read(SPEC220["runtime"] + "-intake.json")
    intake = t.parse_json(raw, "Original220 complete accepted-input restoration")
    prior = validated["intake"]
    variable = {
        "carrier_commit", "candidate_base_commit", "candidate_manifest", "authority_helpers",
        "protected_checkout_files", "protected_absent_agents_files",
        "installed_dependency_fingerprints",
    }
    t.require(set(intake) == set(prior)
              and all(intake[name] == prior[name] for name in set(prior) - variable),
              "Original220 changed an immutable historical restoration field")
    t.require(intake["carrier_commit"] == SPEC220["source_commit"]
              and intake["candidate_base_commit"] == SPEC220["base_commit"]
              and intake["candidate_manifest"]
                  == t.record(read(SPEC220["packet"] + "/candidate-inputs.json"))
              and intake["status"] == original.APPLICATION_SUCCESS,
              "Original220 restoration source or manifest binding differs")
    expected_helpers = {
        label: {**row, **t.record(read(row["path"]))}
        for label, row in original.APPLICATION_AUTHORITY_HELPERS.items()}
    t.require(intake["authority_helpers"] == expected_helpers,
              "Original220 authority-helper receipt differs")
    for row in original.APPLICATION_AUTHORITY_HELPERS.values():
        t.require(t.git_blob(read(row["path"])) == row["git_blob"],
                  "Original220 authority helper bytes differ")
    for module in original.APPLICATION_ACCEPTED_MODULES:
        for name in [t.source_path(module), *t.build_paths(module)]:
            t.require(read(name) == validated["selected_old"][module][name],
                      "Original220 altered an accepted source/product: " + name)
    fingerprints = intake["installed_dependency_fingerprints"]
    old_paths = {name for m in original.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(m)}
    t.require(set(fingerprints) == old_paths and len(fingerprints) == 266,
              "Original220 accepted fingerprint coverage differs")
    for name, fingerprint in fingerprints.items():
        admission.check_original194_fingerprint(t, read(name), fingerprint, name)
    protected = intake["protected_checkout_files"]
    required = set(t.CONTROLS) | set(original.APPLICATION_OWNER_PINS)
    required |= set(original.APPLICATION_SUPPORT_FILES) | set(SPEC220["fixed_files"])
    required |= {row["path"] for row in original.APPLICATION_AUTHORITY_HELPERS.values()}
    required |= {t.source_path(m) for m in original.APPLICATION_ACCEPTED_MODULES}
    required |= {row["source_path"] for row in manifest["targets"]}
    required |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    required |= {row["path"] for row in manifest["imported_audit_inputs"]}
    t.require(required <= set(protected), "Original220 protected source coverage differs")
    omissions = carrier.validate_protected213(protected, directory, files, root, t, "Original220 protected")
    absent = intake["protected_absent_agents_files"]
    t.require(isinstance(absent, list) and len(absent) == len(set(absent))
              and all(isinstance(name, str) and name not in files
                      and name not in protected and not Path(name).is_absolute()
                      and name == Path(name).as_posix() and ".." not in Path(name).parts
                      for name in absent),
              "Original220 absent-instruction observations differ")
    for target in manifest["targets"]:
        module, name = target["module"], target["source_path"]
        raw_source = read(name)
        t.require(t.git_blob(raw_source) == SPEC220["source_blobs"][module]
                  and raw_source == read(target["source_checkpoint_path"])
                  and validated["parser"].imports(raw_source.decode("utf-8"))
                      == original.APPLICATION_IMPORTS[module]
                  and original.declared_audits(module, raw_source)
                      == original.APPLICATION_SOURCE_AUDITS[module],
                  "Original220 source/checkpoint/import/print identity differs: " + module)
        original.require_application_audit_contract(manifest, module, raw_source)
    for row in manifest["imported_audit_inputs"]:
        t.require(t.git_blob(read(row["path"])) == row["git_blob"],
                  "Original220 full imported-example source differs")
    return intake, raw, omissions

def validate_current_intake(root, current, intake, intake_raw, historical_intake, manifest, manifest_raw):
    c = current
    variable = {"schema", "carrier_commit", "candidate_base_commit", "candidate_manifest",
                "authority_helpers", "protected_checkout_files", "protected_absent_agents_files",
                "installed_dependency_fingerprints"}
    c.require(set(intake) == set(historical_intake)
              and all(intake[k] == historical_intake[k] for k in set(intake) - variable)
              and intake["schema"] == SPEC["runtime"] + "-intake-v1"
              and intake["status"] == c.APPLICATION_SUCCESS
              and intake["carrier_commit"] == os.environ["GITHUB_SHA"]
              and intake["candidate_base_commit"] == manifest["base_commit"]
              and intake["candidate_manifest"] == c.record(manifest_raw),
              "Current restoration receipt changed a historical authority field")
    c.require(manifest == c.expected_manifest(SPEC["current_core_git_blob"], manifest["base_commit"])
              and isinstance(manifest["base_commit"], str)
              and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"]),
              "Current bound source manifest differs")
    helpers = {label: {**row, **c.record(c.regular_bytes(root, row["path"]))}
               for label, row in c.APPLICATION_AUTHORITY_HELPERS.items()}
    c.require(intake["authority_helpers"] == helpers, "Current exact helper receipt differs")
    for row in c.APPLICATION_AUTHORITY_HELPERS.values():
        c.require(c.git_blob(c.regular_bytes(root, row["path"])) == row["git_blob"], "Current authority helper changed")
    old_paths = {n for m in c.APPLICATION_ACCEPTED_MODULES for n in c.build_paths(m)}
    c.require(len(old_paths) == 266 and set(intake["installed_dependency_fingerprints"]) == old_paths
              and set(intake["installed_original_files"]) == old_paths | {c.LEDGER}
              and intake["validated_install_plan"] == intake["installed_original_files"],
              "Current266 restoration coverage differs")
    for name in old_paths:
        c.require(c.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name],
                  "An accepted product was regenerated")
        c.check_record(c.regular_bytes(root, name), intake["installed_original_files"][name], "Current accepted product")
    protected = intake["protected_checkout_files"]
    required = set(c.CONTROLS) | set(c.APPLICATION_OWNER_PINS) | set(c.APPLICATION_SUPPORT_FILES)
    required |= {row["path"] for row in c.APPLICATION_AUTHORITY_HELPERS.values()}
    required |= {c.source_path(m) for m in c.APPLICATION_ACCEPTED_MODULES}
    required |= {row["source_path"] for row in manifest["targets"]}
    required |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    required |= {row["path"] for row in manifest["imported_audit_inputs"]}
    required |= {manifest["registry_path"], manifest["workflow_path"]}
    for path in (root / SPEC["packet"]).rglob("*"):
        c.require(not path.is_symlink(), "Current packet contains a symlink")
        if path.is_file():
            required.add(path.relative_to(root).as_posix())
    c.require(required <= set(protected), "Current full source/control protection was weakened")
    for name, identity in protected.items():
        c.check_record(c.regular_bytes(root, name), identity, "Current protected source/control")
    for name in intake["protected_absent_agents_files"]:
        c.require(not c.safe_path(root, name).exists() and not c.safe_path(root, name).is_symlink(),
                  "An absent instruction file was created")
    for module in c.APPLICATION_ACCEPTED_MODULES:
        c.require(c.git_blob(c.regular_bytes(root, c.source_path(module))) == c.APPLICATION_ACCEPTED_SOURCE_BLOBS[module],
                  "Current accepted source changed")
    for target in manifest["targets"]:
        module = target["module"]
        raw = c.regular_bytes(root, target["source_path"])
        c.require(c.git_blob(raw) == c.APPLICATION_BLOBS[module]
                  and raw == c.regular_bytes(root, target["source_checkpoint_path"]),
                  "Current selected source/checkpoint changed")
        c.require_application_audit_contract(manifest, module, raw)

def snapshot_current301(root, current, context, manifest, manifest_raw):
    """A new real filesystem epoch, measured only after the same live admission."""
    c, root = current, Path(root)
    c.require(context.get("live_context_token") is c._LIVE_CONTEXT_TOKEN,
              "A serialized record cannot permit product installation or snapshot creation")
    intake, intake_raw = context["current_intake"], context["current_intake_raw"]
    validate_current_intake(root, c, intake, intake_raw, context["historical220_intake"], manifest, manifest_raw)
    pending = {}
    for name, raw in context["selected_products"].items():
        c.require(c.regular_bytes(root, name) == raw, "Selected original220 product copy differs")
        pending[name] = c.installed_file_fingerprint(root, name)
    c.require(len(pending) == 35 and set(pending) == set(PRODUCT_PINS), "Exactly35 reused products required")
    for module in SPEC["pending_modules"]:
        for name in c.build_paths(module):
            c.require(not c.safe_path(root, name).exists() and not c.safe_path(root, name).is_symlink(),
                      "A failed/unbuilt product was restored")
    c.require(c.regular_bytes(root, c.LEDGER) == context["ledger_raw"], "Admission changed original6535 ledger")
    return {
        "schema": "p196-post220-real301-before-native-v1", "status": "EXACT301_FINGERPRINTS_BEFORE_NATIVE",
        "current_source_commit": os.environ["GITHUB_SHA"], "current_base_commit": manifest["base_commit"],
        "current_manifest_record": c.record(manifest_raw),
        "accepted_product_fingerprints": dict(intake["installed_dependency_fingerprints"]),
        "installed_pending_fingerprints": pending,
        "protected_checkout_files": dict(intake["protected_checkout_files"]),
        "protected_absent_agents_files": list(intake["protected_absent_agents_files"]),
        "original_full_product_pins": PRODUCT_PINS,
        "original_pending_module_keys": context["receipt"]["original_pending_module_keys"],
        "genuine_baseline_ledger": SPEC["original_ledger"], "expected_final_new_modules": list(c.APPLICATION_MODULES),
        "historical_after294_claimed": False, "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }

def read_completed_intake(root, temporary, current):
    """Read-only postvalidation; this function returns no live restoration token."""
    c, root, temporary = current, Path(root), Path(temporary)
    require_current(c)
    manifest_raw = c.regular_bytes(root, SPEC["packet"] + "/candidate-inputs.json")
    manifest = c.parse_json(manifest_raw, "Current source manifest")
    intake_raw = c.regular_bytes(temporary, SPEC["runtime"] + "-intake.json")
    intake = c.parse_json(intake_raw, "Current266 restoration")
    download_raw, metadata_raw = validate_download(root, temporary, c)
    directory = temporary / (SPEC["runtime"] + "-compiled226-donor")
    outer, outer_raw = read_binding(directory, SPEC["binding226"], SPEC["original226"], 19527, c)
    d220 = directory / SPEC["nested220_prefix"]
    original, original_raw = read_binding(d220, SPEC["binding220"], SPEC["original220"], 19494, c)
    require_nested(outer["files"], SPEC["nested220_prefix"], original["files"], original_raw, c)
    read = lambda name: read_bound(d220, original["files"], name, c)
    historical_intake_raw = read(SPEC["historical_runtime"] + "-intake.json")
    historical_intake = c.parse_json(historical_intake_raw, "Pinned original220 restoration receipt")
    historical_before_raw = read(SPEC["historical_runtime"] + "-compiled-prefix-intake.json")
    historical_before = c.parse_json(historical_before_raw, "Pinned original220 historical before294")
    validate_current_intake(root, c, intake, intake_raw, historical_intake, manifest, manifest_raw)
    raw = c.regular_bytes(temporary, SPEC["runtime"] + "-compiled-prefix-intake.json")
    receipt = c.parse_json(raw, "Current live five-compile admission result")
    prior, snapshot = receipt["admission"], receipt["snapshot"]
    c.require(receipt["schema"] == "p196-post220-five-compiled-continuation-intake-v1"
              and receipt["status"] == "FIVE_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_THIRTEEN_FIRST_REPLAYS_PENDING"
              and receipt["source_commit"] == os.environ["GITHUB_SHA"]
              and receipt["current_manifest"] == c.record(manifest_raw)
              and receipt["current_accepted_intake"] == c.record(intake_raw)
              and receipt["original_zip_authentication"] == c.record(download_raw)
              and receipt["copied_products"] == 35
              and receipt["compiler_invocations"] == receipt["kernel_replay_invocations"] == 0
              and receipt["source_overwrites"] == receipt["ledger_entries_synthesized"] == 0,
              "Current live admission result differs")
    c.require(prior["original226"] == SPEC["original226"]
              and prior["original220"] == SPEC["original220"]
              and prior["original226_binding"] == SPEC["binding226"]
              and prior["original220_binding"] == SPEC["binding220"]
              and prior["original226_bound_payloads"] == 19527 and prior["original220_bound_payloads"] == 19494
              and prior["original220_intake"] == c.record(historical_intake_raw)
              and prior["original220_before294"] == c.record(historical_before_raw)
              and prior["original220_report"] == SPEC["raw220"][SPEC["historical_runtime"] + "-verification.json"]
              and prior["original213"] == historical_before["original213_carrier"]
              and prior["original194"] == historical_before["admission"]
              and prior["selected_modules"] == SELECTED
              and prior["original_full_product_pins"] == PRODUCT_PINS
              and prior["original_product_records"] == {n:{k:v for k,v in p.items() if k != "computed_git_blob"} for n,p in PRODUCT_PINS.items()}
              and prior["accepted_product_records"] == {n:p for n,p in historical_intake["installed_original_files"].items() if n != c.LEDGER}
              and prior["genuine_baseline_ledger"] == SPEC["original_ledger"]
              and prior["accepted_module_keys_added"] == {}
              and prior["historical_original220_after294_claimed"] is False,
              "Saved original authority projection differs from its pinned raw receipts")
    original_ledger_raw = read(c.LEDGER)
    c.require(full_record(original_ledger_raw, c) == SPEC["original_ledger"], "Pinned genuine baseline changed")
    baseline = c.parse_json(original_ledger_raw, "Original genuine6535 baseline")
    c.require(all(m not in baseline for m in c.APPLICATION_MODULES), "Original baseline contains a fresh key")
    original_keys = {}
    for row in SPEC["retained_product_sets"]:
        module = row["module"]
        for name, identity in row["products"].items():
            c.require(full_record(c.regular_bytes(root, name), c) == identity, "Current original35 bytes changed")
        stem = c.object_stem(module)
        original_keys[module] = c.replay_key(c.regular_bytes(root, stem + ".olean"), c.regular_bytes(root, stem + ".trace"))
    c.require(prior["original_pending_module_keys"] == original_keys
              and snapshot["original_pending_module_keys"] == original_keys, "Original35 object/trace keys differ")
    progress_raw = c.regular_bytes(temporary, SPEC["runtime"] + "-compiled-prefix-progress.json")
    progress = c.parse_json(progress_raw, "Current exact35 copy progress")
    c.require(receipt["copy_progress"] == c.record(progress_raw)
              and progress["schema"] == "p196-post220-five-compiled-copy-progress-v1"
              and progress["status"] == "EXACT35_COPY_AND301_SNAPSHOT_COMPLETE"
              and progress["source_commit"] == os.environ["GITHUB_SHA"]
              and progress["copied_paths"] == list(PRODUCT_PINS)
              and progress["expected_products"] == 35 and progress["acceptance_claimed"] is False,
              "Current complete35 copy progression differs")
    c.require(receipt["copy_plan_records"] == prior["original_product_records"]
              and receipt["original_pending_module_keys"] == original_keys,
              "Current copy plan differs")
    return {"current": c, "root": root, "temporary": temporary, "manifest": manifest,
            "manifest_raw": manifest_raw, "intake": intake, "intake_raw": intake_raw,
            "receipt": receipt, "receipt_raw": raw, "snapshot": snapshot,
            "ledger": baseline, "ledger_raw": original_ledger_raw, "prior": prior,
            "historical_intake": historical_intake, "historical_before": historical_before,
            "download_raw": download_raw, "metadata_raw": metadata_raw,
            "original226_directory": directory, "original220_directory": d220}

def validate_current_preservation(context, after=False):
    """Independently remeasure current301/357 bytes, stats, controls and ledger phase."""
    c, root, snapshot = context["current"], context["root"], context["snapshot"]
    intake, prior = context["intake"], context["prior"]
    accepted, pending = snapshot["accepted_product_fingerprints"], snapshot["installed_pending_fingerprints"]
    c.require(snapshot["schema"] == "p196-post220-real301-before-native-v1"
              and snapshot["status"] == "EXACT301_FINGERPRINTS_BEFORE_NATIVE"
              and snapshot["current_source_commit"] == os.environ["GITHUB_SHA"]
              and snapshot["current_base_commit"] == context["manifest"]["base_commit"]
              and snapshot["current_manifest_record"] == c.record(context["manifest_raw"])
              and accepted == intake["installed_dependency_fingerprints"] and len(accepted) == 266
              and set(pending) == set(PRODUCT_PINS) and len(pending) == 35
              and not (set(accepted) & set(pending))
              and snapshot["original_full_product_pins"] == PRODUCT_PINS
              and snapshot["genuine_baseline_ledger"] == SPEC["original_ledger"]
              and snapshot["expected_final_new_modules"] == c.APPLICATION_MODULES
              and snapshot["protected_checkout_files"] == intake["protected_checkout_files"]
              and snapshot["protected_absent_agents_files"] == intake["protected_absent_agents_files"]
              and snapshot["historical_after294_claimed"] is False
              and snapshot["source_overwrites"] == snapshot["ledger_entries_synthesized"] == 0,
              "Current real301 snapshot scope differs")
    for name, fingerprint in {**accepted, **pending}.items():
        c.require(c.installed_file_fingerprint(root, name) == fingerprint, "A protected301 product was regenerated: " + name)
        expected = prior["original_product_records"].get(name, prior["accepted_product_records"].get(name))
        c.check_record(c.regular_bytes(root, name), expected, "Preserved301 original bytes")
    for name, identity in snapshot["protected_checkout_files"].items():
        c.check_record(c.regular_bytes(root, name), identity, "Preserved source/control bytes")
    for name in snapshot["protected_absent_agents_files"]:
        c.require(not c.safe_path(root, name).exists() and not c.safe_path(root, name).is_symlink(), "Instruction file created")
    ledger_raw = c.regular_bytes(root, c.LEDGER)
    ledger = c.parse_json(ledger_raw, "Current genuine ledger phase")
    keys, products, fingerprints = {}, {}, {}
    if after:
        for module in c.APPLICATION_ACCEPTED_MODULES + c.APPLICATION_MODULES:
            for name in c.build_paths(module):
                products[name] = c.record(c.regular_bytes(root, name))
                fingerprints[name] = c.installed_file_fingerprint(root, name)
        c.require(len(products) == len(fingerprints) == 357, "All357 current products required")
        for module in c.APPLICATION_MODULES:
            stem = c.object_stem(module)
            keys[module] = c.replay_key(c.regular_bytes(root, stem + ".olean"), c.regular_bytes(root, stem + ".trace"))
        c.require(all(keys[m] == key for m,key in prior["original_pending_module_keys"].items()),
                  "An original220 pending key changed")
        c.require(set(ledger) == set(context["ledger"]) | set(keys)
                  and not (set(context["ledger"]) & set(keys))
                  and all(ledger[m] == key for m,key in context["ledger"].items())
                  and all(ledger[m] == key for m,key in keys.items()),
                  "Final ledger is not the original6535 plus exactly thirteen actual FIRST keys")
    else:
        c.require(ledger_raw == context["ledger_raw"] and ledger == context["ledger"],
                  "Pre-native genuine6535 ledger bytes changed")
        for module in SPEC["pending_modules"]:
            for name in c.build_paths(module):
                c.require(not c.safe_path(root, name).exists() and not c.safe_path(root, name).is_symlink(),
                          "An unbuilt/failed product appeared before native")
    return {"status": "ORIGINAL301_PRESERVATION_PASSED_AFTER" if after else "ORIGINAL301_PRESERVATION_PASSED_BEFORE",
            "preserved_accepted_products": 266, "preserved_compiled_pending_products": 35,
            "original_pending_module_keys": prior["original_pending_module_keys"],
            "final_new_module_keys": keys, "final_product_records": products,
            "all357_product_fingerprints": fingerprints,
            "genuine_baseline_ledger": SPEC["original_ledger"], "current_ledger": full_record(ledger_raw, c),
            "first_replay_and_full_audit_acceptance": "CANONICAL_REPORT_AND_FULL_IMPORTED_AUDITS_REQUIRED",
            "source_overwrites": 0, "ledger_entries_synthesized": 0}

def validate_streamed_completion(context):
    c, root, tmp = context["current"], context["root"], context["temporary"]
    preserved = validate_current_preservation(context, after=True)
    build_dir = tmp / SPEC["runtime"]
    progress_raw = c.regular_bytes(build_dir, "streamed-build-progress.json")
    progress = c.parse_json(progress_raw, "Complete streamed build provenance")
    c.require(progress["schema"] == "p196-thirteen-streamed-build-progress-v1"
              and progress["status"] == "CANONICAL_RETURNED0_FULL_IMPORTED_AUDITS_AND_HOST_ACCEPTANCE_PENDING"
              and progress["source_commit"] == os.environ["GITHUB_SHA"]
              and progress["base_commit"] == context["manifest"]["base_commit"]
              and progress["mathematical_acceptance_claim"] is False
              and progress["pending_keys_created_by_wrapper"] == 0 and progress["active_step"] is None
              and len(progress["steps"]) == 10, "Streamed8 plus canonical completion differs")
    logs, records = [], {}
    for i, step in enumerate(progress["steps"]):
        c.require(step["status"] == "PASSED" and step["returncode"] == 0
                  and step["log_path"] == "%02d.log" % i, "Streamed stage did not pass")
        raw = c.regular_bytes(build_dir, step["log_path"])
        c.require(full_record(raw, c) == step["raw_log_identity"], "Complete streamed log changed")
        records[step["log_path"]] = full_record(raw, c)
        logs.append(raw.decode("utf-8", errors="replace"))
        if i == 0:
            c.require(step["requested_module"] is None and step["label"] == "source rules before provisional builds"
                      and step["command"][1:] == ["-B", "tools/verify.py", "--rules-only", "--report-json",
                                                 str(build_dir / "prebuild-rules.json")]
                      and step["cwd"] == str(root), "Streamed initial rules invocation changed")
        elif i == 9:
            c.require(step["requested_module"] is None and step["label"] == "unchanged canonical verification"
                      and step["command"][1:] == ["-B", "tools/verify.py", "--changed", context["manifest"]["base_commit"],
                                                 "--report-json", str(build_dir / "canonical-verification.json")]
                      and step["cwd"] == str(root), "Canonical invocation changed")
        else:
            module = SPEC["pending_modules"][i - 1]
            c.require(step["requested_module"] == module and step["label"] == "build " + module
                      and step["command"] == ["lake", "build", module] and step["cwd"] == str(root / "lean")
                      and set(step["complete_products"]) == set(c.build_paths(module)),
                      "Streamed selected build or complete product set differs")
            for name, identity in step["complete_products"].items():
                c.require(full_record(c.regular_bytes(root, name), c) == identity,
                          "A provisional output changed before canonical acceptance")
    forbidden = c.APPLICATION_ACCEPTED_MODULES + SELECTED
    repeats = [line for text in logs for line in text.splitlines()
               if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(m) + r"(?![A-Za-z0-9_.])", line)
                      for m in forbidden)
               and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
    c.require(not repeats, "An accepted or reused original module was compiled again")
    report_raw = c.regular_bytes(build_dir, "canonical-verification.json")
    report = c.parse_json(report_raw, "Unchanged canonical13 FIRST result")
    c.validate_report(report, os.environ["GITHUB_SHA"])
    c.require(report["mode"] == "changed" and report["base"] == context["manifest"]["base_commit"]
              and report["requested_build_modules"] == sorted(c.APPLICATION_MODULES)
              and report["requested_audit_projects"] == [c.APPLICATION_PROJECT]
              and report["phases"]["build"]["selected_module_count"] == 13,
              "Canonical selected source/project scope differs")
    replay = report["phases"]["kernel_replay"]
    c.require(replay["module_count"] == replay["requested_replay_count"] == 13
              and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
              and replay["accepted_module_keys"] == preserved["final_new_module_keys"]
              and report["phases"]["axioms"]["endpoint_entries_checked"] == 20,
              "Thirteen actual FIRSTs and twenty source audits are mandatory")
    audit = report["endpoint_audits"][c.APPLICATION_PROJECT]
    c.require(audit["requested"] == c.APPLICATION_AUDITS
              and set(audit["observed_axioms"]) == set(c.APPLICATION_AUDITS)
              and all(isinstance(a,list) and set(a) <= c.AXIOMS for a in audit["observed_axioms"].values()),
              "Canonical full endpoint/axiom coverage differs")
    for module in c.APPLICATION_MODULES + c.APPLICATION_IMPORTED_MODULES:
        c.require(report["source_modules_sha256"][module] == c.sha(c.regular_bytes(root, c.source_path(module))),
                  "Canonical SAME current source binding differs")
    return {"schema": "p196-post220-streamed-canonical-completion-v1",
            "status": "FIVE_ORIGINAL_BUILDS_PRESERVED_THIRTEEN_FIRST_REPLAYS_PASSED",
            "source_commit": os.environ["GITHUB_SHA"], "canonical_report": c.record(report_raw),
            "streamed_progress": full_record(progress_raw, c), "streamed_raw_logs": records,
            "preservation": preserved, "reused_source_builds": 5, "remaining_source_builds": 8,
            "first_official_replays": 13, "full_source_audits": 20, "explicit_arguments": 373,
            "unexpected_original_compilations": repeats, "source_overwrites": 0, "ledger_entries_synthesized": 0,
            "full_imported_example_acceptance": "THIRTEEN_FILES_TWENTY_FULL_EXAMPLES_STILL_REQUIRED"}
