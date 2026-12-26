#!/usr/bin/env python3
"""Read-only authentication of completed original239 and every inherited authority.

No historical main, compiler, replay, downloader or restoration function is called.
The actual full acceptance and all earlier receipts are byte-pinned before parsing.
Original stat epochs are compared to each other, never to extracted archive inodes.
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
sys.dont_write_bytecode = True

PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-four-eighteen-nine-nine-source"
INPUTS_BLOB = "525a5f44808c7e7fdb58a0267a16ab416c1f2075"
SPEC_BLOB = "e3a7e73d41d84b9044ed06af91cbd91bd7c4773d"
_PACKET = Path(__file__).resolve(strict=True).parent

def require(ok, message):
    if not ok:
        raise RuntimeError(message)

def load_exact(root, name, expected, label):
    root = Path(root).resolve(strict=True)
    path = root.joinpath(*name.split("/"))
    require(path.is_file() and not path.is_symlink()
            and path.resolve(strict=True).relative_to(root).as_posix() == name,
            "Missing or redirected immutable source: " + label)
    raw = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    require(blob == expected, "Immutable source differs: " + label)
    loader = importlib.util.spec_from_file_location("native9_original239_" + label, path)
    require(loader is not None and loader.loader is not None, "Immutable loader unavailable")
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    require(module.__name__ != "__main__", "Historical main is not callable here")
    return module

c = load_exact(_PACKET, "native9_inputs.py", INPUTS_BLOB, "primitives")
spec_raw = c.regular_bytes(_PACKET, "original239-spec.json")
require(c.git_blob(spec_raw) == SPEC_BLOB, "Original239 specification differs")
SPEC = c.parse_json(spec_raw, "Original239 immutable specification")
RUNTIME = SPEC["runtime"]
PINS = {
    "restore_inputs.py": "c45f102b76910c1f090bbfe1fc8bbd1bc7026ddf",
    "admit_compiled223.py": "d3bff2e0cbbc0529031baf05108c1d4f52c07c8c",
    "target_constants.py": "3fb33afcb1284ce86336a11ee69f8db337ae6213",
}
PREPARE_SCHEMA = "p196-original235-eleven-compiled-preparation-v1"
INTAKE_SCHEMA = "p196-original235-eleven-compiled-continuation-intake-v1"
AFTER_SCHEMA = "p196-original235-eleven-compiled-continuation-after-v1"

def raw_record(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def stream_record(root, name):
    root = Path(root).resolve(strict=True)
    path = root
    for part in c._relative(name):
        path = path / part
        require(not path.is_symlink(), "Symlink in bound archive path: " + name)
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode), "Nonregular archive member: " + name)
    h = hashlib.sha256()
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    count = 0
    try:
        require(c._stable(os.fstat(fd)) == c._stable(before), "Archive member changed before open")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                block = stream.read(1024 * 1024)
                if not block:
                    break
                count += len(block)
                require(count <= before.st_size, "Archive member grew while hashing")
                h.update(block)
        require(count == before.st_size
                and c._stable(os.fstat(fd)) == c._stable(before)
                and c._stable(path.lstat()) == c._stable(before),
                "Archive member changed while hashing: " + name)
    finally:
        os.close(fd)
    return {"bytes": count, "sha256": h.hexdigest()}

def read_pinned_receipt(directory, name):
    expected = SPEC["raw_receipt_pins"][name]
    require(0 <= expected["bytes"] <= SPEC["current_receipt_single_raw_limit"],
            "Exact parent receipt exceeds the explicit raw bound")
    raw = c.regular_bytes(directory, name, max_bytes=expected["bytes"])
    c.check_record(raw, expected, "Complete original239 raw receipt " + name)
    return raw, c.parse_json(raw, "Complete original239 " + name)

def require_parent_scope():
    s = SPEC
    require((s["source_commit"], s["base_commit"], s["run_id"], s["job_id"], s["run_attempt"]) ==
            ("c556a4e6b998547d83bde0213ac4786c4f48f85e",
             "f18b71831cb4010e6c0b57b6a8be674bb164ef95", 51936138021, 160575988754, 1),
            "Original239 source/run identity differs")
    require(s["artifact"] == {
        "id": 17908720690,
        "name": "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-evidence-51936138021-1",
        "bytes": 1787226677,
        "sha256": "6238f62a4a91b2709c5327cf17ae6d0293201bfbffc6144b2dadc5e283988156"},
        "Original239 carrier identity differs")
    require(len(s["all_parent_modules"]) == len(set(s["all_parent_modules"])) == 63
            and set(s["all_parent_keys"]) == set(s["all_parent_modules"])
            and len(s["original_eighteen_modules"]) == 18
            and set(s["new_original_eighteen_keys"]) == set(s["original_eighteen_modules"])
            and len(s["owner_pins"]) == 25
            and s["expected_bound_payloads"] == 22642 and s["expected_total_files"] == 22643,
            "Original239 complete63/441/25/22642 scope differs")
    require(s["full_acceptance_bytes"] == 46854685
            and s["full_acceptance_raw_readback_before_runtime"] is False
            and s["current_receipt_single_raw_limit"] == 64 * 1024 * 1024
            and s["stdout_raw_file_limit"] == 32 * 1024 * 1024,
            "Artifact-only acceptance or separate raw visibility bounds changed")
    return True

def authenticate_parent_directory(directory, checkout):
    require_parent_scope()
    directory, checkout = Path(directory).resolve(strict=True), Path(checkout).resolve(strict=True)
    expected_view = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    for part in ("serotine90-ten-four-eighteen-nine-nine-source-original247-donor",
                 "original", "original239"):
        expected_view = expected_view / part
        require(expected_view.is_dir() and not expected_view.is_symlink(),
                "Redirected or missing exact247 nested original239 view")
    require(directory == expected_view, "Wrong exact247 nested original239 directory")
    binding_raw, binding = read_pinned_receipt(directory, "artifact-bindings.json")
    require(binding["source_commit"] == SPEC["source_commit"]
            and str(binding["run_id"]) == str(SPEC["run_id"])
            and str(binding["run_attempt"]) == "1"
            and binding["missing"] == [] and binding["custody_errors"] == [],
            "Original239 successful complete custody differs")
    files = binding["files"]
    require(isinstance(files, dict) and len(files) == 22642
            and "artifact-bindings.json" not in files, "Wrong complete original239 inventory")
    disk = set()
    for path in directory.rglob("*"):
        require(not path.is_symlink(), "Symlink in original239 carrier")
        if path.is_file():
            disk.add(path.relative_to(directory).as_posix())
        else:
            require(path.is_dir(), "Special original239 carrier member")
    require(disk == set(files) | {"artifact-bindings.json"}, "Unbound or missing original239 member")
    for name, pin in files.items():
        c._relative(name)
        require(isinstance(pin, dict) and set(pin) == {"bytes", "sha256"}
                and type(pin["bytes"]) is int and pin["bytes"] >= 0
                and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]),
                "Invalid complete original239 member record")
        require(stream_record(directory, name) == pin, "Original239 member bytes differ: " + name)
    for name, pin in SPEC["fixed_files"].items():
        raw = c.regular_bytes(directory, name)
        require(c.git_blob(raw) == pin and c.regular_bytes(checkout, name) == raw,
                "Original239 source-separated authority changed: " + name)
    for name, pin in SPEC["owner_pins"].items():
        raw = c.regular_bytes(directory, name)
        require(c.git_blob(raw) == pin and c.regular_bytes(checkout, name) == raw,
                "Original239 current/archived owner differs: " + name)
    # This frozen central owner admits the external423 supplier in the current checkout.
    # It was not an original239 archived input; the exact25 historical owners remain checked above.
    registry = SPEC["central_registry"]
    raw = c.regular_bytes(checkout, registry["path"])
    require(c.git_blob(raw) == registry["git_blob"],
            "The frozen current supplier central registry differs")
    projects = c.parse_json(raw, "Unchanged central registry")["projects"]
    require(registry["supplier_module"] in projects[registry["supplier_project"]]["modules"]
            and registry["supplier_module"] in projects[registry["supplier_project"]]["roots"],
            "Original423's existing central ownership differs")
    workflow_raw = c.regular_bytes(directory, SPEC["workflow"])
    require(c.git_blob(workflow_raw) == SPEC["workflow_git_blob"],
            "Original239 actual active workflow differs")
    parent = load_exact(checkout, SPEC["packet"] + "/restore_inputs.py",
                        PINS["restore_inputs.py"], "parent239_core")
    admission = load_exact(checkout, SPEC["packet"] + "/admit_compiled223.py",
                           PINS["admit_compiled223.py"], "parent239_admission")
    admission.require_bound_admission()
    require(admission.SPEC == c.parse_json(c.regular_bytes(
                directory, SPEC["packet"] + "/compiled223-admission-spec.json"), "Archived parent admission"),
            "The complete original239 admission specification changed")
    parent.require_application_target_pins()
    require(parent.APPLICATION_MODULES == SPEC["original_eighteen_modules"]
            and parent.APPLICATION_BLOBS == SPEC["original_eighteen_source_blobs"]
            and {**parent.APPLICATION_ACCEPTED_KEYS, **SPEC["new_original_eighteen_keys"]}
                == SPEC["all_parent_keys"],
            "Parent target/key scope differs")
    raw_manifest = c.regular_bytes(directory, SPEC["packet"] + "/candidate-inputs.json")
    manifest = c.parse_json(raw_manifest, "Complete bound original239 manifest")
    require(c.git_blob(raw_manifest) == SPEC["bound_manifest_git_blob"]
            and manifest == parent.expected_manifest(PINS["restore_inputs.py"], SPEC["base_commit"]),
            "Complete actual239 manifest differs")
    reader = admission.load_reader_authority(checkout)
    prefix = SPEC["nested_original235_prefix"]
    nested = admission.read_future_carrier(directory / prefix, checkout, reader)
    nested_raw = c.regular_bytes(directory, prefix + "artifact-bindings.json",
                                 max_bytes=admission.SPEC["future_carrier"]["binding_pin"]["bytes"])
    require({name for name in files if name.startswith(prefix)} ==
                {prefix + name for name in nested["binding"]["files"]} | {prefix + "artifact-bindings.json"}
            and files[prefix + "artifact-bindings.json"] == raw_record(nested_raw)
            and all(files[prefix + name] == pin for name, pin in nested["binding"]["files"].items()),
            "Original239 did not preserve the whole exact original235 carrier")
    expected_views = {"compiled235_carrier": prefix}
    for tag, key in (("original231", "original231_view"), ("original223", "original223_view"),
                     ("original218", "original218_view"), ("original215", "original215_view"),
                     ("original211", "original211_view"), ("continuation202", "original208_view")):
        expected_views[tag] = prefix + admission.SPEC["future_carrier"][key]
    require(binding["preserved_original_view_prefixes"] == expected_views,
            "Original239 nested historical view map differs")
    old = admission.load_original235_core(nested)
    admission.require_current_core(parent, old)
    validated = admission.validate_original235(nested, old)
    return {"directory": directory, "checkout": checkout, "binding": binding,
            "binding_raw": binding_raw, "parent_core": parent, "admission": admission,
            "old": old, "validated": validated, "manifest": manifest, "manifest_raw": raw_manifest}

def validate_parent_restore_intake(bundle, old, parent, selected, manifest, intake):
    directory, inner = bundle["directory"], bundle["inner208"]
    raw_manifest = old.regular_bytes(directory, SPEC["packet"] + "/candidate-inputs.json")
    expected = {
        "schema": "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-application",
        "status": old.APPLICATION_SUCCESS,
        "carrier_commit": SPEC["source_commit"],
        "candidate_base_commit": SPEC["base_commit"],
        "candidate_manifest": old.record(raw_manifest),
        "target_modules": old.APPLICATION_MODULES,
        "requested_new_audits": old.APPLICATION_AUDITS,
        "explicit_endpoint_argument_counts": old.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,
        "complete_source_public_types": old.APPLICATION_PUBLIC_TYPES,
        "public_result_types": old.APPLICATION_RESULT_TYPES,
        "accepted_module_keys": old.APPLICATION_ACCEPTED_KEYS,
        "imported_module_keys": old.APPLICATION_IMPORTED_KEYS,
        "retained_not_imported_modules": old.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,
        "dependency_donors": old.APPLICATION_MODULE_DONORS,
        "acceptance_authorities": old.APPLICATION_ACCEPTANCE_AUTHORITIES,
        "acquisition_carrier": old.carrier_metadata(),
        "carrier_binding": old.record(old.regular_bytes(bundle["inner211"], "artifact-bindings.json")),
        "carrier_raw_receipts": {
            name: old.record(old.regular_bytes(bundle["inner211"], name))
            for name in old.CARRIER211["raw_receipt_pins"]},
        "carrier_original208_view": old.CARRIER211["original208_view"],
        "producers": {"continuation202": old.producer_receipt("continuation202")},
        "original_producer_histories": {"continuation202": old.original_producer_history(parent)},
        "original_bindings": {"continuation202": old.record(old.regular_bytes(inner, "artifact-bindings.json"))},
        "original_raw_receipts": {"continuation202": {
            name: old.record(old.regular_bytes(inner, name))
            for name in old.CONTINUATION_PRODUCER["raw_receipt_pins"]}},
        "used_original_files": {"continuation202": {
            **copy.deepcopy(bundle["inner208_binding"]["files"]),
            "artifact-bindings.json": old.record(old.regular_bytes(inner, "artifact-bindings.json"))}},
        "dependency_original_files": {
            module: {name: old.application_input_path(module, name)
                     for name in [old.source_path(module), *old.build_paths(module)]}
            for module in old.APPLICATION_ACCEPTED_MODULES},
        "known_absent_accepted_ledger_keys": old.APPLICATION_KNOWN_ABSENT_KEYS,
        "provenance_only_modules": old.APPLICATION_PROVENANCE_ONLY_MODULES,
        "target_products_absent": [name for module in SPEC["original_eighteen_modules"] for name in old.build_paths(module)],
        "target_ledger_entry_absent": True,
    }
    for name, value in expected.items():
        require(intake[name] == value, "Historical original239 intake differs: " + name)
    for name in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                 "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
        require(intake[name] == 0, "Historical restoration executed forbidden work: " + name)
    install = {name: old.record(selected[module][name])
               for module in old.APPLICATION_ACCEPTED_MODULES for name in old.build_paths(module)}
    install[old.LEDGER] = old.record(parent["ledger_raw"])
    require(len(install) == 316 and intake["validated_install_plan"] == intake["installed_original_files"] == install
            and len(intake["installed_dependency_fingerprints"]) == 315
            and set(intake["installed_dependency_fingerprints"]) == set(install) - {old.LEDGER},
            "Historical original239 restored315/316 scope differs")
    for module in old.APPLICATION_ACCEPTED_MODULES:
        for name in [old.source_path(module), *old.build_paths(module)]:
            require(old.regular_bytes(directory, name) == selected[module][name],
                    "Original239 changed an accepted source/product: " + name)
        for name in old.build_paths(module):
            old._c.check_fingerprint(old._t, old.regular_bytes(directory, name),
                                     intake["installed_dependency_fingerprints"][name], name)
    require(old.parse_json(old.regular_bytes(directory, old.LEDGER), "Completed239 ledger") ==
                {**parent["ledger"], **SPEC["new_original_eighteen_keys"]}
            and len(parent["ledger_raw"]) == 7514
            and all(module not in parent["ledger"] for module in SPEC["original_eighteen_modules"]),
            "Original239 genuine ledger changed or contains a fresh key")
    membership = old.observed_ledger_membership(parent["ledger"])
    absent = [module for module in old.APPLICATION_ACCEPTED_MODULES if not membership[module]["present"]]
    require(intake["observed_ledger_membership"] == membership
            and intake["absent_accepted_ledger_keys"] == absent
            and intake["separately_accepted_keys_absent_from_live_ledger"] ==
                {module: old.APPLICATION_ACCEPTED_KEYS[module] for module in absent}
            and intake["foundation_entry_present_in_original_ledger"] == (old.FOUNDATION in parent["ledger"])
            and intake["live_ledger"] == {
                "donor": "continuation202", "path": old.LEDGER,
                **old.record(parent["ledger_raw"]), "entries_synthesized": 0}
            and intake["preserved_original_ledgers"] == {
                "continuation202": {"path": old.LEDGER,
                                   **old.record(parent["ledger_raw"]), "installed_live": True}},
            "Historical original239 ledger membership differs")
    helper_records = {}
    for tag, row in old.APPLICATION_AUTHORITY_HELPERS.items():
        raw = old.regular_bytes(directory, row["path"])
        require(old.git_blob(raw) == row["git_blob"], "Historical authority helper changed")
        helper_records[tag] = {"path": row["path"], "git_blob": row["git_blob"], **old.record(raw)}
    require(intake["authority_helpers"] == helper_records, "Historical helper receipt differs")
    protected = intake["protected_checkout_files"]
    mandatory = set(old.CONTROLS) | set(old.APPLICATION_OWNER_PINS) | set(old.APPLICATION_SUPPORT_FILES)
    mandatory |= {row["path"] for row in old.APPLICATION_AUTHORITY_HELPERS.values()}
    mandatory |= {old.source_path(module) for module in old.APPLICATION_ACCEPTED_MODULES}
    mandatory |= set(SPEC["fixed_files"])
    mandatory |= {row["path"] for row in manifest["imported_audit_inputs"]}
    mandatory |= {row["source_path"] for row in manifest["targets"]}
    mandatory |= {row["source_checkpoint_path"] for row in manifest["targets"]}
    require(mandatory <= set(protected) and set(protected) <= set(bundle["binding"]["files"]),
            "Original239 protected-source coverage has an unrecorded omission")
    for name, identity in protected.items():
        old.check_record(old.regular_bytes(directory, name), identity, "Original239 protected source: " + name)
    require(isinstance(intake["protected_absent_agents_files"], list),
            "Original239 absent-instruction record differs")
    return install



def expected_preparation(context):
    c, a, v = context["current"], context["admission"], context["validated"]
    bundle = v["bundle"]
    original_carrier = Path("/home/runner/work/_temp") / (RUNTIME + "-compiled235-carrier-donor")
    original_views = a.SPEC["future_carrier"]
    return {
        "schema": PREPARE_SCHEMA,
        "status": "EXACT_ORIGINAL235_AND_NESTED_AUTHORITIES_AUTHENTICATED",
        "source_commit": SPEC["source_commit"],
        "current_manifest": c.record(context["manifest_raw"]),
        "immutable_helpers": dict(PINS),
        "future_carrier": a.SPEC["future_carrier"],
        "future_binding": c.record(bundle["carrier_raw_binding"]),
        "original235_binding": v["receipt"]["original235_binding"],
        "original231_binding": v["receipt"]["original231_binding"],
        "original223_binding": v["receipt"]["original223_binding"],
        "original218_binding": v["receipt"]["original218_binding"],
        "original215_binding": v["receipt"]["original215_binding"],
        "original211_binding": v["receipt"]["original211_binding"],
        "original208_binding": v["receipt"]["original208_binding"],
        "carrier_directory": str(original_carrier),
        "original235_directory": str(original_carrier),
        "original231_directory": str(original_carrier / original_views["original231_view"]),
        "original223_directory": str(original_carrier / original_views["original223_view"]),
        "original218_directory": str(original_carrier / original_views["original218_view"]),
        "original215_directory": str(original_carrier / original_views["original215_view"]),
        "original211_directory": str(original_carrier / original_views["original211_view"]),
        "logical208_directory": str(original_carrier / original_views["original208_view"]),
        "logical208_view": a.SPEC["future_carrier"]["original208_view"],
        "original_admission": v["receipt"],
        "accepted_modules": 45, "accepted_products": 315,
        "compiled_pending_modules": 11, "compiled_pending_products": 77,
        "first_replays_pending": 18, "full_source_audits_pending": 29,
        "archive_acquisitions_by_helper": 0, "archive_zip_hash_checked_by_helper": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
    }


def validate_preparation(context):
    c = context["current"]
    raw, receipt = context["receipts"][RUNTIME + "-compiled-prefix-preparation.json"]
    assert receipt == expected_preparation(context)
    return receipt, raw


def validate_restore_receipt(context):
    c, v = context["current"], context["validated"]
    preparation, preparation_raw = validate_preparation(context)
    raw, receipt = context["receipts"][RUNTIME + "-compiled-prefix-intake.json"]
    assert receipt["schema"] == INTAKE_SCHEMA
    assert receipt["status"] == "ELEVEN_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_EIGHTEEN_FIRST_REPLAYS_PENDING"
    assert receipt["source_commit"] == SPEC["source_commit"]
    assert receipt["current_manifest"] == c.record(context["manifest_raw"])
    assert receipt["current_accepted_intake"] == c.record(context["intake_raw"])
    assert receipt["preparation_receipt"] == c.record(preparation_raw)
    assert receipt["immutable_helpers"] == PINS
    assert receipt["admission"] == v["receipt"]
    assert receipt["copy_plan_records"] == v["receipt"]["original_product_records"]
    assert receipt["original_pending_module_keys"] == v["receipt"]["original_pending_module_keys"]
    assert receipt["copied_products"] == 77
    assert receipt["compiler_invocations"] == receipt["kernel_replay_invocations"] == 0
    assert receipt["ledger_entries_synthesized"] == receipt["source_overwrites"] == 0
    snapshot = receipt["snapshot"]
    assert snapshot["current_source_commit"] == SPEC["source_commit"]
    assert snapshot["current_base_commit"] == context["manifest"]["base_commit"]
    assert snapshot["accepted_product_fingerprints"] == context["intake"]["installed_dependency_fingerprints"]
    assert receipt["before"] == {
        "status": "ORIGINAL392_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 315, "preserved_compiled_pending_products": 77,
        "original_pending_module_keys": v["receipt"]["original_pending_module_keys"],
        "final_new_module_keys": {}, "final_product_records": {},
        "genuine_baseline_ledger": c.record(v["ledger_raw"]),
        "current_ledger": c.record(v["ledger_raw"]),
        "first_replay_and_full_audit_acceptance": "CURRENT_CANONICAL_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
    return receipt, raw




def authenticate_original239_semantics(context):
    directory, checkout = context["directory"], context["checkout"]
    t, a, v = context["parent_core"], context["admission"], context["validated"]
    manifest = context["manifest"]
    receipts = {}
    for name in SPEC["raw_receipt_pins"]:
        if name == "artifact-bindings.json":
            receipts[name] = (context["binding_raw"], context["binding"])
        else:
            receipts[name] = read_pinned_receipt(directory, name)
    context["receipts"] = receipts
    intake_raw, intake = receipts[RUNTIME + "-intake.json"]
    ledger_raw, ledger = receipts[t.LEDGER]
    require(ledger == {**v["ledger"], **SPEC["new_original_eighteen_keys"]}
            and not (set(v["ledger"]) & set(SPEC["new_original_eighteen_keys"]))
            and len(ledger_raw) == 10148 and len(v["ledger_raw"]) == 7514,
            "Actual239 ledger is not the genuine baseline plus its18 actual keys")
    inherited_bundle = {**v["bundle"], "directory": directory, "binding": context["binding"]}
    install_records = validate_parent_restore_intake(
        inherited_bundle, t, v["parent"], v["selected_old"], manifest, intake)
    clone_context = {
        "current": t, "admission": a, "validated": v,
        "manifest": manifest, "manifest_raw": context["manifest_raw"],
        "root": directory, "tmp": directory, "intake": intake, "intake_raw": intake_raw,
        "receipts": receipts,
    }
    prefix, prefix_raw = validate_restore_receipt(clone_context)
    snapshot = prefix["snapshot"]
    require(snapshot["schema"] == a.SNAPSHOT_SCHEMA
            and snapshot["status"] == "EXACT392_FINGERPRINTS_BEFORE_NATIVE"
            and snapshot["current_source_commit"] == SPEC["source_commit"]
            and snapshot["current_base_commit"] == SPEC["base_commit"]
            and snapshot["current_manifest_record"] == t.record(context["manifest_raw"])
            and snapshot["original235_binding"] == v["receipt"]["original235_binding"]
            and snapshot["future_transport_binding"] == v["receipt"]["future_transport_binding"]
            and snapshot["original_pending_module_keys"] == v["receipt"]["original_pending_module_keys"]
            and snapshot["original_product_records"] == v["receipt"]["original_product_records"]
            and snapshot["genuine_ledger"] == t.record(v["ledger_raw"])
            and snapshot["expected_final_new_modules"] == t.APPLICATION_MODULES
            and snapshot["historical_original235_after336_claimed"] is False
            and snapshot["source_overwrites"] == snapshot["ledger_entries_synthesized"] == 0,
            "Actual239 complete392-before snapshot differs")
    protected = snapshot["protected_checkout_files"]
    require(set(intake["protected_checkout_files"]) <= set(protected),
            "Actual239 source-preservation snapshot omitted a protected path")
    for name, pin in protected.items():
        t.check_record(t.regular_bytes(directory, name), pin,
                       "Archived original239 protected checkout source: " + name)
    for name in snapshot["protected_absent_agents_files"]:
        require(not (directory / name).exists() and not (directory / name).is_symlink(),
                "An originally absent instruction path appeared in the carrier")
    report_raw, report = receipts[RUNTIME + "-verification.json"]
    full_audit_raw, full_audits = receipts[RUNTIME + "-full-imported-audits.json"]
    t.validate_report(report, SPEC["source_commit"])
    require(report["source_commit"] == SPEC["source_commit"]
            and report["mode"] == "changed" and report["base"] == SPEC["base_commit"]
            and report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
            and report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
            and report["phases"]["build"]["selected_module_count"] == 18
            and report["phases"]["axioms"]["endpoint_entries_checked"] == 29,
            "Actual239 canonical complete18/29 scope differs")
    replay = report["phases"]["kernel_replay"]
    require(replay["module_count"] == replay["requested_replay_count"] == 18
            and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
            and replay["accepted_module_keys"] == SPEC["new_original_eighteen_keys"],
            "Actual239's18 FIRST keys differ")
    audit = report["endpoint_audits"][t.APPLICATION_PROJECT]
    require(audit["requested"] == t.APPLICATION_AUDITS
            and set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)
            and all(isinstance(value, list) and set(value) <= t.AXIOMS
                    for value in audit["observed_axioms"].values()),
            "Actual239 exact29 axiom declarations differ")
    require(report["verification_script_sha256"] ==
                hashlib.sha256(c.regular_bytes(directory, "tools/verify.py")).hexdigest()
            and report["verification_support_sha256"]["lean_source.py"] ==
                hashlib.sha256(c.regular_bytes(directory, "tools/lean_source.py")).hexdigest(),
            "Original239 canonical engine/source-parser binding differs")
    for name in t.CONTROLS:
        require(t.regular_bytes(checkout, name) == t.regular_bytes(directory, name),
                "Current protected control differs from original239: " + name)
    expected_modules = [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES]
    require(expected_modules == SPEC["all_parent_modules"]
            and len(expected_modules) == len(set(expected_modules)) == 63,
            "Original239 complete module ordering differs")
    products, source_records = {}, {}
    for module in expected_modules:
        name = t.source_path(module)
        source = t.regular_bytes(directory, name)
        expected_source = (t.APPLICATION_BLOBS[module] if module in t.APPLICATION_MODULES
                           else t.APPLICATION_ACCEPTED_SOURCE_BLOBS[module])
        require(t.git_blob(source) == expected_source and t.regular_bytes(checkout, name) == source
                and report["source_modules_sha256"][module] == t.sha(source),
                "Actual239 retained current/source/report mismatch: " + module)
        source_records[name] = c.record(source)
        for name in t.build_paths(module):
            data = c.regular_bytes(directory, name, max_bytes=64 * 1024 * 1024)
            require(raw_record(data) == context["binding"]["files"][name],
                    "Actual239 product differs from its complete inventory")
            products[name] = data
        stem = t.object_stem(module)
        require(t.replay_key(products[stem + ".olean"], products[stem + ".trace"])
                == SPEC["all_parent_keys"][module],
                "Original239 SAME-object key mismatch: " + module)
    require(len(products) == 441, "Original239 does not contain all441 exact products")
    for target in manifest["targets"]:
        module = target["module"]
        raw = t.regular_bytes(directory, target["source_path"])
        require(raw == t.regular_bytes(directory, target["source_checkpoint_path"])
                and t.declared_audits(module, raw) == t.APPLICATION_SOURCE_AUDITS[module]
                and v["parser"].imports(raw.decode("utf-8")) == t.APPLICATION_IMPORTS[module],
                "Original239 target source/import/print mismatch")
        t.require_application_audit_contract(manifest, module, raw)

    require(full_audits["schema"] ==
                "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits-v1"
            and full_audits["status"] == "ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"
            and full_audits["source_commit"] == SPEC["source_commit"]
            and full_audits["inputs"] == manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
            and full_audits["full_example_count"] == 29 and len(full_audits["results"]) == 18
            and full_audits["accepted_input_compilations"] == full_audits["kernel_replay_invocations"] == 0,
            "Original239 full imported statement scope differs")
    before = full_audits["all441_product_fingerprints_before"]
    after = full_audits["all441_product_fingerprints_after"]
    require(before == after and set(after) == set(products)
            and full_audits["ledger_before"] == full_audits["ledger_after"] == t.record(ledger_raw),
            "Original239 actual final441 and ledger preservation differs")
    accepted = snapshot["accepted_product_fingerprints"]
    pending = snapshot["installed_pending_fingerprints"]
    require(accepted == intake["installed_dependency_fingerprints"]
            and len(accepted) == 315 and len(pending) == 77
            and set(pending) == set(v["selected_products"])
            and not (set(accepted) & set(pending))
            and all(after[name] == fingerprint for name, fingerprint in {**accepted, **pending}.items()),
            "Actual239's392 before fingerprints were not preserved through the final441 epoch")
    for name, data in products.items():
        t._c.check_fingerprint(t._t, data, after[name], "Original239 recorded fingerprint: " + name)
        if name in v["selected_products"]:
            require(data == v["selected_products"][name],
                    "An original235 reused compiled byte changed in actual239")
        elif name in install_records:
            t.check_record(data, install_records[name], "Actual239 original315 byte preservation")
    work = directory / "full-imported-audits"
    expected_names = {"Audit" + str(i) + suffix for i in range(18) for suffix in (".lean", ".log")}
    require(work.is_dir() and not work.is_symlink()
            and {path.name for path in work.iterdir()} == expected_names
            and all(path.is_file() and not path.is_symlink() for path in work.iterdir()),
            "Original239 imported work files were omitted or output objects were added")
    for ordinal, (row, outcome) in enumerate(zip(t.APPLICATION_IMPORTED_AUDIT_INPUTS, full_audits["results"], strict=True)):
        raw = t.regular_bytes(directory, row["path"])
        require(t.git_blob(raw) == row["git_blob"] == outcome["source_git_blob"]
                and outcome["source"] == t.record(raw)
                and outcome["module"] == row["module"] and outcome["endpoints"] == row["endpoints"]
                and outcome["explicit_arguments"] == row["explicit_arguments"] and outcome["returncode"] == 0
                and type(outcome["elapsed_seconds"]) in (int, float)
                and 0 <= outcome["elapsed_seconds"] <= 61,
                "Original239 imported source/outcome differs: " + str(ordinal))
        text = raw.decode("utf-8")
        require(len(re.findall(r"^example\b", text, re.MULTILINE)) == len(row["endpoints"]),
                "Original239 imported example count differs")
        for endpoint in row["endpoints"]:
            header = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example",
                            t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
            require(text.count(header + " := by") == 1, "Original239 complete imported header differs")
        name, log_name = "Audit" + str(ordinal) + ".lean", "Audit" + str(ordinal) + ".log"
        require(t.regular_bytes(work, name) == raw
                and outcome["command"] == ["lake", "env", "lean",
                    "/home/runner/work/_temp/" + RUNTIME + "-full-imported-audits/" + name]
                and outcome["log"] == t.record(t.regular_bytes(work, log_name)),
                "Original239 exact imported command/raw log differs")
    log_raw = c.regular_bytes(directory, RUNTIME + "-verification.log", max_bytes=16 * 1024 * 1024)
    log_text = log_raw.decode("utf-8", errors="strict")
    compiled_lines = [line for line in log_text.splitlines()
                      if any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
    def has_module(line, module):
        return re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line)
    repeated = [line for line in compiled_lines if any(has_module(line, module)
                for module in t.APPLICATION_ACCEPTED_MODULES + a.SPEC["selected_modules"])]
    require(not repeated, "Actual239 repeated an accepted or retained compilation")
    remaining = [module for module in t.APPLICATION_MODULES if module not in a.SPEC["selected_modules"]]
    require(len(remaining) == 7, "Original239 seven new-build scope differs")
    new_keys = dict(SPEC["new_original_eighteen_keys"])
    final_records = {name: t.record(raw) for name, raw in products.items()}
    preservation = {
        "status": "ORIGINAL392_PRESERVATION_PASSED_AFTER",
        "preserved_accepted_products": 315, "preserved_compiled_pending_products": 77,
        "original_pending_module_keys": dict(v["receipt"]["original_pending_module_keys"]),
        "final_new_module_keys": new_keys, "final_product_records": final_records,
        "genuine_baseline_ledger": t.record(v["ledger_raw"]), "current_ledger": t.record(ledger_raw),
        "first_replay_and_full_audit_acceptance": "CURRENT_CANONICAL_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
    canonical = {
        "schema": "p196-original235-eleven-compiled-canonical-continuation-v1",
        "status": "ELEVEN_ORIGINAL_BUILDS_PRESERVED_EIGHTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": SPEC["source_commit"],
        "original_source_commit": a.SPEC["original235"]["source_commit"],
        "original_run_id": a.SPEC["original235"]["run_id"],
        "preservation": preservation, "reused_source_builds": 11, "remaining_source_builds": 7,
        "first_official_replays": 18, "full_source_audits": 29, "explicit_arguments": 321,
        "unexpected_original_compilations": repeated,
        "observed_new_compilation_modules_in_displayed_log": [
            module for module in remaining if any(has_module(line, module) for line in compiled_lines)],
        "remaining_build_authority": "ALL49_ABSENT_BEFORE_SUCCESSFUL_CANONICAL_BUILD_AND_PRESENT_AFTER",
        "displayed_build_log_may_be_truncated": True,
        "full_imported_example_acceptance": "EIGHTEEN_FILES_TWENTYNINE_FULL_EXAMPLES_STILL_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
    after_raw, resumed = receipts[RUNTIME + "-compiled-prefix-after.json"]
    expected_after = {
        "schema": AFTER_SCHEMA, "status": "ELEVEN_ORIGINAL_BUILDS_PRESERVED_EIGHTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": SPEC["source_commit"], "current_manifest": t.record(context["manifest_raw"]),
        "current_accepted_intake": t.record(intake_raw), "original_admission": prefix["admission"],
        "intake_receipt": t.record(prefix_raw),
        "canonical_report": t.record(report_raw), "canonical_log": t.record(log_raw),
        "canonical_completion": canonical, "preservation": preservation,
        "original_compiled_modules": 11, "original_compiled_products_unchanged": 77,
        "accepted_products_unchanged": 315, "preserved_before_native_products": 392,
        "current_final_products": 441, "new_first_replays": 18,
        "unexpected_original_compilations": repeated,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "full_imported_example_acceptance": "CURRENT_FINAL_CHECKER_STILL_REQUIRED",
    }
    require(resumed == expected_after, "The whole original239 after receipt differs from its preserved epoch")
    context.update({
        "intake": intake, "intake_raw": intake_raw, "prefix": prefix, "prefix_raw": prefix_raw,
        "after": resumed, "after_raw": after_raw, "report": report, "report_raw": report_raw,
        "full_audits": full_audits, "full_audit_raw": full_audit_raw, "audit": audit,
        "ledger": ledger, "ledger_raw": ledger_raw, "products": products,
        "source_records": source_records, "unexpected_compilations": repeated,
    })
    return context


def validate_complete_parent_acceptance(context):
    t = context["parent_core"]
    intake = context["intake"]
    new_keys = dict(SPEC["new_original_eighteen_keys"])
    audit = context["audit"]
    full_audit_raw = context["full_audit_raw"]
    unexpected = context["unexpected_compilations"]
    records = {}
    for module in t.APPLICATION_ACCEPTED_MODULES:
        source = t.regular_bytes(context["directory"], t.source_path(module))
        records[module] = {
            "source_sha256": t.sha(source), "accepted_key": t.APPLICATION_ACCEPTED_KEYS[module],
            "donor": t.APPLICATION_MODULE_DONORS[module], "unchanged_file_count": 8,
        }
    new_products = {
        name: t.record(context["products"][name])
        for module in t.APPLICATION_MODULES for name in t.build_paths(module)
    }
    continuation = {
        "intake": context["prefix"],
        "intake_receipt": t.record(context["prefix_raw"]),
        "after_receipt": t.record(context["after_raw"]),
        "original235": context["validated"]["receipt"],
    }
    result = {
        "source_commit": SPEC["source_commit"],
        "status": "EXACT_NEW_MODULES_ACCEPTED",
        "fresh_modules": list(t.APPLICATION_MODULES),
        "fresh_replay_keys": new_keys,
        "audited_endpoints": list(t.APPLICATION_AUDITS),
        "full_imported_example_audits": {"receipt":t.record(full_audit_raw), "files":18, "examples":29,
                                        "inputs":t.APPLICATION_IMPORTED_AUDIT_INPUTS, "all441_products_unchanged":True},
        "observed_axioms": audit["observed_axioms"],
        "dependency_identities_unchanged": records,
        "imported_module_keys": dict(t.APPLICATION_IMPORTED_KEYS),
        "original_dependency_products_and_stat_fingerprints_unchanged": True,
        "original_dependency_product_count": 315,
        "original_compiled_modules_reused": 11,
        "remaining_source_compilations": 7,
        "original_compiled_product_count": 77,
        "original_compiled_products_and_current_stat_fingerprints_unchanged": True,
        "preserved_before_native_product_count": 392,
        "original_pending_module_keys": continuation["intake"]["original_pending_module_keys"],
        "original_compiled_product_records": continuation["intake"]["copy_plan_records"],
        "compiled_prefix_intake": continuation["intake_receipt"],
        "compiled_prefix_after": continuation["after_receipt"],
        "original_failed235_admission": continuation["original235"],
        "unrelated_future_carrier_proof_results_admitted": 0,
        "explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
        "complete_source_public_types": dict(t.APPLICATION_PUBLIC_TYPES),
        "public_result_types": dict(t.APPLICATION_RESULT_TYPES),
        "retained_not_imported_modules": list(t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
        "original_producers": intake["producers"],
        "original_producer_histories": intake["original_producer_histories"],
        "original_bindings": intake["original_bindings"],
        "original_raw_receipts": intake["original_raw_receipts"],
        "original_authority_helpers": intake["authority_helpers"],
        "original_live_ledger": intake["live_ledger"],
        "known_absent_accepted_ledger_keys": intake["known_absent_accepted_ledger_keys"],
        "observed_ledger_membership": intake["observed_ledger_membership"],
        "absent_accepted_ledger_keys": list(intake["absent_accepted_ledger_keys"]),
        "separately_accepted_keys_absent_from_live_ledger": intake["separately_accepted_keys_absent_from_live_ledger"],
        "preserved_original_ledgers": intake["preserved_original_ledgers"],
        "foundation_entry_present_in_original_ledger": intake["foundation_entry_present_in_original_ledger"],
        "fresh_build_products": new_products,
        "unexpected_dependency_build_log_lines": unexpected,
        "provenance_only_modules": list(t.APPLICATION_PROVENANCE_ONLY_MODULES),
        "evidence_limit": "Eleven complete original235 pending compiled modules and seven remaining source compilations receive eighteen FIRST official SAME-object replays and29 complete registered source audits with321 explicit arguments. Eighteen byte-pinned imported-example files compile every complete unspecialized statement and result. All45 old accepted sources,315 products and24 owners remain authenticated. All392 pre-native product bytes and full stat fingerprints remain unchanged, and all441 final products remain unchanged across imported audits. The genuine7514-byte completed208 ledger receives exactly eighteen actual same-object keys. One physical original235 carrier preserves complete original231/223/218/215/211/208 history. The archived331b admission validates original223's three complete sets21 without any historical main or proof execution; their original235 byte identity and the historical336 before snapshot remain separate from the current392 epoch. Original235 failed during build before official replay and audits. Its exact raw report is pinned before parsing; two partial ilean files and all47 missing product paths supply no pending object admission or accepted credit. All older source, receipt, instruction, ledger and authority predicates remain in force.",
        "scope_limit": "Every selected generic, numeric and actual-orbit statement retains its complete original admissibility, SAME-row joins, clocks, supplied canonical target, width and age premises. The fifth/sixth-column returns and ten-thirteen profiles retain their full correlated conclusions; both closed finite controls retain their exact result types. These necessary restrictions and finite controls do not establish actual196 occurrence, unrestricted history realization or a resolution of P196.",
    }
    raw, acceptance = context["receipts"][RUNTIME + "-acceptance.json"]
    require(len(raw) == 46854685 and acceptance == result,
            "The COMPLETE original239 acceptance differs from its exact checker construction")
    context["acceptance"] = acceptance
    context["acceptance_raw"] = raw
    return context

def authenticate_original239(directory, checkout):
    context = authenticate_parent_directory(directory, checkout)
    authenticate_original239_semantics(context)
    validate_complete_parent_acceptance(context)
    t = context["parent_core"]
    context["compact_authority"] = {
        "schema": "p196-original239-complete-authority-validated-v1",
        "status": "FULL_ORIGINAL239_AND_INHERITED_AUTHORITIES_AUTHENTICATED",
        "source_commit": SPEC["source_commit"], "base_commit": SPEC["base_commit"],
        "run_id": SPEC["run_id"], "job_id": SPEC["job_id"], "run_attempt": 1,
        "artifact": copy.deepcopy(SPEC["artifact"]),
        "complete_bound_payloads": 22642, "complete_total_files": 22643,
        "raw_receipt_pins": copy.deepcopy(SPEC["raw_receipt_pins"]),
        "complete_acceptance_validated": True,
        "complete_acceptance_raw_readback_before_runtime": False,
        "parent_accepted_modules": 63, "parent_products": 441,
        "parent_owner_files": 25,
        "parent_prior_product_epoch": 392, "parent_final_product_epoch": 441,
        "parent_first_replays": 18, "parent_full_endpoints": 29, "parent_explicit_arguments": 321,
        "accepted_keys": copy.deepcopy(SPEC["all_parent_keys"]),
        "genuine_ledger": c.record(context["ledger_raw"]),
        "owner_pins": copy.deepcopy(SPEC["owner_pins"]),
        "source_records": copy.deepcopy(context["source_records"]),
        "nested_original235_binding": c.record(context["validated"]["bundle"]["raw_binding"]),
        "historical_validators_unchanged": True, "historical_mains_called": 0,
        "source_compilations": 0, "kernel_replays": 0, "ledger_entries_synthesized": 0,
        "archive_acquisitions_by_authenticator": 0,
        "original_stat_epochs_compared_as_exact_python_integers": True,
        "archive_inode_stats_claimed_as_original": False,
    }
    return context

if __name__ == "__main__":
    raise RuntimeError("Read-only parent authority library; no standalone restoration entry point")
