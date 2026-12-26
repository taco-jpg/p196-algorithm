#!/usr/bin/env python3
"""Bind13 FIRSTs/20 full types while preserving266 accepted plus28 original194 compiled products."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_application_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], manifest["base_commit"])
assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 29
assert manifest["expected_restored_project_modules"] == 38
assert len(t.APPLICATION_IMPORTED_MODULES) == 29 and len(t.APPLICATION_ACCEPTED_MODULES) == 38
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
assert t.PRODUCER_TAGS == ["uniform", "history", "centralone", "actual1359"]
assert t.APPLICATION_SHARED_DONOR_TAGS == ["uniform", "history", "centralone"]
assert manifest["live_ledger_donor"] == "centralone"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["expected_original_product_count"] == 266
assert manifest["expected_installed_file_count"] == 267
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 13
assert manifest["expected_audited_endpoints"] == 20
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert manifest["endpoints"] == t.APPLICATION_AUDITS
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [12, 23, 22, 26, 0, 30, 12, 21, 23, 26, 0, 28, 12, 19, 12, 27, 28, 28, 12, 12]
assert sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 373
assert len(t.APPLICATION_MODULES) == 13 and len(t.APPLICATION_AUDITS) == 20
report = json.loads((tmp / "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
assert report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 13
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 20
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 13
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)
audit = report["endpoint_audits"][t.APPLICATION_PROJECT]
assert audit["requested"] == t.APPLICATION_AUDITS
assert set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-nine-fifteen-outer-five-second-growth-exclusion-intake.json").read_text())
assert intake["schema"] == "serotine90-nine-fifteen-outer-five-second-growth-exclusion-intake-v1"
assert intake["status"] == t.APPLICATION_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.APPLICATION_MODULES
assert intake["requested_new_audits"] == t.APPLICATION_AUDITS
assert intake["explicit_endpoint_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert intake["complete_source_public_types"] == t.APPLICATION_PUBLIC_TYPES
assert intake["public_result_types"] == t.APPLICATION_RESULT_TYPES
assert intake["retained_not_imported_modules"] == t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES
assert intake["accepted_module_keys"] == t.APPLICATION_ACCEPTED_KEYS
assert intake["imported_module_keys"] == t.APPLICATION_IMPORTED_KEYS
assert intake["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert intake["target_ledger_entry_absent"] is True
assert intake["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert intake["producers"] == {tag: t.producer_receipt(tag) for tag in t.PRODUCER_TAGS}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == t.APPLICATION_PROVENANCE_ONLY_MODULES
assert intake["acceptance_authorities"] == t.APPLICATION_ACCEPTANCE_AUTHORITIES
assert set(intake["used_original_files"]) == set(intake["original_producer_histories"]) == set(t.PRODUCER_TAGS)
assert set(intake["original_bindings"]) == set(intake["original_raw_receipts"]) == set(t.PRODUCER_TAGS)
resume_path = packet / "resume_compiled213.py"
assert t.git_blob(resume_path.read_bytes()) == "f3a2be535642f4f56c49150db682c1e19332f39f"
resume_spec = importlib.util.spec_from_file_location("original213_readonly_continuation", resume_path)
assert resume_spec is not None and resume_spec.loader is not None
resume = importlib.util.module_from_spec(resume_spec)
resume_spec.loader.exec_module(resume)
continuation = resume.validate_resume(root, tmp, after=True, current_core=t)
assert continuation["after"]["source_commit"] == os.environ["GITHUB_SHA"]
assert continuation["after"]["original_compiled_modules"] == 4
assert continuation["after"]["original_compiled_products_unchanged"] == 28
assert continuation["after"]["accepted_products_unchanged"] == 266
assert continuation["after"]["preserved_before_native_products"] == 294
assert continuation["after"]["current_final_products"] == 357
assert continuation["after"]["new_first_replays"] == 13
assert continuation["original194"]["original_producer"]["run_id"] == 51881813141
assert len(continuation["original194"]["original_product_records"]) == 28
assert len(continuation["original194"]["original_pending_module_keys"]) == 4
assert continuation["original194"]["accepted_module_keys_added"] == {}
assert continuation["original213"]["original_producer"]["run_id"] == 51904249085
assert continuation["original213"]["original_producer"]["source_commit"] == "c2d5f8ca8374eb025298a518dc49a11cbd6a3384"
assert continuation["original213"]["original_producer"]["artifact"]["id"] == 17895183389
assert continuation["original213"]["original_bound_payloads"] == 18887
assert continuation["original213"]["original_total_files"] == 18888
assert continuation["original213"]["original_pending_module_keys"] == continuation["original194"]["original_pending_module_keys"]
assert continuation["original213"]["original_product_records"] == continuation["original194"]["original_product_records"]
assert continuation["original213"]["original213_after_snapshot_present"] is False
assert continuation["original213"]["historical_after294_invented"] is False
compiled213_directory = tmp / (t.APPLICATION_RUNTIME + "-compiled213-donor")
compiled194_directory = compiled213_directory / "original" / "compiled194"
centralone_directory = compiled194_directory / "original" / "centralone"
actual1359_directory = compiled194_directory / "original" / "actual1359"
donors = {"uniform": centralone_directory / "original" / "uniform",
          "history": centralone_directory / "original" / "history",
          "centralone": centralone_directory,
          "actual1359": actual1359_directory}
assert set(donors) == set(t.PRODUCER_TAGS)
assert len({path.resolve(strict=True) for path in donors.values()}) == 4
bindings, histories, raw_receipts, bundles, original_results = {}, {}, {}, {}, {}
authorities = t.load_authorities(root)
original_parser = t.load_pinned_parser(root)
check_state = {"used_original_files": {tag: {} for tag in t.PRODUCER_TAGS}}
for tag in t.PRODUCER_TAGS:
    original = t.PRODUCERS[tag]
    bundles[tag] = t.read_original_producer(
        tag, donors[tag], root, authorities, original_parser, check_state)
    original_results[tag] = t.validate_original_producer(
        tag, bundles[tag], authorities, original_parser)
    bindings[tag] = bundles[tag]["binding"]
    histories[tag] = original_results[tag]["history"]
    payload = bundles[tag]["payload"]
    raw_receipts[tag] = {name:t.record(payload[name])
                         for name in original["raw_receipt_pins"]}
    assert intake["original_bindings"][tag] == t.record(payload["artifact-bindings.json"])
    assert intake["used_original_files"][tag] == check_state["used_original_files"][tag]
    assert intake["original_raw_receipts"][tag] == raw_receipts[tag]
    assert intake["original_producer_histories"][tag] == histories[tag]
    for name in t.CONTROLS:
        assert t.regular_bytes(root,name) == payload[name]
selected_originals = t.validate_selected_inputs(bundles, original_results, original_parser)
assert len(selected_originals) == 38
assert len(bindings["centralone"]["files"]) == 15809
assert len(bundles["centralone"]["payload"]) == 15810
assert len(bindings["actual1359"]["files"]) == 1976
assert len(bundles["actual1359"]["payload"]) == 1977
extra_modules = [m for m in t.APPLICATION_ACCEPTED_MODULES
                 if t.APPLICATION_MODULE_DONORS[m] == "actual1359"]
old_modules = [m for m in t.APPLICATION_ACCEPTED_MODULES
               if t.APPLICATION_MODULE_DONORS[m] != "actual1359"]
assert len(extra_modules) == 4 and len(old_modules) == 34
extra = original_results["actual1359"]["admission"]
assert extra["receipt"]["selected_modules"] == extra_modules
assert set(extra["selected_sources"]) == {t.source_path(m) for m in extra_modules}
assert set(extra["selected_products"]) == {
    name for m in extra_modules for name in t.build_paths(m)}
assert len(extra["selected_products"]) == 28
extra_owners = {name for name, tag in t.APPLICATION_OWNER_DONORS.items()
                if tag == "actual1359"}
assert set(extra["owner_files"]) == extra_owners and len(extra_owners) == 2
assert extra["receipt"]["used_original_files"] == check_state["used_original_files"]["actual1359"]
assert extra["receipt"]["selected_module_keys"] == {
    m: t.APPLICATION_ACCEPTED_KEYS[m] for m in extra_modules}
assert extra["receipt"]["archived_ledger"]["bytes"] == 6517
assert extra["receipt"]["archived_ledger"]["installed"] is False
assert extra["receipt"]["archived_ledger"]["merged"] is False
assert extra["receipt"]["live_ledger_baseline"]["donor"] == "centralone"
assert extra["receipt"]["live_ledger_baseline"]["bytes"] == 6535
assert extra["receipt"]["live_ledger_baseline"]["entries_synthesized"] == 0
assert original_results["actual1359"]["ledger"] == extra["archived_ledger"]
expected_helpers = {}
assert len(t.APPLICATION_AUTHORITY_HELPERS) == 9
for tag, row in t.APPLICATION_AUTHORITY_HELPERS.items():
    data = t.regular_bytes(root, row["path"])
    assert t.git_blob(data) == row["git_blob"]
    expected_helpers[tag] = {**row, **t.record(data)}
assert intake["authority_helpers"] == expected_helpers
for name, blob in t.APPLICATION_SUPPORT_FILES.items():
    data = t.regular_bytes(root, name)
    assert t.git_blob(data) == blob
    assert data == t.regular_bytes(donors["uniform"], name)
assert manifest["ownership_file_blobs"] == t.APPLICATION_OWNER_PINS
assert len(t.APPLICATION_OWNER_PINS) == 23
for name, blob in t.APPLICATION_OWNER_PINS.items():
    data = t.regular_bytes(root, name)
    assert t.git_blob(data) == blob
    assert data == t.regular_bytes(donors[t.APPLICATION_OWNER_DONORS[name]], name)
shared = {}
for module in t.APPLICATION_SHARED_MODULES:
    files = {}
    for name in [t.source_path(module), *t.build_paths(module)]:
        left = t.regular_bytes(donors["uniform"], name)
        right = t.regular_bytes(donors["history"], name)
        assert left == right == t.regular_bytes(donors["centralone"], name), (
            "Original shared source/product identity differs", name)
        files[name] = t.record(left)
    shared[module] = {"donors": list(t.APPLICATION_SHARED_DONOR_TAGS), "files": files}
assert intake["shared_original_source_product_sets"] == shared
assert intake["preserved_original_ledgers"] == {
    tag: {"path": t.LEDGER, **t.record(t.regular_bytes(donors[tag], t.LEDGER)),
          "installed_live": tag == "centralone"}
    for tag in t.PRODUCER_TAGS
}
target_products = {name for module in t.APPLICATION_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 91
products = {name for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 266
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 267
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "A restored original product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original restored product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

records = {}
expected_maps = {}
parser = t.load_pinned_parser(root)
for module in t.APPLICATION_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
    assert parser.imports(source.decode()) == t.APPLICATION_ACCEPTED_IMPORTS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.APPLICATION_ACCEPTED_KEYS[module]
    if module in t.APPLICATION_IMPORTED_MODULES:
        assert report["source_modules_sha256"][module] == t.sha(source)
    tag = t.APPLICATION_MODULE_DONORS[module]
    expected_paths = {
        name: t.application_input_path(module, name)
        for name in [t.source_path(module), *t.build_paths(module)]
    }
    expected_maps[module] = expected_paths
    for name, original_name in expected_paths.items():
        data = t.regular_bytes(root, name)
        assert data == selected_originals[module][name]
        assert data == t.regular_bytes(donors[tag], original_name)
        if tag != "actual1359":
            assert data == bundles["centralone"]["payload"][name]
            t.check_record(data, bindings["centralone"]["files"][name],
                           "Original central-one selected34 member: " + name)
        else:
            extra_map = extra["selected_sources"] if name == t.source_path(module) else extra["selected_products"]
            assert data == extra_map[name]
        t.check_record(data, bindings[tag]["files"][original_name],
                       "Original restored source/product custody: " + tag + "/" + original_name)
    authority = t.APPLICATION_ACCEPTANCE_AUTHORITIES[module]
    assert authority["donor"] == tag
    accepted_report = t.parse_json(t.regular_bytes(donors[tag], authority["path"]),
                                  "Original selected acceptance report: " + module)
    assert accepted_report["status"] == "passed"
    assert accepted_report["source_modules_sha256"][module] == t.sha(source)
    assert accepted_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key
    records[module] = {
        "source_sha256": t.sha(source), "accepted_key": key,
        "donor": tag, "unchanged_file_count": 8,
    }
assert intake["dependency_original_files"] == expected_maps

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donors["centralone"], t.LEDGER)
t.check_record(original_raw, t.producer_metadata("centralone")["ledger_pin"], "Original genuine central-one ledger")
original_ledger = t.parse_json(original_raw, "Original genuine central-one ledger")
assert len(original_raw) == 6535
archived_extra_raw = t.regular_bytes(donors["actual1359"], t.LEDGER)
assert len(archived_extra_raw) == 6517
assert t.parse_json(archived_extra_raw, "Archived actual1359 ledger") == extra["archived_ledger"]
t.check_record(archived_extra_raw, extra["receipt"]["archived_ledger"],
               "Separate original actual1359 ledger")
t.check_record(original_raw, extra["receipt"]["live_ledger_baseline"],
               "Extra admission authenticated genuine central-one baseline")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "centralone", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
membership = t.observed_ledger_membership(original_ledger)
absent = [m for m in t.APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]
assert intake["observed_ledger_membership"] == membership
assert intake["absent_accepted_ledger_keys"] == absent
assert intake["separately_accepted_keys_absent_from_live_ledger"] == {
    m: t.APPLICATION_ACCEPTED_KEYS[m] for m in absent}
assert intake["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert len(t.APPLICATION_KNOWN_ABSENT_KEYS) == 1
assert intake["foundation_entry_present_in_original_ledger"] is False
assert t.FOUNDATION not in original_ledger
for module in t.APPLICATION_KNOWN_ABSENT_KEYS:
    assert module not in original_ledger

new_keys = {}
new_products = {}
for target in manifest["targets"]:
    module = target["module"]
    source = t.regular_bytes(root, target["source_path"])
    assert t.git_blob(source) == target["source_git_blob"] == t.APPLICATION_BLOBS[module]
    assert source == t.regular_bytes(root, target["source_checkpoint_path"])
    assert parser.imports(source.decode()) == t.APPLICATION_IMPORTS[module]
    assert t.declared_audits(module, source) == t.APPLICATION_SOURCE_AUDITS[module]
    t.require_application_audit_contract(manifest, module, source)
    assert report["source_modules_sha256"][module] == t.sha(source)
    assert module not in original_ledger
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in t.build_paths(module):
        assert name not in new_products
        new_products[name] = t.record(t.regular_bytes(root, name))
assert set(new_keys) == set(t.APPLICATION_MODULES) and len(new_keys) == 13
assert new_keys == continuation["after"]["preservation"]["final_new_module_keys"]
for module, key in continuation["original194"]["original_pending_module_keys"].items():
    assert new_keys[module] == key
assert len(continuation["after"]["preservation"]["final_product_records"]) == 357
assert set(new_products) == target_products and len(new_products) == 91
assert ledger == {**original_ledger, **new_keys}
assert t.observed_ledger_membership(ledger) == membership
log = (tmp / "serotine90-nine-fifteen-outer-five-second-growth-exclusion-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in t.APPLICATION_ACCEPTED_MODULES + continuation["original194"]["selected_modules"])
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
full_audit_raw = t.regular_bytes(tmp, t.APPLICATION_RUNTIME + "-full-imported-audits.json")
full_audits = t.parse_json(full_audit_raw, "Twenty full imported example audits")
assert full_audits["schema"] == "p196-thirteen-source-full-imported-audits-v1"
assert full_audits["status"] == "ALL_TWENTY_FULL_IMPORTED_EXAMPLES_PASSED"
assert full_audits["source_commit"] == os.environ["GITHUB_SHA"]
assert full_audits["inputs"] == manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert full_audits["full_example_count"] == 20 and len(full_audits["results"]) == 13
assert full_audits["accepted_input_compilations"] == full_audits["kernel_replay_invocations"] == 0
all_products = {name for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES
                for name in t.build_paths(module)}
assert len(all_products) == 357
fingerprints = {name:t.installed_file_fingerprint(root,name) for name in all_products}
assert fingerprints == full_audits["all357_product_fingerprints_before"] == full_audits["all357_product_fingerprints_after"]
assert full_audits["ledger_before"] == full_audits["ledger_after"] == t.record(t.regular_bytes(root,t.LEDGER))
audit_work = tmp.resolve(strict=True) / (t.APPLICATION_RUNTIME + "-full-imported-audits")
assert audit_work.is_dir() and not audit_work.is_symlink()
expected_audit_files = {
    name for ordinal in range(13)
    for name in ("Audit" + str(ordinal) + ".lean", "Audit" + str(ordinal) + ".log")}
assert {path.name for path in audit_work.iterdir()} == expected_audit_files
assert all(path.is_file() and not path.is_symlink() for path in audit_work.iterdir())
for ordinal, (row, outcome) in enumerate(zip(t.APPLICATION_IMPORTED_AUDIT_INPUTS, full_audits["results"])):
    raw = t.regular_bytes(root,row["path"])
    assert t.git_blob(raw) == row["git_blob"] == outcome["source_git_blob"]
    assert outcome["source"] == t.record(raw) and outcome["returncode"] == 0
    assert outcome["module"] == row["module"] and outcome["endpoints"] == row["endpoints"]
    assert outcome["explicit_arguments"] == row["explicit_arguments"]
    text = raw.decode("utf-8")
    assert len(re.findall(r"^example\b", text, re.MULTILINE)) == len(row["endpoints"])
    for endpoint in row["endpoints"]:
        header = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example",
                        t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
        assert text.count(header + " := by") == 1, endpoint
    local_name = "Audit" + str(ordinal) + ".lean"
    log_name = "Audit" + str(ordinal) + ".log"
    assert t.regular_bytes(audit_work, local_name) == raw
    assert outcome["command"] == ["lake", "env", "lean", str(audit_work / local_name)]
    assert outcome["log"] == t.record(t.regular_bytes(audit_work, log_name))

result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "original213_failed_carrier": continuation["original213"],
    "original194_compiled_continuation": {
        "intake_receipt": continuation["intake_receipt"],
        "after_receipt": continuation["after_receipt"],
        "download_receipt": continuation["download_receipt"],
        "original_producer": continuation["original194"]["original_producer"],
        "original_raw_receipt_pins": continuation["original194"]["original_receipt_pins"],
        "original_binding": continuation["original194"]["original_binding"],
        "selected_modules": continuation["original194"]["selected_modules"],
        "original_pending_module_keys": continuation["original194"]["original_pending_module_keys"],
        "original_product_records": continuation["original194"]["original_product_records"],
        "original_failed_build": continuation["original194"]["original_failure"],
        "rejected_partial_products_not_installed": continuation["original194"]["rejected_partial_products"],
        "historical_instruction_omissions": continuation["original194"]["original_instruction_omissions"],
        "reused_source_compilations": 4, "remaining_source_compilations": 9,
        "preserved_before_native_products": 294, "final_products": 357,
        "all_thirteen_FIRST_replays_complete": True,
        "original194_after_snapshot_invented": False,
    },
    "fresh_modules": list(t.APPLICATION_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.APPLICATION_AUDITS),
    "full_imported_example_audits": {"receipt":t.record(full_audit_raw), "files":13, "examples":20,
                                    "inputs":t.APPLICATION_IMPORTED_AUDIT_INPUTS, "all357_products_unchanged":True},
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.APPLICATION_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 266,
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
    "shared_original_source_product_sets": intake["shared_original_source_product_sets"],
    "preserved_original_ledgers": intake["preserved_original_ledgers"],
    "foundation_entry_present_in_original_ledger": intake["foundation_entry_present_in_original_ledger"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.APPLICATION_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "One fully authenticated original213 archive retains the complete original194 once. Its original before294 snapshot and failed report remain archived; no original after snapshot is invented. Four exact successful original194 source compilations and all28 original product bytes/stat fingerprints are reused unchanged. Nine remaining sources build. Original failed partial ileans are never installed; their bytes remain only inside the complete archived failed original. The actual current294-product pre-native snapshot is distinct from historical stats. Thirteen fresh modules receive thirteen FIRST official SAME-object replays and twenty complete registered audits with373 explicit arguments. Thirteen byte-pinned imported-example files compile all twenty full public types, with exact header-plus-proof-delimiter matching and no output objects. The actual imported closure has29 modules;38 original accepted modules remain restored custody with266 products and23 owners. Final357 old/fresh product fingerprints are identical before and after imported audits. Only the genuine6535-byte current central-one ledger is installed, and exactly thirteen fresh keys may be added. Complete uniform/history originals and accepted original518675, including original518620 compilation and prior2/new2 first-replay partition, remain authenticated. A separate complete actual1359 original17874134064 retains1976 payloads plus binding, its nested generic4/4/8 authority, selected4 sources/28 products/two owners, and the archived6517 ledger without installation or union. Shared-source comparisons remain limited to the original three donors. Every accepted source/product identity and current source/helper file is protected; no accepted proof compilation or replay is performed.",
    "scope_limit": "The thirteen exact unspecialized sources provide the registered five-row and double-growth geometry/certificates, conditional residual exclusions, actual residual clock restrictions, outer5/2/1 incoming alternatives, and second-growth exclusions under their complete public hypotheses and SAME finite joins. The extra public21-argument geometry helper is support rather than an additional selected audit. No fixed numerical control is promoted to an actual196 occurrence, no complete residual110 elimination is asserted, and no whole F8 or original196 resolution is claimed.",
}
(tmp / "serotine90-nine-fifteen-outer-five-second-growth-exclusion-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
# Keep the complete acceptance file as the artifact authority; stdout is a compact index.
compact_files = {
    "acceptance": (tmp, t.APPLICATION_RUNTIME + "-acceptance.json"),
    "intake": (tmp, t.APPLICATION_RUNTIME + "-intake.json"),
    "verification": (tmp, t.APPLICATION_RUNTIME + "-verification.json"),
    "ledger": (root, t.LEDGER),
    "full_imported_audits": (tmp, t.APPLICATION_RUNTIME + "-full-imported-audits.json"),
    "compiled_prefix_intake": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-intake.json"),
    "compiled_prefix_after": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-after.json"),
    "original213_download": (tmp, t.APPLICATION_RUNTIME + "-original213-download.json"),
    "original213_artifact_metadata": (tmp, t.APPLICATION_RUNTIME + "-original213-artifact-metadata.json"),
    "compiled_prefix_progress": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-progress.json"),
}
compact_pins = {}
for label, (base_directory, relative_path) in compact_files.items():
    raw_receipt = t.regular_bytes(base_directory, relative_path)
    compact_pins[label] = {
        "path": relative_path, **t.record(raw_receipt),
        "computed_git_blob": t.git_blob(raw_receipt),
    }
compact_acceptance = {
    "schema": "COMPACT_ACCEPTANCE_THIRTEEN_SOURCE_V1",
    "evidence_kind": "STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE",
    "status": result["status"],
    "source_commit": result["source_commit"],
    "head": os.environ["GITHUB_SHA"],
    "base_commit": manifest["base_commit"],
    "project": t.APPLICATION_PROJECT,
    "fresh_replay_keys": new_keys,
    "fresh_module_count": 13,
    "first_official_replay_count": replay["requested_replay_count"],
    "accepted_unchanged_count": replay["accepted_unchanged_count"],
    "incomplete_count": replay["incomplete_count"],
    "audited_endpoints": list(t.APPLICATION_AUDITS),
    "audited_endpoint_count": 20,
    "explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
    "explicit_argument_total": 373,
    "allowed_axioms": sorted(t.AXIOMS),
    "observed_axioms": audit["observed_axioms"],
    "actual_imported_module_count": 29,
    "restored_module_count": 38,
    "owner_file_count": 23,
    "original_product_count": 266,
    "original194_compiled_modules_reused": 4,
    "original194_compiled_products_unchanged": 28,
    "remaining_source_builds": 9,
    "preserved_before_native_product_count": 294,
    "original194_run_id": 51881813141,
    "original213_carrier_run_id": 51904249085,
    "original213_carrier_artifact_id": 17895183389,
    "original213_after_snapshot_invented": False,
    "original194_partial_ileans_installed": 0,
    "original_products_and_stat_fingerprints_unchanged": True,
    "all357_products_and_stat_fingerprints_unchanged": True,
    "full_imported_example_audits": {"files": 13, "examples": 20, "all357_products_unchanged": True},
    "full_acceptance_file": compact_pins["acceptance"],
    "runtime_receipt_pins": compact_pins,
    "authority_note": "Complete acceptance.json in the original artifact remains authoritative. This compact stdout is not the raw acceptance file and omits inherited histories, product maps and full public types.",
}
compact_stdout = json.dumps(compact_acceptance, sort_keys=True)
assert len(compact_stdout.encode("utf-8")) < 200000, "Compact acceptance stdout exceeds200KB"
print(compact_stdout)
