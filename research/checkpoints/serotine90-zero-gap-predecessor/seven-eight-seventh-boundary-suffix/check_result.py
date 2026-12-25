#!/usr/bin/env python3
"""Bind one first Suffix replay and two audits while preserving46 original inputs."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-seventh-boundary-suffix"
runtime = "serotine90-seven-eight-seventh-boundary-suffix"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("suffix_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
intake_tools.require_completed_pullback_pins()
intake_tools.require_suffix_target_pins()
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.SUFFIX_MODULES and len(targets) == 1
assert manifest["accepted_dependencies"] == intake_tools.SUFFIX_ACCEPTED_KEYS
assert len(manifest["accepted_dependencies"]) == 46
assert manifest["dependency_donors"] == intake_tools.SUFFIX_MODULE_DONORS
assert set(manifest["dependency_donors"].values()) == {"pullback"}
assert manifest["donors"] == [intake_tools.suffix_donor_metadata()]
assert manifest["live_ledger_donor"] == "pullback"
assert manifest["support_file_blobs"] == intake_tools.SUFFIX_SUPPORT_FILES
assert manifest["ownership_file_blobs"] == intake_tools.SUFFIX_OWNER_PINS
assert len(manifest["ownership_file_blobs"]) == 31
report = json.loads((tmp / (runtime + "-verification.json")).read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [intake_tools.SUFFIX_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][intake_tools.SUFFIX_PROJECT]
assert audit["requested"] == manifest["endpoints"] == intake_tools.SUFFIX_AUDITS
assert len(audit["requested"]) == 2
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS
intake = json.loads((tmp / (runtime + "-intake.json")).read_text())
assert intake["status"] == intake_tools.SUFFIX_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_manifest"] == intake_tools.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["dependency_donors"] == manifest["dependency_donors"]
assert intake["target_ledger_entry_absent"] is True
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == []
assert intake["provenance_only_acceptance_authorities"] == {}
assert set(intake["acceptance_authorities"]) == set(intake_tools.SUFFIX_ACCEPTED_MODULES)
assert intake["producer"] == intake_tools.suffix_producer_receipt()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0

assert isinstance(intake["used_original_files"], dict)
donor = tmp / (runtime + "-donor")
metadata = intake_tools.suffix_donor_metadata()
producer = intake_tools.SUFFIX_PRODUCER
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
intake_tools.check_record(binding_raw, metadata["binding_pin"], "Original Pullback binding")
assert intake["original_binding"] == intake_tools.record(binding_raw)
binding = intake_tools.parse_json(binding_raw, "Original Pullback binding")
assert binding["source_commit"] == metadata["source_commit"]
assert str(binding["run_id"]) == str(metadata["run_id"])
assert str(binding["run_attempt"]) == str(metadata["run_attempt"])
assert binding["missing"] == [] and len(binding["files"]) == metadata["binding_count"]
for name, identity in intake["used_original_files"].items():
    data = intake_tools.regular_bytes(donor, name)
    intake_tools.check_record(data, identity, "Consumed original Pullback member " + name)
    if name != "artifact-bindings.json":
        intake_tools.check_record(data, binding["files"][name], "Bound original Pullback member " + name)
for field, pin in (("report", "report_pin"), ("acceptance", "acceptance_pin")):
    raw = intake_tools.regular_bytes(donor, producer[field])
    intake_tools.check_record(raw, metadata[pin], "Original Pullback " + field)
for name, blob in producer["fixed_files"].items():
    assert intake_tools.git_blob(intake_tools.regular_bytes(donor, name)) == blob, name
original_intake = intake_tools.parse_json(
    intake_tools.regular_bytes(donor, producer["intake"]), "Original Pullback intake")
assert intake["pullback_producer"] == original_intake["producer"]
assert intake["pullback_original_binding"] == original_intake["original_binding"]
assert intake["pullback_preserved_live_ledger"] == original_intake["live_ledger"]
for field in ("source_centre_producer", "even_source_original_binding",
              "even_source_preserved_live_ledger"):
    assert intake[field] == original_intake[field], field
for field in ("source_centre_producers", "source_centre_original_bindings",
              "source_centre_preserved_original_ledgers",
              "source_centre_shared_original_source_product_sets"):
    assert intake[field] == original_intake[field], field
for field in ("nearest_producer", "strip_producer", "next_nine_producer", "seven_eight_producer",
              "alternation_producer", "structure_producer", "state21_producer", "neighbour_producer",
              "growth_early_authority_sources"):
    assert intake[field] == original_intake[field], field
for module, authority in intake["acceptance_authorities"].items():
    assert authority["donor"] == "pullback"
    assert authority["path"] in binding["files"]
    assert authority["path"] in intake["used_original_files"]
target_product_names = {name for module in targets for name in intake_tools.build_paths(module)}
assert len(target_product_names) == 7
assert set(intake["target_products_absent"]) == target_product_names
product_names = {name for module in manifest["accepted_dependencies"]
                 for name in intake_tools.build_paths(module)}
assert len(product_names) == 322
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 323
assert set(intake["installed_dependency_fingerprints"]) == product_names
for name in product_names:
    observed = intake_tools.installed_file_fingerprint(root, name)
    assert observed == intake["installed_dependency_fingerprints"][name], (
        "An original dependency product was changed or regenerated", name)
    intake_tools.check_record(intake_tools.regular_bytes(root, name),
                              intake["installed_original_files"][name], "Original installed product " + name)
for name, identity in intake["protected_checkout_files"].items():
    intake_tools.check_record(intake_tools.regular_bytes(root, name), identity, "Protected checkout " + name)
for name, blob in manifest["support_file_blobs"].items():
    assert name in intake["protected_checkout_files"]
    assert intake_tools.git_blob(intake_tools.regular_bytes(root, name)) == blob
original_ledger_raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
intake_tools.check_record(original_ledger_raw, metadata["ledger_pin"], "Original Pullback ledger")
original_ledger = intake_tools.parse_json(original_ledger_raw, "Original Pullback ledger")
assert intake["live_ledger"] == {
    "donor": "pullback", "path": intake_tools.LEDGER,
    **intake_tools.record(original_ledger_raw), "entries_synthesized": 0}
assert intake["installed_original_files"][intake_tools.LEDGER] == intake_tools.record(original_ledger_raw)
assert intake["separately_accepted_keys_absent_from_live_ledger"] == {
    module: intake_tools.SUFFIX_ACCEPTED_KEYS[module]
    for module in intake_tools.SUFFIX_ABSENT_IMPORTS}
assert len(intake_tools.SUFFIX_ABSENT_IMPORTS) == 5
assert all(module not in original_ledger for module in intake_tools.SUFFIX_ABSENT_IMPORTS)
assert all(module not in original_ledger for module in targets)

records = {}
for module, expected_key in manifest["accepted_dependencies"].items():
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    assert intake_tools.git_blob(source) == intake_tools.SUFFIX_ACCEPTED_SOURCE_BLOBS[module]
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(intake_tools.regular_bytes(root, stem + ".olean"),
                                 intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    if module in original_ledger:
        assert original_ledger[module] == expected_key
    expected_paths = {name: intake_tools.suffix_input_path(module, name)
                      for name in [source_name, *intake_tools.build_paths(module)]}
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(intake_tools.regular_bytes(root, name),
                                  binding["files"][original_name], "Original Pullback input " + original_name)
    records[module] = {"source_sha256": intake_tools.sha(source), "accepted_key": key,
                       "donor": "pullback", "unchanged_file_count": 8}
ledger = intake_tools.parse_json(intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
new_keys, new_products = {}, {}
for target in manifest["targets"]:
    module = target["module"]
    source = intake_tools.regular_bytes(root, target["source_path"])
    assert intake_tools.git_blob(source) == target["source_git_blob"]
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(intake_tools.regular_bytes(root, stem + ".olean"),
                                 intake_tools.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in intake_tools.build_paths(module):
        new_products[name] = intake_tools.record(intake_tools.regular_bytes(root, name))
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
assert all(module not in ledger for module in intake_tools.SUFFIX_ABSENT_IMPORTS)
log = (tmp / (runtime + "-verification.log")).read_text()
unexpected = [line for line in log.splitlines()
              if any(dep in line for dep in manifest["accepted_dependencies"])
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"], "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": targets, "fresh_replay_keys": new_keys, "audited_endpoints": manifest["endpoints"],
    "observed_axioms": audit["observed_axioms"], "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 322, "original_pullback_producer": intake["producer"],
    "original_even_source_producer": intake["pullback_producer"],
    "original_pullback_original_binding": intake["pullback_original_binding"],
    "original_pullback_preserved_live_ledger": intake["pullback_preserved_live_ledger"],
    "original_source_centre_producer": intake["source_centre_producer"],
    "original_even_source_original_binding": intake["even_source_original_binding"],
    "original_even_source_preserved_live_ledger": intake["even_source_preserved_live_ledger"],
    "original_source_centre_producers": intake["source_centre_producers"],
    "original_source_centre_bindings": intake["source_centre_original_bindings"],
    "original_source_centre_preserved_ledgers": intake["source_centre_preserved_original_ledgers"],
    "original_source_centre_shared_source_product_sets":
        intake["source_centre_shared_original_source_product_sets"],
    "live_ledger_donor": "pullback",
    "separately_accepted_keys_absent_from_live_ledger":
        intake["separately_accepted_keys_absent_from_live_ledger"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All46 accepted imports retain original bytes and filesystem identities. Exactly one fresh Suffix module receives its first official SAME-object replay and two imported endpoint audits. The complete original Pullback1/2 acceptance and every historical producer remain retained. The genuine partial ledger gains only the one fresh key.",
    "scope_limit": "Necessary correlated source window [7+9*t,5,9,13,2+9*c] for the same F8/exit10/L=2*v/v=j+7 physical witness only. Both actual carry bits remain free. No fixed zero-bit choice, preceding-growth obstruction, sufficiency, actual196 occurrence or all-time conclusion is inferred.",
    "provenance_only_modules": [],
}
for field in ("nearest_producer", "strip_producer", "next_nine_producer", "seven_eight_producer",
              "alternation_producer", "structure_producer", "state21_producer", "neighbour_producer",
              "growth_early_authority_sources"):
    result["original_" + field] = intake[field]
(tmp / (runtime + "-acceptance.json")).write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
