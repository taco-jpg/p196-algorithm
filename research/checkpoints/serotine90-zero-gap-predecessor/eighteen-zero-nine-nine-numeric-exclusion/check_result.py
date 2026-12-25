#!/usr/bin/env python3
"""Bind one first numeric replay and two audits to the original Twelve producer."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/eighteen-zero-nine-nine-numeric-exclusion"
runtime = "serotine90-eighteen-zero-nine-nine-numeric-exclusion"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("numeric_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
intake_tools.require_completed_twelve_pins()
intake_tools.require_numeric_target_pins()
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.NUMERIC_MODULES and len(targets) == 1
assert manifest["accepted_dependencies"] == intake_tools.NUMERIC_ACCEPTED_KEYS
assert len(manifest["accepted_dependencies"]) == 8
assert manifest["dependency_donors"] == intake_tools.NUMERIC_MODULE_DONORS
assert set(manifest["dependency_donors"].values()) == {"twelve"}
assert manifest["donors"] == [intake_tools.numeric_donor_metadata()]
assert manifest["live_ledger_donor"] == "twelve"
assert manifest["absent_accepted_ledger_keys"] == intake_tools.NUMERIC_ABSENT_IMPORTS
assert manifest["ownership_file_blobs"] == intake_tools.NUMERIC_OWNER_PINS
assert len(manifest["ownership_file_blobs"]) == 5

report = json.loads((tmp / (runtime + "-verification.json")).read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [intake_tools.NUMERIC_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][intake_tools.NUMERIC_PROJECT]
assert audit["requested"] == manifest["endpoints"] == intake_tools.NUMERIC_AUDITS
assert len(audit["requested"]) == 2
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / (runtime + "-intake.json")).read_text())
assert intake["status"] == intake_tools.NUMERIC_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_manifest"] == intake_tools.record((packet / "candidate-inputs.json").read_bytes())
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["dependency_donors"] == manifest["dependency_donors"]
assert intake["target_ledger_entry_absent"] is True
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == intake_tools.NUMERIC_PROVENANCE_ONLY_MODULES
assert intake["producer"] == intake_tools.numeric_producer_receipt()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0

donor = tmp / (runtime + "-donor")
metadata = intake_tools.numeric_donor_metadata()
producer = intake_tools.NUMERIC_PRODUCER
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
intake_tools.check_record(binding_raw, metadata["binding_pin"], "Original Twelve binding")
assert intake["original_binding"] == intake_tools.record(binding_raw)
binding = intake_tools.parse_json(binding_raw, "Original Twelve binding")
assert binding["source_commit"] == metadata["source_commit"]
assert str(binding["run_id"]) == str(metadata["run_id"])
assert str(binding["run_attempt"]) == str(metadata["run_attempt"])
assert binding["missing"] == [] and len(binding["files"]) == metadata["binding_count"]
assert isinstance(intake["used_original_files"], dict)
assert set(intake["used_original_files"]) == set(binding["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = intake_tools.regular_bytes(donor, name)
    intake_tools.check_record(data, identity, "Consumed original Twelve member " + name)
    if name != "artifact-bindings.json":
        intake_tools.check_record(data, binding["files"][name], "Bound original Twelve member " + name)
for field, pin in (("report", "report_pin"), ("acceptance", "acceptance_pin")):
    raw = intake_tools.regular_bytes(donor, producer[field])
    intake_tools.check_record(raw, metadata[pin], "Original Twelve " + field)
for name, blob in producer["fixed_files"].items():
    assert intake_tools.git_blob(intake_tools.regular_bytes(donor, name)) == blob, name
original_intake = intake_tools.parse_json(
    intake_tools.regular_bytes(donor, producer["intake"]), "Original Twelve intake")
original_ledger_bytes = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
intake_tools.check_record(original_ledger_bytes, metadata["ledger_pin"], "Original Twelve ledger")
original_ledger = intake_tools.parse_json(original_ledger_bytes, "Original Twelve ledger")
assert all(module not in original_ledger for module in targets)
original_history = intake_tools.numeric_producer_history(original_intake)
assert len(original_history) == 7
for field, value in original_history.items():
    assert intake[field] == value, ("Original Twelve history differs", field)

target_product_names = {name for module in targets for name in intake_tools.build_paths(module)}
assert len(target_product_names) == 7
assert set(intake["target_products_absent"]) == target_product_names
product_names = {name for module in manifest["accepted_dependencies"]
                 for name in intake_tools.build_paths(module)}
assert len(product_names) == 56
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 57
assert set(intake["installed_dependency_fingerprints"]) == product_names
for name in product_names:
    observed = intake_tools.installed_file_fingerprint(root, name)
    assert observed == intake["installed_dependency_fingerprints"][name], (
        "An original dependency product was changed or regenerated", name)
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name), intake["installed_original_files"][name],
        "Original installed product " + name)
for name, identity in intake["protected_checkout_files"].items():
    intake_tools.check_record(intake_tools.regular_bytes(root, name), identity, "Protected checkout " + name)
for name in intake["protected_absent_agents_files"]:
    assert not intake_tools.safe_path(root, name).exists(), ("An instruction file was created", name)

records = {}
assert intake["live_ledger"] == {
    "donor": "twelve", "path": intake_tools.LEDGER,
    **intake_tools.record(original_ledger_bytes), "entries_synthesized": 0,
}
assert intake["installed_original_files"][intake_tools.LEDGER] == intake_tools.record(
    original_ledger_bytes)
assert intake["absent_accepted_ledger_keys"] == intake_tools.NUMERIC_ABSENT_IMPORTS
assert len(intake_tools.NUMERIC_ABSENT_IMPORTS) == 4
assert intake["foundation_entry_present_in_original_ledger"] is False
assert intake_tools.FOUNDATION not in original_ledger
assert all(module not in original_ledger for module in intake_tools.NUMERIC_ABSENT_IMPORTS)
for module, expected_key in manifest["accepted_dependencies"].items():
    tag = manifest["dependency_donors"][module]
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    assert intake_tools.git_blob(source) == intake_tools.NUMERIC_ACCEPTED_SOURCE_BLOBS[module]
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(intake_tools.regular_bytes(root, stem + ".olean"),
                                 intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    if module in original_ledger:
        assert original_ledger[module] == expected_key
    expected_paths = {name: intake_tools.numeric_input_path(module, name)
                      for name in [source_name, *intake_tools.build_paths(module)]}
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(intake_tools.regular_bytes(root, name),
                                  binding["files"][original_name],
                                  "Original accepted " + tag + " input " + original_name)
    records[module] = {"source_sha256": intake_tools.sha(source), "accepted_key": key,
                       "donor": tag, "unchanged_file_count": 8}

ledger = intake_tools.parse_json(intake_tools.regular_bytes(root, intake_tools.LEDGER),
                                "Current live ledger")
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
assert all(module not in ledger for module in intake_tools.NUMERIC_ABSENT_IMPORTS)
log = (tmp / (runtime + "-verification.log")).read_text()
unexpected = [line for line in log.splitlines()
              if any(dep in line for dep in manifest["accepted_dependencies"])
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"], "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": targets, "fresh_replay_keys": new_keys,
    "audited_endpoints": manifest["endpoints"], "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 56, "original_producer": intake["producer"],
    "original_twelve_authority_history": original_history,
    "live_ledger_donor": "twelve",
    "preserved_original_live_ledger": intake["live_ledger"],
    "absent_accepted_ledger_keys": intake["absent_accepted_ledger_keys"],
    "foundation_entry_present_in_original_ledger": False,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All eight accepted inputs retain their original bytes and filesystem identities. One fresh numeric module receives its first official SAME-object replay and two imported endpoint audits. The complete original Twelve2/2/2 acceptance and its retained Entry3/3/8, Ten1/1/1, Odd/Even2/2/2 and earlier authorities remain available. The genuine original Twelve ledger is preserved with only the fresh numeric key; four authenticated absent import keys stay absent.",
    "scope_limit": "Acceptance concerns canonical pair-column prefix18,0,9,9: exclusion after twelve numeric steps at final width at least16, and exclusion for canonical196 iterates at time at least50. These two registered statements do not assert general palindrome avoidance.",
    "provenance_only_modules": intake["provenance_only_modules"],
}
(tmp / (runtime + "-acceptance.json")).write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
