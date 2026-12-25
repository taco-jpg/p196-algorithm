#!/usr/bin/env python3
"""Bind one fresh SourceCentre replay and three audits to three original producers."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-source-centre"
runtime = "serotine90-seven-eight-source-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("source_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
intake_tools.require_source_centre_producer_pins()
intake_tools.require_source_centre_target_pins()
tags = intake_tools.SOURCE_CENTRE_TAGS
assert tags == ["centre_exit", "entrance", "growth"]
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.SOURCE_CENTRE_MODULES and len(targets) == 1
assert manifest["accepted_dependencies"] == intake_tools.SOURCE_CENTRE_KEYS
assert len(manifest["accepted_dependencies"]) == 41
assert manifest["dependency_donors"] == intake_tools.SOURCE_CENTRE_MODULE_DONORS
assert [sum(d == tag for d in manifest["dependency_donors"].values()) for tag in tags] == [38, 1, 2]
assert manifest["donors"] == [intake_tools.source_producer_metadata(tag) for tag in tags]
assert manifest["live_ledger_donor"] == "centre_exit"
assert manifest["support_file_blobs"] == intake_tools.SOURCE_CENTRE_SUPPORT_FILES
assert manifest["ownership_file_blobs"] == intake_tools.SOURCE_CENTRE_OWNER_PINS
assert len(manifest["ownership_file_blobs"]) == 31

report = json.loads((tmp / (runtime + "-verification.json")).read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [intake_tools.SOURCE_CENTRE_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 3
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][intake_tools.SOURCE_CENTRE_PROJECT]
assert audit["requested"] == manifest["endpoints"] == intake_tools.SOURCE_CENTRE_AUDITS
assert len(audit["requested"]) == 3
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / (runtime + "-intake.json")).read_text())
assert intake["status"] == intake_tools.SOURCE_CENTRE_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_manifest"] == intake_tools.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["dependency_donors"] == manifest["dependency_donors"]
assert intake["target_ledger_entry_absent"] is True
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == []
assert intake["provenance_only_acceptance_authorities"] == {}
assert set(intake["acceptance_authorities"]) == set(intake_tools.SOURCE_CENTRE_ACCEPTED_MODULES)
assert intake["producers"] == {tag: intake_tools.source_producer_receipt(tag) for tag in tags}
assert intake["seven_eight_producer"] == intake_tools.seven_producer_metadata()
assert intake["alternation_producer"] == intake_tools.alternation_producer_metadata()
assert intake["structure_producer"] == intake_tools.structure_producer_metadata()
assert intake["state21_producer"] == intake_tools.state21_producer_metadata()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert set(intake["used_original_files"]) == set(tags)
assert set(intake["original_bindings"]) == set(tags)
assert set(intake["preserved_original_ledgers"]) == set(tags)

directories = {tag: tmp / (runtime + "-" + tag + "-donor") for tag in tags}
bindings, original_ledgers, original_ledger_bytes, original_intakes = {}, {}, {}, {}
for tag in tags:
    donor = directories[tag]
    metadata = intake_tools.source_producer_metadata(tag)
    producer = intake_tools.SOURCE_PRODUCERS[tag]
    binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
    intake_tools.check_record(binding_raw, metadata["binding_pin"], "Original " + tag + " binding")
    assert intake["original_bindings"][tag] == intake_tools.record(binding_raw)
    binding = intake_tools.parse_json(binding_raw, "Original " + tag + " binding")
    assert binding["source_commit"] == metadata["source_commit"]
    assert str(binding["run_id"]) == str(metadata["run_id"])
    assert str(binding["run_attempt"]) == str(metadata["run_attempt"])
    assert binding["missing"] == [] and len(binding["files"]) == metadata["binding_count"]
    bindings[tag] = binding
    for name, identity in intake["used_original_files"][tag].items():
        data = intake_tools.regular_bytes(donor, name)
        intake_tools.check_record(data, identity, "Consumed original " + tag + " member " + name)
        if name != "artifact-bindings.json":
            intake_tools.check_record(data, binding["files"][name], "Bound original " + tag + " member " + name)
    for field, pin in (("report", "report_pin"), ("acceptance", "acceptance_pin")):
        raw = intake_tools.regular_bytes(donor, producer[field])
        intake_tools.check_record(raw, metadata[pin], "Original " + tag + " " + field)
    for name, blob in producer["fixed_files"].items():
        assert intake_tools.git_blob(intake_tools.regular_bytes(donor, name)) == blob, (tag, name)
    original_intakes[tag] = intake_tools.parse_json(
        intake_tools.regular_bytes(donor, producer["intake"]), "Original " + tag + " intake")
    raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
    intake_tools.check_record(raw, metadata["ledger_pin"], "Original " + tag + " ledger")
    original_ledger_bytes[tag] = raw
    original_ledgers[tag] = intake_tools.parse_json(raw, "Original " + tag + " ledger")
    assert intake["preserved_original_ledgers"][tag] == {
        "donor": tag, "path": intake_tools.LEDGER, **intake_tools.record(raw),
        "installed_as_live_ledger": tag == "centre_exit",
    }
    assert all(module not in original_ledgers[tag] for module in targets)
assert intake["nearest_producer"] == original_intakes["centre_exit"]["nearest_producer"]
assert intake["strip_producer"] == original_intakes["centre_exit"]["producer"]
assert intake["next_nine_producer"] == original_intakes["centre_exit"]["next_nine_producer"]
assert intake["neighbour_producer"] == original_intakes["growth"]["producer"]
assert intake["growth_early_authority_sources"] == original_intakes["growth"]["early_authority_sources"]
expected_shared = {}
for left, right, count in (("centre_exit", "entrance", 30),
                           ("centre_exit", "growth", 2), ("entrance", "growth", 2)):
    lspec, rspec = intake_tools.SOURCE_PRODUCERS[left], intake_tools.SOURCE_PRODUCERS[right]
    shared = set(lspec["old_modules"] + lspec["modules"]) & set(rspec["old_modules"] + rspec["modules"])
    assert len(shared) == count
    expected_shared[left + "/" + right] = sorted(shared)
assert intake["shared_original_source_product_sets"] == expected_shared
for module, authority in intake["acceptance_authorities"].items():
    tag, name = authority["donor"], authority["path"]
    assert tag in tags and name in bindings[tag]["files"]
    assert name in intake["used_original_files"][tag]

target_product_names = {name for module in targets for name in intake_tools.build_paths(module)}
assert len(target_product_names) == 7
assert set(intake["target_products_absent"]) == target_product_names
product_names = {name for module in manifest["accepted_dependencies"]
                 for name in intake_tools.build_paths(module)}
assert len(product_names) == 287
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 288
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
for name, blob in manifest["support_file_blobs"].items():
    assert name in intake["protected_checkout_files"]
    assert intake_tools.git_blob(intake_tools.regular_bytes(root, name)) == blob

records = {}
original_ledger = original_ledgers["centre_exit"]
assert intake["live_ledger"] == {
    "donor": "centre_exit", "path": intake_tools.LEDGER,
    **intake_tools.record(original_ledger_bytes["centre_exit"]), "entries_synthesized": 0,
}
assert intake["installed_original_files"][intake_tools.LEDGER] == intake_tools.record(
    original_ledger_bytes["centre_exit"])
assert intake["separately_accepted_keys_absent_from_live_ledger"] == {
    module: intake_tools.SOURCE_CENTRE_KEYS[module]
    for module in intake_tools.SOURCE_CENTRE_ABSENT_IMPORTS
}
assert len(intake_tools.SOURCE_CENTRE_ABSENT_IMPORTS) == 5
assert all(module not in original_ledger for module in intake_tools.SOURCE_CENTRE_ABSENT_IMPORTS)
for module, expected_key in manifest["accepted_dependencies"].items():
    tag = manifest["dependency_donors"][module]
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    assert intake_tools.git_blob(source) == intake_tools.SOURCE_CENTRE_SOURCE_BLOBS[module]
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(intake_tools.regular_bytes(root, stem + ".olean"),
                                 intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    if module in original_ledger:
        assert original_ledger[module] == expected_key
    expected_paths = {name: intake_tools.source_centre_input_path(module, name)
                      for name in [source_name, *intake_tools.build_paths(module)]}
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(intake_tools.regular_bytes(root, name),
                                  bindings[tag]["files"][original_name],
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
assert all(module not in ledger for module in intake_tools.SOURCE_CENTRE_ABSENT_IMPORTS)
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
    "original_dependency_product_count": 287, "original_producers": intake["producers"],
    "original_nearest_producer": intake["nearest_producer"],
    "original_strip_producer": intake["strip_producer"],
    "original_next_nine_producer": intake["next_nine_producer"],
    "original_seven_eight_producer": intake["seven_eight_producer"],
    "original_alternation_producer": intake["alternation_producer"],
    "original_structure_producer": intake["structure_producer"],
    "original_state21_producer": intake["state21_producer"],
    "original_neighbour_producer": intake["neighbour_producer"],
    "original_growth_early_authority_sources": intake["growth_early_authority_sources"],
    "original_shared_source_product_sets": intake["shared_original_source_product_sets"],
    "live_ledger_donor": "centre_exit",
    "preserved_original_ledgers": intake["preserved_original_ledgers"],
    "separately_accepted_keys_absent_from_live_ledger":
        intake["separately_accepted_keys_absent_from_live_ledger"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All41 accepted inputs retain their original bytes and filesystem identities. One fresh SourceCentre module receives its first official SAME-object replay and three imported endpoint audits. The complete original CentreExit1/3, Entrance1/2 and Growth2/3 acceptances and all predecessor authorities remain separate and available. The original CentreExit ledger is preserved with only the one fresh key.",
    "scope_limit": "Acceptance concerns the supplied or retained SAME first-exit witness, its correlated odd-centre source/growth residues, and a conditional half-width bound under explicit source nondivisibility by3. No actual196 occurrence or all-time conclusion is inferred.",
    "provenance_only_modules": [],
}
(tmp / (runtime + "-acceptance.json")).write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
