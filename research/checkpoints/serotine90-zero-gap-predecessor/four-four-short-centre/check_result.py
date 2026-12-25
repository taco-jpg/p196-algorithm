#!/usr/bin/env python3
"""Bind one fresh ShortCentre module and two audits; preserve 36 accepted imports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/four-four-short-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("short_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
intake_tools.require_short_producer_pins()
intake_tools.require_short_target_pins()
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.SHORT_MODULES
assert manifest["accepted_dependencies"] == intake_tools.SHORT_ACCEPTED_KEYS
assert len(manifest["accepted_dependencies"]) == 36
assert manifest["dependency_donors"] == intake_tools.SHORT_DEPENDENCY_DONORS
assert manifest["donors"] == intake_tools.short_donor_metadata()
report_path = tmp / "serotine90-four-four-short-centre-verification.json"
report = json.loads(report_path.read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == ["Actual196ZeroGapFourFourShortCentre"]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"]["Actual196ZeroGapFourFourShortCentre"]
assert audit["requested"] == manifest["endpoints"] == intake_tools.SHORT_AUDITS
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / "serotine90-four-four-short-centre-intake.json").read_text())
assert intake["status"] == intake_tools.SHORT_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["dependency_donors"] == manifest["dependency_donors"]
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"]["official_acceptance"] is True
assert intake["producer"]["validated_fresh_modules"] == intake_tools.CENTRE_PRODUCER_MODULES
assert intake["producer"]["validated_fresh_keys"] == intake_tools.CENTRE_PRODUCER_KEYS
assert intake["producer"]["validated_audited_endpoints"] == intake_tools.CENTRE_PRODUCER_AUDITS
assert intake["even_producer"]["official_acceptance"] is True
assert intake["even_producer"]["validated_fresh_modules"] == intake_tools.EVEN_PRODUCER_MODULES
assert intake["even_producer"]["validated_fresh_keys"] == intake_tools.EVEN_PRODUCER_KEYS
assert intake["even_producer"]["validated_audited_endpoints"] == intake_tools.EVEN_PRODUCER_AUDITS
assert intake["source_exit_producer"] == intake_tools.source_exit_producer_metadata()
assert intake["alternation_producer"] == intake_tools.alternation_producer_metadata()
assert intake["structure_producer"] == intake_tools.structure_producer_metadata()
assert intake["state21_producer"] == intake_tools.state21_producer_metadata()
control = "P196.Actual196NongrowthAdjacency.ZeroGapOriginalCentreControl"
even_module = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21EvenCentre"
assert intake["provenance_only_modules"] == [control]
assert control not in manifest["accepted_dependencies"]
assert intake["live_ledger"]["donor"] == "original_centre"
donors = {tag: tmp / dirname for tag, dirname in intake_tools.SHORT_RUNTIME_DONORS.items()}
assert set(donors) == {"original_centre", "even_centre"}
binding_pins = {
    "original_centre": intake_tools.CENTRE_PRODUCER_BINDING_PIN,
    "even_centre": intake_tools.EVEN_PRODUCER_BINDING_PIN,
}
bindings = {}
for tag, donor in donors.items():
    raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
    intake_tools.check_pin(raw, binding_pins[tag], "Original successful " + tag + " binding")
    bindings[tag] = intake_tools.parse_json(raw, "Original successful " + tag + " binding")
product_names = {
    name for module in manifest["accepted_dependencies"]
    for name in intake_tools.build_paths(module)
}
assert len(product_names) == 252
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 253
assert set(intake["installed_dependency_fingerprints"]) == product_names
for name in product_names:
    observed = intake_tools.installed_file_fingerprint(root, name)
    assert observed == intake["installed_dependency_fingerprints"][name], (
        "An original dependency product was changed or regenerated", name)
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name),
        intake["installed_original_files"][name], "Original installed product " + name)
for name, identity in intake["protected_checkout_files"].items():
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name), identity, "Protected checkout " + name)

records = {}
for module, expected_key in manifest["accepted_dependencies"].items():
    tag = manifest["dependency_donors"][module]
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(
        intake_tools.regular_bytes(root, stem + ".olean"),
        intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    expected_paths = {
        name: intake_tools.short_input_path(module, name)
        for name in [source_name, *intake_tools.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == {"donor": tag, "files": expected_paths}
    for name, original_name in expected_paths.items():
        intake_tools.check_record(
            intake_tools.regular_bytes(root, name), bindings[tag]["files"][original_name],
            "Original accepted " + tag + " input " + original_name)
    records[module] = {
        "source_sha256": intake_tools.sha(source),
        "accepted_key": key,
        "unchanged_file_count": 8,
        "donor": tag,
    }

ledger = intake_tools.parse_json(
    intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
original_ledger_raw = intake_tools.regular_bytes(donors["original_centre"], intake_tools.LEDGER)
intake_tools.check_pin(original_ledger_raw, intake_tools.CENTRE_PRODUCER_LEDGER_PIN,
                       "Original unchanged OriginalCentre ledger")
original_ledger = intake_tools.parse_json(original_ledger_raw, "OriginalCentre live ledger")
assert even_module not in original_ledger
for module, expected_key in manifest["accepted_dependencies"].items():
    if manifest["dependency_donors"][module] == "original_centre":
        if module in original_ledger:
            assert original_ledger[module] == expected_key
    else:
        assert module == even_module
        assert intake["even_producer"]["validated_fresh_keys"][module] == expected_key
assert intake["installed_original_files"][intake_tools.LEDGER] == intake_tools.record(original_ledger_raw)
new_keys, new_products = {}, {}
for target in manifest["targets"]:
    module = target["module"]
    source = intake_tools.regular_bytes(root, target["source_path"])
    assert intake_tools.git_blob(source) == target["source_git_blob"]
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    assert module not in original_ledger
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(
        intake_tools.regular_bytes(root, stem + ".olean"),
        intake_tools.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in intake_tools.build_paths(module):
        new_products[name] = intake_tools.record(intake_tools.regular_bytes(root, name))
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
assert even_module not in ledger
log = (tmp / "serotine90-four-four-short-centre-verification.log").read_text()
unexpected = [
    line for line in log.splitlines()
    if any(dep in line for dep in manifest["accepted_dependencies"])
    and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))
]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": targets,
    "fresh_replay_keys": new_keys,
    "audited_endpoints": manifest["endpoints"],
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 252,
    "original_centre_producer": intake["producer"],
    "original_even_centre_producer": intake["even_producer"],
    "original_source_exit_producer": intake["source_exit_producer"],
    "original_alternation_producer": intake["alternation_producer"],
    "original_structural_producer": intake["structure_producer"],
    "original_state21_producer": intake["state21_producer"],
    "live_ledger_donor": "original_centre",
    "independently_accepted_even_centre_key": records[even_module]["accepted_key"],
    "even_centre_key_synthesized_into_live_ledger": False,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All 36 accepted imports retain their original bytes and filesystem identities. Only ShortCentre receives one first official SAME-object replay and two endpoint audits. The live ledger is the genuine unchanged OriginalCentre ledger plus only the fresh ShortCentre key. EvenCentre is separately accepted by its original successful two-module/three-audit report; its key is not synthesized into the live ledger.",
    "scope_limit": "The complete short four-four source profile has value modulo 11 in {2,5,6,9}. For the SAME first-marker-four/next-four physical history with two growths, three nongrowth successors, a globally small final paired row and 11 dividing the complete source value, prove 2*j+6<=L. No ordinary-seed realization, actual196 membership, converse or all-time conclusion.",
    "provenance_only_modules": [control],
}
(tmp / "serotine90-four-four-short-centre-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
