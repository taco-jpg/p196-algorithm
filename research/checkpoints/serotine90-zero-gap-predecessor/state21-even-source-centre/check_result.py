#!/usr/bin/env python3
"""Bind one fresh EvenSourceCentre module and two audits; preserve 34 accepted imports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-source-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("even_source_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.CENTRE_MODULES
assert len(manifest["accepted_dependencies"]) == 34
assert manifest["dependency_donors"] == {m: "source_exit" for m in manifest["accepted_dependencies"]}
report_path = tmp / "serotine90-state21-even-source-centre-verification.json"
report = json.loads(report_path.read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == ["Actual196ZeroGapMarkerState21EvenSourceCentre"]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"]["Actual196ZeroGapMarkerState21EvenSourceCentre"]
assert audit["requested"] == manifest["endpoints"] == intake_tools.CENTRE_AUDITS
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / "serotine90-state21-even-source-centre-intake.json").read_text())
assert intake["status"] == intake_tools.CENTRE_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"]["official_acceptance"] is True
assert intake["producer"]["validated_fresh_modules"] == intake_tools.LIFT_MODULES
assert intake["producer"]["validated_fresh_keys"] == intake_tools.LIFT_ACCEPTED_KEYS
assert intake["producer"]["validated_audited_endpoints"] == intake_tools.LIFT_ENDPOINTS
assert intake["alternation_producer"] == intake_tools.alternation_producer_metadata()
assert intake["structure_producer"] == intake_tools.structure_producer_metadata()
assert intake["state21_producer"] == intake_tools.state21_producer_metadata()
assert intake["provenance_only_modules"] == []
donor = tmp / "serotine90-state21-even-source-centre-donor"
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
intake_tools.check_pin(binding_raw, intake_tools.LIFT_BINDING_PIN, "Original SourceExitLift binding")
bindings = intake_tools.parse_json(binding_raw, "Original SourceExitLift binding")
product_names = {
    name for module in manifest["accepted_dependencies"]
    for name in intake_tools.build_paths(module)
}
assert len(product_names) == 238
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 239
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
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(
        intake_tools.regular_bytes(root, stem + ".olean"),
        intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    expected_paths = {
        name: intake_tools.centre_input_path(module, name)
        for name in [source_name, *intake_tools.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(
            intake_tools.regular_bytes(root, name), bindings["files"][original_name],
            "Original accepted SourceExitLift input " + original_name)
    records[module] = {
        "source_sha256": intake_tools.sha(source),
        "accepted_key": key,
        "unchanged_file_count": 8,
    }

ledger = intake_tools.parse_json(
    intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
original_ledger_raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
intake_tools.check_pin(original_ledger_raw, intake_tools.LIFT_LEDGER_PIN,
                       "Original SourceExitLift ledger")
original_ledger = intake_tools.parse_json(original_ledger_raw, "Original SourceExitLift ledger")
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
log = (tmp / "serotine90-state21-even-source-centre-verification.log").read_text()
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
    "original_dependency_product_count": 238,
    "original_source_exit_producer": intake["producer"],
    "original_alternation_producer": intake["alternation_producer"],
    "original_structural_producer": intake["structure_producer"],
    "original_state21_producer": intake["state21_producer"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All 34 accepted imports retain their original bytes and filesystem identities. Only EvenSourceCentre receives one first official SAME-object replay and two imported endpoint audits. The sole donor is the original accepted SourceExitLift artifact.",
    "scope_limit": "Preserve the SAME SourceExitLift witness and prior conclusions. Conditionally at the even original source centre L=2*v+2, force the previous four/five phase to five, q(v) in {2,11}, and actual e/h/k/m four-column profiles17/11/11/17,15/4/4/15,10/9/9/10,1/0/0/1. The generic endpoint uses the literal actual centre coupling and State21 ports. No ordinary-seed, orbit196 membership, all-time conclusion or even-centre exclusion.",
}
(tmp / "serotine90-state21-even-source-centre-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
