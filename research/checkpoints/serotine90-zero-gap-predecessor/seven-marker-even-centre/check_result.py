#!/usr/bin/env python3
"""Bind one fresh SevenEven module and two audits; preserve 28 accepted imports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-marker-even-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("seven_even_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
intake_tools.require_accepted_seven_producer_pins()
intake_tools.require_seven_even_target_pins()
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.SEVEN_EVEN_MODULES
assert len(manifest["accepted_dependencies"]) == 28
assert manifest["accepted_dependencies"] == intake_tools.SEVEN_EVEN_ACCEPTED_KEYS
assert manifest["donors"] == [intake_tools.seven_producer_metadata()]
assert manifest["dependency_donors"] == {m: "seven" for m in manifest["accepted_dependencies"]}
report_path = tmp / "serotine90-seven-marker-even-centre-verification.json"
report = json.loads(report_path.read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [intake_tools.SEVEN_EVEN_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][intake_tools.SEVEN_EVEN_PROJECT]
assert audit["requested"] == manifest["endpoints"] == intake_tools.SEVEN_EVEN_AUDITS
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / "serotine90-seven-marker-even-centre-intake.json").read_text())
assert intake["status"] == intake_tools.SEVEN_EVEN_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["target_ledger_entry_absent"] is True
assert set(intake["target_products_absent"]) == {
    name for module in targets for name in intake_tools.build_paths(module)
}
assert intake["producer"]["official_acceptance"] is True
assert intake["producer"]["validated_fresh_modules"] == intake_tools.SEVEN_PRODUCER_MODULES
assert intake["producer"]["validated_fresh_keys"] == intake_tools.SEVEN_PRODUCER_ACCEPTED_KEYS
assert intake["producer"]["validated_audited_endpoints"] == intake_tools.SEVEN_PRODUCER_ENDPOINTS
assert intake["nonempty_producer"] == intake_tools.nonempty_producer_metadata()
assert intake["centre_producer"] == intake_tools.centre_producer_metadata()
assert intake["provenance_only_modules"] == [intake_tools.CONTROL_TARGET]
assert intake["historical_centre_zip_receipt_reused_without_reexecution"] is True
assert intake["provenance_centre_ledger"]["installed_as_live_ledger"] is False
assert intake["independently_accepted_centre_absent_from_live_ledger"] is True
assert intake["live_ledger"]["donor"] == "seven"
assert intake["live_ledger"]["entries_synthesized"] == 0
donor = tmp / "serotine90-seven-marker-even-centre-donor"
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
intake_tools.check_pin(binding_raw, intake_tools.SEVEN_PRODUCER_BINDING_PIN, "Original SevenMarkerNearestCentre binding")
bindings = intake_tools.parse_json(binding_raw, "Original SevenMarkerNearestCentre binding")
producer_intake_raw = intake_tools.regular_bytes(donor, intake_tools.SEVEN_PRODUCER_INTAKE)
intake_tools.check_record(producer_intake_raw, bindings["files"][intake_tools.SEVEN_PRODUCER_INTAKE],
                         "Original successful Seven producer intake")
producer_intake = intake_tools.parse_json(producer_intake_raw, "Original Seven producer intake")
assert intake["original_centre_archive_validation"] == producer_intake["archive_validation"]
product_names = {
    name for module in manifest["accepted_dependencies"]
    for name in intake_tools.build_paths(module)
}
assert len(product_names) == 196
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 197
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
        name: intake_tools.seven_even_input_path(module, name)
        for name in [source_name, *intake_tools.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(
            intake_tools.regular_bytes(root, name), bindings["files"][original_name],
            "Original accepted SevenMarkerNearestCentre input " + original_name)
    records[module] = {
        "source_sha256": intake_tools.sha(source),
        "accepted_key": key,
        "unchanged_file_count": 8,
    }

ledger = intake_tools.parse_json(
    intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
original_ledger_raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
intake_tools.check_pin(original_ledger_raw, intake_tools.SEVEN_PRODUCER_LEDGER_PIN,
                       "Original SevenMarkerNearestCentre ledger")
original_ledger = intake_tools.parse_json(original_ledger_raw, "Original SevenMarkerNearestCentre ledger")
assert intake_tools.MARKER_CENTRE not in original_ledger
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
log = (tmp / "serotine90-seven-marker-even-centre-verification.log").read_text()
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
    "original_dependency_product_count": 196,
    "original_seven_producer": intake["producer"],
    "original_nonempty_producer": intake["nonempty_producer"],
    "original_centre_producer": intake["centre_producer"],
    "original_centre_archive_validation": intake["original_centre_archive_validation"],
    "historical_centre_zip_receipt_reused_without_reexecution": True,
    "provenance_only_modules": intake["provenance_only_modules"],
    "independently_accepted_centre_absent_from_live_ledger": True,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All 28 accepted imports retain their original bytes and filesystem identities. Only SevenEven receives one first official SAME-object replay and two endpoint audits. The sole donor is the original accepted SevenMarkerNearestCentre artifact, including its complete original Nonempty and MarkerCentre authority. The genuine original partial ledger is preserved with only the fresh SevenEven key; the separately accepted MarkerCentre key is not synthesized into it.",
    "scope_limit": "The SAME physical seven-marker next-even-centre boundary receives its exact source-coefficient restriction and one complete j=6,L=16 sharpness control with carries11000, globally small fifth row and complete-value residues modulo11 and modulo3. No actual196 occurrence, new orbit invariant or all-time P196 resolution.",

}
(tmp / "serotine90-seven-marker-even-centre-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
