#!/usr/bin/env python3
"""Bind the two fresh growth modules and three audits; preserve two accepted imports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-nine-strip"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("growth_nine_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.GROWTH_NINE_MODULES
assert len(manifest["accepted_dependencies"]) == 2
assert manifest["dependency_donors"] == {m: "neighbour" for m in manifest["accepted_dependencies"]}
report_path = tmp / "serotine90-seven-eight-growth-nine-strip-verification.json"
report = json.loads(report_path.read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [intake_tools.GROWTH_NINE_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 2
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 3
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 2
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][intake_tools.GROWTH_NINE_PROJECT]
assert audit["requested"] == manifest["endpoints"] == intake_tools.GROWTH_NINE_AUDITS
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / "serotine90-seven-eight-growth-nine-strip-intake.json").read_text())
assert intake["status"] == intake_tools.GROWTH_NINE_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"]["official_acceptance"] is True
assert intake["producer"]["validated_fresh_modules"] == intake_tools.PRODUCER_MODULES
assert intake["producer"]["validated_fresh_keys"] == intake_tools.PRODUCER_ACCEPTED_KEYS
assert intake["producer"]["validated_audited_endpoints"] == intake_tools.PRODUCER_ENDPOINTS
assert intake["producer"] == {
    **intake_tools.neighbour_donor_metadata(),
    "validated_fresh_modules": list(intake_tools.PRODUCER_MODULES),
    "validated_fresh_keys": dict(intake_tools.PRODUCER_ACCEPTED_KEYS),
    "validated_audited_endpoints": list(intake_tools.PRODUCER_ENDPOINTS),
    "official_acceptance": True,
}
assert intake["producer_preservation"] == {
    "original_arithmetic_first_replay_key": intake_tools.PRODUCER_ACCEPTED_KEYS[intake_tools.ARITHMETIC],
    "original_arithmetic_seven_products_preserved": True,
    "original_one_inverse_first_replay_key": intake_tools.PRODUCER_ACCEPTED_KEYS[intake_tools.ONE_INVERSE],
    "original_live_ledger_is_genuine": True,
    "original_producer_fresh_modules": 3,
    "original_producer_first_replays": 3,
    "original_producer_audits": 5,
}
assert intake["early_authority_sources"] == {
    row["path"]: {"source_commit": row["commit"], "modules": row["modules"]}
    for row in intake_tools.EARLY_AUTHORITY_ROWS
}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == intake_tools.GROWTH_NINE_PROVENANCE_ONLY_MODULES
assert set(intake["acceptance_authorities"]) == set(intake_tools.GROWTH_NINE_ACCEPTED_MODULES)
assert set(intake["provenance_only_acceptance_authorities"]) == set(intake_tools.GROWTH_NINE_PROVENANCE_ONLY_MODULES)
donor = tmp / "serotine90-seven-eight-growth-nine-strip-donor"
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
intake_tools.check_pin(binding_raw, intake_tools.PRODUCER_BINDING_PIN, "Original Neighbour binding")
bindings = intake_tools.parse_json(binding_raw, "Original Neighbour binding")
for name, identity in intake["used_original_files"].items():
    intake_tools.check_record(
        intake_tools.regular_bytes(donor, name), identity, "Consumed original Neighbour input " + name)
assert set(intake["target_products_absent"]) == {
    name for module in targets for name in intake_tools.build_paths(module)
}
assert len(intake["target_products_absent"]) == 14
product_names = {
    name for module in manifest["accepted_dependencies"]
    for name in intake_tools.build_paths(module)
}
assert len(product_names) == 14
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 15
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
        name: intake_tools.growth_nine_input_path(module, name)
        for name in [source_name, *intake_tools.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(
            intake_tools.regular_bytes(root, name), bindings["files"][original_name],
            "Original accepted Neighbour transport input " + original_name)
    records[module] = {
        "source_sha256": intake_tools.sha(source),
        "accepted_key": key,
        "unchanged_file_count": 8,
    }

ledger = intake_tools.parse_json(
    intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
original_ledger_raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
intake_tools.check_pin(original_ledger_raw, intake_tools.PRODUCER_LEDGER_PIN,
                       "Original Neighbour ledger")
original_ledger = intake_tools.parse_json(original_ledger_raw, "Original Neighbour ledger")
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
assert len(new_products) == 14
assert ledger == {**original_ledger, **new_keys}
log = (tmp / "serotine90-seven-eight-growth-nine-strip-verification.log").read_text()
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
    "original_dependency_product_count": 14,
    "original_neighbour_producer": intake["producer"],
    "original_early_acceptance_authorities": intake["early_authority_sources"],
    "original_producer_preservation": intake["producer_preservation"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "Both selected imports retain their original bytes and filesystem identities. Exactly two fresh growth modules receive their first official SAME-object replays and three imported endpoint audits. The complete original Neighbour three-module/five-audit acceptance and six earlier source/object authorities are retained.",
    "scope_limit": "Only the two actual growth-strip statements and the complete symmetric three/six profile residue statement receive acceptance. The actual-q consumer is outside this packet. No actual196 occurrence, reachability or all-time conclusion is inferred.",
    "provenance_only_modules": list(intake_tools.GROWTH_NINE_PROVENANCE_ONLY_MODULES),
}
(tmp / "serotine90-seven-eight-growth-nine-strip-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
