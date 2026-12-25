#!/usr/bin/env python3
"""Bind both first replays and three audits; preserve 33 accepted imports and seven original compiled-only products."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/state21-even-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("even_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.FRESH_MODULES
assert len(manifest["accepted_dependencies"]) == 33
assert manifest["dependency_donors"] == {m: "alternation" for m in manifest["accepted_dependencies"]}
report_path = tmp / "serotine90-state21-even-centre-verification.json"
report = json.loads(report_path.read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == ["Actual196ZeroGapMarkerState21EvenCentre"]
assert report["phases"]["build"]["selected_module_count"] == 2
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 3
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 2
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"]["Actual196ZeroGapMarkerState21EvenCentre"]
assert audit["requested"] == manifest["endpoints"] == intake_tools.FRESH_AUDITS
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / "serotine90-state21-even-centre-intake.json").read_text())
assert intake["status"] == intake_tools.GATE_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"]["official_acceptance"] is True
assert intake["producer"]["validated_fresh_modules"] == intake_tools.ALTERNATION_MODULES
assert intake["producer"]["validated_fresh_keys"] == intake_tools.ALTERNATION_ACCEPTED_KEYS
assert intake["producer"]["validated_audited_endpoints"] == intake_tools.ALTERNATION_ENDPOINTS
assert intake["structure_producer"] == intake_tools.structure_producer_metadata()
assert intake["state21_producer"] == intake_tools.state21_producer_metadata()
assert intake["provenance_only_modules"] == []
compiled_donor = tmp / "serotine90-state21-even-centre-compiled-donor"
assert intake["transport_donor"] == intake_tools.failed_even_centre_donor_metadata()
assert intake["accepted_donor_subdirectory"] == intake_tools.EVEN_ACCEPTED_SUBDIRECTORY
donor = compiled_donor / intake_tools.EVEN_ACCEPTED_SUBDIRECTORY
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
intake_tools.check_pin(binding_raw, intake_tools.ALTERNATION_BINDING_PIN, "Original SourceAlternation binding")
bindings = intake_tools.parse_json(binding_raw, "Original SourceAlternation binding")
product_names = {
    name for module in manifest["accepted_dependencies"]
    for name in intake_tools.build_paths(module)
}
assert len(product_names) == 231
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 232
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

pending = intake["pending_even_centre"]
for name, value in intake_tools.EVEN_COMPILED_METADATA.items():
    assert pending[name] == value, ("Original compiled metadata changed", name)
assert pending["official_acceptance"] is False
assert pending["kernel_replay_pending"] is True
assert pending["imported_endpoint_audit_pending"] is True
assert pending["original_report_status"] != "passed"
assert pending["ledger_installed_from_failed_packet"] is False
assert pending["failed_control_products_installed"] == 0
assert pending["verified_accepted_input_file_count"] == 232
pending_names = set(intake_tools.build_paths(intake_tools.EVEN_CENTRE))
pending_files = intake["pending_even_centre_files"]
assert set(pending_files) == pending_names == set(intake["pending_even_centre_fingerprints"])
assert len(pending_names) == 7
assert pending_names.isdisjoint(intake["installed_original_files"])
assert len(pending_names | set(intake["installed_original_files"])) == 239
compiled_raw = intake_tools.regular_bytes(compiled_donor, "artifact-bindings.json")
intake_tools.check_pin(compiled_raw, intake_tools.EVEN_COMPILED_BINDING_PIN,
                       "Original failed EvenCentre binding")
compiled_binding = intake_tools.parse_json(compiled_raw, "Original failed EvenCentre binding")
assert pending["bindings"] == intake_tools.record(compiled_raw)
for name, identity in pending_files.items():
    assert identity == compiled_binding["files"][name] == pending["used_files"][name]
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name), identity, "Original compiled EvenCentre product " + name)
    assert intake_tools.installed_file_fingerprint(root, name) == (
        intake["pending_even_centre_fingerprints"][name]), (
        "Pending EvenCentre cache was changed or regenerated", name)
even_source_name = intake_tools.source_path(intake_tools.EVEN_CENTRE)
even_source = intake_tools.regular_bytes(root, even_source_name)
assert pending["used_files"][even_source_name] == compiled_binding["files"][even_source_name]
intake_tools.check_record(even_source, pending["used_files"][even_source_name],
                         "Original compiled EvenCentre source")
assert intake_tools.git_blob(even_source) == pending["source_git_blob"]
even_stem = intake_tools.object_stem(intake_tools.EVEN_CENTRE)
pending_key = intake_tools.replay_key(
    intake_tools.regular_bytes(compiled_donor, even_stem + ".olean"),
    intake_tools.regular_bytes(compiled_donor, even_stem + ".trace"))
assert pending["expected_first_replay_key"] == pending_key
assert replay["accepted_module_keys"][intake_tools.EVEN_CENTRE] == pending_key
assert set(intake["target_products_absent"]) == set(
    intake_tools.build_paths(intake_tools.ORIGINAL_CENTRE_CONTROL))
assert len(intake["target_products_absent"]) == 7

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
        name: intake_tools.fresh_input_path(module, name)
        for name in [source_name, *intake_tools.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(
            intake_tools.regular_bytes(root, name), bindings["files"][original_name],
            "Original accepted SourceAlternation input " + original_name)
    records[module] = {
        "source_sha256": intake_tools.sha(source),
        "accepted_key": key,
        "unchanged_file_count": 8,
    }

ledger = intake_tools.parse_json(
    intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
original_ledger_raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
intake_tools.check_pin(original_ledger_raw, intake_tools.ALTERNATION_LEDGER_PIN,
                       "Original SourceAlternation ledger")
original_ledger = intake_tools.parse_json(original_ledger_raw, "Original SourceAlternation ledger")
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
log = (tmp / "serotine90-state21-even-centre-verification.log").read_text()
unexpected = [
    line for line in log.splitlines()
    if any(dep in line for dep in [*manifest["accepted_dependencies"], intake_tools.EVEN_CENTRE])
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
    "original_dependency_product_count": 231,
    "original_pending_even_centre_products_and_stat_fingerprints_unchanged": True,
    "reused_previously_unaccepted_even_centre_product_count": 7,
    "even_centre_first_official_replay_key": pending_key,
    "original_compiled_even_centre": {
        name: value for name, value in pending.items() if name != "used_files"
    },
    "original_alternation_producer": intake["producer"],
    "original_structural_producer": intake["structure_producer"],
    "original_state21_producer": intake["state21_producer"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All 33 accepted imports and seven original compiled-only EvenCentre products retain their bytes and filesystem identities. Both targets receive their first official replays and all three endpoint audits. The failed packet supplies cache provenance only; its ledger and failed Control partial output are never installed.",
    "scope_limit": "The same physical State21 even centre pair is seventeen; the same two-growth witness satisfies the strict source bound 2*v<L. A separate fixed width19 folded-word certificate realizes an exit at the original source centre. No ordinary-seed, orbit196 membership or all-time conclusion.",
}
(tmp / "serotine90-state21-even-centre-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
