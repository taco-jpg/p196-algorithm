#!/usr/bin/env python3
"""Bind one precursor-structure replay/two audits and preserve21 original import products."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-predecessor-structure"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("growth_predecessor_structure_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_obstruction_producer_pins()
t.require_structure_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.STRUCTURE_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "obstruction" for m in t.STRUCTURE_ACCEPTED_MODULES}
assert manifest["donors"] == [t.obstruction_producer_metadata()]
assert [row["module"] for row in manifest["targets"]] == t.STRUCTURE_MODULES
assert manifest["endpoints"] == t.STRUCTURE_AUDITS
report = json.loads((tmp / "serotine90-seven-eight-growth-predecessor-structure-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.STRUCTURE_MODULES)
assert report["requested_audit_projects"] == [t.STRUCTURE_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.STRUCTURE_MODULES)
audit = report["endpoint_audits"][t.STRUCTURE_PROJECT]
assert audit["requested"] == t.STRUCTURE_AUDITS
assert set(audit["observed_axioms"]) == set(t.STRUCTURE_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-seven-eight-growth-predecessor-structure-intake.json").read_text())
assert intake["status"] == t.STRUCTURE_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.STRUCTURE_MODULES
assert intake["requested_new_audits"] == t.STRUCTURE_AUDITS
assert intake["accepted_module_keys"] == t.STRUCTURE_ACCEPTED_KEYS
assert intake["dependency_donors"] == {m: "obstruction" for m in t.STRUCTURE_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"] == {
    **t.obstruction_producer_metadata(),
    "validated_fresh_modules": list(t.OBSTRUCTION_PRODUCER_MODULES),
    "validated_fresh_keys": dict(t.OBSTRUCTION_PRODUCER_KEYS),
    "validated_audited_endpoints": list(t.OBSTRUCTION_PRODUCER_ENDPOINTS),
    "official_acceptance": True,
}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.STRUCTURE_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == {
    t.FOUNDATION: t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT,
    t.CONTROL_MODULE: t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_REPORT,
    t.OBSTRUCTION_MODULE: t.OBSTRUCTION_PRODUCER_REPORT,
}

donor = tmp / "serotine90-seven-eight-growth-predecessor-structure-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.OBSTRUCTION_PRODUCER_METADATA["binding_pin"],
               "Original accepted GrowthObstruction binding")
bindings = t.parse_json(binding_raw, "Original accepted GrowthObstruction binding")
assert bindings["source_commit"] == t.OBSTRUCTION_PRODUCER_METADATA["source_commit"]
assert str(bindings["run_id"]) == str(t.OBSTRUCTION_PRODUCER_METADATA["run_id"])
assert str(bindings["run_attempt"]) == str(t.OBSTRUCTION_PRODUCER_METADATA["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.OBSTRUCTION_PRODUCER_METADATA["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original GrowthObstruction file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound GrowthObstruction file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.OBSTRUCTION_PRODUCER_INTAKE),
                         "Original GrowthObstruction intake")
assert intake["original_control_producer"] == old_intake["producer"]
assert intake["original_growth_producer"] == old_intake["original_growth_producer"]
assert intake["original_neighbour_producer"] == old_intake["original_neighbour_producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["original_early_acceptance_authorities"]
assert intake["original_foundation_authority"] == old_intake["original_foundation_authority"]
assert intake["original_bindings"] == {
    "obstruction": t.record(binding_raw),
    "control": t.record(t.regular_bytes(donor,
        t.OBSTRUCTION_CONTROL_PREFIX + "artifact-bindings.json")),
    "growth": t.record(t.regular_bytes(donor,
        t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + "artifact-bindings.json")),
    "neighbour": t.record(t.regular_bytes(donor,
        t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + "artifact-bindings.json")),
}
full_name = t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
assert set(intake["target_products_absent"]) == set(t.build_paths(t.STRUCTURE_MODULE))
assert len(intake["target_products_absent"]) == 7
products = {name for module in t.STRUCTURE_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 21
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 22
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "An accepted Foundation/Control/GrowthObstruction product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original installed import product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

records = {}
expected_maps = {}
for module in t.STRUCTURE_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.STRUCTURE_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.STRUCTURE_ACCEPTED_KEYS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.structure_input_path(module, name)
        for name in [t.source_path(module), *t.build_paths(module)]
    }
    expected_maps[module] = expected_paths
    for name, original_name in expected_paths.items():
        t.check_record(t.regular_bytes(root, name), bindings["files"][original_name],
                       "Original imported source/product custody: " + original_name)
    records[module] = {
        "source_sha256": t.sha(source), "accepted_key": key, "unchanged_file_count": 8,
    }
assert intake["dependency_original_files"] == expected_maps
t.check_pin(t.regular_bytes(root, t.source_path(t.CONTROL_MODULE)), t.CONTROL_PRODUCER_SOURCE_PIN,
            "Accepted Control source")
for name, pin in zip(t.build_paths(t.CONTROL_MODULE), t.CONTROL_PRODUCER_PRODUCT_PINS):
    t.check_pin(t.regular_bytes(root, name), pin, "Accepted Control product: " + name)

for name, pin in t.OBSTRUCTION_PRODUCER_PRODUCT_PINS.items():
    t.check_record(t.regular_bytes(root, name), pin, "Accepted GrowthObstruction product: " + name)

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.OBSTRUCTION_PRODUCER_METADATA["ledger_pin"], "Original GrowthObstruction ledger")
original_ledger = t.parse_json(original_raw, "Original GrowthObstruction ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "obstruction", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
assert original_ledger[t.CONTROL_MODULE] == t.CONTROL_PRODUCER_KEYS[t.CONTROL_MODULE]
assert original_ledger[t.OBSTRUCTION_MODULE] == t.OBSTRUCTION_PRODUCER_KEYS[t.OBSTRUCTION_MODULE]
assert t.FOUNDATION not in original_ledger
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
if t.FOUNDATION in original_ledger:
    assert original_ledger[t.FOUNDATION] == t.FOUNDATION_KEY
target = manifest["targets"][0]
source = t.regular_bytes(root, target["source_path"])
assert t.git_blob(source) == target["source_git_blob"] == t.STRUCTURE_BLOBS[t.STRUCTURE_MODULE]
assert report["source_modules_sha256"][t.STRUCTURE_MODULE] == t.sha(source)
assert t.STRUCTURE_MODULE not in original_ledger
stem = t.object_stem(t.STRUCTURE_MODULE)
key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                   t.regular_bytes(root, stem + ".trace"))
assert replay["accepted_module_keys"][t.STRUCTURE_MODULE] == key == ledger[t.STRUCTURE_MODULE]
new_keys = {t.STRUCTURE_MODULE: key}
new_products = {name: t.record(t.regular_bytes(root, name))
                for name in t.build_paths(t.STRUCTURE_MODULE)}
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-seven-eight-growth-predecessor-structure-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(module in line for module in t.STRUCTURE_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.STRUCTURE_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.STRUCTURE_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 21,
    "original_obstruction_producer": intake["producer"],
    "original_control_producer": intake["original_control_producer"],
    "original_growth_producer": intake["original_growth_producer"],
    "original_neighbour_producer": intake["original_neighbour_producer"],
    "original_early_acceptance_authorities": intake["original_early_acceptance_authorities"],
    "original_foundation_authority": intake["original_foundation_authority"],
    "original_live_ledger": intake["live_ledger"],
    "foundation_entry_present_in_original_ledger": t.FOUNDATION in original_ledger,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.STRUCTURE_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "One precursor-structure module receives its first official SAME-object replay and two endpoint audits. All21 accepted Foundation/Control/GrowthObstruction products retain original bytes and filesystem identities; the genuine3317-byte ledger retains its absent Foundation key.",
    "scope_limit": "An actual odd-width growth precursor with correlated suffix7+9*t,5,9,13,2+9*c has complementary selector bits and the stated necessary inner coefficient/carry families. The literal-target adapter uses the SAME complete finite successor. No converse or actual196 occurrence is asserted.",
}
(tmp / "serotine90-seven-eight-growth-predecessor-structure-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
