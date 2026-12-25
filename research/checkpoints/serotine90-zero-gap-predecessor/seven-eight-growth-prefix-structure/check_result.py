#!/usr/bin/env python3
"""Bind one prefix-structure replay/two audits and preserve 28 original import products."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-growth-prefix-structure"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("growth_prefix_structure_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_precursor_producer_pins()
t.require_prefix_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.PREFIX_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "precursor" for m in t.PREFIX_ACCEPTED_MODULES}
assert manifest["donors"] == [t.precursor_producer_metadata()]
assert [row["module"] for row in manifest["targets"]] == t.PREFIX_MODULES
assert manifest["endpoints"] == t.PREFIX_AUDITS
report = json.loads((tmp / "serotine90-seven-eight-growth-prefix-structure-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.PREFIX_MODULES)
assert report["requested_audit_projects"] == [t.PREFIX_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.PREFIX_MODULES)
audit = report["endpoint_audits"][t.PREFIX_PROJECT]
assert audit["requested"] == t.PREFIX_AUDITS
assert set(audit["observed_axioms"]) == set(t.PREFIX_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-seven-eight-growth-prefix-structure-intake.json").read_text())
assert intake["status"] == t.PREFIX_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.PREFIX_MODULES
assert intake["requested_new_audits"] == t.PREFIX_AUDITS
assert intake["accepted_module_keys"] == t.PREFIX_ACCEPTED_KEYS
assert intake["dependency_donors"] == {m: "precursor" for m in t.PREFIX_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"] == {
    **t.precursor_producer_metadata(),
    "validated_fresh_modules": list(t.PRECURSOR_PRODUCER_MODULES),
    "validated_fresh_keys": dict(t.PRECURSOR_PRODUCER_KEYS),
    "validated_audited_endpoints": list(t.PRECURSOR_PRODUCER_ENDPOINTS),
    "official_acceptance": True,
}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.PREFIX_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == {
    t.FOUNDATION: t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT,
    t.CONTROL_MODULE: t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_REPORT,
    t.OBSTRUCTION_MODULE: t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_PRODUCER_REPORT,
    t.PRECURSOR_MODULE: t.PRECURSOR_PRODUCER_REPORT,
}

donor = tmp / "serotine90-seven-eight-growth-prefix-structure-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.PRECURSOR_PRODUCER_METADATA["binding_pin"],
               "Original accepted Precursor binding")
bindings = t.parse_json(binding_raw, "Original accepted Precursor binding")
assert bindings["source_commit"] == t.PRECURSOR_PRODUCER_METADATA["source_commit"]
assert str(bindings["run_id"]) == str(t.PRECURSOR_PRODUCER_METADATA["run_id"])
assert str(bindings["run_attempt"]) == str(t.PRECURSOR_PRODUCER_METADATA["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.PRECURSOR_PRODUCER_METADATA["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original Precursor file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound Precursor file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.PRECURSOR_PRODUCER_INTAKE),
                         "Original Precursor intake")
assert intake["original_obstruction_producer"] == old_intake["producer"]
assert intake["original_control_producer"] == old_intake["original_control_producer"]
assert intake["original_growth_producer"] == old_intake["original_growth_producer"]
assert intake["original_neighbour_producer"] == old_intake["original_neighbour_producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["original_early_acceptance_authorities"]
assert intake["original_foundation_authority"] == old_intake["original_foundation_authority"]
assert intake["original_bindings"] == {
    "precursor": t.record(binding_raw),
    "obstruction": t.record(t.regular_bytes(donor,
        t.PRECURSOR_OBSTRUCTION_PREFIX + "artifact-bindings.json")),
    "control": t.record(t.regular_bytes(donor,
        t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_CONTROL_PREFIX + "artifact-bindings.json")),
    "growth": t.record(t.regular_bytes(donor,
        t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + "artifact-bindings.json")),
    "neighbour": t.record(t.regular_bytes(donor,
        t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + "artifact-bindings.json")),
}
full_name = t.PRECURSOR_OBSTRUCTION_PREFIX + t.OBSTRUCTION_CONTROL_PREFIX + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
assert set(intake["target_products_absent"]) == set(t.build_paths(t.PREFIX_MODULE))
assert len(intake["target_products_absent"]) == 7
products = {name for module in t.PREFIX_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 28
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 29
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "An accepted Foundation/Control/GrowthObstruction/Precursor product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original installed import product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

records = {}
expected_maps = {}
for module in t.PREFIX_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.PREFIX_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.PREFIX_ACCEPTED_KEYS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.prefix_input_path(module, name)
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
for name, pin in t.PRECURSOR_PRODUCER_PRODUCT_PINS.items():
    t.check_record(t.regular_bytes(root, name), pin, "Accepted Precursor product: " + name)

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.PRECURSOR_PRODUCER_METADATA["ledger_pin"], "Original Precursor ledger")
original_ledger = t.parse_json(original_raw, "Original Precursor ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "precursor", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
assert original_ledger[t.CONTROL_MODULE] == t.CONTROL_PRODUCER_KEYS[t.CONTROL_MODULE]
assert original_ledger[t.OBSTRUCTION_MODULE] == t.OBSTRUCTION_PRODUCER_KEYS[t.OBSTRUCTION_MODULE]
assert original_ledger[t.PRECURSOR_MODULE] == t.PRECURSOR_PRODUCER_KEYS[t.PRECURSOR_MODULE]
assert t.FOUNDATION not in original_ledger
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
if t.FOUNDATION in original_ledger:
    assert original_ledger[t.FOUNDATION] == t.FOUNDATION_KEY
target = manifest["targets"][0]
source = t.regular_bytes(root, target["source_path"])
assert t.git_blob(source) == target["source_git_blob"] == t.PREFIX_BLOBS[t.PREFIX_MODULE]
assert report["source_modules_sha256"][t.PREFIX_MODULE] == t.sha(source)
assert t.PREFIX_MODULE not in original_ledger
stem = t.object_stem(t.PREFIX_MODULE)
key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                   t.regular_bytes(root, stem + ".trace"))
assert replay["accepted_module_keys"][t.PREFIX_MODULE] == key == ledger[t.PREFIX_MODULE]
new_keys = {t.PREFIX_MODULE: key}
new_products = {name: t.record(t.regular_bytes(root, name))
                for name in t.build_paths(t.PREFIX_MODULE)}
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-seven-eight-growth-prefix-structure-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(module in line for module in t.PREFIX_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.PREFIX_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.PREFIX_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 28,
    "original_precursor_producer": intake["producer"],
    "original_obstruction_producer": intake["original_obstruction_producer"],
    "original_control_producer": intake["original_control_producer"],
    "original_growth_producer": intake["original_growth_producer"],
    "original_neighbour_producer": intake["original_neighbour_producer"],
    "original_early_acceptance_authorities": intake["original_early_acceptance_authorities"],
    "original_foundation_authority": intake["original_foundation_authority"],
    "original_live_ledger": intake["live_ledger"],
    "foundation_entry_present_in_original_ledger": t.FOUNDATION in original_ledger,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.PREFIX_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "One prefix-structure module receives its first official SAME-object replay and two endpoint audits. All 28 accepted Foundation/Control/GrowthObstruction/Precursor products retain original bytes and filesystem identities; the genuine original producer ledger retains its absent Foundation key.",
    "scope_limit": "An admissible growth predecessor of a 9,9,10 prefix followed by neutral nines and a four entry has the stated leading coefficients and carry states. For the SAME complete successor p at width2*j+13 to q at width2*j+14, the F8/correlated suffix assumptions force actual selector bits0/0/1, q(j+1)=8, p(j)=14 and the retained SixPrecursor window with actual cuts. Necessary structure only; no converse or actual196 occurrence.",
}
(tmp / "serotine90-seven-eight-growth-prefix-structure-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
