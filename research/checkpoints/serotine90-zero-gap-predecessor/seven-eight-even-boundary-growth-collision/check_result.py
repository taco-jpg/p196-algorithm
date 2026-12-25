#!/usr/bin/env python3
"""Bind one fresh growth-collision replay/audit and preserve fourteen original import products."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-growth-collision"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("even_boundary_growth_collision_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_control_producer_acceptance_pins()
t.require_growth_collision_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.GROWTH_COLLISION_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "control" for m in t.GROWTH_COLLISION_ACCEPTED_MODULES}
assert manifest["donors"] == [t.control_producer_metadata()]
assert [row["module"] for row in manifest["targets"]] == t.GROWTH_COLLISION_MODULES
assert manifest["endpoints"] == t.GROWTH_COLLISION_AUDITS
report = json.loads((tmp / "serotine90-seven-eight-even-boundary-growth-collision-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.GROWTH_COLLISION_MODULES)
assert report["requested_audit_projects"] == [t.GROWTH_COLLISION_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 1
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.GROWTH_COLLISION_MODULES)
audit = report["endpoint_audits"][t.GROWTH_COLLISION_PROJECT]
assert audit["requested"] == t.GROWTH_COLLISION_AUDITS
assert set(audit["observed_axioms"]) == set(t.GROWTH_COLLISION_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-seven-eight-even-boundary-growth-collision-intake.json").read_text())
assert intake["status"] == t.GROWTH_COLLISION_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.GROWTH_COLLISION_MODULES
assert intake["requested_new_audits"] == t.GROWTH_COLLISION_AUDITS
assert intake["accepted_module_keys"] == t.GROWTH_COLLISION_ACCEPTED_KEYS
assert intake["dependency_donors"] == {m: "control" for m in t.GROWTH_COLLISION_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"] == {
    **t.control_producer_metadata(),
    "validated_fresh_modules": list(t.CONTROL_PRODUCER_MODULES),
    "validated_fresh_keys": dict(t.CONTROL_PRODUCER_KEYS),
    "validated_audited_endpoints": list(t.CONTROL_PRODUCER_ENDPOINTS),
    "official_acceptance": True,
}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.GROWTH_COLLISION_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == {
    t.FOUNDATION: t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT,
    t.CONTROL_MODULE: t.CONTROL_PRODUCER_REPORT,
}

donor = tmp / "serotine90-seven-eight-even-boundary-growth-collision-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.CONTROL_PRODUCER_METADATA["binding_pin"],
               "Original successful Control binding")
bindings = t.parse_json(binding_raw, "Original successful Control binding")
assert bindings["source_commit"] == t.CONTROL_PRODUCER_METADATA["source_commit"]
assert str(bindings["run_id"]) == str(t.CONTROL_PRODUCER_METADATA["run_id"])
assert str(bindings["run_attempt"]) == str(t.CONTROL_PRODUCER_METADATA["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.CONTROL_PRODUCER_METADATA["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original Control file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound Control file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.CONTROL_PRODUCER_INTAKE),
                         "Original Control intake")
assert intake["original_growth_producer"] == old_intake["producer"]
assert intake["original_neighbour_producer"] == old_intake["original_neighbour_producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["original_early_acceptance_authorities"]
assert intake["original_foundation_authority"] == old_intake["foundation_authority"]
assert intake["original_bindings"] == {
    "control": t.record(binding_raw),
    "growth": t.record(t.regular_bytes(donor,
        t.CONTROL_PRODUCER_GROWTH_PREFIX + "artifact-bindings.json")),
    "neighbour": t.record(t.regular_bytes(donor,
        t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + "artifact-bindings.json")),
}
full_name = t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
assert set(intake["target_products_absent"]) == set(t.build_paths(t.GROWTH_COLLISION_MODULE))
assert len(intake["target_products_absent"]) == 7
products = {name for module in t.GROWTH_COLLISION_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 14
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 15
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "An accepted Foundation/Control product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original installed import product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

records = {}
expected_maps = {}
for module in t.GROWTH_COLLISION_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.GROWTH_COLLISION_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.GROWTH_COLLISION_ACCEPTED_KEYS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.growth_collision_input_path(module, name)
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

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.CONTROL_PRODUCER_METADATA["ledger_pin"], "Original Control ledger")
original_ledger = t.parse_json(original_raw, "Original Control ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "control", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
assert original_ledger[t.CONTROL_MODULE] == t.CONTROL_PRODUCER_KEYS[t.CONTROL_MODULE]
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
if t.FOUNDATION in original_ledger:
    assert original_ledger[t.FOUNDATION] == t.FOUNDATION_KEY
target = manifest["targets"][0]
source = t.regular_bytes(root, target["source_path"])
assert t.git_blob(source) == target["source_git_blob"] == t.GROWTH_COLLISION_BLOBS[t.GROWTH_COLLISION_MODULE]
assert report["source_modules_sha256"][t.GROWTH_COLLISION_MODULE] == t.sha(source)
assert t.GROWTH_COLLISION_MODULE not in original_ledger
stem = t.object_stem(t.GROWTH_COLLISION_MODULE)
key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                   t.regular_bytes(root, stem + ".trace"))
assert replay["accepted_module_keys"][t.GROWTH_COLLISION_MODULE] == key == ledger[t.GROWTH_COLLISION_MODULE]
new_keys = {t.GROWTH_COLLISION_MODULE: key}
new_products = {name: t.record(t.regular_bytes(root, name))
                for name in t.build_paths(t.GROWTH_COLLISION_MODULE)}
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-seven-eight-even-boundary-growth-collision-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(module in line for module in t.GROWTH_COLLISION_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.GROWTH_COLLISION_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.GROWTH_COLLISION_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 14,
    "original_control_producer": intake["producer"],
    "original_growth_producer": intake["original_growth_producer"],
    "original_neighbour_producer": intake["original_neighbour_producer"],
    "original_early_acceptance_authorities": intake["original_early_acceptance_authorities"],
    "original_foundation_authority": intake["original_foundation_authority"],
    "original_live_ledger": intake["live_ledger"],
    "foundation_entry_present_in_original_ledger": t.FOUNDATION in original_ledger,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.GROWTH_COLLISION_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "One fresh growth-collision module receives its first official SAME-object replay and one endpoint audit. Fourteen accepted Foundation/Control products retain original bytes and filesystem identities; no old replay or synthetic ledger entry is permitted.",
    "scope_limit": "One fixed admissible width29 growth predecessor reaches a central-eleven width30 word whose entire successor equals the accepted Control successor. The accepted downstream two-growth/three-nongrowth control history is reused; no actual196 occurrence or inverse classification is asserted.",
}
(tmp / "serotine90-seven-eight-even-boundary-growth-collision-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
