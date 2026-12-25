#!/usr/bin/env python3
"""Bind one CentreExit first replay and three audits while preserving37 original imports."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-nine-centre-exit"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("nine_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_centre_producer_pins()
t.require_nine_centre_target_pins()
targets = [row["module"] for row in manifest["targets"]]
assert targets == t.NINE_CENTRE_MODULES
assert manifest["accepted_dependencies"] == t.NINE_CENTRE_KEYS
assert manifest["dependency_donors"] == t.NINE_CENTRE_MODULE_DONORS
assert len(manifest["accepted_dependencies"]) == 37
assert manifest["live_ledger_donor"] == "nearest" and manifest["provenance_only_modules"] == []
assert manifest["donors"] == [t.centre_producer_metadata("nearest"), t.centre_producer_metadata("strip")]
report = json.loads((tmp / "serotine90-seven-eight-nine-centre-exit-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [t.NINE_CENTRE_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 3
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][t.NINE_CENTRE_PROJECT]
assert audit["requested"] == manifest["endpoints"] == t.NINE_CENTRE_AUDITS
assert set(audit["observed_axioms"]) == set(t.NINE_CENTRE_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

def producer_receipt(tag):
    if tag == "nearest":
        modules, keys, endpoints = t.NEAREST_PRODUCER_MODULES, t.NEAREST_PRODUCER_KEYS, t.NEAREST_PRODUCER_AUDITS
    else:
        assert tag == "strip"
        modules, keys, endpoints = t.STRIP_PRODUCER_MODULES, t.STRIP_PRODUCER_KEYS, t.STRIP_AUDITS
    return {
        **t.centre_producer_metadata(tag),
        "validated_fresh_modules": list(modules),
        "validated_fresh_keys": dict(keys),
        "validated_audited_endpoints": list(endpoints),
        "official_acceptance": True,
    }

intake = json.loads((tmp / "serotine90-seven-eight-nine-centre-exit-intake.json").read_text())
assert intake["status"] == t.NINE_CENTRE_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["dependency_donors"] == manifest["dependency_donors"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_ledger_entry_absent"] is True
assert intake["target_products_absent"] == [name for module in targets for name in t.build_paths(module)]
assert len(intake["target_products_absent"]) == 7
for name in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
             "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[name] == 0
assert intake["producer"] == producer_receipt("strip")
assert intake["nearest_producer"] == producer_receipt("nearest")
assert intake["next_nine_producer"] == {
    **t.next_nine_donor_metadata(),
    "validated_fresh_modules": list(t.NEXT_NINE_MODULES),
    "validated_fresh_keys": dict(t.NEXT_NINE_REPLAY_KEYS),
    "validated_audited_endpoints": list(t.NEXT_NINE_AUDITS),
    "official_acceptance": True,
}
assert intake["seven_eight_producer"] == t.seven_producer_metadata()
assert intake["alternation_producer"] == t.alternation_producer_metadata()
assert intake["structure_producer"] == t.structure_producer_metadata()
assert intake["state21_producer"] == t.state21_producer_metadata()
assert intake["provenance_only_modules"] == []
assert intake["provenance_only_acceptance_authorities"] == {}
assert set(intake["acceptance_authorities"]) == set(t.NINE_CENTRE_ACCEPTED_MODULES)
shared = set(t.NEAREST_COMPLETE_MODULES) & set(t.STRIP_COMPLETE_MODULES)
assert len(shared) == 29 and intake["shared_original_source_product_sets"] == sorted(shared)
donors = {
    "nearest": tmp / "serotine90-seven-eight-nine-centre-exit-nearest-donor",
    "strip": tmp / "serotine90-seven-eight-nine-centre-exit-strip-donor",
}
assert set(intake["used_original_files"]) == set(intake["original_bindings"]) == set(donors)
bindings, original_ledgers = {}, {}
for tag, directory in donors.items():
    metadata = t.centre_producer_metadata(tag)
    raw = t.regular_bytes(directory, "artifact-bindings.json")
    t.check_record(raw, metadata["binding_pin"], "Original producer binding " + tag)
    assert intake["original_bindings"][tag] == t.record(raw)
    binding = t.parse_json(raw, "Original producer binding " + tag)
    assert binding["source_commit"] == metadata["source_commit"]
    assert str(binding["run_id"]) == str(metadata["run_id"])
    assert str(binding["run_attempt"]) == str(metadata["run_attempt"])
    assert binding["missing"] == [] and len(binding["files"]) == metadata["binding_count"]
    bindings[tag] = binding
    for name, identity in intake["used_original_files"][tag].items():
        t.check_record(t.regular_bytes(directory, name), identity,
                       "Consumed original " + tag + " member " + name)
    ledger_raw = t.regular_bytes(directory, t.LEDGER)
    t.check_record(ledger_raw, metadata["ledger_pin"], "Original genuine producer ledger " + tag)
    original_ledgers[tag] = t.parse_json(ledger_raw, "Original genuine producer ledger " + tag)
    assert intake["preserved_original_ledgers"][tag] == {
        "donor": tag, "path": t.LEDGER, **t.record(ledger_raw),
        "installed_as_live_ledger": tag == "nearest",
    }
assert set(intake["preserved_original_ledgers"]) == set(donors)
for module, authority in intake["acceptance_authorities"].items():
    assert authority["donor"] == t.NINE_CENTRE_MODULE_DONORS[module]
    assert authority["path"] in intake["used_original_files"][authority["donor"]]

product_names = {
    name for module in t.NINE_CENTRE_ACCEPTED_MODULES for name in t.build_paths(module)
}
assert len(product_names) == 259
assert set(intake["installed_original_files"]) == product_names | {t.LEDGER}
assert len(intake["installed_original_files"]) == 260
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert set(intake["installed_dependency_fingerprints"]) == product_names
for name in product_names:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "An original accepted product was changed or regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original installed product " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout " + name)
nearest_ledger_raw = t.regular_bytes(donors["nearest"], t.LEDGER)
assert intake["live_ledger"] == {
    "donor": "nearest", "path": t.LEDGER, **t.record(nearest_ledger_raw), "entries_synthesized": 0,
}
t.check_record(nearest_ledger_raw, intake["installed_original_files"][t.LEDGER],
               "Originally installed genuine Nearest ledger")
assert t.NEXT_NINE not in original_ledgers["nearest"]
assert t.SEVEN_EIGHT_NINE_STRIP not in original_ledgers["nearest"]
assert t.NEAREST_CENTRE not in original_ledgers["strip"]
separate = {
    module: t.NINE_CENTRE_KEYS[module] for module in (t.NEXT_NINE, t.SEVEN_EIGHT_NINE_STRIP)
}
assert intake["separately_accepted_keys_absent_from_live_ledger"] == separate
for module, key in separate.items():
    assert original_ledgers["strip"][module] == key
assert original_ledgers["nearest"][t.NEAREST_CENTRE] == t.NEAREST_PRODUCER_KEYS[t.NEAREST_CENTRE]

records = {}
for module, expected_key in t.NINE_CENTRE_KEYS.items():
    donor = t.NINE_CENTRE_MODULE_DONORS[module]
    source_name = t.source_path(module)
    source = t.regular_bytes(root, source_name)
    assert t.git_blob(source) == t.NINE_CENTRE_SOURCE_BLOBS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == expected_key
    paths = {
        name: t.centre_input_path(module, name)
        for name in [source_name, *t.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == paths
    for name, original in paths.items():
        t.check_record(t.regular_bytes(root, name), bindings[donor]["files"][original],
                       "Original selected " + donor + " source/product " + original)
    for ledger in original_ledgers.values():
        if module in ledger:
            assert ledger[module] == expected_key
    records[module] = {
        "source_sha256": t.sha(source), "accepted_key": key, "unchanged_file_count": 8,
    }
assert set(intake["dependency_original_files"]) == set(t.NINE_CENTRE_ACCEPTED_MODULES)
ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current live ledger")
new_keys, new_products = {}, {}
for row in manifest["targets"]:
    module = row["module"]
    source = t.regular_bytes(root, row["source_path"])
    assert t.git_blob(source) == row["source_git_blob"] == t.NINE_CENTRE_BLOBS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    assert all(module not in previous for previous in original_ledgers.values())
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in t.build_paths(module):
        new_products[name] = t.record(t.regular_bytes(root, name))
assert len(new_products) == 7
assert ledger == {**original_ledgers["nearest"], **new_keys}
assert t.NEXT_NINE not in ledger and t.SEVEN_EIGHT_NINE_STRIP not in ledger
log = (tmp / "serotine90-seven-eight-nine-centre-exit-verification.log").read_text()
unexpected = [
    line for line in log.splitlines()
    if any(module in line for module in t.NINE_CENTRE_ACCEPTED_MODULES)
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
    "dependency_donors": dict(t.NINE_CENTRE_MODULE_DONORS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 259,
    "original_strip_producer": intake["producer"],
    "original_nearest_producer": intake["nearest_producer"],
    "original_next_nine_producer": intake["next_nine_producer"],
    "original_seven_eight_producer": intake["seven_eight_producer"],
    "original_alternation_producer": intake["alternation_producer"],
    "original_structural_producer": intake["structure_producer"],
    "original_state21_producer": intake["state21_producer"],
    "original_live_ledger_donor": "nearest",
    "original_live_ledger_bytes": len(nearest_ledger_raw),
    "original_live_ledger_sha256": t.sha(nearest_ledger_raw),
    "separately_accepted_keys_absent_from_live_ledger": separate,
    "ledger_entries_synthesized": 0,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": [],
    "evidence_limit": "All37 accepted imports retain original source/product bytes and259 product filesystem identities. Exactly one fresh CentreExit module receives its first official SAME-object replay and three imported endpoint audits. Original Nearest1/1 and Strip1/2 authorities remain independently validated; the genuine Nearest ledger receives only the fresh key.",
    "scope_limit": "Acceptance covers the three source-pinned same-history centre-exit endpoints. No actual196 orbit occurrence or all-time P196 verdict follows from this local gate.",
}
(tmp / "serotine90-seven-eight-nine-centre-exit-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
