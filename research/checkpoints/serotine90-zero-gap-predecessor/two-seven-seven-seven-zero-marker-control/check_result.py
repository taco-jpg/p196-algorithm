#!/usr/bin/env python3
"""Bind two first replays and three audits; preserve 63 products across nine restored originals."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-zero-marker-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("lookahead_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_exit_producer_pins()
t.require_lookahead_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.LOOKAHEAD_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.LOOKAHEAD_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 8
assert manifest["expected_restored_project_modules"] == 9
assert manifest["dependency_donors"] == {m: "exit" for m in t.LOOKAHEAD_ACCEPTED_MODULES}
assert manifest["donors"] == [t.exit_producer_metadata()]
assert manifest["live_ledger_donor"] == "exit"
assert manifest["absent_accepted_ledger_keys"] == t.LOOKAHEAD_ABSENT_IMPORTS
assert [row["module"] for row in manifest["targets"]] == t.LOOKAHEAD_MODULES
assert manifest["endpoints"] == t.LOOKAHEAD_AUDITS
report = json.loads((tmp / "serotine90-two-seven-seven-seven-zero-marker-control-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.LOOKAHEAD_MODULES)
assert report["requested_audit_projects"] == [t.LOOKAHEAD_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 2
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.LOOKAHEAD_AUDITS) == 3
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 2
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.LOOKAHEAD_MODULES)
audit = report["endpoint_audits"][t.LOOKAHEAD_PROJECT]
assert audit["requested"] == t.LOOKAHEAD_AUDITS
assert set(audit["observed_axioms"]) == set(t.LOOKAHEAD_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-two-seven-seven-seven-zero-marker-control-intake.json").read_text())
assert intake["status"] == t.LOOKAHEAD_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.LOOKAHEAD_MODULES
assert intake["requested_new_audits"] == t.LOOKAHEAD_AUDITS
assert intake["accepted_module_keys"] == t.LOOKAHEAD_ACCEPTED_KEYS
assert intake["imported_module_keys"] == t.LOOKAHEAD_IMPORTED_KEYS
assert intake["dependency_donors"] == {m: "exit" for m in t.LOOKAHEAD_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["absent_accepted_ledger_keys"] == t.LOOKAHEAD_ABSENT_IMPORTS
assert intake["producer"] == t.exit_producer_receipt()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.LOOKAHEAD_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == {
    t.FOUNDATION: "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT,
    t.NG_FIRST_MODULE: "original/sixth/original/continuation/original/profiles/original/ng_history/" + t.NG_PRODUCER["report"],
    t.NG_SECOND_MODULE: "original/sixth/original/continuation/original/profiles/original/ng_history/" + t.NG_PRODUCER["report"],
    t.PROFILE_PRODUCER["modules"][1]: "original/sixth/original/continuation/original/profiles/" + t.PROFILE_PRODUCER["report"],
    t.CONTINUATION_PRODUCER["modules"][0]: "original/sixth/original/continuation/" + t.CONTINUATION_PRODUCER["report"],
    t.SIXTH_PRODUCER["modules"][0]: "original/sixth/" + t.SIXTH_PRODUCER["report"],
    t.SIXTH_PRODUCER["modules"][1]: "original/sixth/" + t.SIXTH_PRODUCER["report"],
    t.EXIT_PRODUCER["modules"][0]: t.EXIT_PRODUCER["report"],
    t.EXIT_PRODUCER["modules"][1]: t.EXIT_PRODUCER["report"],
}

donor = tmp / "serotine90-two-seven-seven-seven-zero-marker-control-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.EXIT_PRODUCER["metadata"]["binding_pin"],
               "Original successful ExitContinuation binding")
bindings = t.parse_json(binding_raw, "Original successful ExitContinuation binding")
assert bindings["source_commit"] == t.EXIT_PRODUCER["metadata"]["source_commit"]
assert str(bindings["run_id"]) == str(t.EXIT_PRODUCER["metadata"]["run_id"])
assert str(bindings["run_attempt"]) == str(t.EXIT_PRODUCER["metadata"]["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.EXIT_PRODUCER["metadata"]["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original ExitContinuation file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound ExitContinuation file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.EXIT_PRODUCER["intake"]),
                         "Original ExitContinuation intake")
assert intake["original_sixth_producer"] == old_intake["producer"]
assert intake["original_continuation_producer"] == old_intake["original_continuation_producer"]
assert intake["original_profiles_producer"] == old_intake["original_profiles_producer"]
assert intake["original_ng_history_producer"] == old_intake["original_ng_history_producer"]
assert intake["original_control_producer"] == old_intake["original_control_producer"]
assert intake["original_growth_producer"] == old_intake["original_growth_producer"]
assert intake["original_neighbour_producer"] == old_intake["original_neighbour_producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["original_early_acceptance_authorities"]
assert intake["original_foundation_authority"] == old_intake["original_foundation_authority"]
assert intake["original_bindings"] == {
    "exit": t.record(binding_raw),
    "sixth": t.record(t.regular_bytes(donor, "original/sixth/artifact-bindings.json")),
    "continuation": t.record(t.regular_bytes(donor, "original/sixth/original/continuation/artifact-bindings.json")),
    "profiles": t.record(t.regular_bytes(donor, "original/sixth/original/continuation/original/profiles/artifact-bindings.json")),
    "ng_history": t.record(t.regular_bytes(donor, "original/sixth/original/continuation/original/profiles/original/ng_history/artifact-bindings.json")),
    "control": t.record(t.regular_bytes(donor, "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/artifact-bindings.json")),
    "growth": t.record(t.regular_bytes(donor,
        "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + "artifact-bindings.json")),
    "neighbour": t.record(t.regular_bytes(donor,
        "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + "artifact-bindings.json")),
}
full_name = "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
target_products = {name for module in t.LOOKAHEAD_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 14
products = {name for module in t.LOOKAHEAD_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 63
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 64
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "A restored original product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original restored product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

records = {}
expected_maps = {}
for module in t.LOOKAHEAD_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.LOOKAHEAD_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.LOOKAHEAD_ACCEPTED_KEYS[module]
    if module in t.LOOKAHEAD_IMPORTED_MODULES:
        assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.lookahead_input_path(module, name)
        for name in [t.source_path(module), *t.build_paths(module)]
    }
    expected_maps[module] = expected_paths
    for name, original_name in expected_paths.items():
        t.check_record(t.regular_bytes(root, name), bindings["files"][original_name],
                       "Original restored source/product custody: " + original_name)
    records[module] = {
        "source_sha256": t.sha(source), "accepted_key": key, "unchanged_file_count": 8,
    }
assert intake["dependency_original_files"] == expected_maps
t.check_pin(t.regular_bytes(donor, "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.source_path(t.CONTROL_MODULE)), t.CONTROL_PRODUCER_SOURCE_PIN,
            "Original accepted Control source retained as provenance")
for name, pin in zip(t.build_paths(t.CONTROL_MODULE), t.CONTROL_PRODUCER_PRODUCT_PINS):
    t.check_pin(t.regular_bytes(donor, "original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + name), pin, "Original Control provenance product: " + name)

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.EXIT_PRODUCER["metadata"]["ledger_pin"], "Original ExitContinuation ledger")
original_ledger = t.parse_json(original_raw, "Original ExitContinuation ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "exit", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
assert original_ledger[t.CONTROL_MODULE] == t.CONTROL_PRODUCER_KEYS[t.CONTROL_MODULE]
for module, key in t.NG_PRODUCER["keys"].items():
    assert original_ledger[module] == key
for module, key in t.PROFILE_PRODUCER["keys"].items():
    assert original_ledger[module] == key
for module, key in t.CONTINUATION_PRODUCER["keys"].items():
    assert original_ledger[module] == key
for module, key in t.SIXTH_PRODUCER["keys"].items():
    assert original_ledger[module] == key
for module, key in t.EXIT_PRODUCER["keys"].items():
    assert original_ledger[module] == key
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
assert t.FOUNDATION not in original_ledger
assert intake["foundation_entry_present_in_original_ledger"] is False
new_keys = {}
new_products = {}
for target in manifest["targets"]:
    module = target["module"]
    source = t.regular_bytes(root, target["source_path"])
    assert t.git_blob(source) == target["source_git_blob"] == t.LOOKAHEAD_BLOBS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    assert module not in original_ledger
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in t.build_paths(module):
        assert name not in new_products
        new_products[name] = t.record(t.regular_bytes(root, name))
assert set(new_keys) == set(t.LOOKAHEAD_MODULES) and len(new_keys) == 2
assert set(new_products) == target_products and len(new_products) == 14
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-two-seven-seven-seven-zero-marker-control-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in t.LOOKAHEAD_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.LOOKAHEAD_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.LOOKAHEAD_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.LOOKAHEAD_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 63,
    "original_exit_producer": intake["producer"],
    "original_sixth_producer": intake["original_sixth_producer"],
    "original_continuation_producer": intake["original_continuation_producer"],
    "original_profiles_producer": intake["original_profiles_producer"],
    "original_ng_history_producer": intake["original_ng_history_producer"],
    "original_control_producer": intake["original_control_producer"],
    "original_growth_producer": intake["original_growth_producer"],
    "original_neighbour_producer": intake["original_neighbour_producer"],
    "original_early_acceptance_authorities": intake["original_early_acceptance_authorities"],
    "original_foundation_authority": intake["original_foundation_authority"],
    "original_live_ledger": intake["live_ledger"],
    "absent_accepted_ledger_keys": list(intake["absent_accepted_ledger_keys"]),
    "foundation_entry_present_in_original_ledger": t.FOUNDATION in original_ledger,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.LOOKAHEAD_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "Two fresh zero-marker/control modules receive two first official SAME-object replays and three ordered audits. The actual project-import closure contains eight accepted modules through FirstExit, excluding AfterFourExit. Nine accepted original modules are restored as an explicit custody superset; all 63 products retain original bytes and filesystem identities. The genuine original ExitContinuation ledger preserves both parent keys and every nested Sixth/Nine/PROFILE/NG/Control historical key, with Foundation absent. Complete original Exit2/2/2, Sixth2/2/5, Nine1/1/1, PROFILE5/5/5, NG3/3/3 and Control/Growth/Neighbour/Foundation authority remains authenticated; no old replay or synthetic ledger entry is permitted.",
    "scope_limit": "The two ZeroMarkerObstruction endpoints exclude the zero/ten/one marker for every j<L on the SAME admissible G/NG/NG rows with full joins, then preserve the original FirstExit hypotheses and all thirteen fifth-entry facts while forcing a strictly earlier four/fourteen/nine exit. The LongStripControl endpoint supplies a concrete four-row 47/48/48/48 reverse-add witness with G/NG/NG clocks, all full joins, the 2/7/7/7 profile and fifth-entry facts, and a 9,9,10 then nine-prefix target ending at column17 with four; all four integers are divisible by eleven and have exact nonzero mod9 residues. The surviving exit is not excluded. No occurrence in the original196 orbit or global resolution is asserted.",
}
(tmp / "serotine90-two-seven-seven-seven-zero-marker-control-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
