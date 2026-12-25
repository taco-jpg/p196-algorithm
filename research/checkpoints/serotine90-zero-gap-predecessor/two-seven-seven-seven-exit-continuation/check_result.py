#!/usr/bin/env python3
"""Bind two first replays and two audits; preserve 49 original accepted products."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/two-seven-seven-seven-exit-continuation"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("exit_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_sixth_producer_pins()
t.require_exit_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.EXIT_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {m: "sixth" for m in t.EXIT_ACCEPTED_MODULES}
assert manifest["donors"] == [t.sixth_producer_metadata()]
assert manifest["live_ledger_donor"] == "sixth"
assert manifest["absent_accepted_ledger_keys"] == t.EXIT_ABSENT_IMPORTS
assert [row["module"] for row in manifest["targets"]] == t.EXIT_MODULES
assert manifest["endpoints"] == t.EXIT_AUDITS
report = json.loads((tmp / "serotine90-two-seven-seven-seven-exit-continuation-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.EXIT_MODULES)
assert report["requested_audit_projects"] == [t.EXIT_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 2
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.EXIT_AUDITS) == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 2
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.EXIT_MODULES)
audit = report["endpoint_audits"][t.EXIT_PROJECT]
assert audit["requested"] == t.EXIT_AUDITS
assert set(audit["observed_axioms"]) == set(t.EXIT_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-two-seven-seven-seven-exit-continuation-intake.json").read_text())
assert intake["status"] == t.EXIT_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.EXIT_MODULES
assert intake["requested_new_audits"] == t.EXIT_AUDITS
assert intake["accepted_module_keys"] == t.EXIT_ACCEPTED_KEYS
assert intake["dependency_donors"] == {m: "sixth" for m in t.EXIT_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["absent_accepted_ledger_keys"] == t.EXIT_ABSENT_IMPORTS
assert intake["producer"] == t.sixth_producer_receipt()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.EXIT_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == {
    t.FOUNDATION: "original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT,
    t.NG_FIRST_MODULE: "original/continuation/original/profiles/original/ng_history/" + t.NG_PRODUCER["report"],
    t.NG_SECOND_MODULE: "original/continuation/original/profiles/original/ng_history/" + t.NG_PRODUCER["report"],
    t.PROFILE_PRODUCER["modules"][1]: "original/continuation/original/profiles/" + t.PROFILE_PRODUCER["report"],
    t.CONTINUATION_PRODUCER["modules"][0]: "original/continuation/" + t.CONTINUATION_PRODUCER["report"],
    t.SIXTH_PRODUCER["modules"][0]: t.SIXTH_PRODUCER["report"],
    t.SIXTH_PRODUCER["modules"][1]: t.SIXTH_PRODUCER["report"],
}

donor = tmp / "serotine90-two-seven-seven-seven-exit-continuation-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.SIXTH_PRODUCER["metadata"]["binding_pin"],
               "Original successful SixthContinuation binding")
bindings = t.parse_json(binding_raw, "Original successful SixthContinuation binding")
assert bindings["source_commit"] == t.SIXTH_PRODUCER["metadata"]["source_commit"]
assert str(bindings["run_id"]) == str(t.SIXTH_PRODUCER["metadata"]["run_id"])
assert str(bindings["run_attempt"]) == str(t.SIXTH_PRODUCER["metadata"]["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.SIXTH_PRODUCER["metadata"]["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original SixthContinuation file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound SixthContinuation file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.SIXTH_PRODUCER["intake"]),
                         "Original SixthContinuation intake")
assert intake["original_continuation_producer"] == old_intake["producer"]
assert intake["original_profiles_producer"] == old_intake["original_profiles_producer"]
assert intake["original_ng_history_producer"] == old_intake["original_ng_history_producer"]
assert intake["original_control_producer"] == old_intake["original_control_producer"]
assert intake["original_growth_producer"] == old_intake["original_growth_producer"]
assert intake["original_neighbour_producer"] == old_intake["original_neighbour_producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["original_early_acceptance_authorities"]
assert intake["original_foundation_authority"] == old_intake["original_foundation_authority"]
assert intake["original_bindings"] == {
    "sixth": t.record(binding_raw),
    "continuation": t.record(t.regular_bytes(donor, "original/continuation/artifact-bindings.json")),
    "profiles": t.record(t.regular_bytes(donor, "original/continuation/original/profiles/artifact-bindings.json")),
    "ng_history": t.record(t.regular_bytes(donor, "original/continuation/original/profiles/original/ng_history/artifact-bindings.json")),
    "control": t.record(t.regular_bytes(donor, "original/continuation/original/profiles/original/ng_history/original/control/artifact-bindings.json")),
    "growth": t.record(t.regular_bytes(donor,
        "original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + "artifact-bindings.json")),
    "neighbour": t.record(t.regular_bytes(donor,
        "original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + "artifact-bindings.json")),
}
full_name = "original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
target_products = {name for module in t.EXIT_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 14
products = {name for module in t.EXIT_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 49
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 50
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "An accepted import product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original installed import product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

records = {}
expected_maps = {}
for module in t.EXIT_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.EXIT_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.EXIT_ACCEPTED_KEYS[module]
    assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.exit_input_path(module, name)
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
t.check_pin(t.regular_bytes(donor, "original/continuation/original/profiles/original/ng_history/original/control/" + t.source_path(t.CONTROL_MODULE)), t.CONTROL_PRODUCER_SOURCE_PIN,
            "Original accepted Control source retained as provenance")
for name, pin in zip(t.build_paths(t.CONTROL_MODULE), t.CONTROL_PRODUCER_PRODUCT_PINS):
    t.check_pin(t.regular_bytes(donor, "original/continuation/original/profiles/original/ng_history/original/control/" + name), pin, "Original Control provenance product: " + name)

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.SIXTH_PRODUCER["metadata"]["ledger_pin"], "Original SixthContinuation ledger")
original_ledger = t.parse_json(original_raw, "Original SixthContinuation ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "sixth", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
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
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
assert t.FOUNDATION not in original_ledger
assert intake["foundation_entry_present_in_original_ledger"] is False
new_keys = {}
new_products = {}
for target in manifest["targets"]:
    module = target["module"]
    source = t.regular_bytes(root, target["source_path"])
    assert t.git_blob(source) == target["source_git_blob"] == t.EXIT_BLOBS[module]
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
assert set(new_keys) == set(t.EXIT_MODULES) and len(new_keys) == 2
assert set(new_products) == target_products and len(new_products) == 14
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-two-seven-seven-seven-exit-continuation-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(module in line for module in t.EXIT_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.EXIT_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.EXIT_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 49,
    "original_sixth_producer": intake["producer"],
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
    "provenance_only_modules": list(t.EXIT_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "Two fresh first-exit and after-exit modules receive two first official SAME-object replays and two ordered audits. All 49 accepted Foundation/NGfirst/NGsecond/Gprofile/NineContinuation/SixthContinuation/FourMarker products retain original bytes and filesystem identities. The genuine original SixthContinuation ledger retains both original parent keys, the NineContinuation key, all five PROFILE keys, every historical key, and the absent Foundation key. Complete SixthContinuation 2/2/5, NineContinuation 1/1/1, PROFILE 5/5/5, NG 3/3/3 and Control/Growth/Neighbour/Foundation authority remains authenticated; no old replay or synthetic ledger entry is permitted.",
    "scope_limit": "The two endpoints retain the SAME supplied growth/nongrowth rows, complete finite joins and actual carry ports. FirstExit preserves all thirteen fifth-entry facts and selects a stable nine prefix ending at a first 4/14/9 exit or at the supplied 0/10/1 marker. AfterFourExit retains the previous source coefficient four and previous low carry one; actual output nine gives (7+9*a,11,4) or (9,14,9), while output four gives (6+9*a,10,1), with the stated actual carry correlations. No predecessor existence, indefinite propagation, automatic incoming-growth premise or actual196 occurrence is asserted.",
}
(tmp / "serotine90-two-seven-seven-seven-exit-continuation-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
