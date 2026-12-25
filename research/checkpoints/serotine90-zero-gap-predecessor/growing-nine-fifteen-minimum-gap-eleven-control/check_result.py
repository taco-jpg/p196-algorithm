#!/usr/bin/env python3
"""Bind two first replays and two complete49/69-field audits; preserve77 products across eleven restored originals."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/growing-nine-fifteen-minimum-gap-eleven-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("eleven_control_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_zero_control_producer_pins()
t.require_incoming_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.INCOMING_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.INCOMING_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 1
assert manifest["expected_restored_project_modules"] == 11
assert manifest["dependency_donors"] == {m: "zero_control" for m in t.INCOMING_ACCEPTED_MODULES}
assert manifest["donors"] == [t.zero_control_producer_metadata()]
assert manifest["live_ledger_donor"] == "zero_control"
assert manifest["absent_accepted_ledger_keys"] == t.INCOMING_ABSENT_IMPORTS
assert [row["module"] for row in manifest["targets"]] == t.INCOMING_MODULES
assert manifest["endpoints"] == t.INCOMING_AUDITS
report = json.loads((tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.INCOMING_MODULES)
assert report["requested_audit_projects"] == [t.INCOMING_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 2
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.INCOMING_AUDITS) == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 2
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.INCOMING_MODULES)
audit = report["endpoint_audits"][t.INCOMING_PROJECT]
assert audit["requested"] == t.INCOMING_AUDITS
assert set(audit["observed_axioms"]) == set(t.INCOMING_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-intake.json").read_text())
assert intake["status"] == t.INCOMING_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.INCOMING_MODULES
assert intake["requested_new_audits"] == t.INCOMING_AUDITS
assert intake["accepted_module_keys"] == t.INCOMING_ACCEPTED_KEYS
assert intake["imported_module_keys"] == t.INCOMING_IMPORTED_KEYS
assert intake["dependency_donors"] == {m: "zero_control" for m in t.INCOMING_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["absent_accepted_ledger_keys"] == t.INCOMING_ABSENT_IMPORTS
assert intake["producer"] == t.zero_control_producer_receipt()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.INCOMING_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == {
    t.FOUNDATION: "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT,
    t.NG_FIRST_MODULE: "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/" + t.NG_PRODUCER["report"],
    t.NG_SECOND_MODULE: "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/" + t.NG_PRODUCER["report"],
    t.CONTINUATION_G_MODULE: "original/exit/original/sixth/original/continuation/original/profiles/" + t.PROFILE_PRODUCER["report"],
    t.SIXTH_NINE_MODULE: "original/exit/original/sixth/original/continuation/" + t.CONTINUATION_PRODUCER["report"],
    t.SIXTH_MODULES[0]: "original/exit/original/sixth/" + t.SIXTH_PRODUCER["report"],
    t.SIXTH_MODULES[1]: "original/exit/original/sixth/" + t.SIXTH_PRODUCER["report"],
    t.EXIT_MODULES[0]: "original/exit/" + t.EXIT_PRODUCER["report"],
    t.EXIT_MODULES[1]: "original/exit/" + t.EXIT_PRODUCER["report"],
    t.LOOKAHEAD_MODULES[0]: t.ZERO_CONTROL_PRODUCER["report"],
    t.LOOKAHEAD_MODULES[1]: t.ZERO_CONTROL_PRODUCER["report"],
}

donor = tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.ZERO_CONTROL_PRODUCER["metadata"]["binding_pin"],
               "Original successful ZeroMarkerControl binding")
bindings = t.parse_json(binding_raw, "Original successful ZeroMarkerControl binding")
assert bindings["source_commit"] == t.ZERO_CONTROL_PRODUCER["metadata"]["source_commit"]
assert str(bindings["run_id"]) == str(t.ZERO_CONTROL_PRODUCER["metadata"]["run_id"])
assert str(bindings["run_attempt"]) == str(t.ZERO_CONTROL_PRODUCER["metadata"]["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.ZERO_CONTROL_PRODUCER["metadata"]["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original ZeroMarkerControl file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound ZeroMarkerControl file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.ZERO_CONTROL_PRODUCER["intake"]),
                         "Original ZeroMarkerControl intake")
assert intake["original_exit_producer"] == old_intake["producer"]
assert intake["original_sixth_producer"] == old_intake["original_sixth_producer"]
assert intake["original_continuation_producer"] == old_intake["original_continuation_producer"]
assert intake["original_profiles_producer"] == old_intake["original_profiles_producer"]
assert intake["original_ng_history_producer"] == old_intake["original_ng_history_producer"]
assert intake["original_control_producer"] == old_intake["original_control_producer"]
assert intake["original_growth_producer"] == old_intake["original_growth_producer"]
assert intake["original_neighbour_producer"] == old_intake["original_neighbour_producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["original_early_acceptance_authorities"]
assert intake["original_foundation_authority"] == old_intake["original_foundation_authority"]
assert intake["original_bindings"] == {
    "zero_control": t.record(binding_raw),
    "exit": t.record(t.regular_bytes(donor, "original/exit/artifact-bindings.json")),
    "sixth": t.record(t.regular_bytes(donor, "original/exit/original/sixth/artifact-bindings.json")),
    "continuation": t.record(t.regular_bytes(donor, "original/exit/original/sixth/original/continuation/artifact-bindings.json")),
    "profiles": t.record(t.regular_bytes(donor, "original/exit/original/sixth/original/continuation/original/profiles/artifact-bindings.json")),
    "ng_history": t.record(t.regular_bytes(donor, "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/artifact-bindings.json")),
    "control": t.record(t.regular_bytes(donor, "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/artifact-bindings.json")),
    "growth": t.record(t.regular_bytes(donor,
        "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + "artifact-bindings.json")),
    "neighbour": t.record(t.regular_bytes(donor,
        "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + "artifact-bindings.json")),
}
full_name = "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
target_products = {name for module in t.INCOMING_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 14
products = {name for module in t.INCOMING_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 77
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 78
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
for module in t.INCOMING_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.INCOMING_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.INCOMING_ACCEPTED_KEYS[module]
    if module in t.INCOMING_IMPORTED_MODULES:
        assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.incoming_input_path(module, name)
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
t.check_pin(t.regular_bytes(donor, "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.source_path(t.CONTROL_MODULE)), t.CONTROL_PRODUCER_SOURCE_PIN,
            "Original accepted Control source retained as provenance")
for name, pin in zip(t.build_paths(t.CONTROL_MODULE), t.CONTROL_PRODUCER_PRODUCT_PINS):
    t.check_pin(t.regular_bytes(donor, "original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + name), pin, "Original Control provenance product: " + name)

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.ZERO_CONTROL_PRODUCER["metadata"]["ledger_pin"], "Original ZeroMarkerControl ledger")
original_ledger = t.parse_json(original_raw, "Original ZeroMarkerControl ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "zero_control", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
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
for module, key in t.ZERO_CONTROL_PRODUCER["keys"].items():
    assert original_ledger[module] == key
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
assert t.FOUNDATION not in original_ledger
assert intake["foundation_entry_present_in_original_ledger"] is False
new_keys = {}
new_products = {}
for target in manifest["targets"]:
    module = target["module"]
    source = t.regular_bytes(root, target["source_path"])
    assert t.git_blob(source) == target["source_git_blob"] == t.INCOMING_BLOBS[module]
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
assert set(new_keys) == set(t.INCOMING_MODULES) and len(new_keys) == 2
assert set(new_products) == target_products and len(new_products) == 14
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in t.INCOMING_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.INCOMING_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.INCOMING_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.INCOMING_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 77,
    "original_zero_control_producer": intake["producer"],
    "original_exit_producer": intake["original_exit_producer"],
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
    "provenance_only_modules": list(t.INCOMING_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "Two fresh growing-nine/fifteen control modules each receive one first official SAME-object replay and one complete endpoint audit (49 and 69 output fields, both closed with zero explicit arguments). Foundation is the sole old imported module; the incoming extension imports the freshly compiled base control. Eleven accepted original modules remain restored custody; all77 products retain original bytes and filesystem identities. The genuine5350-byte original ZeroMarkerControl ledger preserves both parent keys and every earlier Exit/Sixth/Nine/PROFILE/NG/Control historical key, with Foundation absent. Complete original ZeroMarkerControl2/2/3 and the nested official acceptance chain remain authenticated; no accepted-input build/replay or synthetic ledger entry is permitted.",
    "scope_limit": "The parent49-field endpoint provides one complete explicit j47/v54 coefficient9/15 F8 minimum-gap control with NG/G/NG ancestry, all canonical numerals and paired values divisible11/nondivisible3, and every finite numeric/physical join. The69-field incoming extension adds one NG107 edge reaching the SAME oldest pair row, explicitly distinguishes its reached numeral from the old chosen seed, merges at controlNumber1, and retains all49 parent fields verbatim. Neither theorem asserts actual196 membership or a further earlier ancestor. The repaired parent uses local add_pair_congr instead of unavailable congrArg2.",
}
(tmp / "serotine90-growing-nine-fifteen-minimum-gap-eleven-control-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
