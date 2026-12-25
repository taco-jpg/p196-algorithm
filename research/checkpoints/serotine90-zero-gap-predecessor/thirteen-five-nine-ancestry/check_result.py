#!/usr/bin/env python3
"""Bind four first replays and eight full public audits; preserve 98 products across fourteen originals."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-five-nine-ancestry"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("uniform_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_bc77_producer_pins()
t.require_uniform_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest["accepted_dependencies"] == t.UNIFORM_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.UNIFORM_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 2
assert manifest["expected_restored_project_modules"] == 14
assert manifest["dependency_donors"] == {m: "bc77" for m in t.UNIFORM_ACCEPTED_MODULES}
assert manifest["donors"] == [t.bc77_producer_metadata()]
assert manifest["live_ledger_donor"] == "bc77"
assert manifest["absent_accepted_ledger_keys"] == t.UNIFORM_ABSENT_IMPORTS
assert [row["module"] for row in manifest["targets"]] == t.UNIFORM_MODULES
assert manifest["endpoints"] == t.UNIFORM_AUDITS
for target in manifest["targets"]:
    t.require_uniform_audit_contract(manifest, target["module"], (root / target["source_path"]).read_bytes())
report = json.loads((tmp / "serotine90-thirteen-five-nine-ancestry-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.UNIFORM_MODULES)
assert report["requested_audit_projects"] == [t.UNIFORM_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 4
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.UNIFORM_AUDITS) == 8
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 4
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.UNIFORM_MODULES)
audit = report["endpoint_audits"][t.UNIFORM_PROJECT]
assert audit["requested"] == t.UNIFORM_AUDITS
assert set(audit["observed_axioms"]) == set(t.UNIFORM_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-thirteen-five-nine-ancestry-intake.json").read_text())
assert intake["status"] == t.UNIFORM_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.UNIFORM_MODULES
assert intake["requested_new_audits"] == t.UNIFORM_AUDITS
assert intake["accepted_module_keys"] == t.UNIFORM_ACCEPTED_KEYS
assert intake["imported_module_keys"] == t.UNIFORM_IMPORTED_KEYS
assert intake["dependency_donors"] == {m: "bc77" for m in t.UNIFORM_ACCEPTED_MODULES}
assert intake["target_ledger_entry_absent"] is True
assert intake["absent_accepted_ledger_keys"] == t.UNIFORM_ABSENT_IMPORTS
assert intake["producer"] == t.bc77_producer_receipt()
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == (
    t.UNIFORM_PROVENANCE_ONLY_MODULES)
assert intake["acceptance_authorities"] == t.UNIFORM_AUTHORITY_PATHS

donor = tmp / "serotine90-thirteen-five-nine-ancestry-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.UNIFORM_BC77_PRODUCER["metadata"]["binding_pin"],
               "Original successful bc77 binding")
bindings = t.parse_json(binding_raw, "Original successful bc77 binding")
assert bindings["source_commit"] == t.UNIFORM_BC77_PRODUCER["metadata"]["source_commit"]
assert str(bindings["run_id"]) == str(t.UNIFORM_BC77_PRODUCER["metadata"]["run_id"])
assert str(bindings["run_attempt"]) == str(t.UNIFORM_BC77_PRODUCER["metadata"]["run_attempt"])
assert bindings["missing"] == []
assert len(bindings["files"]) == t.UNIFORM_BC77_PRODUCER["metadata"]["binding_count"]
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original bc77 file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound bc77 file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.UNIFORM_BC77_PRODUCER["intake"]),
                         "Original bc77 intake")
assert intake["original_nine15_control_producer"] == old_intake["producer"]
assert intake["original_zero_control_producer"] == old_intake["original_zero_control_producer"]
assert intake["original_exit_producer"] == old_intake["original_exit_producer"]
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
    tag: t.record(t.regular_bytes(donor, name))
    for tag, name in t.UNIFORM_ORIGINAL_BINDING_PATHS.items()
}
full_name = "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.CONTROL_PRODUCER_GROWTH_PREFIX + t.NEIGHBOUR_PREFIX + t.FULL_REPORT
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
target_products = {name for module in t.UNIFORM_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 28
products = {name for module in t.UNIFORM_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 98
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 99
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
for module in t.UNIFORM_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.UNIFORM_ACCEPTED_SOURCE_BLOBS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.UNIFORM_ACCEPTED_KEYS[module]
    if module in t.UNIFORM_IMPORTED_MODULES:
        assert report["source_modules_sha256"][module] == t.sha(source)
    expected_paths = {
        name: t.uniform_input_path(module, name)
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
t.check_pin(t.regular_bytes(donor, "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + t.source_path(t.CONTROL_MODULE)), t.CONTROL_PRODUCER_SOURCE_PIN,
            "Original accepted Control source retained as provenance")
for name, pin in zip(t.build_paths(t.CONTROL_MODULE), t.CONTROL_PRODUCER_PRODUCT_PINS):
    t.check_pin(t.regular_bytes(donor, "original/nine15_control/original/zero_control/original/exit/original/sixth/original/continuation/original/profiles/original/ng_history/original/control/" + name), pin, "Original Control provenance product: " + name)

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.UNIFORM_BC77_PRODUCER["metadata"]["ledger_pin"], "Original bc77 ledger")
original_ledger = t.parse_json(original_raw, "Original bc77 ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "bc77", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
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
for module, key in t.NINE15_PRODUCER["keys"].items():
    assert original_ledger[module] == key
for module, key in t.UNIFORM_BC77_PRODUCER["keys"].items():
    assert original_ledger[module] == key
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
assert t.FOUNDATION not in original_ledger
assert intake["foundation_entry_present_in_original_ledger"] is False
new_keys = {}
new_products = {}
for target in manifest["targets"]:
    module = target["module"]
    source = t.regular_bytes(root, target["source_path"])
    assert t.git_blob(source) == target["source_git_blob"] == t.UNIFORM_BLOBS[module]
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
assert set(new_keys) == set(t.UNIFORM_MODULES) and len(new_keys) == 4
assert set(new_products) == target_products and len(new_products) == 28
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-thirteen-five-nine-ancestry-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in t.UNIFORM_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.UNIFORM_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.UNIFORM_AUDITS),
    "explicit_argument_counts": dict(t.UNIFORM_EXPLICIT_ARGUMENTS),
    "public_result_types": dict(t.UNIFORM_RESULT_TYPES),
    "complete_source_public_types": dict(t.UNIFORM_PUBLIC_TYPES),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.UNIFORM_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 98,
    "original_bc77_producer": intake["producer"],
    "original_nine15_control_producer": intake["original_nine15_control_producer"],
    "original_zero_control_producer": intake["original_zero_control_producer"],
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
    "provenance_only_modules": list(t.UNIFORM_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "Four fresh thirteen-five-nine ancestry modules receive four first official SAME-object replays and eight complete endpoint audits, with explicit argument counts 8/13, 9/8/24/0, 23, and 0. The closed final control preserves its full 58-field statement. Foundation and ThirteenFiveNinePredecessor are the two actual imported project modules. Fourteen accepted modules remain restored custody with all 98 original products and the genuine 5645-byte bc77 ledger. The promoted ThirteenFiveNinePredecessor source and seven products are read only from its authenticated nested original NG 3/3/3 path; its existing accepted key remains in the genuine ledger. Foundation remains absent, and only four genuinely accepted fresh keys may be added. Complete original bc77 1/1/2 and every nested historical authority remain authenticated without accepted-input build or replay.",
    "scope_limit": "The incoming-clock source preserves its full growing 6/12/14 profile and the thirteen-five-nine clock split. The conditional ancestry source retains its 9/8/24-argument statements plus the closed width-10 three-row control. The four-row composition retains all 23 supplied-row, admissibility, width, complete finite join, and output assumptions while deriving the fourth-nine entry without an incoming-clock premise. The closed 58-field control records the exact 519999290701 decimal trajectory, five complete paired rows and finite joins, actual clocks, and modulo-11/modulo-3 facts. These statements do not assert occurrence in the original 196 orbit or a full F8 target.",
}
(tmp / "serotine90-thirteen-five-nine-ancestry-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
