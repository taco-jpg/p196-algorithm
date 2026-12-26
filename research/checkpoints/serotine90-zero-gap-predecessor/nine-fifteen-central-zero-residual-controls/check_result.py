#!/usr/bin/env python3
"""Bind seven first replays, nine full types and imported examples; preserve238 original products."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_application_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], manifest["base_commit"])
assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 26
assert manifest["expected_restored_project_modules"] == 34
assert len(t.APPLICATION_IMPORTED_MODULES) == 26 and len(t.APPLICATION_ACCEPTED_MODULES) == 34
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
assert t.PRODUCER_TAGS == ["uniform", "history", "centralone"]
assert manifest["live_ledger_donor"] == "centralone"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["expected_original_product_count"] == 238
assert manifest["expected_installed_file_count"] == 239
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert manifest["endpoints"] == t.APPLICATION_AUDITS
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [23, 17, 26, 13, 13, 0, 27, 5, 11]
report = json.loads((tmp / "serotine90-nine-fifteen-central-zero-residual-controls-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
assert report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 7
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 9
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 7
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)
audit = report["endpoint_audits"][t.APPLICATION_PROJECT]
assert audit["requested"] == t.APPLICATION_AUDITS
assert set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-nine-fifteen-central-zero-residual-controls-intake.json").read_text())
assert intake["schema"] == "serotine90-nine-fifteen-central-zero-residual-controls-intake-v1"
assert intake["status"] == t.APPLICATION_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.APPLICATION_MODULES
assert intake["requested_new_audits"] == t.APPLICATION_AUDITS
assert intake["explicit_endpoint_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert intake["complete_source_public_types"] == t.APPLICATION_PUBLIC_TYPES
assert intake["public_result_types"] == t.APPLICATION_RESULT_TYPES
assert intake["retained_not_imported_modules"] == t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES
assert intake["accepted_module_keys"] == t.APPLICATION_ACCEPTED_KEYS
assert intake["imported_module_keys"] == t.APPLICATION_IMPORTED_KEYS
assert intake["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert intake["target_ledger_entry_absent"] is True
assert intake["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert intake["producers"] == {tag: t.producer_receipt(tag) for tag in t.PRODUCER_TAGS}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == t.APPLICATION_PROVENANCE_ONLY_MODULES
assert intake["acceptance_authorities"] == t.APPLICATION_ACCEPTANCE_AUTHORITIES
assert set(intake["used_original_files"]) == set(intake["original_producer_histories"]) == set(t.PRODUCER_TAGS)
assert set(intake["original_bindings"]) == set(intake["original_raw_receipts"]) == set(t.PRODUCER_TAGS)
centralone_directory = tmp / (t.APPLICATION_RUNTIME + "-compiled190-donor") / "original" / "centralone"
donors = {"uniform": centralone_directory / "original" / "uniform",
          "history": centralone_directory / "original" / "history",
          "centralone": centralone_directory}
bindings, histories, raw_receipts, bundles, original_results = {}, {}, {}, {}, {}
authorities = t.load_authorities(root)
original_parser = t.load_pinned_parser(root)
check_state = {"used_original_files": {tag: {} for tag in t.PRODUCER_TAGS}}
for tag in t.PRODUCER_TAGS:
    original = t.PRODUCERS[tag]
    bundles[tag] = t.read_original_producer(
        tag, donors[tag], root, authorities, original_parser, check_state)
    original_results[tag] = t.validate_original_producer(
        tag, bundles[tag], authorities, original_parser)
    bindings[tag] = bundles[tag]["binding"]
    histories[tag] = original_results[tag]["history"]
    payload = bundles[tag]["payload"]
    raw_receipts[tag] = {name:t.record(payload[name])
                         for name in original["raw_receipt_pins"]}
    assert intake["original_bindings"][tag] == t.record(payload["artifact-bindings.json"])
    assert intake["used_original_files"][tag] == check_state["used_original_files"][tag]
    assert intake["original_raw_receipts"][tag] == raw_receipts[tag]
    assert intake["original_producer_histories"][tag] == histories[tag]
    for name in t.CONTROLS:
        assert t.regular_bytes(root,name) == payload[name]
t.validate_selected_inputs(bundles, original_results, original_parser)
expected_helpers = {}
for tag, row in t.APPLICATION_AUTHORITY_HELPERS.items():
    data = t.regular_bytes(root, row["path"])
    assert t.git_blob(data) == row["git_blob"]
    expected_helpers[tag] = {**row, **t.record(data)}
assert intake["authority_helpers"] == expected_helpers
for name, blob in t.APPLICATION_SUPPORT_FILES.items():
    data = t.regular_bytes(root, name)
    assert t.git_blob(data) == blob
    assert data == t.regular_bytes(donors["uniform"], name)
assert manifest["ownership_file_blobs"] == t.APPLICATION_OWNER_PINS
assert len(t.APPLICATION_OWNER_PINS) == 21
for name, blob in t.APPLICATION_OWNER_PINS.items():
    data = t.regular_bytes(root, name)
    assert t.git_blob(data) == blob
    assert data == t.regular_bytes(donors[t.APPLICATION_OWNER_DONORS[name]], name)
shared = {}
for module in t.APPLICATION_SHARED_MODULES:
    files = {}
    for name in [t.source_path(module), *t.build_paths(module)]:
        left = t.regular_bytes(donors["uniform"], name)
        right = t.regular_bytes(donors["history"], name)
        assert left == right == t.regular_bytes(donors["centralone"], name), (
            "Original shared source/product identity differs", name)
        files[name] = t.record(left)
    shared[module] = {"donors": list(t.PRODUCER_TAGS), "files": files}
assert intake["shared_original_source_product_sets"] == shared
assert intake["preserved_original_ledgers"] == {
    tag: {"path": t.LEDGER, **t.record(t.regular_bytes(donors[tag], t.LEDGER)),
          "installed_live": tag == "centralone"}
    for tag in t.PRODUCER_TAGS
}
target_products = {name for module in t.APPLICATION_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 49
products = {name for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 238
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 239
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
parser = t.load_pinned_parser(root)
for module in t.APPLICATION_ACCEPTED_MODULES:
    source = t.regular_bytes(root, t.source_path(module))
    assert t.git_blob(source) == t.APPLICATION_ACCEPTED_SOURCE_BLOBS[module]
    assert parser.imports(source.decode()) == t.APPLICATION_ACCEPTED_IMPORTS[module]
    stem = t.object_stem(module)
    key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                       t.regular_bytes(root, stem + ".trace"))
    assert key == t.APPLICATION_ACCEPTED_KEYS[module]
    if module in t.APPLICATION_IMPORTED_MODULES:
        assert report["source_modules_sha256"][module] == t.sha(source)
    tag = t.APPLICATION_MODULE_DONORS[module]
    expected_paths = {
        name: t.application_input_path(module, name)
        for name in [t.source_path(module), *t.build_paths(module)]
    }
    expected_maps[module] = expected_paths
    for name, original_name in expected_paths.items():
        data = t.regular_bytes(root, name)
        assert data == t.regular_bytes(donors[tag], original_name)
        t.check_record(data, bindings[tag]["files"][original_name],
                       "Original restored source/product custody: " + tag + "/" + original_name)
    authority = t.APPLICATION_ACCEPTANCE_AUTHORITIES[module]
    assert authority["donor"] == tag
    accepted_report = t.parse_json(t.regular_bytes(donors[tag], authority["path"]),
                                  "Original selected acceptance report: " + module)
    assert accepted_report["status"] == "passed"
    assert accepted_report["source_modules_sha256"][module] == t.sha(source)
    assert accepted_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key
    records[module] = {
        "source_sha256": t.sha(source), "accepted_key": key,
        "donor": tag, "unchanged_file_count": 8,
    }
assert intake["dependency_original_files"] == expected_maps

ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donors["centralone"], t.LEDGER)
t.check_record(original_raw, t.producer_metadata("centralone")["ledger_pin"], "Original genuine central-one ledger")
original_ledger = t.parse_json(original_raw, "Original genuine central-one ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "centralone", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
membership = t.observed_ledger_membership(original_ledger)
absent = [m for m in t.APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]
assert intake["observed_ledger_membership"] == membership
assert intake["absent_accepted_ledger_keys"] == absent
assert intake["separately_accepted_keys_absent_from_live_ledger"] == {
    m: t.APPLICATION_ACCEPTED_KEYS[m] for m in absent}
assert intake["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert len(t.APPLICATION_KNOWN_ABSENT_KEYS) == 1
assert intake["foundation_entry_present_in_original_ledger"] is False
assert t.FOUNDATION not in original_ledger
for module in t.APPLICATION_KNOWN_ABSENT_KEYS:
    assert module not in original_ledger

new_keys = {}
new_products = {}
for target in manifest["targets"]:
    module = target["module"]
    source = t.regular_bytes(root, target["source_path"])
    assert t.git_blob(source) == target["source_git_blob"] == t.APPLICATION_BLOBS[module]
    assert source == t.regular_bytes(root, target["source_checkpoint_path"])
    assert parser.imports(source.decode()) == t.APPLICATION_IMPORTS[module]
    assert t.declared_audits(module, source) == t.APPLICATION_SOURCE_AUDITS[module]
    t.require_application_audit_contract(manifest, module, source)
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
assert set(new_keys) == set(t.APPLICATION_MODULES) and len(new_keys) == 7
assert set(new_products) == target_products and len(new_products) == 49
assert ledger == {**original_ledger, **new_keys}
assert t.observed_ledger_membership(ledger) == membership
log = (tmp / "serotine90-nine-fifteen-central-zero-residual-controls-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in t.APPLICATION_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
full_audit_raw = t.regular_bytes(tmp, t.APPLICATION_RUNTIME + "-full-imported-audits.json")
full_audits = t.parse_json(full_audit_raw, "Nine full imported example audits")
assert full_audits["schema"] == "p196-seven-source-full-imported-audits-v1"
assert full_audits["status"] == "ALL_NINE_FULL_IMPORTED_EXAMPLES_PASSED"
assert full_audits["source_commit"] == os.environ["GITHUB_SHA"]
assert full_audits["inputs"] == manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert full_audits["full_example_count"] == 9 and len(full_audits["results"]) == 7
assert full_audits["accepted_input_compilations"] == full_audits["kernel_replay_invocations"] == 0
all_products = {name for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES
                for name in t.build_paths(module)}
assert len(all_products) == 287
fingerprints = {name:t.installed_file_fingerprint(root,name) for name in all_products}
assert fingerprints == full_audits["all287_product_fingerprints_before"] == full_audits["all287_product_fingerprints_after"]
assert full_audits["ledger_before"] == full_audits["ledger_after"] == t.record(t.regular_bytes(root,t.LEDGER))
for row, outcome in zip(t.APPLICATION_IMPORTED_AUDIT_INPUTS, full_audits["results"]):
    raw = t.regular_bytes(root,row["path"])
    assert t.git_blob(raw) == row["git_blob"] == outcome["source_git_blob"]
    assert outcome["source"] == t.record(raw) and outcome["returncode"] == 0
    assert outcome["module"] == row["module"] and outcome["endpoints"] == row["endpoints"]
    assert outcome["explicit_arguments"] == row["explicit_arguments"]

prefix_intake_raw = t.regular_bytes(tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-intake.json")
prefix_after_raw = t.regular_bytes(tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-after.json")
prefix_intake = t.parse_json(prefix_intake_raw, "Six original compiled sets before native")
prefix_after = t.parse_json(prefix_after_raw, "Six original compiled sets after native")
assert prefix_intake["status"] == "SIX_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_SEVEN_FIRST_REPLAYS_PENDING"
assert prefix_after["status"] == "ORIGINAL_SIX_COMPILES_PRESERVED_SEVEN_FIRST_REPLAYS_PASSED"
assert prefix_intake["source_commit"] == prefix_after["source_commit"] == os.environ["GITHUB_SHA"]
assert prefix_after["intake_receipt"] == t.record(prefix_intake_raw)
assert prefix_after["canonical_report"] == t.record(t.regular_bytes(tmp, t.APPLICATION_RUNTIME + "-verification.json"))
assert prefix_after["original_admission"] == prefix_intake["admission"]
prefix_original = prefix_after["original_admission"]["original_producer"]
assert prefix_original["source_commit"] == "078ac61aa70fd0436d6a5a442301d5fb4e6ffde0"
assert prefix_original["run_id"] == 51875879691 and prefix_original["job_id"] == 160383586878
assert prefix_original["run_attempt"] == 1 and prefix_original["artifact"]["id"] == 17882863798
assert prefix_after["original_compiled_modules"] == 6
assert prefix_after["original_compiled_products_unchanged"] == 42
assert prefix_after["accepted_products_unchanged"] == 238
assert prefix_after["new_first_replays"] == 7 and prefix_after["unexpected_original_compilations"] == []
assert prefix_after["preservation"]["final_new_module_keys"] == new_keys
assert prefix_after["geometry_source_git_blob"] == "f42416ecd66d3c2e84d69c1ebe4d1a411d850d75"
assert len(prefix_intake["admission"]["original_pending_module_keys"]) == 6
assert prefix_intake["admission"]["original_pending_module_keys"] == {
    m: new_keys[m] for m in t.APPLICATION_MODULES
    if not m.endswith(".ZeroGapNineFifteenSixRowGrowthGeometry")}
assert prefix_after["preservation"]["status"] == "ORIGINAL280_PRESERVATION_PASSED_AFTER"

result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "compiled_prefix_resume": {"intake": t.record(prefix_intake_raw), "after": t.record(prefix_after_raw),
                               "complete_after": prefix_after, "snapshot": prefix_intake["snapshot"]},
    "fresh_modules": list(t.APPLICATION_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.APPLICATION_AUDITS),
    "full_imported_example_audits": {"receipt":t.record(full_audit_raw), "files":7, "examples":9,
                                    "inputs":t.APPLICATION_IMPORTED_AUDIT_INPUTS, "all287_products_unchanged":True},
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.APPLICATION_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 238,
    "explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
    "complete_source_public_types": dict(t.APPLICATION_PUBLIC_TYPES),
    "public_result_types": dict(t.APPLICATION_RESULT_TYPES),
    "retained_not_imported_modules": list(t.APPLICATION_RETAINED_NOT_IMPORTED_MODULES),
    "original_producers": intake["producers"],
    "original_producer_histories": intake["original_producer_histories"],
    "original_bindings": intake["original_bindings"],
    "original_raw_receipts": intake["original_raw_receipts"],
    "original_authority_helpers": intake["authority_helpers"],
    "original_live_ledger": intake["live_ledger"],
    "known_absent_accepted_ledger_keys": intake["known_absent_accepted_ledger_keys"],
    "observed_ledger_membership": intake["observed_ledger_membership"],
    "absent_accepted_ledger_keys": list(intake["absent_accepted_ledger_keys"]),
    "separately_accepted_keys_absent_from_live_ledger": intake["separately_accepted_keys_absent_from_live_ledger"],
    "shared_original_source_product_sets": intake["shared_original_source_product_sets"],
    "preserved_original_ledgers": intake["preserved_original_ledgers"],
    "foundation_entry_present_in_original_ledger": intake["foundation_entry_present_in_original_ledger"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.APPLICATION_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "Seven fresh modules receive seven FIRST official SAME-object replays and nine complete 23/17/26/13/13/0/27/5/11-argument registered audits. Seven byte-pinned imported-example files independently compile all nine full public types without output objects. The actual imported closure has26 modules;34 accepted originals remain restored custody with238 products and21 ownership files. Only the genuine6535-byte current central-one ledger is installed and only seven fresh keys may be added. Complete uniform/history originals and current original518675, including original518620 compilation and exact prior2/new2 first-replay partition, remain authenticated. One current whole archive is retained; no duplicate nested donor copies are created. All accepted source/product bytes and filesystem identities are protected. No accepted input compilation, accepted proof replay, or synthetic ledger entry is allowed.",
    "scope_limit": "The first four modules exclude only central-zero selectors000/010/100 under complete generic/growing/all-clock/actual13 premises. The fifth combines these exclusions with accepted central-one to retain the correlated17/16/2 tail. The closed0/102 control proves a fixed arbitrary canonical twelve-number history satisfying the stated modular, six-ancestor and full F8 continuation conditions; it makes no actual196 occurrence claim. Three full27/5/11 geometric theorems retain all actual six-row transition and centre assumptions. No residual110 exclusion, whole F8 exclusion, or original196 resolution is claimed.",
}
(tmp / "serotine90-nine-fifteen-central-zero-residual-controls-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
