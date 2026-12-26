#!/usr/bin/env python3
"""Bind three reused builds plus fifteen new builds to eighteen FIRSTs and29 complete endpoint types."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_application_target_pins()
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], manifest["base_commit"])
assert len(manifest) == 39
assert manifest["acquisition_carrier"] == t.carrier_metadata()
assert manifest["source_peer_indexes"] == [*t.SOURCE_PEER_INDEXES, t.SOURCE_REPAIR_PEER]
assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 3
assert manifest["expected_restored_project_modules"] == 45
assert len(t.APPLICATION_IMPORTED_MODULES) == 3 and len(t.APPLICATION_ACCEPTED_MODULES) == 45
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
assert t.PRODUCER_TAGS == ["continuation202"]
assert manifest["live_ledger_donor"] == "continuation202"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["expected_original_product_count"] == 315
assert manifest["expected_installed_file_count"] == 316
assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 18
assert manifest["expected_audited_endpoints"] == 29
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert manifest["endpoints"] == t.APPLICATION_AUDITS
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [13, 10, 10, 12, 9, 9, 23, 10, 10, 6, 11, 23, 10, 10, 8, 23, 10, 10, 5, 5, 8, 23, 10, 10, 23, 0, 0, 10, 10]
assert sum(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == 321
assert len(t.APPLICATION_MODULES) == 18 and len(t.APPLICATION_AUDITS) == 29
report = json.loads((tmp / "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
assert report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 18
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 29
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 18
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)
audit = report["endpoint_audits"][t.APPLICATION_PROJECT]
assert audit["requested"] == t.APPLICATION_AUDITS
assert set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-intake.json").read_text())
assert intake["schema"] == "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-application"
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
resume_path = packet / "resume_compiled223.py"
assert t.git_blob(resume_path.read_bytes()) == "1633cf26667a0f4be1a0bc347eeeb7353bb7900c"
resume_spec = importlib.util.spec_from_file_location("exact_original223_resume_checker", resume_path)
assert resume_spec is not None and resume_spec.loader is not None
resume = importlib.util.module_from_spec(resume_spec)
resume_spec.loader.exec_module(resume)
continuation = resume.validate_resume(root, tmp, after=True, current_core=t)
resumed = continuation["after"]
assert resumed["original_compiled_modules"] == 3
assert resumed["original_compiled_products_unchanged"] == 21
assert resumed["accepted_products_unchanged"] == 315
assert resumed["preserved_before_native_products"] == 336
assert resumed["current_final_products"] == 441
assert resumed["new_first_replays"] == 18
assert resumed["unexpected_original_compilations"] == []
logical = continuation["logical_authority"]
directory, binding = logical["directory"], logical["binding"]
parent, selected_originals = logical["parent"], logical["selected_originals"]
assert t.PRODUCER_TAGS == ["continuation202"]
t.require_continuation_producer_pins()
assert len(selected_originals) == 45
assert len(binding["files"]) == t.CONTINUATION_PRODUCER["expected_bound_payloads"]
donors = {"continuation202": directory}
bindings = {"continuation202": binding}
assert intake["original_bindings"] == {
    "continuation202": t.record(t.regular_bytes(directory, "artifact-bindings.json"))}
assert intake["used_original_files"] == {"continuation202": {
    **binding["files"], "artifact-bindings.json": t.record(t.regular_bytes(directory, "artifact-bindings.json"))}}
assert intake["original_raw_receipts"] == {"continuation202": {
    name: t.record(t.regular_bytes(directory, name))
    for name in t.CONTINUATION_PRODUCER["raw_receipt_pins"]}}
assert intake["original_producer_histories"] == {
    "continuation202": t.original_producer_history(parent)}
for name in t.CONTROLS:
    assert t.regular_bytes(root, name) == t.regular_bytes(directory, name)
expected_helpers = {}
assert len(t.APPLICATION_AUTHORITY_HELPERS) == 12
for tag, row in t.APPLICATION_AUTHORITY_HELPERS.items():
    data = t.regular_bytes(root, row["path"])
    assert t.git_blob(data) == row["git_blob"]
    expected_helpers[tag] = {**row, **t.record(data)}
assert intake["authority_helpers"] == expected_helpers
for name, blob in t.APPLICATION_SUPPORT_FILES.items():
    data = t.regular_bytes(root, name)
    assert t.git_blob(data) == blob
    assert data == t.regular_bytes(directory, name)
assert manifest["ownership_file_blobs"] == t.APPLICATION_OWNER_PINS
assert len(t.APPLICATION_OWNER_PINS) == 24
for name, blob in t.APPLICATION_OWNER_PINS.items():
    data = t.regular_bytes(root, name)
    assert t.git_blob(data) == blob
    assert data == t.regular_bytes(donors[t.APPLICATION_OWNER_DONORS[name]], name)
assert intake["preserved_original_ledgers"] == {
    "continuation202": {"path": t.LEDGER, **t.record(parent["ledger_raw"]), "installed_live": True}}
target_products = {name for module in t.APPLICATION_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 126
products = {name for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 315
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 316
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
        assert data == selected_originals[module][name]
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
original_raw = parent["ledger_raw"]
t.check_pin(original_raw, t.CONTINUATION_PRODUCER["ledger_pin"], "Original genuine completed208 ledger")
original_ledger = parent["ledger"]
assert len(original_raw) == 7514
assert parent["acceptance"]["all315_original_bytes_and_continuation_stats_unchanged"] is True
assert parent["acceptance"]["complete_imported_examples"] == 20
assert parent["acceptance"]["current_source_module_compilations"] == 0
assert parent["acceptance"]["current_kernel_replay_invocations"] == 0
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "continuation202", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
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
assert set(new_keys) == set(t.APPLICATION_MODULES) and len(new_keys) == 18
assert set(new_products) == target_products and len(new_products) == 126
assert ledger == {**original_ledger, **new_keys}
assert t.observed_ledger_membership(ledger) == membership
log = (tmp / "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in t.APPLICATION_ACCEPTED_MODULES)
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
full_audit_raw = t.regular_bytes(tmp, t.APPLICATION_RUNTIME + "-full-imported-audits.json")
full_audits = t.parse_json(full_audit_raw, "Twenty-nine full imported endpoint example audits")
assert full_audits["schema"] == "p196-ten-five-nine-nine-eighteen-source-incoming-refinement-full-imported-audits-v1"
assert full_audits["status"] == "ALL_TWENTYNINE_FULL_IMPORTED_EXAMPLES_PASSED"
assert full_audits["source_commit"] == os.environ["GITHUB_SHA"]
assert full_audits["inputs"] == manifest["imported_audit_inputs"] == t.APPLICATION_IMPORTED_AUDIT_INPUTS
assert full_audits["full_example_count"] == 29 and len(full_audits["results"]) == 18
assert full_audits["accepted_input_compilations"] == full_audits["kernel_replay_invocations"] == 0
all_products = {name for module in t.APPLICATION_ACCEPTED_MODULES + t.APPLICATION_MODULES
                for name in t.build_paths(module)}
assert len(all_products) == 441
fingerprints = {name:t.installed_file_fingerprint(root,name) for name in all_products}
assert fingerprints == full_audits["all441_product_fingerprints_before"] == full_audits["all441_product_fingerprints_after"]
assert full_audits["ledger_before"] == full_audits["ledger_after"] == t.record(t.regular_bytes(root,t.LEDGER))
audit_work = tmp.resolve(strict=True) / (t.APPLICATION_RUNTIME + "-full-imported-audits")
assert audit_work.is_dir() and not audit_work.is_symlink()
expected_audit_files = {
    name for ordinal in range(18)
    for name in ("Audit" + str(ordinal) + ".lean", "Audit" + str(ordinal) + ".log")}
assert {path.name for path in audit_work.iterdir()} == expected_audit_files
assert all(path.is_file() and not path.is_symlink() for path in audit_work.iterdir())
for ordinal, (row, outcome) in enumerate(zip(t.APPLICATION_IMPORTED_AUDIT_INPUTS, full_audits["results"])):
    raw = t.regular_bytes(root,row["path"])
    assert t.git_blob(raw) == row["git_blob"] == outcome["source_git_blob"]
    assert outcome["source"] == t.record(raw) and outcome["returncode"] == 0
    assert outcome["module"] == row["module"] and outcome["endpoints"] == row["endpoints"]
    assert outcome["explicit_arguments"] == row["explicit_arguments"]
    text = raw.decode("utf-8")
    assert len(re.findall(r"^example\b", text, re.MULTILINE)) == len(row["endpoints"])
    for endpoint in row["endpoints"]:
        header = re.sub(r"^theorem\s+[A-Za-z0-9_]+", "example",
                        t.APPLICATION_PUBLIC_TYPES[endpoint], count=1)
        assert text.count(header + " := by") == 1, endpoint
    local_name = "Audit" + str(ordinal) + ".lean"
    log_name = "Audit" + str(ordinal) + ".log"
    assert t.regular_bytes(audit_work, local_name) == raw
    assert outcome["command"] == ["lake", "env", "lean", str(audit_work / local_name)]
    assert outcome["log"] == t.record(t.regular_bytes(audit_work, log_name))

result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.APPLICATION_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.APPLICATION_AUDITS),
    "full_imported_example_audits": {"receipt":t.record(full_audit_raw), "files":18, "examples":29,
                                    "inputs":t.APPLICATION_IMPORTED_AUDIT_INPUTS, "all441_products_unchanged":True},
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.APPLICATION_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 315,
    "original_compiled_modules_reused": 3,
    "remaining_source_compilations": 15,
    "original_compiled_product_count": 21,
    "original_compiled_products_and_current_stat_fingerprints_unchanged": True,
    "preserved_before_native_product_count": 336,
    "original_pending_module_keys": continuation["intake"]["original_pending_module_keys"],
    "original_compiled_product_records": continuation["intake"]["copy_plan_records"],
    "compiled_prefix_intake": continuation["intake_receipt"],
    "compiled_prefix_after": continuation["after_receipt"],
    "original_failed223_admission": continuation["original223"],
    "unrelated_future_carrier_proof_results_admitted": 0,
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
    "preserved_original_ledgers": intake["preserved_original_ledgers"],
    "foundation_entry_present_in_original_ledger": intake["foundation_entry_present_in_original_ledger"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.APPLICATION_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "Three unchanged original223 compiled modules and fifteen remaining source compilations receive eighteen FIRST official SAME-object replays and29 complete registered source audits with321 explicit arguments. Eighteen byte-pinned imported-example files compile every complete unspecialized statement and result. The actual old imported closure is Foundation, OuterTenIncomingPrefixes and FiveTwoIncomingGrowth; all45 old accepted sources,315 products and24 owners remain authenticated. All336 pre-native product bytes and full stat fingerprints remain unchanged, and all441 final products remain unchanged across imported audits. The genuine7514-byte completed208 ledger receives exactly eighteen actual same-object keys. One physical original231 carrier preserves complete original223 and its218,215,211 and208 chain. The historical215 validator remains immutable, and its two compiled sets are compared byte-for-byte with223 before admitting those14 plus the third seven-product inlet set. Original223 failed before official replay and audits; its complete pinned raw report was recovered from the saved231 log and is checked again against exact bytes during this required intake, without reconstructing discarded earlier stdout. All older source, receipt, instruction, ledger and authority predicates remain in force.",
    "scope_limit": "Every selected generic, numeric and actual-orbit statement retains its complete original admissibility, SAME-row joins, clocks, supplied canonical target, width and age premises. The fifth/sixth-column returns and ten-thirteen profiles retain their full correlated conclusions; both closed finite controls retain their exact result types. These necessary restrictions and finite controls do not establish actual196 occurrence, unrestricted history realization or a resolution of P196.",
}
(tmp / "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
# Keep the complete acceptance file as the artifact authority; stdout is a compact index.
compact_files = {
    "acceptance": (tmp, t.APPLICATION_RUNTIME + "-acceptance.json"),
    "intake": (tmp, t.APPLICATION_RUNTIME + "-intake.json"),
    "verification": (tmp, t.APPLICATION_RUNTIME + "-verification.json"),
    "ledger": (root, t.LEDGER),
    "full_imported_audits": (tmp, t.APPLICATION_RUNTIME + "-full-imported-audits.json"),
    "compiled_prefix_preparation": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-preparation.json"),
    "compiled_prefix_intake": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-intake.json"),
    "compiled_prefix_after": (tmp, t.APPLICATION_RUNTIME + "-compiled-prefix-after.json"),
}
compact_pins = {}
for label, (base_directory, relative_path) in compact_files.items():
    raw_receipt = t.regular_bytes(base_directory, relative_path)
    compact_pins[label] = {
        "path": relative_path, **t.record(raw_receipt),
        "computed_git_blob": t.git_blob(raw_receipt),
    }
compact_acceptance = {
    "schema": "COMPACT_ACCEPTANCE_EIGHTEEN_SOURCE_INCOMING_REFINEMENT_V1",
    "evidence_kind": "STDOUT_INDEX_OF_COMPLETE_ARTIFACT_ACCEPTANCE",
    "status": result["status"],
    "source_commit": result["source_commit"],
    "head": os.environ["GITHUB_SHA"],
    "base_commit": manifest["base_commit"],
    "project": t.APPLICATION_PROJECT,
    "fresh_replay_keys": new_keys,
    "fresh_module_count": 18,
    "original_compiled_module_count": 3,
    "remaining_source_compilation_count": 15,
    "original_compiled_product_count": 21,
    "preserved_before_native_product_count": 336,
    "first_official_replay_count": replay["requested_replay_count"],
    "accepted_unchanged_count": replay["accepted_unchanged_count"],
    "incomplete_count": replay["incomplete_count"],
    "audited_endpoints": list(t.APPLICATION_AUDITS),
    "audited_endpoint_count": 29,
    "explicit_endpoint_argument_counts": dict(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),
    "explicit_argument_total": 321,
    "allowed_axioms": sorted(t.AXIOMS),
    "observed_axioms": audit["observed_axioms"],
    "actual_imported_module_count": 3,
    "restored_module_count": 45,
    "owner_file_count": 24,
    "original_product_count": 315,
    "original_products_and_stat_fingerprints_unchanged": True,
    "all441_products_and_stat_fingerprints_unchanged": True,
    "full_imported_example_audits": {"files": 18, "examples": 29, "all441_products_unchanged": True},
    "full_acceptance_file": compact_pins["acceptance"],
    "runtime_receipt_pins": compact_pins,
    "authority_note": "Complete acceptance.json in the original artifact remains authoritative. This compact stdout is not the raw acceptance file and omits inherited histories, product maps and full public types.",
}
compact_stdout = json.dumps(compact_acceptance, sort_keys=True)
assert len(compact_stdout.encode("utf-8")) < 200000, "Compact acceptance stdout exceeds200KB"
print(compact_stdout)
