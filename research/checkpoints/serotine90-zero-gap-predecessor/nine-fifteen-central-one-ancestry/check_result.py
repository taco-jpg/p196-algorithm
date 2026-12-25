#!/usr/bin/env python3
"""Complete four original modules: preserve every authenticated prior replay, perform only its pending complement, audit4 complete public types, and protect238 original products."""
import importlib.util
import json
import os
import re
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-one-ancestry"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_ancestry_application_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_application_target_pins()
resume_spec = importlib.util.spec_from_file_location("central_one_original_resume", packet / "resume_original.py")
assert resume_spec is not None and resume_spec.loader is not None
resume_authority = importlib.util.module_from_spec(resume_spec)
resume_spec.loader.exec_module(resume_authority)
resume = resume_authority.validate_resume(root, tmp, after=True)
assert 0 < len(resume["prior_accepted_module_keys"]) < 4
assert len(resume["pending_module_keys"]) == 4 - len(resume["prior_accepted_module_keys"])
assert set(resume["prior_accepted_module_keys"]).isdisjoint(resume["pending_module_keys"])
assert resume["original_module_keys"] == {**resume["prior_accepted_module_keys"], **resume["pending_module_keys"]}
assert set(resume["original_module_keys"]) == set(t.APPLICATION_MODULES)
assert manifest["restorer_source_git_blob"] == t.git_blob((packet / "restore_inputs.py").read_bytes())
assert manifest == t.expected_manifest(manifest["restorer_source_git_blob"], manifest["base_commit"])
assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
assert manifest["accepted_dependencies"] == t.APPLICATION_ACCEPTED_KEYS
assert manifest["imported_dependencies"] == t.APPLICATION_IMPORTED_KEYS
assert manifest["expected_imported_project_modules"] == 22
assert manifest["expected_restored_project_modules"] == 30
assert len(t.APPLICATION_IMPORTED_MODULES) == 22 and len(t.APPLICATION_ACCEPTED_MODULES) == 30
assert manifest["dependency_donors"] == t.APPLICATION_MODULE_DONORS
assert manifest["donors"] == [t.producer_metadata(tag) for tag in t.PRODUCER_TAGS]
assert t.PRODUCER_TAGS == ["uniform", "history"]
assert manifest["live_ledger_donor"] == "uniform"
assert manifest["known_absent_accepted_ledger_keys"] == t.APPLICATION_KNOWN_ABSENT_KEYS
assert manifest["expected_original_product_count"] == 210
assert manifest["expected_installed_file_count"] == 211
assert [row["module"] for row in manifest["targets"]] == t.APPLICATION_MODULES
assert manifest["endpoints"] == t.APPLICATION_AUDITS
assert manifest["audit_explicit_argument_counts"] == t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS
assert list(t.APPLICATION_EXPLICIT_ARGUMENT_COUNTS.values()) == [23, 17, 26, 13]
report = json.loads((tmp / "serotine90-nine-fifteen-central-one-ancestry-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.APPLICATION_MODULES)
assert report["requested_audit_projects"] == [t.APPLICATION_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 4
assert report["phases"]["axioms"]["endpoint_entries_checked"] == len(t.APPLICATION_AUDITS) == 4
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == 4
assert replay["requested_replay_count"] == len(resume["pending_module_keys"])
assert replay["accepted_unchanged_count"] == len(resume["prior_accepted_module_keys"])
assert replay["incomplete_count"] == 0
assert replay["accepted_module_keys"] == resume["original_module_keys"]
assert set(replay["accepted_module_keys"]) == set(t.APPLICATION_MODULES)
audit = report["endpoint_audits"][t.APPLICATION_PROJECT]
assert audit["requested"] == t.APPLICATION_AUDITS
assert set(audit["observed_axioms"]) == set(t.APPLICATION_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-nine-fifteen-central-one-ancestry-intake.json").read_text())
assert intake["schema"] == "serotine90-nine-fifteen-central-one-ancestry-intake-v1"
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
donors, bindings, histories, raw_receipts = {}, {}, {}, {}
for tag in t.PRODUCER_TAGS:
    original = t.PRODUCERS[tag]
    metadata = t.producer_metadata(tag)
    donor = tmp / (t.APPLICATION_RUNTIME + "-" + tag + "-donor")
    donors[tag] = donor
    binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
    t.check_record(binding_raw, metadata["binding_pin"], "Original " + tag + " binding")
    bound = t.parse_json(binding_raw, "Original " + tag + " binding")
    bindings[tag] = bound
    assert bound["source_commit"] == metadata["source_commit"]
    assert str(bound["run_id"]) == str(metadata["run_id"])
    assert str(bound["run_attempt"]) == str(metadata["run_attempt"])
    assert bound["missing"] == []
    assert len(bound["files"]) == metadata["binding_count"]
    assert intake["original_bindings"][tag] == t.record(binding_raw)
    consumed = intake["used_original_files"][tag]
    assert set(consumed) == set(bound["files"]) | {"artifact-bindings.json"}
    for name, identity in consumed.items():
        data = t.regular_bytes(donor, name)
        t.check_record(data, identity, "Consumed original " + tag + " file: " + name)
        if name != "artifact-bindings.json":
            t.check_record(data, bound["files"][name], "Original bound " + tag + " file: " + name)
    for name, blob in {**original["fixed_files"], **original["additional_fixed_files"]}.items():
        assert t.git_blob(t.regular_bytes(donor, name)) == blob, (tag, name)
    raw_receipts[tag] = {}
    for name, identity in original["raw_receipt_pins"].items():
        data = t.regular_bytes(donor, name)
        t.check_record(data, identity, "Original raw receipt: " + tag + "/" + name)
        raw_receipts[tag][name] = t.record(data)
    assert intake["original_raw_receipts"][tag] == raw_receipts[tag]
    original_report = t.parse_json(t.regular_bytes(donor, original["report"]), "Original " + tag + " report")
    original_acceptance = t.parse_json(t.regular_bytes(donor, original["acceptance"]), "Original raw " + tag + " acceptance")
    original_intake = t.parse_json(t.regular_bytes(donor, original["intake"]), "Original " + tag + " intake")
    t.validate_report(original_report, metadata["source_commit"])
    assert original_report["source_commit"] == original_acceptance["source_commit"] == metadata["source_commit"]
    assert original_report["mode"] == "changed" and original_report["base"] == metadata["base_commit"]
    assert original_report["requested_build_modules"] == sorted(original["modules"])
    assert original_report["requested_audit_projects"] == [original["project"]]
    assert original_report["phases"]["build"]["selected_module_count"] == metadata["expected_fresh_modules"]
    assert original_report["phases"]["axioms"]["endpoint_entries_checked"] == metadata["expected_audited_endpoints"]
    original_replay = original_report["phases"]["kernel_replay"]
    assert original_replay["module_count"] == original_replay["requested_replay_count"] == metadata["expected_fresh_replays"]
    assert original_replay["accepted_unchanged_count"] == original_replay["incomplete_count"] == 0
    assert original_replay["accepted_module_keys"] == original["keys"]
    original_audit = original_report["endpoint_audits"][original["project"]]
    assert original_audit["requested"] == original["audits"]
    assert set(original_audit["observed_axioms"]) == set(original["audits"])
    for axioms in original_audit["observed_axioms"].values():
        assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS
    assert original_acceptance["status"] == "EXACT_NEW_MODULES_ACCEPTED"
    assert original_acceptance["fresh_modules"] == original["modules"]
    assert original_acceptance["fresh_replay_keys"] == original["keys"]
    assert original_acceptance["audited_endpoints"] == original["audits"]
    assert original_acceptance["observed_axioms"] == original_audit["observed_axioms"]
    assert original_intake["status"] == original["success"]
    assert original_intake["carrier_commit"] == metadata["source_commit"]
    history_payload = {name: t.regular_bytes(donor, name) for name in original["raw_receipt_pins"]}
    histories[tag] = t.producer_history(tag, original_intake, original_acceptance, history_payload)
    assert intake["original_producer_histories"][tag] == histories[tag]
    for name in t.CONTROLS:
        assert t.regular_bytes(root, name) == t.regular_bytes(donor, name)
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
assert len(t.APPLICATION_OWNER_PINS) == 20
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
        assert left == right, ("Original shared source/product identity differs", name)
        files[name] = t.record(left)
    shared[module] = {"donors": list(t.PRODUCER_TAGS), "files": files}
assert intake["shared_original_source_product_sets"] == shared
assert intake["preserved_original_ledgers"] == {
    tag: {"path": t.LEDGER, **t.record(t.regular_bytes(donors[tag], t.LEDGER)),
          "installed_live": tag == "uniform"}
    for tag in t.PRODUCER_TAGS
}
target_products = {name for module in t.APPLICATION_MODULES for name in t.build_paths(module)}
assert set(intake["target_products_absent"]) == target_products
assert len(intake["target_products_absent"]) == len(target_products) == 28
products = {name for module in t.APPLICATION_ACCEPTED_MODULES for name in t.build_paths(module)}
assert len(products) == 210
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 211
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
original_raw = t.regular_bytes(donors["uniform"], t.LEDGER)
t.check_record(original_raw, t.producer_metadata("uniform")["ledger_pin"], "Original genuine uniform ledger")
original_ledger = t.parse_json(original_raw, "Original genuine uniform ledger")
t.check_record(original_raw, intake["installed_original_files"][t.LEDGER], "Installed original ledger")
assert intake["live_ledger"] == {
    "donor": "uniform", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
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
assert set(new_keys) == set(t.APPLICATION_MODULES) and len(new_keys) == 4
assert set(new_products) == target_products and len(new_products) == 28
assert new_products == resume["original_product_records"]
assert new_keys == resume["original_module_keys"]
assert ledger == {**original_ledger, **new_keys}
assert t.observed_ledger_membership(ledger) == membership
log = (tmp / "serotine90-nine-fifteen-central-one-ancestry-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) +
                               r"(?![A-Za-z0-9_.])", line)
                     for module in [*t.APPLICATION_ACCEPTED_MODULES, *t.APPLICATION_MODULES])
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.APPLICATION_MODULES),
    "original_compiled_module_count": 4,
    "modules_recompiled_in_current_run": 0,
    "prior_first_replayed_module_keys": resume["prior_accepted_module_keys"],
    "new_first_replayed_module_keys": resume["pending_module_keys"],
    "original_compilation_and_partial_replay_producer": resume["original_producer"],
    "original_compilation_and_partial_replay_receipt_pins": resume["original_receipt_pins"],
    "resume_admission": t.record((tmp / (t.APPLICATION_RUNTIME + "-resume-intake.json")).read_bytes()),
    "all28_original_pending_product_fingerprints_unchanged": True,
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.APPLICATION_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "imported_module_keys": dict(t.APPLICATION_IMPORTED_KEYS),
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 210,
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
    "evidence_limit": "All four source-identical modules were compiled in original run51862043464. The exact prior replay set is derived from its authenticated genuine6231-byte partial ledger minus the unchanged genuine5937-byte baseline; every derived key matches its original compiled object and trace. Progress-log counters are not used to infer ledger membership. This continuation installs the exact original partial ledger and all28 original compiled products, preserves every prior accepted key, and performs only the pending complement of FIRST SAME-object kernel replays plus all four complete23/17/26/13 imported audits. No compiled module is rebuilt and no accepted replay is repeated. The original5937-byte uniform ledger is preserved separately; the four final keys are checked against the original compiled objects and all original ledger keys remain unchanged. Both complete prior2/2/2 authorities, original failed run bindings/report/intake/ledger, all238 original product bytes and filesystem identities, and the independent source/type reviews remain exact. No ledger entries are synthesized.",
    "scope_limit": "Four conditional modules preserve the complete 23/17/26/13-argument theorem types. The common-width G/NG/NG/NG result excludes the three additional central-one suffix cases; the growing-pair result excludes all four central-one choices; the all-clock bridge and actual canonical196 attachment retain the SAME full finite joins and geometry. Their target has prefix9910, the stated nine strip, tail4,(8 or17),(7 or16),5,9,13,11, width2*j+14 and j>=14. The actual attachment derives its required past times and rows from the canonical196 input, with no additional time or predecessor-existence premise. The source-identical ordinary proof closures and their public interfaces were compiled in the original run and receive complete independent kernel verification here. No whole F8 exclusion, original196 resolution, or actual central-zero existence claim is made.",
}
(tmp / "serotine90-nine-fifteen-central-one-ancestry-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
