#!/usr/bin/env python3
"""Bind two first actual-history replays with two audits to three original producers."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-nine-prefix-four-history"
runtime = "serotine90-actual-nine-prefix-four-history"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_history_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
intake_tools.require_actual_producer_pins()
intake_tools.require_actual_target_pins()
tags = intake_tools.ACTUAL_PRODUCER_TAGS
assert tags == ["prefix98", "ng333", "numeric"]
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.ACTUAL_MODULES and len(targets) == 2
assert manifest["accepted_dependencies"] == intake_tools.ACTUAL_ACCEPTED_KEYS
assert len(manifest["accepted_dependencies"]) == 16
assert manifest["dependency_donors"] == intake_tools.ACTUAL_MODULE_DONORS
assert [sum(d == tag for d in manifest["dependency_donors"].values()) for tag in tags] == [5, 3, 8]
assert manifest["donors"] == [intake_tools.actual_donor_metadata(tag) for tag in tags]
assert manifest["live_ledger_donor"] == "prefix98"
assert manifest["absent_accepted_ledger_keys"] == intake_tools.ACTUAL_ABSENT_IMPORTS
assert manifest["ownership_file_blobs"] == intake_tools.ACTUAL_OWNER_PINS
assert len(manifest["ownership_file_blobs"]) == 11
assert manifest["authority_helpers"] == {
    intake_tools.ACTUAL_PREFIX_AUTHORITY_FILE: intake_tools.ACTUAL_PREFIX_AUTHORITY_BLOB}
for name, blob in manifest["authority_helpers"].items():
    assert intake_tools.git_blob(intake_tools.regular_bytes(packet, name)) == blob, name

report = json.loads((tmp / (runtime + "-verification.json")).read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == [intake_tools.ACTUAL_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 2
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 2
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 2
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"][intake_tools.ACTUAL_PROJECT]
assert audit["requested"] == manifest["endpoints"] == intake_tools.ACTUAL_AUDITS
assert len(audit["requested"]) == 2
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / (runtime + "-intake.json")).read_text())
assert intake["status"] == intake_tools.ACTUAL_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_manifest"] == intake_tools.record((packet / "candidate-inputs.json").read_bytes())
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["dependency_donors"] == manifest["dependency_donors"]
assert intake["target_ledger_entry_absent"] is True
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == intake_tools.ACTUAL_PROVENANCE_ONLY_MODULES
assert intake["producers"] == {tag: intake_tools.actual_producer_receipt(tag) for tag in tags}
assert set(intake["producer_authority_histories"]) == set(tags)
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert set(intake["used_original_files"]) == set(tags)
assert set(intake["original_bindings"]) == set(tags)
assert set(intake["preserved_original_ledgers"]) == set(tags)

directories = {tag: tmp / (runtime + "-" + tag + "-donor") for tag in tags}
bindings, original_ledgers, original_ledger_bytes, original_intakes = {}, {}, {}, {}
for tag in tags:
    donor = directories[tag]
    metadata = intake_tools.actual_donor_metadata(tag)
    producer = intake_tools.ACTUAL_PRODUCERS[tag]
    binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
    intake_tools.check_record(binding_raw, metadata["binding_pin"], "Original " + tag + " binding")
    assert intake["original_bindings"][tag] == intake_tools.record(binding_raw)
    binding = intake_tools.parse_json(binding_raw, "Original " + tag + " binding")
    assert binding["source_commit"] == metadata["source_commit"]
    assert str(binding["run_id"]) == str(metadata["run_id"])
    assert str(binding["run_attempt"]) == str(metadata["run_attempt"])
    assert binding["missing"] == [] and len(binding["files"]) == metadata["binding_count"]
    bindings[tag] = binding
    assert set(intake["used_original_files"][tag]) == set(binding["files"]) | {"artifact-bindings.json"}
    for name, identity in intake["used_original_files"][tag].items():
        data = intake_tools.regular_bytes(donor, name)
        intake_tools.check_record(data, identity, "Consumed original " + tag + " member " + name)
        if name != "artifact-bindings.json":
            intake_tools.check_record(data, binding["files"][name], "Bound original " + tag + " member " + name)
    for field, pin in (("report", "report_pin"), ("acceptance", "acceptance_pin")):
        raw = intake_tools.regular_bytes(donor, producer[field])
        intake_tools.check_record(raw, metadata[pin], "Original " + tag + " " + field)
    for name, blob in producer["fixed_files"].items():
        assert intake_tools.git_blob(intake_tools.regular_bytes(donor, name)) == blob, (tag, name)
    original_intakes[tag] = intake_tools.parse_json(
        intake_tools.regular_bytes(donor, producer["intake"]), "Original " + tag + " intake")
    raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
    intake_tools.check_record(raw, metadata["ledger_pin"], "Original " + tag + " ledger")
    original_ledger_bytes[tag] = raw
    original_ledgers[tag] = intake_tools.parse_json(raw, "Original " + tag + " ledger")
    assert intake["preserved_original_ledgers"][tag] == {
        "path": intake_tools.LEDGER, **intake_tools.record(raw),
        "installed_live": tag == "prefix98",
    }
    assert all(module not in original_ledgers[tag] for module in targets)
assert intake["producer_authority_histories"] == {
    tag: intake_tools.actual_producer_history(tag, original_intakes[tag]) for tag in tags
}
foundation_names = [intake_tools.source_path(intake_tools.FOUNDATION),
                    *intake_tools.build_paths(intake_tools.FOUNDATION)]
assert len(foundation_names) == 8
shared_files = {}
for name in foundation_names:
    data = intake_tools.regular_bytes(directories["prefix98"], name)
    for tag in tags:
        assert intake_tools.regular_bytes(directories[tag], name) == data, (tag, name)
        intake_tools.check_record(data, bindings[tag]["files"][name],
                                  "Shared original Foundation member " + tag + "/" + name)
    shared_files[name] = intake_tools.record(data)
assert intake["shared_original_source_product_sets"] == {
    intake_tools.FOUNDATION: {"donors": tags, "files": shared_files}
}

target_product_names = {name for module in targets for name in intake_tools.build_paths(module)}
assert len(target_product_names) == 14
assert set(intake["target_products_absent"]) == target_product_names
product_names = {name for module in manifest["accepted_dependencies"]
                 for name in intake_tools.build_paths(module)}
assert len(product_names) == 112
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 113
assert set(intake["installed_dependency_fingerprints"]) == product_names
for name in product_names:
    observed = intake_tools.installed_file_fingerprint(root, name)
    assert observed == intake["installed_dependency_fingerprints"][name], (
        "An original dependency product was changed or regenerated", name)
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name), intake["installed_original_files"][name],
        "Original installed product " + name)
for name, identity in intake["protected_checkout_files"].items():
    intake_tools.check_record(intake_tools.regular_bytes(root, name), identity, "Protected checkout " + name)
for name in intake["protected_absent_agents_files"]:
    assert not intake_tools.safe_path(root, name).exists(), ("An instruction file was created", name)

records = {}
original_ledger = original_ledgers["prefix98"]
assert intake["live_ledger"] == {
    "donor": "prefix98", "path": intake_tools.LEDGER,
    **intake_tools.record(original_ledger_bytes["prefix98"]), "entries_synthesized": 0,
}
assert intake["installed_original_files"][intake_tools.LEDGER] == intake_tools.record(
    original_ledger_bytes["prefix98"])
assert intake["absent_accepted_ledger_keys"] == intake_tools.ACTUAL_ABSENT_IMPORTS
assert len(intake_tools.ACTUAL_ABSENT_IMPORTS) == 12
assert intake["foundation_entry_present_in_original_ledger"] is False
assert intake_tools.FOUNDATION not in original_ledger
assert all(module not in original_ledger for module in intake_tools.ACTUAL_ABSENT_IMPORTS)
for module, expected_key in manifest["accepted_dependencies"].items():
    tag = manifest["dependency_donors"][module]
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    assert intake_tools.git_blob(source) == intake_tools.ACTUAL_ACCEPTED_SOURCE_BLOBS[module]
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(intake_tools.regular_bytes(root, stem + ".olean"),
                                 intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    if module in original_ledger:
        assert original_ledger[module] == expected_key
    expected_paths = {name: intake_tools.actual_input_path(module, name)
                      for name in [source_name, *intake_tools.build_paths(module)]}
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(intake_tools.regular_bytes(root, name),
                                  bindings[tag]["files"][original_name],
                                  "Original accepted " + tag + " input " + original_name)
    records[module] = {"source_sha256": intake_tools.sha(source), "accepted_key": key,
                       "donor": tag, "unchanged_file_count": 8}

ledger = intake_tools.parse_json(intake_tools.regular_bytes(root, intake_tools.LEDGER),
                                "Current live ledger")
new_keys, new_products = {}, {}
for target in manifest["targets"]:
    module = target["module"]
    source = intake_tools.regular_bytes(root, target["source_path"])
    assert intake_tools.git_blob(source) == target["source_git_blob"]
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(intake_tools.regular_bytes(root, stem + ".olean"),
                                 intake_tools.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in intake_tools.build_paths(module):
        new_products[name] = intake_tools.record(intake_tools.regular_bytes(root, name))
assert len(new_products) == 14
assert ledger == {**original_ledger, **new_keys}
assert all(module not in ledger for module in intake_tools.ACTUAL_ABSENT_IMPORTS)
log = (tmp / (runtime + "-verification.log")).read_text()
unexpected = [line for line in log.splitlines()
              if any(dep in line for dep in manifest["accepted_dependencies"])
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"], "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": targets, "fresh_replay_keys": new_keys,
    "audited_endpoints": manifest["endpoints"], "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 112, "original_producers": intake["producers"],
    "original_producer_authority_histories": intake["producer_authority_histories"],
    "original_shared_source_product_sets": intake["shared_original_source_product_sets"],
    "live_ledger_donor": "prefix98",
    "preserved_original_ledgers": intake["preserved_original_ledgers"],
    "absent_accepted_ledger_keys": intake["absent_accepted_ledger_keys"],
    "foundation_entry_present_in_original_ledger": False,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "All sixteen accepted inputs retain their original bytes with their filesystem identities. Two fresh actual-history modules receive their first official SAME-object replays with two imported endpoint audits. The complete original Prefix98 1/1/2, NG333 3/3/3, Numeric 1/1/2 acceptances with all earlier authorities remain separate. The genuine Prefix98 ledger is preserved with only the two fresh keys; twelve authenticated absent import keys stay absent.",
    "scope_limit": "Acceptance concerns the two conditional actual196 canonical statements at k >= 50, with a supplied representation whose next columns have the stated nine-prefix/four-marker pattern. The first endpoint proves nongrowth; the second retains actual earlier canonical rows, finite joins, correlated predecessor support, with the stated conditional earlier-entry conclusion. No occurrence of the assumed prefix pattern is asserted.",
    "provenance_only_modules": intake["provenance_only_modules"],
}
(tmp / (runtime + "-acceptance.json")).write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
