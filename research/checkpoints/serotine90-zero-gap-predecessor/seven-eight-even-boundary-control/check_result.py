#!/usr/bin/env python3
"""Bind one fresh Control replay/audit; preserve exactly seven Foundation products."""
import importlib.util
import json
import os
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/seven-eight-even-boundary-control"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("even_boundary_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
t = importlib.util.module_from_spec(spec)
spec.loader.exec_module(t)
t.require_growth_producer_pins()
t.require_control_target_pins()
assert manifest["accepted_dependencies"] == t.CONTROL_ACCEPTED_KEYS
assert manifest["dependency_donors"] == {t.FOUNDATION: "growth"}
assert [row["module"] for row in manifest["targets"]] == t.CONTROL_MODULES
assert manifest["endpoints"] == t.CONTROL_AUDITS
report = json.loads((tmp / "serotine90-seven-eight-even-boundary-control-verification.json").read_text())
t.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(t.CONTROL_MODULES)
assert report["requested_audit_projects"] == [t.CONTROL_PROJECT]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 1
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(t.CONTROL_MODULES)
audit = report["endpoint_audits"][t.CONTROL_PROJECT]
assert audit["requested"] == t.CONTROL_AUDITS
assert set(audit["observed_axioms"]) == set(t.CONTROL_AUDITS)
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= t.AXIOMS

intake = json.loads((tmp / "serotine90-seven-eight-even-boundary-control-intake.json").read_text())
assert intake["status"] == t.CONTROL_SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["candidate_base_commit"] == manifest["base_commit"]
assert intake["candidate_manifest"] == t.record((packet / "candidate-inputs.json").read_bytes())
assert intake["target_modules"] == t.CONTROL_MODULES
assert intake["requested_new_audits"] == t.CONTROL_AUDITS
assert intake["accepted_module_keys"] == t.CONTROL_ACCEPTED_KEYS
assert intake["dependency_donors"] == {t.FOUNDATION: "growth"}
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"] == {
    **t.growth_donor_metadata(),
    "validated_fresh_modules": list(t.GROWTH_MODULES),
    "validated_fresh_keys": dict(t.GROWTH_KEYS),
    "validated_audited_endpoints": list(t.GROWTH_ENDPOINTS),
    "official_acceptance": True,
}
for counter in ("source_overwrites", "ledger_entries_synthesized", "compiler_invocations",
                "lake_build_invocations", "kernel_replay_invocations", "new_mathematical_results"):
    assert intake[counter] == 0
assert intake["provenance_only_modules"] == manifest["provenance_only_modules"] == t.CONTROL_PROVENANCE_ONLY_MODULES
assert intake["acceptance_authorities"] == {t.FOUNDATION: t.NEIGHBOUR_PREFIX + t.FULL_REPORT}

donor = tmp / "serotine90-seven-eight-even-boundary-control-donor"
binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
t.check_record(binding_raw, t.GROWTH_METADATA["binding_pin"], "Original Growth binding")
bindings = t.parse_json(binding_raw, "Original Growth binding")
assert bindings["source_commit"] == t.GROWTH_METADATA["source_commit"]
assert str(bindings["run_id"]) == str(t.GROWTH_METADATA["run_id"])
assert str(bindings["run_attempt"]) == "1" and bindings["missing"] == []
assert len(bindings["files"]) == 530
assert set(intake["used_original_files"]) == set(bindings["files"]) | {"artifact-bindings.json"}
for name, identity in intake["used_original_files"].items():
    data = t.regular_bytes(donor, name)
    t.check_record(data, identity, "Consumed original Growth file: " + name)
    if name != "artifact-bindings.json":
        t.check_record(data, bindings["files"][name], "Original bound Growth file: " + name)
old_intake = t.parse_json(t.regular_bytes(donor, t.GROWTH_INTAKE), "Original Growth intake")
assert intake["original_neighbour_producer"] == old_intake["producer"]
assert intake["original_early_acceptance_authorities"] == old_intake["early_authority_sources"]
full_name = t.NEIGHBOUR_PREFIX + t.FULL_REPORT
own_binding_name = t.NEIGHBOUR_PREFIX + t.OWN_BINDING
assert intake["foundation_authority"] == {
    "source_commit": t.FULL_COMMIT,
    "report_path": full_name,
    "report": t.record(t.regular_bytes(donor, full_name)),
    "accepted_key": t.FOUNDATION_KEY,
    "source_git_blob": t.FOUNDATION_SOURCE_BLOB,
    "original_own_binding_path": own_binding_name,
    "original_own_binding": t.record(t.regular_bytes(donor, own_binding_name)),
    "seven_original_products_pinned": True,
}
t.check_pin(t.regular_bytes(donor, full_name), t.FULL_REPORT_PIN,
            "Retained original full92af report")
assert set(intake["target_products_absent"]) == set(t.build_paths(t.CONTROL_MODULE))
assert len(intake["target_products_absent"]) == 7
products = set(t.build_paths(t.FOUNDATION))
assert len(products) == 7
assert set(intake["installed_original_files"]) == products | {t.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 8
assert set(intake["installed_dependency_fingerprints"]) == products
for name in products:
    assert t.installed_file_fingerprint(root, name) == intake["installed_dependency_fingerprints"][name], (
        "An accepted Foundation product changed or was regenerated", name)
    t.check_record(t.regular_bytes(root, name), intake["installed_original_files"][name],
                   "Original installed Foundation product: " + name)
for name, identity in intake["protected_checkout_files"].items():
    t.check_record(t.regular_bytes(root, name), identity, "Protected checkout: " + name)
for name in intake["protected_absent_agents_files"]:
    assert not t.safe_path(root, name).exists(), ("Unexpected instruction file", name)

foundation_source = t.regular_bytes(root, t.source_path(t.FOUNDATION))
assert t.git_blob(foundation_source) == t.FOUNDATION_SOURCE_BLOB
stem = t.object_stem(t.FOUNDATION)
foundation_key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                              t.regular_bytes(root, stem + ".trace"))
assert foundation_key == t.FOUNDATION_KEY
assert report["source_modules_sha256"][t.FOUNDATION] == t.sha(foundation_source)
expected_paths = {
    name: t.control_input_path(t.FOUNDATION, name)
    for name in [t.source_path(t.FOUNDATION), *t.build_paths(t.FOUNDATION)]
}
assert intake["dependency_original_files"] == {t.FOUNDATION: expected_paths}
for name, original_name in expected_paths.items():
    t.check_record(t.regular_bytes(root, name), bindings["files"][original_name],
                   "Original Foundation custody: " + original_name)
records = {t.FOUNDATION: {
    "source_sha256": t.sha(foundation_source),
    "accepted_key": foundation_key, "unchanged_file_count": 8,
}}
ledger = t.parse_json(t.regular_bytes(root, t.LEDGER), "Current ledger")
original_raw = t.regular_bytes(donor, t.LEDGER)
t.check_record(original_raw, t.GROWTH_METADATA["ledger_pin"], "Original Growth ledger")
original_ledger = t.parse_json(original_raw, "Original Growth ledger")
assert intake["live_ledger"] == {
    "donor": "growth", "path": t.LEDGER, **t.record(original_raw), "entries_synthesized": 0,
}
assert intake["foundation_entry_present_in_original_ledger"] == (t.FOUNDATION in original_ledger)
if t.FOUNDATION in original_ledger:
    assert original_ledger[t.FOUNDATION] == foundation_key
target = manifest["targets"][0]
source = t.regular_bytes(root, target["source_path"])
assert t.git_blob(source) == target["source_git_blob"] == t.CONTROL_BLOBS[t.CONTROL_MODULE]
assert report["source_modules_sha256"][t.CONTROL_MODULE] == t.sha(source)
assert t.CONTROL_MODULE not in original_ledger
stem = t.object_stem(t.CONTROL_MODULE)
key = t.replay_key(t.regular_bytes(root, stem + ".olean"),
                   t.regular_bytes(root, stem + ".trace"))
assert replay["accepted_module_keys"][t.CONTROL_MODULE] == key == ledger[t.CONTROL_MODULE]
new_keys = {t.CONTROL_MODULE: key}
new_products = {name: t.record(t.regular_bytes(root, name))
                for name in t.build_paths(t.CONTROL_MODULE)}
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
assert (t.FOUNDATION in ledger) == (t.FOUNDATION in original_ledger)
log = (tmp / "serotine90-seven-eight-even-boundary-control-verification.log").read_text()
unexpected = [line for line in log.splitlines()
              if t.FOUNDATION in line
              and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))]
assert not unexpected, unexpected
result = {
    "source_commit": os.environ["GITHUB_SHA"],
    "status": "EXACT_NEW_MODULES_ACCEPTED",
    "fresh_modules": list(t.CONTROL_MODULES),
    "fresh_replay_keys": new_keys,
    "audited_endpoints": list(t.CONTROL_AUDITS),
    "observed_axioms": audit["observed_axioms"],
    "dependency_identities_unchanged": records,
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 7,
    "original_growth_producer": intake["producer"],
    "original_neighbour_producer": intake["original_neighbour_producer"],
    "original_early_acceptance_authorities": intake["original_early_acceptance_authorities"],
    "original_foundation_authority": intake["foundation_authority"],
    "original_live_ledger": intake["live_ledger"],
    "foundation_entry_present_in_original_ledger": t.FOUNDATION in original_ledger,
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "provenance_only_modules": list(t.CONTROL_PROVENANCE_ONLY_MODULES),
    "evidence_limit": "One fresh complete-word finite certificate receives its first official SAME-object replay and one imported endpoint audit. The seven accepted Foundation products retain original bytes and filesystem identities; no Foundation replay or ledger-key synthesis is permitted.",
    "scope_limit": "The reviewed fixed complete word has width at least29 and is a local-hypothesis obstruction. No occurrence on the original196 orbit is asserted.",
}
(tmp / "serotine90-seven-eight-even-boundary-control-acceptance.json").write_text(json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
