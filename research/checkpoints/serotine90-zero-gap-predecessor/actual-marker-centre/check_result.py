#!/usr/bin/env python3
"""Bind one fresh ActualMarkerCentre module and one audit; preserve two accepted imports."""
import hashlib
import importlib.util
import json
import os
import io
import zipfile
from pathlib import Path

root = Path(".")
tmp = Path(os.environ["RUNNER_TEMP"])
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/actual-marker-centre"
manifest = json.loads((packet / "candidate-inputs.json").read_text())
spec = importlib.util.spec_from_file_location("actual_marker_centre_intake", packet / "restore_inputs.py")
assert spec is not None and spec.loader is not None
intake_tools = importlib.util.module_from_spec(spec)
spec.loader.exec_module(intake_tools)
targets = [row["module"] for row in manifest["targets"]]
assert targets == intake_tools.TARGET_MODULES
assert len(manifest["accepted_dependencies"]) == 2
assert manifest["dependency_donors"] == {m: "centre" for m in manifest["accepted_dependencies"]}
report_path = tmp / "serotine90-actual-marker-centre-verification.json"
report = json.loads(report_path.read_text())
intake_tools.validate_report(report, os.environ["GITHUB_SHA"])
assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
assert report["requested_build_modules"] == sorted(targets)
assert report["requested_audit_projects"] == ["Actual196ZeroGapActualMarkerCentre"]
assert report["phases"]["build"]["selected_module_count"] == 1
assert report["phases"]["axioms"]["endpoint_entries_checked"] == 1
replay = report["phases"]["kernel_replay"]
assert replay["module_count"] == replay["requested_replay_count"] == 1
assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
assert set(replay["accepted_module_keys"]) == set(targets)
audit = report["endpoint_audits"]["Actual196ZeroGapActualMarkerCentre"]
assert audit["requested"] == manifest["endpoints"] == intake_tools.ENDPOINTS
assert set(audit["observed_axioms"]) == set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
    assert isinstance(axioms, list) and set(axioms) <= intake_tools.AXIOMS

intake = json.loads((tmp / "serotine90-actual-marker-centre-intake.json").read_text())
assert intake["status"] == intake_tools.SUCCESS
assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
assert intake["target_modules"] == targets
assert intake["requested_new_audits"] == manifest["endpoints"]
assert intake["accepted_module_keys"] == manifest["accepted_dependencies"]
assert intake["target_ledger_entry_absent"] is True
assert intake["producer"]["official_acceptance"] is True
assert intake["producer"]["validated_fresh_modules"] == intake_tools.PRODUCER_MODULES
assert intake["producer"]["validated_fresh_keys"] == intake_tools.PRODUCER_ACCEPTED_KEYS
assert intake["producer"]["validated_audited_endpoints"] == intake_tools.PRODUCER_ENDPOINTS
assert intake["provenance_only_modules"] == []
donor = tmp / "serotine90-actual-marker-centre-donor"
binding_raw = intake_tools.regular_bytes(donor, "artifact-bindings.json")
archive_raw = intake_tools.regular_bytes(tmp, intake_tools.RUNTIME + ".zip")
intake_tools.check_pin(archive_raw, (
    intake_tools.PRODUCER_ZIP_BYTES, intake_tools.PRODUCER_ZIP_SHA256), "Entire original Centre ZIP")
with zipfile.ZipFile(io.BytesIO(archive_raw), "r") as original_archive:
    assert binding_raw == original_archive.read("artifact-bindings.json")
    zip_ledger_raw = original_archive.read(intake_tools.LEDGER)
bindings = intake_tools.parse_json(binding_raw, "Original Centre binding")
assert intake["archive_validation"]["status"] == "EXACT_ORIGINAL_ZIP_VERIFIED_AND_SAFELY_EXTRACTED"
assert intake["archive_validation"]["artifact_id"] == intake_tools.PRODUCER_ARTIFACT_ID
assert intake["archive_validation"]["zip"] == intake_tools.record(archive_raw)
assert intake["archive_validation"]["member_count"] == 47
product_names = {
    name for module in manifest["accepted_dependencies"]
    for name in intake_tools.build_paths(module)
}
assert len(product_names) == 14
assert set(intake["installed_original_files"]) == product_names | {intake_tools.LEDGER}
assert intake["validated_install_plan"] == intake["installed_original_files"]
assert len(intake["installed_original_files"]) == 15
assert set(intake["installed_dependency_fingerprints"]) == product_names
for name in product_names:
    observed = intake_tools.installed_file_fingerprint(root, name)
    assert observed == intake["installed_dependency_fingerprints"][name], (
        "An original dependency product was changed or regenerated", name)
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name),
        intake["installed_original_files"][name], "Original installed product " + name)
for name, identity in intake["protected_checkout_files"].items():
    intake_tools.check_record(
        intake_tools.regular_bytes(root, name), identity, "Protected checkout " + name)

records = {}
for module, expected_key in manifest["accepted_dependencies"].items():
    source_name = intake_tools.source_path(module)
    source = intake_tools.regular_bytes(root, source_name)
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(
        intake_tools.regular_bytes(root, stem + ".olean"),
        intake_tools.regular_bytes(root, stem + ".trace"))
    assert key == expected_key, (module, key)
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    expected_paths = {
        name: name
        for name in [source_name, *intake_tools.build_paths(module)]
    }
    assert intake["dependency_original_files"][module] == expected_paths
    for name, original_name in expected_paths.items():
        intake_tools.check_record(
            intake_tools.regular_bytes(root, name), bindings["files"][original_name],
            "Original accepted Centre input " + original_name)
    records[module] = {
        "source_sha256": intake_tools.sha(source),
        "accepted_key": key,
        "unchanged_file_count": 8,
    }

ledger = intake_tools.parse_json(
    intake_tools.regular_bytes(root, intake_tools.LEDGER), "Current live ledger")
original_ledger_raw = intake_tools.regular_bytes(donor, intake_tools.LEDGER)
assert original_ledger_raw == zip_ledger_raw
original_ledger = intake_tools.parse_json(original_ledger_raw, "Original Centre ledger")
new_keys, new_products = {}, {}
for target in manifest["targets"]:
    module = target["module"]
    source = intake_tools.regular_bytes(root, target["source_path"])
    assert intake_tools.git_blob(source) == target["source_git_blob"]
    assert report["source_modules_sha256"][module] == intake_tools.sha(source)
    assert module not in original_ledger
    stem = intake_tools.object_stem(module)
    key = intake_tools.replay_key(
        intake_tools.regular_bytes(root, stem + ".olean"),
        intake_tools.regular_bytes(root, stem + ".trace"))
    assert replay["accepted_module_keys"][module] == key == ledger[module]
    new_keys[module] = key
    for name in intake_tools.build_paths(module):
        new_products[name] = intake_tools.record(intake_tools.regular_bytes(root, name))
assert len(new_products) == 7
assert ledger == {**original_ledger, **new_keys}
log = (tmp / "serotine90-actual-marker-centre-verification.log").read_text()
unexpected = [
    line for line in log.splitlines()
    if any(dep in line for dep in manifest["accepted_dependencies"])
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
    "original_dependency_products_and_stat_fingerprints_unchanged": True,
    "original_dependency_product_count": 14,
    "original_centre_producer": intake["producer"],
    "original_archive": {k: intake["archive_validation"][k] for k in ("status", "artifact_id", "zip", "member_count")},
    "original_receipt_identities": intake["original_receipt_identities"],
    "fresh_build_products": new_products,
    "unexpected_dependency_build_log_lines": unexpected,
    "evidence_limit": "Both accepted imports retain their original bytes and filesystem identities. Only ActualMarkerCentre receives one first official SAME-object replay and one imported endpoint audit. The sole donor is the original accepted Centre artifact.",
    "scope_limit": "For a positive ordinary seed, source time at least five, a SAME canonical iterate, a finite complete paired-column equality and the specified first low marker, prove 2*j+2<=L by reusing the accepted complete-value divisibility theorem. No marker existence, actual196 membership or all-time conclusion.",
}
(tmp / "serotine90-actual-marker-centre-acceptance.json").write_text(
    json.dumps(result, indent=2) + "\n")
print(json.dumps(result, sort_keys=True))
