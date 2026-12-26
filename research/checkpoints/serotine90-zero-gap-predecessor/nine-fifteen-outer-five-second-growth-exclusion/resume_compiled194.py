#!/usr/bin/env python3
"""Reuse four original194 compiles; all thirteen FIRST replays remain mandatory."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-outer-five-second-growth-exclusion"
RUNTIME = "serotine90-nine-fifteen-outer-five-second-growth-exclusion"
PINS = {
    "restore_inputs.py": "d205dc2b5b4c2f6053058eb80d54cab53aca2bee",
    "admit_compiled194.py": "49bc3e0a661b02106d354c7b48c9edc600862a1e",
    "fetch_original194.py": "c59d4d272f4bf2956b86c7bb71cd3c601e97fb1f",
}
INTAKE_SCHEMA = "p196-original194-four-compiled-continuation-intake-v1"
INTAKE_STATUS = "FOUR_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_THIRTEEN_FIRST_REPLAYS_PENDING"
AFTER_SCHEMA = "p196-original194-four-compiled-continuation-after-v1"

def load_exact(packet, name, module_name):
    path = packet / name
    assert path.is_file() and not path.is_symlink(), name
    raw = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == PINS[name], ("Immutable continuation helper changed", name)
    spec = importlib.util.spec_from_file_location(module_name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def load_context(root, tmp, current_core=None):
    root, tmp = Path(root).resolve(strict=True), Path(tmp).resolve(strict=True)
    assert os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
    assert os.environ.get("RUNNER_OS") == "Linux"
    assert str(tmp).startswith("/home/runner/work/") and str(root).startswith("/home/runner/work/")
    packet = root / PACKET
    current = current_core or load_exact(packet, "restore_inputs.py", "current_thirteen_restore")
    assert Path(current.__file__).resolve(strict=True) == packet / "restore_inputs.py"
    assert current.git_blob(current.regular_bytes(packet, "restore_inputs.py")) == PINS["restore_inputs.py"]
    admission = load_exact(packet, "admit_compiled194.py", "original194_compiled_admission")
    assert current.git_blob(current.regular_bytes(packet, "fetch_original194.py")) == PINS["fetch_original194.py"]
    current.require_application_target_pins()
    manifest_raw = current.regular_bytes(packet, "candidate-inputs.json")
    manifest = current.parse_json(manifest_raw, "Current exact continuation manifest")
    assert manifest == current.expected_manifest(PINS["restore_inputs.py"], manifest["base_commit"])
    assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
    assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 13
    assert manifest["expected_audited_endpoints"] == 20
    assert sum(manifest["audit_explicit_argument_counts"].values()) == 373
    intake_raw = current.regular_bytes(tmp, RUNTIME + "-intake.json")
    intake = current.parse_json(intake_raw, "Current accepted38 restoration")
    assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
    assert intake["status"] == current.APPLICATION_SUCCESS
    assert intake["candidate_manifest"] == current.record(manifest_raw)
    assert intake["candidate_base_commit"] == manifest["base_commit"]
    download_raw = current.regular_bytes(tmp, RUNTIME + "-original194-download.json")
    download = current.parse_json(download_raw, "Exact original194 ZIP authentication")
    expected_original = {name: admission.SPEC[name] for name in
                         ("source_commit", "run_id", "job_id", "run_attempt", "artifact")}
    assert download["schema"] == "p196-original194-authenticated-download-v1"
    assert download["status"] == "EXACT_ORIGINAL194_ZIP_AND_COMPLETE_MEMBERS_VERIFIED"
    assert download["source_commit"] == os.environ["GITHUB_SHA"]
    assert download["original"] == expected_original
    assert download["archive_acquisitions"] == 1
    assert download["member_bytes_rewritten"] == download["case_aliases_synthesized"] == 0
    assert download["ledger_entries_synthesized"] == download["instruction_files_synthesized"] == 0
    assert download["exact_case_sensitive_inventory"] is True
    assert download["bound_payloads"] == admission.SPEC["expected_bound_payloads"] == 18305
    assert download["total_files"] == 18306
    assert download["original_binding"] == admission.SPEC["raw_receipt_pins"]["artifact-bindings.json"]
    artifact = admission.SPEC["artifact"]
    assert download["archive"] == {"path": RUNTIME + "-original194.zip",
                                   "bytes": artifact["bytes"], "sha256": artifact["sha256"]}
    assert download["directory"] == RUNTIME + "-compiled194-donor"
    metadata_raw = current.regular_bytes(tmp, RUNTIME + "-original194-artifact-metadata.json")
    assert download["artifact_metadata"] == {
        **current.record(metadata_raw), "computed_git_blob": current.git_blob(metadata_raw)}
    original_directory = tmp / download["directory"]
    old = admission.load_original194_core(original_directory)
    admission.require_current194_core(current, old)
    bundle = admission.read_compiled194_original(original_directory, root, old)
    validated = admission.validate_compiled194_original(bundle, old)
    assert validated["receipt"]["original_producer"]["source_commit"] != os.environ["GITHUB_SHA"]
    return {"root": root, "tmp": tmp, "current": current, "old": old, "admission": admission,
            "validated": validated, "manifest": manifest, "manifest_raw": manifest_raw,
            "intake": intake, "intake_raw": intake_raw, "download_raw": download_raw}

def validate_restore_receipt(context):
    c, a, v = context["current"], context["admission"], context["validated"]
    raw = c.regular_bytes(context["tmp"], RUNTIME + "-compiled-prefix-intake.json")
    receipt = c.parse_json(raw, "Current four-original-copy receipt")
    assert receipt["schema"] == INTAKE_SCHEMA and receipt["status"] == INTAKE_STATUS
    assert receipt["source_commit"] == os.environ["GITHUB_SHA"]
    assert receipt["current_manifest"] == c.record(context["manifest_raw"])
    assert receipt["current_accepted_intake"] == c.record(context["intake_raw"])
    assert receipt["original_zip_authentication"] == c.record(context["download_raw"])
    assert receipt["immutable_helpers"] == PINS
    assert receipt["admission"] == v["receipt"]
    assert receipt["copy_plan_records"] == v["receipt"]["original_product_records"]
    assert receipt["original_pending_module_keys"] == v["receipt"]["original_pending_module_keys"]
    assert receipt["copied_products"] == 28
    assert receipt["compiler_invocations"] == receipt["kernel_replay_invocations"] == 0
    assert receipt["ledger_entries_synthesized"] == receipt["source_overwrites"] == 0
    snapshot = receipt["snapshot"]
    assert snapshot["current_source_commit"] == os.environ["GITHUB_SHA"]
    assert snapshot["current_base_commit"] == context["manifest"]["base_commit"]
    assert snapshot["accepted_product_fingerprints"] == context["intake"]["installed_dependency_fingerprints"]
    assert receipt["before"] == {
        "status": "ORIGINAL294_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 266, "preserved_compiled_pending_products": 28,
        "original_pending_module_keys": v["receipt"]["original_pending_module_keys"],
        "final_new_module_keys": {}, "final_product_records": {},
        "genuine_baseline_ledger": c.record(v["ledger_raw"]),
        "current_ledger": c.record(v["ledger_raw"]),
        "first_replay_and_full_audit_acceptance": "HOST_CANONICAL_REPORT_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
    return receipt, raw

def completion_result(context, receipt, receipt_raw):
    c, a, v = context["current"], context["admission"], context["validated"]
    report_raw = c.regular_bytes(context["tmp"], RUNTIME + "-verification.json")
    report = c.parse_json(report_raw, "Current canonical continuation report")
    log_raw = c.regular_bytes(context["tmp"], RUNTIME + "-verification.log")
    canonical = a.validate_compiled194_canonical_completion(
        context["root"], v, receipt["snapshot"], context["manifest"],
        report, log_raw.decode("utf-8"), context["old"], c)
    assert canonical["source_commit"] == os.environ["GITHUB_SHA"]
    assert canonical["original_run_id"] == 51881813141
    assert canonical["first_official_replays"] == 13
    assert canonical["full_source_audits"] == 20 and canonical["explicit_arguments"] == 373
    return {
        "schema": AFTER_SCHEMA,
        "status": "FOUR_ORIGINAL_BUILDS_PRESERVED_THIRTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": os.environ["GITHUB_SHA"],
        "current_manifest": c.record(context["manifest_raw"]),
        "current_accepted_intake": c.record(context["intake_raw"]),
        "original_zip_authentication": c.record(context["download_raw"]),
        "original_admission": receipt["admission"],
        "intake_receipt": c.record(receipt_raw),
        "canonical_report": c.record(report_raw), "canonical_log": c.record(log_raw),
        "canonical_completion": canonical, "preservation": canonical["preservation"],
        "original_compiled_modules": 4, "original_compiled_products_unchanged": 28,
        "accepted_products_unchanged": 266, "preserved_before_native_products": 294,
        "current_final_products": 357, "new_first_replays": 13,
        "unexpected_original_compilations": canonical["unexpected_original_compilations"],
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "full_imported_example_acceptance": "CURRENT_FINAL_CHECKER_STILL_REQUIRED",
    }

def validate_resume(root, tmp, after=False, current_core=None):
    """Read-only current snapshot/receipt authentication for the final checker."""
    context = load_context(root, tmp, current_core)
    receipt, raw = validate_restore_receipt(context)
    c, a, v = context["current"], context["admission"], context["validated"]
    if not after:
        before = a.validate_compiled194_preservation(
            context["root"], v, receipt["snapshot"], context["old"], c, after=False)
        assert before == receipt["before"]
        return {"intake": receipt, "before": before}
    expected = completion_result(context, receipt, raw)
    after_raw = c.regular_bytes(context["tmp"], RUNTIME + "-compiled-prefix-after.json")
    final = c.parse_json(after_raw, "Current four-compile continuation after receipt")
    assert final == expected
    return {"intake": receipt, "after": final,
            "intake_receipt": c.record(raw), "after_receipt": c.record(after_raw),
            "original194": v["receipt"],
            "download_receipt": c.record(context["download_raw"])}

def main():
    assert len(sys.argv) == 2 and sys.argv[1] in ("restore", "after")
    mode = sys.argv[1]
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    context = load_context(root, tmp)
    c, old, a, v = (context[name] for name in ("current", "old", "admission", "validated"))
    receipt_path = tmp / (RUNTIME + "-compiled-prefix-intake.json")
    after_path = tmp / (RUNTIME + "-compiled-prefix-after.json")
    assert not after_path.exists() and not after_path.is_symlink()
    if mode == "restore":
        assert not receipt_path.exists() and not receipt_path.is_symlink()
        plan = a.validate_compiled194_copy_plan(
            root, v, context["intake"], context["manifest"], old, c)
        assert plan["status"] == "EXACT28_COPY_PLAN_READY_NO_FILES_WRITTEN"
        assert len(plan["files"]) == 28
        assert plan["ledger_write_permitted"] is plan["source_write_permitted"] is False
        assert plan["first_replays_pending"] == a.SPEC["modules"]
        assert set(plan["files"]) == set(a.SPEC["selected_product_paths"])
        assert not (set(plan["files"]) & set(a.SPEC["rejected_partial_product_paths"]))
        for name, raw in plan["files"].items():
            assert name != old.LEDGER
            old.install_exact(root, name, raw)
        snapshot = a.snapshot_compiled194_preservation(
            root, v, context["intake"], context["manifest"], old, c)
        before = a.validate_compiled194_preservation(root, v, snapshot, old, c, after=False)
        receipt = {
            "schema": INTAKE_SCHEMA, "status": INTAKE_STATUS,
            "source_commit": os.environ["GITHUB_SHA"],
            "current_manifest": c.record(context["manifest_raw"]),
            "current_accepted_intake": c.record(context["intake_raw"]),
            "original_zip_authentication": c.record(context["download_raw"]),
            "immutable_helpers": dict(PINS), "admission": v["receipt"],
            "copy_plan_records": plan["records"],
            "original_pending_module_keys": plan["original_pending_module_keys"],
            "snapshot": snapshot, "before": before, "copied_products": 28,
            "compiler_invocations": 0, "kernel_replay_invocations": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
        }
        c.write_receipt(receipt_path, receipt)
        assert c.parse_json(c.regular_bytes(tmp, receipt_path.name), "Written admission receipt") == receipt
        print(json.dumps({"status": INTAKE_STATUS, "reused_compiled_modules": 4,
                          "copied_products": 28, "accepted_products_preserved": 266,
                          "remaining_source_builds": 9, "FIRST_replays_pending": 13,
                          "full_source_audits_pending": 20}, sort_keys=True))
        return
    receipt, raw = validate_restore_receipt(context)
    final = completion_result(context, receipt, raw)
    c.write_receipt(after_path, final)
    assert c.parse_json(c.regular_bytes(tmp, after_path.name), "Written preservation receipt") == final
    print(json.dumps({"status": final["status"], "preserved_before_native_products": 294,
                      "current_final_products": 357, "new_FIRST_replays": 13,
                      "original_compilations_repeated": 0}, sort_keys=True))

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        failure = {
            "schema": "p196-original194-four-compiled-continuation-failure-v1",
            "status": "FAILED_CLOSED", "source_commit": os.environ.get("GITHUB_SHA"),
            "mode": sys.argv[1] if len(sys.argv) > 1 else None,
            "failure": {"type": type(error).__name__, "message": str(error)},
        }
        path = Path(os.environ["RUNNER_TEMP"]) / (RUNTIME + "-compiled-prefix-failure.json")
        assert not path.is_symlink()
        path.write_text(json.dumps(failure, indent=2) + "\n")
        raise
