#!/usr/bin/env python3
"""Prepare/admit original77 products, then require eighteen FIRST replays and29 full audits."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys
sys.dont_write_bytecode = True

PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/ten-five-nine-nine-eighteen-source-incoming-refinement"
RUNTIME = "serotine90-ten-five-nine-nine-eighteen-source-incoming-refinement"
PINS = {
    "restore_inputs.py": "c45f102b76910c1f090bbfe1fc8bbd1bc7026ddf",
    "admit_compiled223.py": "d3bff2e0cbbc0529031baf05108c1d4f52c07c8c",
    "target_constants.py": "3fb33afcb1284ce86336a11ee69f8db337ae6213"
}

PREPARE_SCHEMA = "p196-original235-eleven-compiled-preparation-v1"
INTAKE_SCHEMA = "p196-original235-eleven-compiled-continuation-intake-v1"
AFTER_SCHEMA = "p196-original235-eleven-compiled-continuation-after-v1"

def load_exact(packet, name, module_name):
    path = packet / name
    assert path.is_file() and not path.is_symlink(), name
    raw = path.read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    assert blob == PINS[name], ("Immutable continuation helper changed", name)
    loader = importlib.util.spec_from_file_location(module_name, path)
    assert loader is not None and loader.loader is not None
    module = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(module)
    return module

def load_context(root, tmp, require_intake=True, current_core=None, after_native=False):
    root, tmp = Path(root).resolve(strict=True), Path(tmp).resolve(strict=True)
    assert os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
    assert os.environ.get("RUNNER_OS") == "Linux"
    assert str(tmp).startswith("/home/runner/work/") and str(root).startswith("/home/runner/work/")
    packet = root / PACKET
    current = current_core or load_exact(packet, "restore_inputs.py", "current_original235_continuation")
    assert Path(current.__file__).resolve(strict=True) == packet / "restore_inputs.py"
    assert current.git_blob(current.regular_bytes(packet, "restore_inputs.py")) == PINS["restore_inputs.py"]
    assert current.git_blob(current.regular_bytes(packet, "target_constants.py")) == PINS["target_constants.py"]
    admission = load_exact(packet, "admit_compiled223.py", "exact_original235_pending_admission")
    admission.require_bound_admission()
    assert admission.SPEC["packet"] == PACKET and admission.SPEC["runtime"] == RUNTIME
    current.require_application_target_pins()
    manifest_raw = current.regular_bytes(packet, "candidate-inputs.json")
    manifest = current.parse_json(manifest_raw, "Current exact original235 continuation manifest")
    assert manifest == current.expected_manifest(PINS["restore_inputs.py"], manifest["base_commit"])
    assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
    assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 18
    assert manifest["expected_audited_endpoints"] == 29
    assert sum(manifest["audit_explicit_argument_counts"].values()) == 321
    reader = admission.load_reader_authority(root)
    carrier = tmp / admission.SPEC["future_carrier"]["directory_name"]
    bundle = admission.read_future_carrier(carrier, root, reader)
    old = admission.load_original235_core(bundle)
    admission.require_current_core(current, old)
    validated = admission.validate_original235(bundle, old)
    assert validated["receipt"]["original235"]["source_commit"] != os.environ["GITHUB_SHA"]
    context = {"root": root, "tmp": tmp, "current": current, "admission": admission,
               "reader": reader, "old": old, "validated": validated,
               "manifest": manifest, "manifest_raw": manifest_raw,
               "pinned_admission_git_blob": PINS["admit_compiled223.py"]}
    if require_intake:
        raw = current.regular_bytes(tmp, RUNTIME + "-intake.json")
        intake = current.parse_json(raw, "Current exact315 accepted-input restoration")
        admission.check_current_restore(root, validated, intake, manifest, old, current,
                                        after_native=after_native)
        context.update({"intake": intake, "intake_raw": raw})
    return context

def expected_preparation(context):
    c, a, v = context["current"], context["admission"], context["validated"]
    bundle = v["bundle"]
    return {
        "schema": PREPARE_SCHEMA,
        "status": "EXACT_ORIGINAL235_AND_NESTED_AUTHORITIES_AUTHENTICATED",
        "source_commit": os.environ["GITHUB_SHA"],
        "current_manifest": c.record(context["manifest_raw"]),
        "immutable_helpers": dict(PINS),
        "future_carrier": a.SPEC["future_carrier"],
        "future_binding": c.record(bundle["carrier_raw_binding"]),
        "original235_binding": v["receipt"]["original235_binding"],
        "original231_binding": v["receipt"]["original231_binding"],
        "original223_binding": v["receipt"]["original223_binding"],
        "original218_binding": v["receipt"]["original218_binding"],
        "original215_binding": v["receipt"]["original215_binding"],
        "original211_binding": v["receipt"]["original211_binding"],
        "original208_binding": v["receipt"]["original208_binding"],
        "carrier_directory": str(bundle["carrier"]),
        "original235_directory": str(bundle["directory"]),
        "original231_directory": str(bundle["inner231"]),
        "original223_directory": str(bundle["inner223"]),
        "original218_directory": str(bundle["inner218"]),
        "original215_directory": str(bundle["inner215"]),
        "original211_directory": str(bundle["inner211"]),
        "logical208_directory": str(bundle["inner208"]),
        "logical208_view": a.SPEC["future_carrier"]["original208_view"],
        "original_admission": v["receipt"],
        "accepted_modules": 45, "accepted_products": 315,
        "compiled_pending_modules": 11, "compiled_pending_products": 77,
        "first_replays_pending": 18, "full_source_audits_pending": 29,
        "archive_acquisitions_by_helper": 0, "archive_zip_hash_checked_by_helper": False,
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "compiler_invocations": 0, "kernel_replay_invocations": 0,
    }

def validate_preparation(context):
    c = context["current"]
    raw = c.regular_bytes(context["tmp"], RUNTIME + "-compiled-prefix-preparation.json")
    receipt = c.parse_json(raw, "Current exact future-carrier preparation")
    assert receipt == expected_preparation(context)
    return receipt, raw

def validate_restore_receipt(context):
    c, v = context["current"], context["validated"]
    preparation, preparation_raw = validate_preparation(context)
    raw = c.regular_bytes(context["tmp"], RUNTIME + "-compiled-prefix-intake.json")
    receipt = c.parse_json(raw, "Current original77 installation receipt")
    assert receipt["schema"] == INTAKE_SCHEMA
    assert receipt["status"] == "ELEVEN_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_EIGHTEEN_FIRST_REPLAYS_PENDING"
    assert receipt["source_commit"] == os.environ["GITHUB_SHA"]
    assert receipt["current_manifest"] == c.record(context["manifest_raw"])
    assert receipt["current_accepted_intake"] == c.record(context["intake_raw"])
    assert receipt["preparation_receipt"] == c.record(preparation_raw)
    assert receipt["immutable_helpers"] == PINS
    assert receipt["admission"] == v["receipt"]
    assert receipt["copy_plan_records"] == v["receipt"]["original_product_records"]
    assert receipt["original_pending_module_keys"] == v["receipt"]["original_pending_module_keys"]
    assert receipt["copied_products"] == 77
    assert receipt["compiler_invocations"] == receipt["kernel_replay_invocations"] == 0
    assert receipt["ledger_entries_synthesized"] == receipt["source_overwrites"] == 0
    snapshot = receipt["snapshot"]
    assert snapshot["current_source_commit"] == os.environ["GITHUB_SHA"]
    assert snapshot["current_base_commit"] == context["manifest"]["base_commit"]
    assert snapshot["accepted_product_fingerprints"] == context["intake"]["installed_dependency_fingerprints"]
    assert receipt["before"] == {
        "status": "ORIGINAL392_PRESERVATION_PASSED_BEFORE",
        "preserved_accepted_products": 315, "preserved_compiled_pending_products": 77,
        "original_pending_module_keys": v["receipt"]["original_pending_module_keys"],
        "final_new_module_keys": {}, "final_product_records": {},
        "genuine_baseline_ledger": c.record(v["ledger_raw"]),
        "current_ledger": c.record(v["ledger_raw"]),
        "first_replay_and_full_audit_acceptance": "CURRENT_CANONICAL_AND_FULL_IMPORTED_AUDITS_REQUIRED",
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
    }
    return receipt, raw


def completion_result(context, receipt, receipt_raw):
    c, a, v = context["current"], context["admission"], context["validated"]
    report_raw = c.regular_bytes(context["tmp"], RUNTIME + "-verification.json")
    report = c.parse_json(report_raw, "Current canonical original235 continuation")
    log_raw = c.regular_bytes(context["tmp"], RUNTIME + "-verification.log")
    canonical = a.validate_canonical_completion(
        context["root"], v, receipt["snapshot"], context["manifest"],
        report, log_raw.decode("utf-8"), context["old"], c)
    assert canonical["first_official_replays"] == 18
    assert canonical["full_source_audits"] == 29 and canonical["explicit_arguments"] == 321
    return {
        "schema": AFTER_SCHEMA,
        "status": "ELEVEN_ORIGINAL_BUILDS_PRESERVED_EIGHTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": os.environ["GITHUB_SHA"],
        "current_manifest": c.record(context["manifest_raw"]),
        "current_accepted_intake": c.record(context["intake_raw"]),
        "original_admission": receipt["admission"],
        "intake_receipt": c.record(receipt_raw),
        "canonical_report": c.record(report_raw), "canonical_log": c.record(log_raw),
        "canonical_completion": canonical, "preservation": canonical["preservation"],
        "original_compiled_modules": 11, "original_compiled_products_unchanged": 77,
        "accepted_products_unchanged": 315, "preserved_before_native_products": 392,
        "current_final_products": 441, "new_first_replays": 18,
        "unexpected_original_compilations": canonical["unexpected_original_compilations"],
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "full_imported_example_acceptance": "CURRENT_FINAL_CHECKER_STILL_REQUIRED",
    }

def validate_resume(root, tmp, after=False, current_core=None):
    context = load_context(root, tmp, current_core=current_core, after_native=after)
    receipt, raw = validate_restore_receipt(context)
    c, a, v = context["current"], context["admission"], context["validated"]
    if not after:
        before = a.validate_preservation(
            context["root"], v, receipt["snapshot"], context["old"], c, after=False)
        assert before == receipt["before"]
        return {"intake": receipt, "before": before}
    expected = completion_result(context, receipt, raw)
    after_raw = c.regular_bytes(context["tmp"], RUNTIME + "-compiled-prefix-after.json")
    final = c.parse_json(after_raw, "Current original77 preservation after receipt")
    assert final == expected
    return {"intake": receipt, "after": final,
            "intake_receipt": c.record(raw), "after_receipt": c.record(after_raw),
            "original235": v["receipt"],
            "logical_authority": {"directory": v["bundle"]["inner208"],
                                  "binding": v["bundle"]["inner208_binding"],
                                  "parent": v["parent"], "selected_originals": v["selected_old"]}}

def main():
    assert len(sys.argv) == 2 and sys.argv[1] in ("prepare", "admit", "after", "prepare_restore_admit")
    mode = sys.argv[1]
    root = Path.cwd().resolve(strict=True)
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    context = load_context(root, tmp,
                           require_intake=mode not in ("prepare", "prepare_restore_admit"),
                           after_native=mode == "after")
    c, old, a, v = (context[name] for name in ("current", "old", "admission", "validated"))
    prepare_path = tmp / (RUNTIME + "-compiled-prefix-preparation.json")
    receipt_path = tmp / (RUNTIME + "-compiled-prefix-intake.json")
    after_path = tmp / (RUNTIME + "-compiled-prefix-after.json")
    assert not after_path.exists() and not after_path.is_symlink()
    if mode in ("prepare", "prepare_restore_admit"):
        assert not prepare_path.exists() and not prepare_path.is_symlink()
        assert not receipt_path.exists() and not receipt_path.is_symlink()
        prepared = expected_preparation(context)
        c.write_receipt(prepare_path, prepared)
        assert c.parse_json(c.regular_bytes(tmp, prepare_path.name), "Written preparation") == prepared
        print(json.dumps({"status": prepared["status"], "pending_original_products": 77,
                          "accepted_products_pending_restore": 315,
                          "source_compilations": 0, "official_replays": 0}, sort_keys=True))
        if mode == "prepare":
            return
        # This pinned process retains the already authenticated raw objects and receipts.
        # No serialized validation cache or alternate authority is accepted.
        accepted_intake_path = tmp / (RUNTIME + "-intake.json")
        c.main([str(v["bundle"]["inner211"]), str(accepted_intake_path)],
               verified_context=context)
        accepted_intake_raw = c.regular_bytes(tmp, accepted_intake_path.name)
        accepted_intake = c.parse_json(accepted_intake_raw, "Current exact315 restoration")
        a.check_current_restore(root, v, accepted_intake, context["manifest"], old, c,
                                after_native=False)
        context.update({"intake": accepted_intake, "intake_raw": accepted_intake_raw})
    preparation, preparation_raw = validate_preparation(context)
    if mode in ("admit", "prepare_restore_admit"):
        assert not receipt_path.exists() and not receipt_path.is_symlink()
        plan = a.validate_copy_plan(root, v, context["intake"], context["manifest"], old, c)
        assert plan["status"] == "EXACT77_COPY_PLAN_READY_NO_FILES_WRITTEN"
        assert len(plan["files"]) == 77
        assert plan["ledger_write_permitted"] is plan["source_write_permitted"] is False
        assert plan["first_replays_pending"] == a.SPEC["modules"]
        for name, raw in plan["files"].items():
            assert name != old.LEDGER
            old.install_exact(root, name, raw)
        snapshot = a.snapshot_preservation(root, v, context["intake"], context["manifest"], old, c)
        before = a.validate_preservation(root, v, snapshot, old, c, after=False)
        receipt = {
            "schema": INTAKE_SCHEMA,
            "status": "ELEVEN_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_EIGHTEEN_FIRST_REPLAYS_PENDING",
            "source_commit": os.environ["GITHUB_SHA"],
            "current_manifest": c.record(context["manifest_raw"]),
            "current_accepted_intake": c.record(context["intake_raw"]),
            "preparation_receipt": c.record(preparation_raw),
            "immutable_helpers": dict(PINS), "admission": v["receipt"],
            "copy_plan_records": plan["records"],
            "original_pending_module_keys": plan["original_pending_module_keys"],
            "snapshot": snapshot, "before": before, "copied_products": 77,
            "compiler_invocations": 0, "kernel_replay_invocations": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
        }
        c.write_receipt(receipt_path, receipt)
        assert c.parse_json(c.regular_bytes(tmp, receipt_path.name), "Written original77 receipt") == receipt
        print(json.dumps({"status": receipt["status"], "reused_compiled_modules": 11,
                          "copied_products": 77, "accepted_products_preserved": 315,
                          "remaining_source_builds": 7, "FIRST_replays_pending": 18,
                          "full_source_audits_pending": 29}, sort_keys=True))
        return
    receipt, raw = validate_restore_receipt(context)
    final = completion_result(context, receipt, raw)
    c.write_receipt(after_path, final)
    assert c.parse_json(c.regular_bytes(tmp, after_path.name), "Written preservation receipt") == final
    print(json.dumps({"status": final["status"], "preserved_before_native_products": 392,
                      "current_final_products": 441, "new_FIRST_replays": 18,
                      "original_compilations_repeated": 0}, sort_keys=True))

if __name__ == "__main__":
    try:
        main()
    except BaseException as error:
        failure = {
            "schema": "p196-original235-eleven-compiled-continuation-failure-v1",
            "status": "FAILED_CLOSED", "source_commit": os.environ.get("GITHUB_SHA"),
            "mode": sys.argv[1] if len(sys.argv) > 1 else None,
            "failure": {"type": type(error).__name__, "message": str(error)},
        }
        path = Path(os.environ["RUNNER_TEMP"]) / (RUNTIME + "-compiled-prefix-failure.json")
        assert not path.is_symlink()
        path.write_text(json.dumps(failure, indent=2) + "\n")
        raise
