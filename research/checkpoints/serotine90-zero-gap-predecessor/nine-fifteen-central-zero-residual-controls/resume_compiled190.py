#!/usr/bin/env python3
"""Reuse six original compiled objects; preserve all seven pending FIRST replays."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/nine-fifteen-central-zero-residual-controls"
RUNTIME = "serotine90-nine-fifteen-central-zero-residual-controls"
PINS = {
    "restore_inputs.py": "fa80ab79577439642e00b156415b3e2e30e7a6eb",
    "original190/restore_inputs.py": "a4ba5e14a2b01ba2912f7850bd3df2de289f53a1",
    "admit_compiled190.py": "fd802982eafd999de566ccde96ff66e29f2b0c1c",
}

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

def main():
    assert len(sys.argv) == 2 and sys.argv[1] in ("restore", "after")
    mode = sys.argv[1]
    root = Path.cwd().resolve(strict=True)
    packet = root / PACKET
    tmp = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    assert os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
    assert str(tmp).startswith("/home/runner/work/") and str(root).startswith("/home/runner/work/")
    current = load_exact(packet, "restore_inputs.py", "current_seven_restore")
    old = load_exact(packet, "original190/restore_inputs.py", "original190_immutable_restore")
    admission = load_exact(packet, "admit_compiled190.py", "original190_compiled_admission")
    current.require_application_target_pins()
    manifest_raw = current.regular_bytes(root, PACKET + "/candidate-inputs.json")
    manifest = current.parse_json(manifest_raw, "Current exact manifest")
    assert manifest == current.expected_manifest(current.git_blob((packet / "restore_inputs.py").read_bytes()),
                                                 manifest["base_commit"])
    assert manifest["expected_fresh_modules"] == manifest["expected_fresh_replays"] == 7
    assert manifest["expected_audited_endpoints"] == 9
    intake_raw = current.regular_bytes(tmp, RUNTIME + "-intake.json")
    intake = current.parse_json(intake_raw, "Current accepted34 restoration")
    assert intake["carrier_commit"] == os.environ["GITHUB_SHA"]
    original_directory = tmp / (RUNTIME + "-compiled190-donor")
    bundle = admission.read_compiled190_original(original_directory, root, old)
    parser = old.load_pinned_parser(root)
    validated = admission.validate_compiled190_original(bundle, parser, old)
    receipt_path = tmp / (RUNTIME + "-compiled-prefix-intake.json")
    after_path = tmp / (RUNTIME + "-compiled-prefix-after.json")
    assert not after_path.exists() and not after_path.is_symlink()
    if mode == "restore":
        assert not receipt_path.exists() and not receipt_path.is_symlink()
        plan = admission.validate_compiled190_copy_plan(root, validated, intake, manifest, old)
        assert plan["status"] == "EXACT42_COPY_PLAN_READY_NO_FILES_WRITTEN"
        assert len(plan["files"]) == 42 and plan["ledger_write_permitted"] is False
        for name, raw in plan["files"].items():
            assert name != old.LEDGER
            old.install_exact(root, name, raw)
        snapshot = admission.snapshot_compiled190_preservation(root, validated, intake, manifest, old)
        before = admission.validate_compiled190_preservation(root, validated, snapshot, old, after=False)
        receipt = {
            "schema": "p196-original190-six-compiled-continuation-intake-v1",
            "status": "SIX_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_SEVEN_FIRST_REPLAYS_PENDING",
            "source_commit": os.environ["GITHUB_SHA"],
            "current_manifest": current.record(manifest_raw),
            "current_accepted_intake": current.record(intake_raw),
            "immutable_helpers": dict(PINS),
            "admission": validated["receipt"],
            "copy_plan_records": plan["records"],
            "snapshot": snapshot,
            "before": before,
            "copied_products": 42,
            "compiler_invocations": 0, "kernel_replay_invocations": 0,
            "ledger_entries_synthesized": 0,
        }
        current.write_receipt(receipt_path, receipt)
        print(json.dumps({"status": receipt["status"], "reused_compiled_modules": 6,
                          "copied_products": 42, "accepted_products_preserved": 238,
                          "geometry_compilations_pending": 1, "FIRST_replays_pending": 7,
                          "full_audits_pending": 9}, sort_keys=True))
        return
    raw = current.regular_bytes(tmp, receipt_path.name)
    receipt = current.parse_json(raw, "Original six-copy receipt")
    assert receipt["schema"] == "p196-original190-six-compiled-continuation-intake-v1"
    assert receipt["status"] == "SIX_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_SEVEN_FIRST_REPLAYS_PENDING"
    assert receipt["source_commit"] == os.environ["GITHUB_SHA"]
    assert receipt["current_manifest"] == current.record(manifest_raw)
    assert receipt["current_accepted_intake"] == current.record(intake_raw)
    assert receipt["immutable_helpers"] == PINS
    assert receipt["admission"] == validated["receipt"]
    assert receipt["copy_plan_records"] == validated["receipt"]["original_product_records"]
    assert receipt["copied_products"] == 42
    assert receipt["compiler_invocations"] == receipt["kernel_replay_invocations"] == 0
    assert receipt["ledger_entries_synthesized"] == 0
    after = admission.validate_compiled190_preservation(
        root, validated, receipt["snapshot"], old, after=True)
    report_raw = current.regular_bytes(tmp, RUNTIME + "-verification.json")
    report = current.parse_json(report_raw, "Current canonical first replay report")
    current.validate_report(report, os.environ["GITHUB_SHA"])
    assert report["mode"] == "changed" and report["base"] == manifest["base_commit"]
    assert report["requested_build_modules"] == sorted(current.APPLICATION_MODULES)
    replay = report["phases"]["kernel_replay"]
    assert replay["module_count"] == replay["requested_replay_count"] == 7
    assert replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
    assert replay["accepted_module_keys"] == after["final_new_module_keys"]
    assert report["requested_audit_projects"] == [current.APPLICATION_PROJECT]
    assert report["phases"]["axioms"]["endpoint_entries_checked"] == 9
    log_raw = current.regular_bytes(tmp, RUNTIME + "-verification.log")
    log = log_raw.decode("utf-8")
    unexpected = [
        line for line in log.splitlines()
        if any(re.search(r"(?<![A-Za-z0-9_.])" + re.escape(module) + r"(?![A-Za-z0-9_.])", line)
               for module in admission.SPEC["selected_modules"])
        and any(word in line for word in ("Built ", "Rebuilt ", "Building ", "Compiling "))
    ]
    assert not unexpected, ("A reused original compiled module was rebuilt", unexpected)
    final = {
        "schema": "p196-original190-six-compiled-continuation-after-v1",
        "status": "ORIGINAL_SIX_COMPILES_PRESERVED_SEVEN_FIRST_REPLAYS_PASSED",
        "source_commit": os.environ["GITHUB_SHA"],
        "original_admission": receipt["admission"],
        "intake_receipt": current.record(raw),
        "canonical_report": current.record(report_raw),
        "canonical_log": current.record(log_raw),
        "preservation": after,
        "original_compiled_modules": 6,
        "original_compiled_products_unchanged": 42,
        "accepted_products_unchanged": 238,
        "new_first_replays": 7,
        "unexpected_original_compilations": unexpected,
        "geometry_source_git_blob": admission.SPEC["repaired_geometry_blob"],
        "full_imported_example_acceptance": "CURRENT_CANONICAL_CHECKER_STILL_REQUIRED",
    }
    current.write_receipt(after_path, final)
    print(json.dumps({"status": final["status"], "preserved_products": 280,
                      "new_FIRST_replays": 7, "original_compilations_repeated": 0}, sort_keys=True))

if __name__ == "__main__":
    main()
