#!/usr/bin/env python3
"""One live prepare/restore/admit operation; later read-only exact301/357 checks."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
PACKET = "research/checkpoints/serotine90-zero-gap-predecessor/thirteen-post220-streamed"
RUNTIME = "serotine90-thirteen-post220-streamed"
PINS = {
    "restore_inputs.py": "38d27a0885648fce40321b272f0ea455940fabb7",
    "admit_compiled220.py": "ea0cb38fa5fb7f0e71084420023db4c2bba90a7d",
    "fetch_original237.py": "d08d35280226469d3c9521a3201e8fee79262ebc",
    "original237-carrier-spec.json": "49d3fab4d1ba05585001ff1406880c9d733d6cfc",
    "streamed_build.py": "182eed4f2074b0cc81ffab4bcbd9a8c8957428b7"
}

def load_exact(packet, filename, label):
    path = packet / filename
    assert path.is_file() and not path.is_symlink(), filename
    raw = path.read_bytes()
    assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == PINS[filename], filename
    loader = importlib.util.spec_from_file_location("post220_" + label, path)
    assert loader is not None and loader.loader is not None
    result = importlib.util.module_from_spec(loader)
    loader.loader.exec_module(result)
    assert result.__name__ != "__main__"
    return result

def current_context(root, temporary, current_core=None):
    root, temporary = Path(root).resolve(strict=True), Path(temporary).resolve(strict=True)
    assert os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted" and os.environ.get("RUNNER_OS") == "Linux"
    assert str(root).startswith("/home/runner/work/") and str(temporary).startswith("/home/runner/work/")
    packet = root / PACKET
    c = current_core or load_exact(packet, "restore_inputs.py", "current_restore")
    assert Path(c.__file__).resolve(strict=True) == packet / "restore_inputs.py"
    assert c.git_blob(c.regular_bytes(packet, "restore_inputs.py")) == PINS["restore_inputs.py"]
    a = load_exact(packet, "admit_compiled220.py", "current_admission")
    a.require_current(c)
    for name, pin in PINS.items():
        assert c.git_blob(c.regular_bytes(packet, name)) == pin, name
    manifest_raw = c.regular_bytes(packet, "candidate-inputs.json")
    manifest = c.parse_json(manifest_raw, "Current exact13 manifest")
    assert manifest == c.expected_manifest(PINS["restore_inputs.py"], manifest["base_commit"])
    assert isinstance(manifest["base_commit"], str) and re.fullmatch(r"[0-9a-f]{40}", manifest["base_commit"])
    stream_raw = c.regular_bytes(packet, "streamed-build-spec.json")
    stream = c.parse_json(stream_raw, "Bound exact streamed build specification")
    assert stream["base_commit"] == manifest["base_commit"] and stream["controller_integration_complete"] is True
    unbound = dict(stream)
    unbound["base_commit"] = None
    assert c.git_blob((json.dumps(unbound, indent=2) + "\n").encode()) == a.SPEC["stream_spec_unbound_git_blob"]
    assert stream["sources"] == a.SPEC["sources"]
    assert stream["retained_product_sets"] == a.SPEC["retained_product_sets"]
    assert stream["pending_modules"] == a.SPEC["pending_modules"]
    assert stream["original_ledger"] == a.SPEC["original_ledger"]
    assert stream["resources"] == a.SPEC["resources"]
    assert len(stream["retained_product_sets"]) == 5 and len(stream["pending_modules"]) == 8
    return root, temporary, c, a, manifest, manifest_raw

def prepare_restore_admit(root, temporary):
    root, temporary, c, a, manifest, manifest_raw = current_context(root, temporary)
    receipt_path = temporary / (RUNTIME + "-compiled-prefix-intake.json")
    after_path = temporary / (RUNTIME + "-compiled-prefix-after.json")
    progress_path = temporary / (RUNTIME + "-compiled-prefix-progress.json")
    failure_path = temporary / (RUNTIME + "-compiled-prefix-failure.json")
    assert all(not p.exists() and not p.is_symlink() for p in
               (receipt_path, after_path, progress_path, failure_path, temporary / (RUNTIME + "-intake.json")))
    progress = {"schema": "p196-post220-five-compiled-copy-progress-v1", "status": "AUTHENTICATING_ORIGINALS",
                "source_commit": os.environ["GITHUB_SHA"], "original237_run_id": 51934057440,
                "original233_run_id": 51928242777, "original226_run_id": 51921126532,
                "original220_run_id": 51911546745, "expected_products": 35,
                "copied_paths": [], "acceptance_claimed": False}
    c.write_receipt(progress_path, progress)
    try:
        # This is the sole complete historical validation invocation.
        live = a.authenticate_original237(root, temporary, c)
        assert live["live_context_token"] is c._LIVE_CONTEXT_TOKEN
        progress["status"] = "ALL_HISTORICAL_INPUTS_AUTHENTICATED_RESTORING266"
        c.write_receipt(progress_path, progress)
        c.main(live)
        assert live["current_intake"]["status"] == c.APPLICATION_SUCCESS
        assert c.regular_bytes(root, c.LEDGER) == live["ledger_raw"]
        assert set(live["selected_products"]) == set(a.PRODUCT_PINS)
        assert len(live["selected_products"]) == 35
        for name in live["selected_products"]:
            assert name != c.LEDGER
            assert not c.safe_path(root, name).exists() and not c.safe_path(root, name).is_symlink()
        progress["status"] = "COPYING35_ORIGINAL_COMPILED_PRODUCTS_NO_ACCEPTANCE"
        c.write_receipt(progress_path, progress)
        for name, raw in live["selected_products"].items():
            c.install_exact(root, name, raw)
            progress["copied_paths"].append(name)
            c.write_receipt(progress_path, progress)
        snapshot = a.snapshot_current301(root, c, live, manifest, manifest_raw)
        before_context = {"current": c, "root": root, "snapshot": snapshot,
                          "intake": live["current_intake"], "prior": live["receipt"],
                          "manifest": manifest, "manifest_raw": manifest_raw,
                          "ledger": live["ledger"], "ledger_raw": live["ledger_raw"]}
        before = a.validate_current_preservation(before_context, after=False)
        progress["status"] = "EXACT35_COPY_AND301_SNAPSHOT_COMPLETE"
        c.write_receipt(progress_path, progress)
        receipt = {
            "schema": "p196-post220-five-compiled-continuation-intake-v1",
            "status": "FIVE_ORIGINAL_COMPILED_SETS_INSTALLED_ALL_THIRTEEN_FIRST_REPLAYS_PENDING",
            "source_commit": os.environ["GITHUB_SHA"], "immutable_helpers": PINS,
            "current_manifest": c.record(manifest_raw),
            "current_accepted_intake": c.record(live["current_intake_raw"]),
            "original_zip_authentication": c.record(live["download_raw"]),
            "admission": live["receipt"],
            "copy_progress": c.record(c.regular_bytes(temporary, progress_path.name)),
            "copy_plan_records": live["receipt"]["original_product_records"],
            "original_pending_module_keys": live["receipt"]["original_pending_module_keys"],
            "snapshot": snapshot, "before": before, "copied_products": 35,
            "compiler_invocations": 0, "kernel_replay_invocations": 0,
            "ledger_entries_synthesized": 0, "source_overwrites": 0,
        }
        c.write_receipt(receipt_path, receipt)
        assert c.parse_json(c.regular_bytes(temporary, receipt_path.name), "Written301 receipt") == receipt
        print(json.dumps({"status": receipt["status"], "accepted_products": 266,
                          "reused_compiled_products": 35, "real_before_products": 301,
                          "remaining_builds": 8, "FIRST_replays_pending": 13,
                          "full_audits_pending": 20, "explicit_arguments": 373}, sort_keys=True))
    except BaseException as error:
        failed_at = progress["status"]
        progress["status"] = "FAILED_CLOSED_NO_ACCEPTANCE"
        progress["failure"] = {"type": type(error).__name__, "message": str(error), "failed_at": failed_at}
        c.write_receipt(progress_path, progress)
        c.write_receipt(failure_path, {
            "schema": "p196-post220-prepare-failure-v1", "status": "FAILED_CLOSED_NO_ACCEPTANCE",
            "source_commit": os.environ["GITHUB_SHA"], "failure": progress["failure"],
            "copied_product_paths": progress["copied_paths"], "acceptance_claimed": False,
            "original233_archive_reacquisitions": 0, "original226_archive_reacquisitions": 0})
        raise

def completion_result(context, current, admission):
    c, a = current, admission
    canonical = a.validate_streamed_completion(context)
    return {
        "schema": "p196-post220-five-compiled-continuation-after-v1",
        "status": "FIVE_ORIGINAL_BUILDS_PRESERVED_THIRTEEN_FIRST_REPLAYS_PASSED",
        "source_commit": os.environ["GITHUB_SHA"],
        "current_manifest": c.record(context["manifest_raw"]),
        "current_accepted_intake": c.record(context["intake_raw"]),
        "original_zip_authentication": c.record(context["download_raw"]),
        "intake_receipt": c.record(context["receipt_raw"]),
        "original_admission": context["prior"],
        "canonical_completion": canonical, "preservation": canonical["preservation"],
        "original_compiled_modules": 5, "original_compiled_products_unchanged": 35,
        "accepted_products_unchanged": 266, "preserved_before_native_products": 301,
        "current_final_products": 357, "new_first_replays": 13,
        "unexpected_original_compilations": canonical["unexpected_original_compilations"],
        "source_overwrites": 0, "ledger_entries_synthesized": 0,
        "full_imported_example_acceptance": "CURRENT_FINAL_CHECKER_STILL_REQUIRED",
    }

def validate_resume(root, temporary, after=False, current_core=None):
    """No installation and no historical validator rerun; remeasure actual current data."""
    root, temporary, c, a, manifest, manifest_raw = current_context(root, temporary, current_core)
    context = a.read_completed_intake(root, temporary, c)
    assert context["receipt"]["immutable_helpers"] == PINS
    expected_before = dict(context)
    if not after:
        before = a.validate_current_preservation(expected_before, after=False)
        assert before == context["receipt"]["before"]
        return {"intake": context["receipt"], "before": before}
    expected = completion_result(context, c, a)
    raw = c.regular_bytes(temporary, RUNTIME + "-compiled-prefix-after.json")
    actual = c.parse_json(raw, "Current301/357 after receipt")
    assert actual == expected
    assert c.regular_bytes(temporary, RUNTIME + "-verification.json") == c.regular_bytes(temporary / RUNTIME, "canonical-verification.json")
    assert c.regular_bytes(temporary, RUNTIME + "-verification.log") == c.regular_bytes(temporary / RUNTIME, "09.log")
    return {"intake": context["receipt"], "after": actual,
            "intake_receipt": c.record(context["receipt_raw"]), "after_receipt": c.record(raw),
            "original194": context["prior"]["original194"],
            "original213": context["prior"]["original213"],
            "original220": context["prior"], "historical_intake": context["historical_intake"],
            "download_receipt": c.record(context["download_raw"])}

def main():
    assert len(sys.argv) == 2 and sys.argv[1] in ("prepare_restore_admit", "after")
    root = Path.cwd().resolve(strict=True)
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    if sys.argv[1] == "prepare_restore_admit":
        prepare_restore_admit(root, temporary)
        return
    root, temporary, c, a, manifest, manifest_raw = current_context(root, temporary)
    path = temporary / (RUNTIME + "-compiled-prefix-after.json")
    assert not path.exists() and not path.is_symlink()
    context = a.read_completed_intake(root, temporary, c)
    assert context["receipt"]["immutable_helpers"] == PINS
    result = completion_result(context, c, a)
    for source_name, destination_name in (("canonical-verification.json", RUNTIME + "-verification.json"),
                                          ("09.log", RUNTIME + "-verification.log")):
        raw = c.regular_bytes(temporary / RUNTIME, source_name)
        destination = temporary / destination_name
        assert not destination.exists() and not destination.is_symlink()
        with destination.open("xb") as output:
            output.write(raw)
        assert c.regular_bytes(temporary, destination_name) == raw
    c.write_receipt(path, result)
    assert c.parse_json(c.regular_bytes(temporary, path.name), "Written final receipt") == result
    print(json.dumps({"status": result["status"], "preserved_before_products": 301,
                      "final_products": 357, "new_FIRST_replays": 13,
                      "reused_products_unchanged": 35}, sort_keys=True))

if __name__ == "__main__":
    main()
