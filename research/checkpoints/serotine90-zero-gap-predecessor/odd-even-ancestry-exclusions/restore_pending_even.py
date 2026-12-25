#!/usr/bin/env python3
"""Restore only the original unaccepted Even products, then check their first-replay custody.

Usage: restore_pending_even.py restore FAILED_DONOR RECEIPT
       restore_pending_even.py check FAILED_DONOR RECEIPT

No compiler, checker, network request, source write, or ledger write occurs here.
The unchanged accepted-Foundation intake must run first. The unchanged main
result checker must also pass before the candidate can be accepted.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
ROOT = Path.cwd().resolve(strict=True)
PACKET = Path(__file__).resolve(strict=True).parent
SPEC = importlib.util.spec_from_file_location("pending_even_original_intake",
                                            PACKET / "restore_inputs.py")
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("Reviewed intake unavailable")
t = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(t)

ORIGINAL = {
    "source_commit": "4fabb7e018fbb2d62bfd2a1e2394dad10a66a56b",
    "run_id": 51782404112, "run_attempt": 1,
    "artifact_id": 17847590761,
    "artifact_name": "serotine90-odd-even-ancestry-exclusions-evidence-51782404112-1",
    "zip_bytes": 64135752,
    "zip_sha256": "a830de22e00767b2779a0c3d45698aa7b016b478e402a64dd96147dd504e311f",
}
BINDING_PIN = (173640, "4e867c2012eb0109b39dae10c2fd5569fc7443dbbea39a31de5b3c48634306dd")
BINDING_GIT = "19f8d22c6ac6192b5f591fa6158e6d960f3fd4d0"
LEDGER_PIN = (3166, "42918d461a28082ac46db2bce2a84d15d59d83da40d51d91124ada75b2ba1497")
EVEN_SOURCE = "25fafd5194feab2ba6af379010c430c5c16188fd"
FAILED_ODD_SOURCE = "0251e125cfc3f3ce34c1f70c93e7a07984e5451a"
ORIGINAL_MANIFEST = "9dcaacb5b6c910ecb8b2d155ca6891da2e3d602b"
ORIGINAL_WORKFLOW = "0b285ec947992003a32d70816c101d3271b48b01"
ORIGINAL_INTAKE_SOURCE = "77a1d3b897f5964396cd40f3d98d960deb5b9f52"
ORIGINAL_REGISTRY = "0200d403a4ec4da59829fe121df1ebe79f0df1f2"
READY = "EXACT_ORIGINAL_PENDING_EVEN_SEVEN_INSTALLED"
PRESERVED = "EXACT_ORIGINAL_PENDING_EVEN_SEVEN_PRESERVED"
TMP = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
RUNTIME = t.ODD_EVEN_RUNTIME


def current_context():
    t.require(PACKET.relative_to(ROOT).as_posix() == t.ODD_EVEN_PACKET, "Wrong packet")
    t.require_control_producer_acceptance_pins()
    t.require_odd_even_target_pins()
    raw = t.regular_bytes(PACKET, "candidate-inputs.json")
    m = t.parse_json(raw, "Current manifest")
    t.require(m["restorer_source_git_blob"] == t.git_blob(
        t.regular_bytes(PACKET, "restore_inputs.py")), "Current intake self-pin differs")
    t.require(re.fullmatch(r"[0-9a-f]{40}", m["base_commit"]) is not None, "Unbound base")
    t.require([r["module"] for r in m["targets"]] == t.ODD_EVEN_MODULES
              and m["endpoints"] == t.ODD_EVEN_AUDITS
              and m["expected_fresh_modules"] == m["expected_fresh_replays"] == 2
              and m["expected_audited_endpoints"] == 2, "Different target scope")
    t.require(t.ODD_EVEN_BLOBS[t.EVEN_MODULE] == EVEN_SOURCE
              and t.ODD_EVEN_BLOBS[t.ODD_MODULE] != FAILED_ODD_SOURCE,
              "This helper requires unchanged Even plus a changed reviewed Odd source")
    for row in m["targets"]:
        module = row["module"]
        source = t.regular_bytes(ROOT, row["source_path"])
        t.require(row["source_git_blob"] == t.ODD_EVEN_BLOBS[module]
                  == t.git_blob(source), "Current target source differs")
        t.require(t.regular_bytes(ROOT, row["source_checkpoint_path"]) == source,
                  "Current target checkpoint differs")
    intake_raw = t.regular_bytes(TMP, RUNTIME + "-intake.json")
    intake = t.parse_json(intake_raw, "Completed Foundation intake")
    t.require(intake["status"] == t.ODD_EVEN_SUCCESS
              and intake["carrier_commit"] == os.environ["GITHUB_SHA"]
              and intake["candidate_manifest"] == t.record(raw)
              and intake["candidate_base_commit"] == m["base_commit"],
              "The original Foundation intake must complete first")
    foundation = t.build_paths(t.FOUNDATION)
    t.require(len(foundation) == 7
              and set(intake["installed_original_files"]) == set(foundation) | {t.LEDGER}
              and set(intake["installed_dependency_fingerprints"]) == set(foundation),
              "Foundation receipt coverage differs")
    for name in foundation:
        t.require(t.installed_file_fingerprint(ROOT, name)
                  == intake["installed_dependency_fingerprints"][name],
                  "Original Foundation product changed: " + name)
    return m, raw, intake, intake_raw


def original_packet(donor, used):
    binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
    t.check_pin(binding_raw, BINDING_PIN, "Original failed-run binding")
    t.require(t.git_blob(binding_raw) == BINDING_GIT, "Original binding Git identity differs")
    b = t.parse_json(binding_raw, "Original failed-run binding")
    missing = set(t.build_paths(t.ODD_MODULE)) - {
        t.object_stem(t.ODD_MODULE) + ".ilean"}
    missing |= {RUNTIME + "-verification.json", RUNTIME + "-acceptance.json"}
    t.require(b["source_commit"] == ORIGINAL["source_commit"]
              and str(b["run_id"]) == str(ORIGINAL["run_id"])
              and str(b["run_attempt"]) == str(ORIGINAL["run_attempt"])
              and isinstance(b["files"], dict) and len(b["files"]) == 703
              and len(b["missing"]) == 8 and set(b["missing"]) == missing,
              "Wrong original failed-run scope")
    used["artifact-bindings.json"] = t.record(binding_raw)

    def read(name):
        t.require(name in b["files"] and name not in missing, "Unbound original input: " + name)
        data = t.regular_bytes(donor, name)
        t.check_record(data, b["files"][name], "Original bound input: " + name)
        used[name] = t.record(data)
        return data

    manifest_raw = read(t.ODD_EVEN_PACKET + "/candidate-inputs.json")
    original_manifest = t.parse_json(manifest_raw, "Original failed manifest")
    for name, pin in (
            (t.ODD_EVEN_PACKET + "/candidate-inputs.json", ORIGINAL_MANIFEST),
            (t.ODD_EVEN_WORKFLOW, ORIGINAL_WORKFLOW),
            (t.ODD_EVEN_PACKET + "/restore_inputs.py", ORIGINAL_INTAKE_SOURCE),
            ("lean/registry.d/" + t.ODD_EVEN_PROJECT + ".json", ORIGINAL_REGISTRY)):
        t.require(t.git_blob(read(name)) == pin, "Original control source differs: " + name)
    t.require([r["module"] for r in original_manifest["targets"]] == t.ODD_EVEN_MODULES
              and [r["source_git_blob"] for r in original_manifest["targets"]]
                  == [FAILED_ODD_SOURCE, EVEN_SOURCE]
              and original_manifest["restorer_source_git_blob"] == ORIGINAL_INTAKE_SOURCE,
              "Original failed target identities differ")
    source = read(t.source_path(t.EVEN_MODULE))
    t.require(t.git_blob(source) == EVEN_SOURCE
              and read(original_manifest["targets"][1]["source_checkpoint_path"]) == source,
              "Original Even source differs")
    old_intake = t.parse_json(read(RUNTIME + "-intake.json"), "Original failed-run intake")
    t.require(old_intake["status"] == t.ODD_EVEN_SUCCESS
              and old_intake["carrier_commit"] == ORIGINAL["source_commit"]
              and old_intake["candidate_manifest"] == t.record(manifest_raw)
              and old_intake["target_ledger_entry_absent"] is True,
              "Original failed intake differs")
    ledger_raw = read(t.LEDGER)
    t.check_pin(ledger_raw, LEDGER_PIN, "Original genuine3166 ledger")
    ledger = t.parse_json(ledger_raw, "Original ledger")
    t.require(all(module not in ledger for module in t.ODD_EVEN_MODULES),
              "An original fresh replay key already exists")
    for name in (RUNTIME + "-verification.json", RUNTIME + "-acceptance.json"):
        t.require(not t.safe_path(donor, name).exists(), "Unexpected original result file")
    read(RUNTIME + "-verification.log")
    products = {name: read(name) for name in t.build_paths(t.EVEN_MODULE)}
    t.require(len(products) == 7 and t.LEDGER not in products, "Only seven Even products permitted")
    return products, ledger_raw, old_intake, used


def main():
    t.require(len(sys.argv) == 4 and sys.argv[1] in ("restore", "check"),
              "Usage: restore_pending_even.py restore|check FAILED_DONOR RECEIPT")
    mode, donor_arg, receipt_arg = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    t.require(not donor_arg.is_symlink(), "Symlink donor rejected")
    donor = donor_arg.resolve(strict=True)
    t.require(donor.is_dir(), "Original extracted artifact directory required")
    receipt = receipt_arg.absolute()
    t.require(receipt.parent == TMP and receipt.name == RUNTIME + "-pending-even.json"
              and not receipt.is_symlink(), "Wrong pending receipt path")
    output = receipt if mode == "restore" else TMP / (RUNTIME + "-pending-even-postcheck.json")
    t.require(not output.exists() and not output.is_symlink(), "Output receipt already exists")
    state = {"schema": "serotine90-original-pending-even-seven-v1", "mode": mode,
             "status": "VALIDATING", "carrier_commit": os.environ["GITHUB_SHA"],
             "original_producer": ORIGINAL, "accepted_before_replay": False,
             "source_writes": 0, "ledger_writes": 0, "compiler_invocations": 0,
             "kernel_replay_invocations": 0, "new_acceptance_keys_synthesized": 0,
             "used_original_files": {}}
    t.write_receipt(output, state)
    try:
        m, manifest_raw, intake, intake_raw = current_context()
        products, ledger_raw, old_intake, used = original_packet(donor, state["used_original_files"])
        t.require(old_intake["installed_original_files"] == intake["installed_original_files"]
                  and old_intake["producer"] == intake["producer"],
                  "Failed-run Foundation authority differs from current accepted intake")
        originals = {name: t.record(data) for name, data in products.items()}
        stem = t.object_stem(t.EVEN_MODULE)
        pending_key = t.replay_key(products[stem + ".olean"], products[stem + ".trace"])
        identities = {"candidate_manifest": t.record(manifest_raw),
                      "foundation_intake": t.record(intake_raw),
                      "helper_git_blob": t.git_blob(Path(__file__).read_bytes()),
                      "original_binding": {"bytes": BINDING_PIN[0], "sha256": BINDING_PIN[1]},
                      "used_original_files": used, "original_product_identities": originals,
                      "pending_first_replay_key": pending_key, "even_source_git_blob": EVEN_SOURCE,
                      "original_live_ledger": t.record(ledger_raw)}
        state.update(identities)
        if mode == "restore":
            t.require(t.regular_bytes(ROOT, t.LEDGER) == ledger_raw, "Live ledger is not original")
            for name in products:
                t.require(not t.safe_path(ROOT, name).exists(), "Pending destination already exists")
            state["destinations_absent_before_copy"] = list(products)
            state["status"] = "ALL_ORIGINAL_PENDING_INPUTS_VALIDATED"
            t.write_receipt(output, state)
            for name, data in products.items():
                t.install_exact(ROOT, name, data)
            state["installed_pending_files"] = {
                name: t.installed_file_fingerprint(ROOT, name) for name in products}
            t.require(t.regular_bytes(ROOT, t.LEDGER) == ledger_raw, "Helper changed live ledger")
            current_context()
            state["status"] = READY
        else:
            before = t.parse_json(t.regular_bytes(TMP, receipt.name), "Pending installation receipt")
            t.require(before["status"] == READY
                      and before["carrier_commit"] == os.environ["GITHUB_SHA"]
                      and before["original_producer"] == ORIGINAL,
                      "Pending installation did not complete in this candidate")
            for name, value in identities.items():
                t.require(before[name] == value, "Pending receipt identity changed: " + name)
            t.require(set(before["installed_pending_files"]) == set(products)
                      and set(before["destinations_absent_before_copy"]) == set(products),
                      "Pending seven-file receipt coverage differs")
            for name, data in products.items():
                t.require(t.regular_bytes(ROOT, name) == data
                          and t.installed_file_fingerprint(ROOT, name)
                              == before["installed_pending_files"][name],
                          "Pending original Even bytes/stat changed: " + name)
            report_raw = t.regular_bytes(TMP, RUNTIME + "-verification.json")
            report = t.parse_json(report_raw, "Current canonical report")
            t.validate_report(report, os.environ["GITHUB_SHA"])
            replay = report["phases"]["kernel_replay"]
            t.require(report["mode"] == "changed" and report["base"] == m["base_commit"]
                      and replay["module_count"] == replay["requested_replay_count"] == 2
                      and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
                      and set(replay["accepted_module_keys"]) == set(t.ODD_EVEN_MODULES)
                      and replay["accepted_module_keys"][t.EVEN_MODULE] == pending_key,
                      "The original Even object did not receive its first official replay")
            # The unchanged main checker validates both audits and the legitimate ledger delta.
            log = t.regular_bytes(TMP, RUNTIME + "-verification.log").decode()
            unexpected = [line for line in log.splitlines()
                          if t.EVEN_MODULE in line and any(word in line for word in
                              ("Built ", "Rebuilt ", "Building ", "Compiling "))]
            t.require(not unexpected, "Original pending Even was recompiled: " + repr(unexpected))
            state["installed_pending_files"] = before["installed_pending_files"]
            state["current_report"] = t.record(report_raw)
            state["validated_first_replay_key"] = pending_key
            state["status"] = PRESERVED
        t.write_receipt(output, state)
        print(json.dumps(state, sort_keys=True))
    except BaseException as error:
        state["failed_at"] = state["status"]
        state["status"] = "FAILED_CLOSED"
        state["failure"] = {"type": type(error).__name__, "message": str(error)}
        t.write_receipt(output, state)
        raise


if __name__ == "__main__":
    main()
