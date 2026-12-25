#!/usr/bin/env python3
"""Restore only the original unaccepted Classifier products, then check their first-replay custody.

Usage: restore_pending_classifier.py restore FAILED_DONOR RECEIPT
       restore_pending_classifier.py check FAILED_DONOR RECEIPT

No compiler, checker, network request, source write, or ledger write occurs here.
The unchanged accepted-six-import intake must run first. The unchanged main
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
SPEC = importlib.util.spec_from_file_location("pending_classifier_original_intake",
                                            PACKET / "restore_inputs.py")
if SPEC is None or SPEC.loader is None:
    raise RuntimeError("Reviewed intake unavailable")
t = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(t)

ORIGINAL = {
    "source_commit": "dc2c0711e9638a92851a91a30d5a2fc25b6e5bf4",
    "run_id": 51786868393, "run_attempt": 1,
    "artifact_id": 17849645462,
    "artifact_name": "serotine90-eighteen-zero-nine-nine-ancestry-exclusion-evidence-51786868393-1",
    "zip_bytes": 201662798,
    "zip_sha256": "977d33e125e6b60ff4ae3872db78b21feca142d859b19c65cbf523549352be88",
}
BINDING_PIN = (555370, "b4094972be5f6f48243877fc661eb0ca526a3b714c57f6516150ecf44e894499")
BINDING_GIT = "e3ea6776c98dbc0b6f1d1feb8965f881af7e20b1"
LEDGER_PIN = (3563, "213194440feeb4d32b8bc8f8c0d2e42b5c0aaf99927598aacef9d9e2c243112e")
REPORT_PIN = (821376, "8900acfbf355f01d0bdb3790d9694ed951cb919355881a15b3bbe3a89392bafc")
REPORT_GIT = "bb5f3d7b67c00bae0e5d0ce9dc8e23c4c714a0cc"
CLASSIFIER_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNinePredecessorCases"
CONSUMER_MODULE = "P196.Actual196NongrowthAdjacency.ZeroGapEighteenZeroNineNineAncestryExclusion"
CLASSIFIER_SOURCE = "76ea90f39386625e12bb06852308315df4fed6c1"
FAILED_CONSUMER_SOURCE = "c6f59129c6b9654facb6aa9c4fe46a690a60f27f"
ORIGINAL_MANIFEST = "527d1a3e0a1a048e54b45ce2e182027a516b671a"
ORIGINAL_WORKFLOW = "54c583060b761f5ea56ba008156be980375ed5ea"
ORIGINAL_INTAKE_SOURCE = "843942f17caaf7d3ce77fcf0ebfd81c0452b71d8"
ORIGINAL_REGISTRY = "70407cd7a0d5756357865864e9912554d150bf39"
READY = "EXACT_ORIGINAL_PENDING_CLASSIFIER_SEVEN_INSTALLED"
PRESERVED = "EXACT_ORIGINAL_PENDING_CLASSIFIER_SEVEN_PRESERVED"
TMP = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
RUNTIME = t.TWELVE_RUNTIME


def current_context():
    t.require(PACKET.relative_to(ROOT).as_posix() == t.TWELVE_PACKET, "Wrong packet")
    t.require_twelve_producer_pins()
    t.require_twelve_target_pins()
    raw = t.regular_bytes(PACKET, "candidate-inputs.json")
    m = t.parse_json(raw, "Current manifest")
    t.require(m["restorer_source_git_blob"] == t.git_blob(
        t.regular_bytes(PACKET, "restore_inputs.py")), "Current intake self-pin differs")
    t.require(re.fullmatch(r"[0-9a-f]{40}", m["base_commit"]) is not None, "Unbound base")
    t.require(t.TWELVE_MODULES == [CLASSIFIER_MODULE, CONSUMER_MODULE]
              and [r["module"] for r in m["targets"]] == t.TWELVE_MODULES
              and m["endpoints"] == t.TWELVE_AUDITS
              and m["expected_fresh_modules"] == m["expected_fresh_replays"] == 2
              and m["expected_audited_endpoints"] == 2
              and m["expected_imported_project_modules"] == 6, "Different target scope")
    t.require(t.TWELVE_BLOBS[CLASSIFIER_MODULE] == CLASSIFIER_SOURCE
              and t.TWELVE_BLOBS[CONSUMER_MODULE] != FAILED_CONSUMER_SOURCE,
              "This helper requires unchanged Classifier plus a changed reviewed Consumer source")
    for row in m["targets"]:
        module = row["module"]
        source = t.regular_bytes(ROOT, row["source_path"])
        t.require(row["source_git_blob"] == t.TWELVE_BLOBS[module]
                  == t.git_blob(source), "Current target source differs")
        t.require(t.regular_bytes(ROOT, row["source_checkpoint_path"]) == source,
                  "Current target checkpoint differs")
    intake_raw = t.regular_bytes(TMP, RUNTIME + "-intake.json")
    intake = t.parse_json(intake_raw, "Completed accepted-import intake")
    t.require(intake["status"] == t.TWELVE_SUCCESS
              and intake["carrier_commit"] == os.environ["GITHUB_SHA"]
              and intake["candidate_manifest"] == t.record(raw)
              and intake["candidate_base_commit"] == m["base_commit"],
              "The original accepted-import intake must complete first")
    originals = [name for module in t.TWELVE_ACCEPTED_MODULES
                 for name in t.build_paths(module)]
    t.require(len(t.TWELVE_ACCEPTED_MODULES) == 6
              and len(originals) == len(set(originals)) == 42
              and set(intake["installed_original_files"]) == set(originals) | {t.LEDGER}
              and set(intake["installed_dependency_fingerprints"]) == set(originals),
              "Six-import receipt coverage differs")
    for name in originals:
        t.require(t.installed_file_fingerprint(ROOT, name)
                  == intake["installed_dependency_fingerprints"][name],
                  "Original accepted import product changed: " + name)
    return m, raw, intake, intake_raw


def original_packet(donor, used):
    binding_raw = t.regular_bytes(donor, "artifact-bindings.json")
    t.check_pin(binding_raw, BINDING_PIN, "Original failed-run binding")
    t.require(t.git_blob(binding_raw) == BINDING_GIT, "Original binding Git identity differs")
    b = t.parse_json(binding_raw, "Original failed-run binding")
    missing = set(t.build_paths(CONSUMER_MODULE)) - {
        t.object_stem(CONSUMER_MODULE) + ".ilean"}
    missing |= {RUNTIME + "-acceptance.json"}
    t.require(b["source_commit"] == ORIGINAL["source_commit"]
              and str(b["run_id"]) == str(ORIGINAL["run_id"])
              and str(b["run_attempt"]) == str(ORIGINAL["run_attempt"])
              and isinstance(b["files"], dict) and len(b["files"]) == 2148
              and len(b["missing"]) == 7 and set(b["missing"]) == missing,
              "Wrong original failed-run scope")
    used["artifact-bindings.json"] = t.record(binding_raw)

    def read(name):
        t.require(name in b["files"] and name not in missing, "Unbound original input: " + name)
        data = t.regular_bytes(donor, name)
        t.check_record(data, b["files"][name], "Original bound input: " + name)
        used[name] = t.record(data)
        return data

    manifest_raw = read(t.TWELVE_PACKET + "/candidate-inputs.json")
    original_manifest = t.parse_json(manifest_raw, "Original failed manifest")
    for name, pin in (
            (t.TWELVE_PACKET + "/candidate-inputs.json", ORIGINAL_MANIFEST),
            (t.TWELVE_WORKFLOW, ORIGINAL_WORKFLOW),
            (t.TWELVE_PACKET + "/restore_inputs.py", ORIGINAL_INTAKE_SOURCE),
            ("lean/registry.d/" + t.TWELVE_PROJECT + ".json", ORIGINAL_REGISTRY)):
        t.require(t.git_blob(read(name)) == pin, "Original control source differs: " + name)
    t.require([r["module"] for r in original_manifest["targets"]] == t.TWELVE_MODULES
              and [r["source_git_blob"] for r in original_manifest["targets"]]
                  == [CLASSIFIER_SOURCE, FAILED_CONSUMER_SOURCE]
              and original_manifest["restorer_source_git_blob"] == ORIGINAL_INTAKE_SOURCE,
              "Original failed target identities differ")
    source = read(t.source_path(CLASSIFIER_MODULE))
    t.require(t.git_blob(source) == CLASSIFIER_SOURCE
              and read(original_manifest["targets"][0]["source_checkpoint_path"]) == source,
              "Original Classifier source differs")
    old_intake = t.parse_json(read(RUNTIME + "-intake.json"), "Original failed-run intake")
    t.require(old_intake["status"] == t.TWELVE_SUCCESS
              and old_intake["carrier_commit"] == ORIGINAL["source_commit"]
              and old_intake["candidate_manifest"] == t.record(manifest_raw)
              and old_intake["target_ledger_entry_absent"] is True,
              "Original failed intake differs")
    ledger_raw = read(t.LEDGER)
    t.check_pin(ledger_raw, LEDGER_PIN, "Original genuine3563 Entry ledger")
    ledger = t.parse_json(ledger_raw, "Original ledger")
    t.require(all(module not in ledger for module in t.TWELVE_MODULES),
              "An original fresh replay key already exists")
    t.require(not t.safe_path(donor, RUNTIME + "-acceptance.json").exists(),
              "Unexpected original acceptance file")
    failure_raw = read(RUNTIME + "-verification.json")
    t.check_pin(failure_raw, REPORT_PIN, "Original failed canonical report")
    t.require(t.git_blob(failure_raw) == REPORT_GIT, "Original report Git identity differs")
    failure = t.parse_json(failure_raw, "Original failed canonical report")
    t.require(failure["schema"] == 1 and failure["status"] == "failed"
              and failure["source_commit"] == ORIGINAL["source_commit"]
              and failure["mode"] == "changed"
              and failure["base"] == original_manifest["base_commit"]
              and failure["toolchain"] == t.TOOLCHAIN
              and failure["verification_script_sha256"] == t.CONTROL_PINS["tools/verify.py"]
              and failure["verification_support_sha256"]["lean_source.py"]
                  == t.CONTROL_PINS["tools/lean_source.py"],
              "Original canonical failure identity differs")
    t.require(set(failure["phases"]) == {"rules", "build"}
              and failure["phases"]["rules"]["status"] == "passed"
              and failure["phases"]["build"]["status"] == "failed"
              and failure["phases"]["build"]["returncode"] == 1
              and failure["requested_build_modules"] == sorted(t.TWELVE_MODULES)
              and failure["requested_audit_projects"] == [t.TWELVE_PROJECT]
              and "endpoint_audits" not in failure,
              "Original failure must precede every official replay and endpoint audit")
    read(RUNTIME + "-verification.log")
    products = {name: read(name) for name in t.build_paths(CLASSIFIER_MODULE)}
    t.require(len(products) == 7 and t.LEDGER not in products, "Only seven Classifier products permitted")
    t.require(len(used) == 18, "Original selected custody must contain exactly18 members")
    return products, ledger_raw, old_intake, used


def main():
    t.require(len(sys.argv) == 4 and sys.argv[1] in ("restore", "check"),
              "Usage: restore_pending_classifier.py restore|check FAILED_DONOR RECEIPT")
    mode, donor_arg, receipt_arg = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    t.require(not donor_arg.is_symlink(), "Symlink donor rejected")
    donor = donor_arg.resolve(strict=True)
    t.require(donor.is_dir(), "Original extracted artifact directory required")
    receipt = receipt_arg.absolute()
    t.require(receipt.parent == TMP and receipt.name == RUNTIME + "-pending-classifier.json"
              and not receipt.is_symlink(), "Wrong pending receipt path")
    output = receipt if mode == "restore" else TMP / (RUNTIME + "-pending-classifier-postcheck.json")
    t.require(not output.exists() and not output.is_symlink(), "Output receipt already exists")
    state = {"schema": "serotine90-original-pending-classifier-seven-v1", "mode": mode,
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
                  and old_intake["producers"] == intake["producers"]
                  and old_intake["accepted_module_keys"] == intake["accepted_module_keys"],
                  "Failed-run accepted-import authority differs from current accepted intake")
        originals = {name: t.record(data) for name, data in products.items()}
        stem = t.object_stem(CLASSIFIER_MODULE)
        pending_key = t.replay_key(products[stem + ".olean"], products[stem + ".trace"])
        identities = {"candidate_manifest": t.record(manifest_raw),
                      "accepted_import_intake": t.record(intake_raw),
                      "helper_git_blob": t.git_blob(Path(__file__).read_bytes()),
                      "original_binding": {"bytes": BINDING_PIN[0], "sha256": BINDING_PIN[1]},
                      "used_original_files": used, "original_product_identities": originals,
                      "pending_first_replay_key": pending_key, "classifier_source_git_blob": CLASSIFIER_SOURCE,
                      "original_live_ledger": t.record(ledger_raw),
                      "original_failure_report": used[RUNTIME + "-verification.json"]}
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
                          "Pending original Classifier bytes/stat changed: " + name)
            report_raw = t.regular_bytes(TMP, RUNTIME + "-verification.json")
            report = t.parse_json(report_raw, "Current canonical report")
            t.validate_report(report, os.environ["GITHUB_SHA"])
            replay = report["phases"]["kernel_replay"]
            t.require(report["mode"] == "changed" and report["base"] == m["base_commit"]
                      and replay["module_count"] == replay["requested_replay_count"] == 2
                      and replay["accepted_unchanged_count"] == replay["incomplete_count"] == 0
                      and set(replay["accepted_module_keys"]) == set(t.TWELVE_MODULES)
                      and replay["accepted_module_keys"][CLASSIFIER_MODULE] == pending_key,
                      "The original Classifier object did not receive its first official replay")
            # The unchanged main checker validates both audits and the legitimate ledger delta.
            log = t.regular_bytes(TMP, RUNTIME + "-verification.log").decode()
            unexpected = [line for line in log.splitlines()
                          if CLASSIFIER_MODULE in line and any(word in line for word in
                              ("Built ", "Rebuilt ", "Building ", "Compiling "))]
            t.require(not unexpected, "Original pending Classifier was recompiled: " + repr(unexpected))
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
