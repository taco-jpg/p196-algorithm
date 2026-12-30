#!/usr/bin/env python3
"""Exact normal-push entry and bounded receipts for one original Git blob."""
import argparse
import base64
import json
import io
import unittest
import os
from pathlib import Path
import re
import stat
import sys

from native_common import atomic_json, identity, require, unique_json, VerificationError
from guard import load_activation, read_exact_tree_file
import stage_one_exact_blob as stager

BASE = "9ab4ecbc53a3f0e954a1f43498aa4373720f1c7f"
REPOSITORY = "taco-jpg/p196-algorithm"
TEMP_REF = "refs/heads/research/direct196-terminal-three-5c8c"
WORKFLOW = ".github/workflows/p196-terminal-three.yml"
PACKET = "research/checkpoints/direct196-5c8c/terminal-three-ci"
POLICY_PATH = PACKET + "/ORIGINAL_LARGE_BLOB_POLICY.json"
HELPER_PATH = PACKET + "/stage_one_exact_blob.py"
TEST_PATH = PACKET + "/test_original_blob_transport.py"
FIXTURE_PATH = PACKET + "/UTF8_REQUEST_FIXTURES.json"
EVIDENCE_NAMES = (
    "BOOTSTRAP.json", "ACTIVATION.detached.json", "ACTIVATION_BINDING.json",
    "ROOT_SELECTED_AUTHORIZATION.json", "ENTRY_RESULT.json", "HELPER_RECEIPT.json",
    "COLLECTION.json", "TRANSPORT_TESTS.json",
)
EVIDENCE_FILE_MAX = 256 * 1024
EVIDENCE_TOTAL_MAX = 512 * 1024
LOG_MAX = 1024 * 1024

def regular(path, limit=EVIDENCE_FILE_MAX):
    return stager.read_regular(Path(path), limit)

def private_evidence(path):
    path = Path(path)
    base = Path(os.environ["RUNNER_TEMP"])
    require(base.is_absolute() and base.is_dir() and not base.is_symlink(),
            "Invalid runner temporary directory")
    require(path == base / "terminal-original-large-blob",
            "Unexpected staging evidence directory")
    require(path.is_dir() and not path.is_symlink(),
            "Missing private staging evidence directory")
    require(stat.S_IMODE(path.stat().st_mode) == 0o700,
            "Staging evidence permissions differ")
    return path

def exact_policy(activation, checkout):
    pin = activation["reviewed_files"][POLICY_PATH]
    policy = unique_json(read_exact_tree_file(checkout, POLICY_PATH, pin))
    require(policy["schema"] == "p196.exact-original-large-blob.ci-policy.v1"
            and policy["repository"] == REPOSITORY
            and policy["activation_base"] == BASE
            and policy["activation_mode"] == "maintenance_only"
            and policy["operation"] == "stage_one_original_git_blob",
            "Exact one-blob policy scope differs")
    require((policy["original_run"], policy["original_artifact"], policy["relay_run"])
            == (52763589711, 18247170934, 52779019395),
            "Original member provenance differs")
    require(policy["carrier"] == stager.CARRIER
            and policy["layout"] == stager.LAYOUT
            and {key: policy["original_member"][key] for key in stager.MEMBER}
                == stager.MEMBER,
            "Original carrier or member identity differs")
    require(policy["original_member"]["path"] == stager.MEMBER_PATH
            and policy["original_member"]["target_path"] == stager.TARGET_PATH,
            "Original member role differs")
    helper = activation["reviewed_files"][HELPER_PATH]
    require(policy["helper"] == {key: helper[key] for key in
                                ("bytes", "sha256", "git_blob")},
            "Selected helper pin differs")
    read_exact_tree_file(checkout, HELPER_PATH, helper)
    require(stager.WRITE_ENABLED is True
            and policy["independent_review_required"] == "PASS"
            and policy["permissions"] == {
                "contents": "write", "actions": "none", "persist_credentials": False}
            and policy["post_endpoint"] == stager.BLOB_ENDPOINT,
            "Explicit staging permission or operation differs")
    require(policy["limits"] == {
        "wall_seconds": 1200, "cpu_seconds": 300, "address_space_bytes": 805306368,
        "file_bytes": 67108864, "post_request_bytes": 46185155, "post_attempts": 1,
        "automatic_retries": 0, "job_minutes": 25}, "Staging bounds differ")
    require(policy["post_encoding"] == "utf-8"
            and policy["post_request_identity"] == stager.POST_REQUEST,
            "Exact measured UTF8 request differs")
    require(policy["diagnostics"] == {
        "maximum_response_bytes": 65536, "maximum_error_items": 8,
        "allowed_values_only": True, "raw_response_persisted": False,
        "request_content_persisted": False, "response_headers_persisted": False},
        "Bounded nonsecret diagnostics policy differs")
    return policy

def run_transport_tests(activation, policy, checkout, evidence):
    test_pin = activation["reviewed_files"][TEST_PATH]
    fixture_pin = activation["reviewed_files"][FIXTURE_PATH]
    require(policy["pure_tests"] == {
        "test": {key: test_pin[key] for key in ("bytes", "sha256", "git_blob")},
        "fixtures": {key: fixture_pin[key] for key in ("bytes", "sha256", "git_blob")},
        "test_cases": 9, "network_actions": 0, "post_actions": 0,
        "must_pass_before_post": True}, "Pure transport test identities differ")
    read_exact_tree_file(checkout, TEST_PATH, test_pin)
    read_exact_tree_file(checkout, FIXTURE_PATH, fixture_pin)
    record = {"schema": "p196.original-blob.pure-transport-tests.v1",
              "status": "STARTED", "run_id": os.environ["GITHUB_RUN_ID"],
              "head": os.environ["GITHUB_SHA"], "test": policy["pure_tests"]["test"],
              "fixtures": policy["pure_tests"]["fixtures"],
              "helper": policy["helper"], "network_actions": 0,
              "post_actions": 0, "native_actions": 0}
    atomic_json(evidence / "TRANSPORT_TESTS.json", record)
    import test_original_blob_transport as transport_tests
    require(Path(transport_tests.__file__).resolve()
            == (checkout / TEST_PATH).resolve(), "Test import path differs")
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(
        transport_tests.ExactRequestTests)
    require(suite.countTestCases() == 9, "Pure test count differs")
    output = io.StringIO()
    result = unittest.TextTestRunner(stream=output, verbosity=2).run(suite)
    record.update(status="PASS" if result.wasSuccessful() else "FAILED_PRESERVED",
                  tests_run=result.testsRun, failures=len(result.failures),
                  errors=len(result.errors), skipped=len(result.skipped),
                  unsuccessful_cases=[case.id() for case, _ in
                                      result.failures + result.errors],
                  output_pin=identity(output.getvalue().encode("utf-8")))
    atomic_json(evidence / "TRANSPORT_TESTS.json", record)
    require(result.wasSuccessful() and result.testsRun == 9
            and not result.skipped, "Pure transport tests must pass before POST")

def collect(evidence):
    evidence = private_evidence(evidence)
    base = Path(os.environ["RUNNER_TEMP"])
    candidates = sorted(base.glob("exact-generated-blob-*"))
    require(len(candidates) <= 1, "More than one staging workspace")
    record = {"schema": "p196.single-large-blob.receipt-collection.v1",
              "run_id": os.environ["GITHUB_RUN_ID"],
              "head": os.environ["GITHUB_SHA"], "workspace_count": len(candidates),
              "helper_receipt": None, "post_outcome": "NOT_OBSERVED",
              "native_actions": 0, "ref_mutations": 0}
    if candidates:
        work = candidates[0]
        require(work.is_dir() and not work.is_symlink()
                and stat.S_IMODE(work.stat().st_mode) == 0o700,
                "Unsafe staging workspace")
        source = work / "receipt.json"
        if source.exists():
            raw = regular(source)
            value = unique_json(raw)
            require(value["schema"] == "p196.single-large-blob.actual-staging-receipt.v1"
                    and value["repository"] == REPOSITORY
                    and value["actual_run_id"] == os.environ["GITHUB_RUN_ID"]
                    and value["actual_head"] == os.environ["GITHUB_SHA"]
                    and value["member"] == stager.MEMBER
                    and value["carrier"] == stager.CARRIER
                    and value["layout"] == stager.LAYOUT
                    and value["post_attempts"] in (0, 1),
                    "Helper receipt identity or context differs")
            for key in ("native_actions", "maintenance_actions", "provider_actions",
                        "source_regenerations", "ref_mutations", "tree_creations",
                        "commit_creations", "automatic_retries",
                        "original_gzip_recompressions"):
                require(value[key] == 0, "Unexpected helper action: " + key)
            destination = evidence / "HELPER_RECEIPT.json"
            if destination.exists():
                old = unique_json(regular(destination))
                require(old["actual_run_id"] == value["actual_run_id"],
                        "Different original receipt already present")
            destination.write_bytes(raw)
            record["helper_receipt"] = identity(raw)
            record["post_outcome"] = value["status"]
            record["post_attempts"] = value["post_attempts"]
            record["post_http_status"] = value.get("post_http_status")
    atomic_json(evidence / "COLLECTION.json", record)
    return record

def emit(evidence):
    evidence = private_evidence(evidence)
    rows, total, wire_total = [], 0, 0
    for name in EVIDENCE_NAMES:
        path = evidence / name
        if not path.exists():
            continue
        raw = regular(path)
        total += len(raw)
        require(total <= EVIDENCE_TOTAL_MAX, "Exact receipt set exceeds bound")
        pin = identity(raw)
        encoded = base64.b64encode(raw).decode("ascii")
        pieces = [encoded[i:i + 3072] for i in range(0, len(encoded), 3072)]
        meta = {"name": name, **pin, "base64_characters": len(encoded),
                "chunks": len(pieces), "run_id": os.environ["GITHUB_RUN_ID"],
                "head": os.environ["GITHUB_SHA"]}
        lines = ["P196_EXACT_BLOB_RECEIPT_BEGIN " +
                 json.dumps(meta, sort_keys=True, separators=(",", ":"))]
        for index, data in enumerate(pieces):
            lines.append("P196_EXACT_BLOB_RECEIPT_CHUNK " +
                         json.dumps({"name": name, "index": index, "data": data},
                                    sort_keys=True, separators=(",", ":")))
        lines.append("P196_EXACT_BLOB_RECEIPT_END " +
                     json.dumps({"name": name, **pin},
                                sort_keys=True, separators=(",", ":")))
        wire_total += sum(len(line.encode("utf-8")) + 1 for line in lines)
        require(wire_total <= LOG_MAX, "Receipt frame log bound exceeded")
        for line in lines:
            print(line, flush=True)
        rows.append(meta)
    return {"files": len(rows), "raw_bytes": total, "frame_bytes": wire_total}

def stage(checkout, evidence):
    checkout, evidence = Path(checkout).resolve(), private_evidence(evidence)
    entry = {"schema": "p196.single-large-blob.actual-entry.v1",
             "status": "ENTRY_STARTED", "phase": "ACTIVATION",
             "run_id": os.environ["GITHUB_RUN_ID"], "head": os.environ["GITHUB_SHA"],
             "helper_calls": 0, "native_actions": 0, "ref_mutations": 0,
             "maintenance_actions": 0, "provider_actions": 0}
    atomic_json(evidence / "ENTRY_RESULT.json", entry)
    try:
        activation, binding = load_activation(checkout, evidence)
        require(activation["mode"] == "maintenance_only"
                and activation["base_commit"] == BASE
                and activation["parents"] == [BASE]
                and activation["event_before"] == BASE,
                "Staging requires the exact current forward lease")
        review = activation.get("independent_control_review")
        require(isinstance(review, dict) and review.get("status") == "PASS"
                and re.fullmatch(r"[0-9a-f]{40}", review.get("map", "")),
                "Actual independent staging review is required")
        policy = exact_policy(activation, checkout)
        entry["phase"] = "PURE_TRANSPORT_TESTS"
        atomic_json(evidence / "ENTRY_RESULT.json", entry)
        run_transport_tests(activation, policy, checkout, evidence)
        require(not list(Path(os.environ["RUNNER_TEMP"]).glob("exact-generated-blob-*")),
                "A staging workspace already exists; no second entry")
        authorization = {
            "schema": "p196.single-large-blob.root-selected-activation.v1",
            "enabled": True, "repository": REPOSITORY, "helper_pin": policy["helper"],
            "expected_head": binding["commit"], "expected_ref": TEMP_REF,
            "expected_workflow_ref": REPOSITORY + "/" + WORKFLOW + "@" + TEMP_REF,
            "expected_event": "push", "review_record": review["map"]}
        auth_path = evidence / "ROOT_SELECTED_AUTHORIZATION.json"
        atomic_json(auth_path, authorization)
        entry.update(status="REVIEWED_NORMAL_PUSH_BOUND", phase="HELPER",
                     activation_manifest=binding["manifest"],
                     independent_control_review=review["map"], helper_calls=1)
        atomic_json(evidence / "ENTRY_RESULT.json", entry)
        os.environ.pop("TERMINAL_ACTIONS_TOKEN", None)
        outcome = stager.stage(auth_path)
        require(outcome["status"] == "BLOB_POST_CONFIRMED_WHOLE_READBACK_VERIFIED"
                and outcome["git_blob"] == stager.MEMBER["git_blob"],
                "Exact single-blob result is incomplete")
        entry.update(status="EXACT_ORIGINAL_BLOB_STAGED_AND_READBACK_VERIFIED",
                     phase="COMPLETE", blob=outcome["git_blob"])
        return_code = 0
    except BaseException as error:
        entry["status"] = "FAILED_OR_INCOMPLETE_PRESERVED"
        entry["failure_type"] = type(error).__name__
        if isinstance(error, (stager.StageError, VerificationError)):
            message = str(error)
            if re.fullmatch(r"[A-Za-z0-9_ .:/-]{1,240}", message):
                entry["safe_failure_code"] = message
        return_code = 1
    finally:
        os.environ.pop("TERMINAL_ACTIONS_TOKEN", None)
        os.environ.pop("LARGE_BLOB_TOKEN", None)
        atomic_json(evidence / "ENTRY_RESULT.json", entry)
        try:
            collect(evidence)
        except BaseException as error:
            entry["collection_failure_type"] = type(error).__name__
            atomic_json(evidence / "ENTRY_RESULT.json", entry)
            return_code = 1
    return return_code

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("command", choices=("stage", "collect"))
    parser.add_argument("--evidence", required=True, type=Path)
    parser.add_argument("--checkout", type=Path)
    args = parser.parse_args()
    if args.command == "stage":
        require(args.checkout is not None, "Checkout is required")
        return stage(args.checkout, args.evidence)
    collect(args.evidence)
    print("P196_EXACT_BLOB_RECEIPT_SET " +
          json.dumps(emit(args.evidence), sort_keys=True), flush=True)
    return 0

if __name__ == "__main__":
    sys.exit(main())
