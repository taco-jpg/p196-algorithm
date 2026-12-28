"""Contingent whole-result custody only. No CLI, constructor, decoder, exporter or proof call."""
import base64
import hashlib
import json
import os
from pathlib import Path
import signal
import time
import urllib.request
import zipfile

ARCHIVE_SOURCE_SHA = "8cb518b6d9c5ba082867e490cbd07504050c42cec0f1c4086d00b26ffb60d8c3"
if hashlib.sha256((Path(__file__).parent / "archive_parts.py").read_bytes()).hexdigest() != ARCHIVE_SOURCE_SHA:
    raise RuntimeError("ARCHIVE_PRIMITIVE_SOURCE_IDENTITY")
from archive_parts import (need, integer, HEX40, HEX64, parse, encode, pin, read,
    file_pin, compare, write_new, save, new_directory, absolute_plain,
    NoRedirect, fetch_metadata_once, download_once, zip_inventory, copy_member,
    PartsPublisher, RESULT_PREFIX)

SCOPE = "original196-whole-result-recovery-0001"
DESTINATION = Path("/tmp/p196_original196_whole_result_recovery_0001")
RESULT_NAME = "construction_result.json"
RESULT_CAP = 128 * 1024 * 1024
SMALL_CAP = 1024 * 1024
BUNDLE_CAP = 160 * 1024 * 1024
EXPECTED_CONSTRUCTION_OPERATIONS = "bd28431809d0b4caf13dca9d82b361ba07f0fc81"
CONSTRUCTION_BRANCH = "research/41ada-original196-sparse-sink-construction-0001"
CONSTRUCTION_WORKFLOW = ".github/workflows/research-41ada-original196-sparse-sink-construction-0001.yml"
RESULT_STATUSES = ("CLOSED_LABEL_MODEL_UNVERIFIED", "PARTIAL_RESOURCE_LIMIT_UNVERIFIED",
                   "FINITE_CONSTRAINT_CONTRADICTION_UNVERIFIED")


RECOVERY_BRANCH = "research/41ada-original196-whole-result-recovery-0001"
RECOVERY_WORKFLOW = ".github/workflows/research-41ada-original196-whole-result-recovery-0001.yml"
MODES = ("SAVED_DIAGNOSTIC_PINS", "WHOLE_ZIP_RECEIPT_BOOTSTRAP")
FROZEN_CONSTRUCTION_SOURCES = {
    "driver": {"suffix": "source/run_constructor_once.mjs", "bytes": 6404,
        "sha256": "2b73b091e43097f31db1f413c374821b5e481de25c75ffe357902edec4fe52e6",
        "git_blob": "c6276ba9f4d9c53139d3933516777a4e50103ea9"},
    "coordinator": {"suffix": "run_hosted.py", "bytes": 16247,
        "sha256": "3dd4a3f4d3a21ec92566508cd7aa988364c5570f28a8a46e699f9ece7fb4c13a",
        "git_blob": "77ee1fcf01444838612096f57e1873718a5ff851"},
    "plan": {"suffix": "construction_plan.json", "bytes": 14403,
        "sha256": "b0d64d7b29a9d63ab82bcf2a37567f61245720eb908eb6fa158da4eccff3b2d6",
        "git_blob": "2649f5f05aa6b0c8c25c7b035659ce42d8ec5652"}}


def exact_pin(value, cap, positive=True):
    need(type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"},
         "EXACT_PIN_FIELDS")
    need(integer(value["bytes"], 1 if positive else 0) and value["bytes"] <= cap and
         type(value["sha256"]) is str and HEX64.fullmatch(value["sha256"]) and
         type(value["git_blob"]) is str and HEX40.fullmatch(value["git_blob"]),
         "EXACT_PIN_DOMAIN")
    return value


def actual(value, pending_numeric_job=False):
    need(type(value) is dict and set(value) == {
        "candidate_sha", "source_parent", "run_id", "job_id", "attempt", "event",
        "branch", "workflow_path", "job_name"}, "ACTUAL_FIELDS")
    for key in ("candidate_sha", "source_parent"):
        need(type(value[key]) is str and HEX40.fullmatch(value[key]), "ACTUAL_SHA")
    need(integer(value["run_id"], 1), "ACTUAL_RUN_ID")
    need(value["job_id"] is None if pending_numeric_job else integer(value["job_id"], 1),
         "ACTUAL_JOB_ID_OR_EXPLICIT_PENDING_PROVIDER_BINDING")
    need(value["attempt"] == 1 and type(value["attempt"]) is int and value["event"] == "push",
         "ACTUAL_ATTEMPT_EVENT")
    for key in ("branch", "workflow_path", "job_name"):
        need(type(value[key]) is str and value[key] and
             all(ord(c) >= 32 and ord(c) != 127 for c in value[key]), "ACTUAL_TEXT")
    need(value["workflow_path"].startswith(".github/workflows/"), "ACTUAL_WORKFLOW")
    return value


def checked_binding(raw, expected):
    exact_pin(expected, SMALL_CAP)
    compare(pin(raw), expected)
    b = parse(raw)
    need(type(b) is dict and b.get("schema") ==
         "p196.original196.whole_result_recovery.actual_binding.v1" and
         b.get("status") == "ROOT_BOUND_SINGLE_WHOLE_RESULT_RECOVERY" and
         b.get("scope_id") == SCOPE and b.get("source_only") is False and
         b.get("repository") == "taco-jpg/p196-algorithm", "BOUND_RECOVERY_REQUIRED")
    need(b.get("construction_operations") == EXPECTED_CONSTRUCTION_OPERATIONS,
         "CONSTRUCTION_SOURCE_SCOPE")
    c, r = actual(b["construction_actual"]), actual(b["recovery_actual"], True)
    need(c["source_parent"] == EXPECTED_CONSTRUCTION_OPERATIONS and
         c["branch"] == CONSTRUCTION_BRANCH and c["workflow_path"] == CONSTRUCTION_WORKFLOW and
         c["job_name"] == "construct-original196", "EXACT_CONSTRUCTION_TUPLE")
    need(r["candidate_sha"] != c["candidate_sha"] and r["run_id"] != c["run_id"] and
         r["branch"] == RECOVERY_BRANCH and r["workflow_path"] == RECOVERY_WORKFLOW and
         r["job_name"] == "recover-whole-result" and
         b.get("recovery_numeric_job_id_binding") == "PENDING_ROOT_PROVIDER_METADATA",
         "DISTINCT_RECOVERY_SCOPE")
    need(os.environ.get("GITHUB_ACTIONS") == "true" and
         os.environ.get("GITHUB_REPOSITORY") == b["repository"] and
         os.environ.get("GITHUB_SHA") == r["candidate_sha"] and
         os.environ.get("GITHUB_RUN_ID") == str(r["run_id"]) and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + r["branch"] and
         os.environ.get("GITHUB_JOB") == r["job_name"] and
         os.environ.get("GITHUB_WORKFLOW_REF") ==
           b["repository"] + "/" + r["workflow_path"] + "@refs/heads/" + r["branch"],
         "ROOT_BOUND_RECOVERY_ENVIRONMENT")
    mode = b.get("receipt_admission_mode")
    need(mode in MODES, "EXPLICIT_RECEIPT_ADMISSION_MODE")
    if b["target_result"] is not None:
        exact_pin(b["target_result"], RESULT_CAP)
    need(type(b["receipt_pins"]) is dict and
         set(b["receipt_pins"]) == {"node_receipt.json", "execution_receipt.json"},
         "EXACT_SAVED_RECEIPT_SET")
    for q in b["receipt_pins"].values():
        if q is not None:
            exact_pin(q, SMALL_CAP)
    if mode == "SAVED_DIAGNOSTIC_PINS":
        need(b["target_result"] is not None and
             all(q is not None for q in b["receipt_pins"].values()) and
             b.get("bootstrap_authorized") is False, "DIRECT_SAVED_PINS_REQUIRED")
    else:
        need(b.get("bootstrap_authorized") is True and
             b.get("automatic_fallback") is False,
             "SEPARATELY_RESERVED_WHOLE_ZIP_RECEIPT_BOOTSTRAP_REQUIRED")
    a = b["artifact"]
    need(type(a) is dict and set(a) == {"id", "name", "bytes", "sha256"} and
         integer(a["id"], 1) and
         a["name"] == "p196-original196-sparse-sink-construction-0001-" +
                      str(c["run_id"]) + "-" + str(c["attempt"]) and
         (a["bytes"] is None or
          (integer(a["bytes"], 1) and a["bytes"] <= 576 * 1024 * 1024)) and
         type(a["sha256"]) is str and HEX64.fullmatch(a["sha256"]), "ARTIFACT_SELECTOR")
    expected_environment = {"candidate_sha": c["candidate_sha"], "run_id": str(c["run_id"]),
        "attempt": "1", "event": "push", "branch": c["branch"],
        "repository": b["repository"], "logical_job": c["job_name"]}
    need(b["construction_environment"] == expected_environment, "EXACT_CONSTRUCTION_ENVIRONMENT")
    need(b.get("automatic_fallback") is False, "NO_AUTOMATIC_FALLBACK")

    need(b.get("result_semantics_admitted") is False and
         b.get("proof_acceptance") is False and b.get("old_scopes_reentered") is False,
         "BYTE_CUSTODY_ONLY")
    for key, status in (
        ("Root_copy_reservation", "ROOT_RESERVED_SINGLE_ORIGINAL196_WHOLE_RESULT_COPY"),
        ("Root_publication_reservation", "ROOT_RESERVED_SINGLE_ORIGINAL196_WHOLE_RESULT_PUBLICATION")):
        q = b[key]
        need(type(q) is dict and q.get("status") == status and q.get("scope_id") == SCOPE and
             q.get("retry_budget") == 0 and q.get("one_shot") is True and
             q.get("authorized") is True and q.get("receipt_admission_mode") == mode and
             q.get("bootstrap_authorized") is b["bootstrap_authorized"] and
             q.get("actual") == r and type(q.get("Root_reservation_commit")) is str and
             HEX40.fullmatch(q["Root_reservation_commit"]), "SEPARATE_ROOT_RESERVATION")
    need(b["Root_copy_reservation"]["calls"] ==
         {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1} and
         b["Root_copy_reservation"]["seconds"] == 600, "EXACT_COPY_ALLOWANCE")
    need(b["Root_publication_reservation"]["calls"] ==
         {"metadata_GET": 16, "blob_POST": 256, "tree_POST": 1, "commit_POST": 1} and
         b["Root_publication_reservation"]["seconds"] == 480, "EXACT_PUBLICATION_ALLOWANCE")
    return b


def deadline_call(seconds, function):
    def expired(_signal, _frame):
        raise TimeoutError("RECOVERY_PHASE_DEADLINE")
    previous = signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL, seconds)
    try:
        return function()
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)


def unique_member(members, suffix):
    found = [name for name, info in members.items() if not info.is_dir() and
             (name == suffix or name.endswith("/" + suffix))]
    need(len(found) == 1, "UNIQUE_EXACT_ARCHIVE_MEMBER_REQUIRED")
    return found[0]


def read_receipt_member(zf, info, destination, expected):
    need(info is not None and not info.is_dir() and
         0 < info.file_size <= SMALL_CAP, "BOUNDED_COMPLETE_RECEIPT_MEMBER")
    with zf.open(info, "r") as source:
        raw = source.read(SMALL_CAP + 1)
    need(len(raw) == info.file_size and len(raw) <= SMALL_CAP, "COMPLETE_RECEIPT_BYTES")
    q = write_new(destination, raw)
    if expected is not None:
        compare(q, expected)
    return parse(raw), q


def validate_receipts(b, driver, execution):
    need(type(driver) is dict and
         driver.get("schema") == "p196.original196.fresh_constructor.driver_receipt.v1" and
         driver.get("status") == "COMPLETE_UNVERIFIED_CONSTRUCTION_RESULT_WRITTEN" and
         driver.get("proof_acceptance") is False and driver.get("compiled") is False and
         driver.get("original196_resolved") is False and
         driver.get("result_status") in RESULT_STATUSES and
         driver.get("constructor_invocations") == 1 and driver.get("node_invocations") == 1,
         "EXACT_SAVED_DRIVER_RECEIPT")
    result = exact_pin(driver["result"], RESULT_CAP)
    if b["target_result"] is not None:
        compare(result, b["target_result"])
    package = "/home/runner/work/p196-algorithm/p196-algorithm/reproduction/" + \
              "actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/" + \
              "hosted_construction_0001"
    command = ["node", "--max-old-space-size=4096", package + "/source/run_constructor_once.mjs",
               package + "/construction_plan.json",
               "/home/runner/work/_temp/p196-original196-sparse-sink-construction-0001-output"]
    need(type(execution) is dict and
         execution.get("schema") == "p196.original196.fresh_constructor.execution_receipt.v1" and
         execution.get("status") == "COMPLETE_UNVERIFIED_CONSTRUCTION_OUTPUT" and
         execution.get("returncode") == 0 and execution.get("hard_timeout") is False and
         execution.get("hard_seconds") == 180 and execution.get("command") == command and
         execution.get("node_subprocess_invocations") == 1 and
         execution.get("constructor_invocation_claim_present") is True and
         execution.get("protected_inputs_unchanged") is True and
         execution.get("protected_input_count") == 19 and
         execution.get("stdout_stderr_soft_bounds_pass") is True and
         execution.get("result_whole_pin_matches_driver") is True and
         execution.get("constructor_status_reported") == driver["result_status"] and
         execution.get("proof_acceptance") is False and
         execution.get("original196_resolved") is False and
         execution.get("automatic_retry") is False and
         execution.get("actual_environment") == b["construction_environment"] and
         all(execution.get(key) == 0 for key in
             ("exporter_calls", "compiler_calls", "kernel_calls", "axiom_audit_calls")),
         "EXACT_SAVED_EXECUTION_RECEIPT")
    compare(exact_pin(execution["complete_result_file"], RESULT_CAP), result)
    return result


def recover_once(binding_raw, binding_pin, token):
    """Direct entry: all whole pins must come from independently saved diagnostics."""
    return _recover_once(binding_raw, binding_pin, token, "SAVED_DIAGNOSTIC_PINS")


def recover_from_verified_zip_receipts_once(binding_raw, binding_pin, token):
    """Distinct fallback entry: requires explicit future Root bootstrap authorization."""
    return _recover_once(binding_raw, binding_pin, token, "WHOLE_ZIP_RECEIPT_BOOTSTRAP")


def _recover_once(binding_raw, binding_pin, token, required_mode):
    b = checked_binding(binding_raw, binding_pin)
    need(b["receipt_admission_mode"] == required_mode, "ENTRY_MODE_MISMATCH_NO_FALLBACK")
    root = new_directory(DESTINATION)
    write_new(root / "actual_binding.raw.json", binding_raw)
    save(root / "copy_claim.json", {"state": "ATTEMPTED_CLOSED_NO_RETRY",
        "binding": binding_pin, "scope": SCOPE, "receipt_admission_mode": required_mode,
        "subject_calls": 0, "automatic_fallback": False})
    counters = {"metadata_GET": 0, "archive_API_GET": 0, "signed_redirect_GET": 0}

    def perform():
        opener = urllib.request.build_opener(NoRedirect())
        frozen = fetch_metadata_once(opener, b["construction_actual"], b["artifact"],
                                     root, token, counters)
        archive = download_once(opener, b["construction_actual"], frozen, root, token, counters)
        with zipfile.ZipFile(archive, "r") as zf:
            members, index = zip_inventory(zf)
            raw_index = encode({"schema": "p196.original196.recovery.zip_index.v1",
                "archive": frozen, "members": index, "result_payload_inspected": False})
            write_new(root / "archive_index.json", raw_index)
            need(len(raw_index) <= SMALL_CAP, "COMPLETE_INDEX_CAP")
            source_evidence = {}
            for role, expected in FROZEN_CONSTRUCTION_SOURCES.items():
                selected = unique_member(members, expected["suffix"])
                info = members[selected]
                need(info.file_size == expected["bytes"], "FROZEN_CONSTRUCTION_SOURCE_SIZE")
                destination = root / "construction_sources" / (role + ".raw")
                q = copy_member(zf, info, destination, expected,
                                root / (role + ".source.partial"))
                source_evidence[role] = {"member": selected, **q}
            member = unique_member(members, RESULT_NAME)
            parent = member.rsplit("/", 1)[0] + "/" if "/" in member else ""
            selection = {RESULT_NAME: member,
                         **{name: parent + name for name in b["receipt_pins"]}}
            save(root / "selected_members.json", {
                "member_selection": "UNIQUE_EXACT_BASENAME_IN_VERIFIED_WHOLE_ZIP",
                "files": selection, "frozen_construction_sources": source_evidence,
                "prefix_not_assumed": True, "result_payload_inspected": False})
            receipts, receipt_pins = {}, {}
            for name in ("node_receipt.json", "execution_receipt.json"):
                metadata, q = read_receipt_member(
                    zf, members.get(selection[name]), root / "recovered" / name,
                    b["receipt_pins"][name])
                receipts[name], receipt_pins[name] = metadata, q
            result = validate_receipts(b, receipts["node_receipt.json"],
                                       receipts["execution_receipt.json"])
            resolved = {"schema": "p196.original196.recovery.frozen_receipt_binding.v1",
                "receipt_admission_mode": required_mode, "artifact": frozen,
                "target_result": result, "receipt_pins": receipt_pins,
                "Root_supplied_target_result": b["target_result"],
                "Root_supplied_receipt_pins": b["receipt_pins"],
                "construction_actual": b["construction_actual"],
                "construction_environment": b["construction_environment"],
                "frozen_construction_sources": source_evidence,
                "all_available_whole_pins_agree": True,
                "whole_ZIP_verified_before_receipt_read": True,
                "result_JSON_parsed": False, "result_semantics_admitted": False}
            resolved_pin = save(root / "receipt_binding_frozen.json", resolved)
            info = members[member]
            need(info.file_size == result["bytes"], "EXACT_RESULT_MEMBER_SIZE")
            destination = root / "recovered" / RESULT_NAME
            q = copy_member(zf, info, destination, result, root / (RESULT_NAME + ".partial"))
            output = {"path": RESULT_NAME, "absolute": str(destination),
                      **{key: q[key] for key in ("bytes", "sha256", "git_blob")}}
        need(counters == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1},
             "EXACT_COPY_ATTEMPTS")
        receipt = {"schema": "p196.original196.whole_result_recovery.copy_receipt.v1",
            "status": "COMPLETE_WHOLE_RESULT_BYTE_CUSTODY_PENDING_INDEPENDENT_REVIEW",
            "binding": binding_pin, "construction_actual": b["construction_actual"],
            "recovery_actual": b["recovery_actual"], "artifact": frozen,
            "result": output, "saved_receipts": receipt_pins,
            "receipt_admission_mode": required_mode, "frozen_receipt_binding": resolved_pin,
            "selected_members": selection, "attempts": counters,
            "result_JSON_parsed": False, "result_semantics_admitted": False,
            "constructor_calls": 0, "exporter_calls": 0, "proof_calls": 0,
            "original_calls": 0, "decoder_calls": 0, "old_scopes_reentered": False}
        save(root / "copy_receipt.json", receipt)
        return receipt
    try:
        return deadline_call(600, perform)
    except BaseException as error:
        save(root / "copy_failure.json", {"state": "FAILED_OR_UNKNOWN_CLOSED_NO_RETRY",
            "error_class": type(error).__name__, "attempts": counters,
            "whole_result_admitted": False, "automatic_fallback": False,
            "raw_archive_and_available_bytes_retained": True})
        raise


def publish_once(binding_raw, binding_pin, copy_receipt_pin, token):
    b = checked_binding(binding_raw, binding_pin)
    exact_pin(copy_receipt_pin, SMALL_CAP)
    receipt = parse(read(DESTINATION / "copy_receipt.json", copy_receipt_pin, SMALL_CAP))
    need(receipt.get("status") ==
         "COMPLETE_WHOLE_RESULT_BYTE_CUSTODY_PENDING_INDEPENDENT_REVIEW" and
         receipt.get("binding") == binding_pin and
         receipt.get("construction_actual") == b["construction_actual"] and
         receipt.get("recovery_actual") == b["recovery_actual"] and
         receipt.get("result_JSON_parsed") is False, "EXACT_COMPLETE_COPY_REQUIRED")
    need(receipt.get("receipt_admission_mode") == b["receipt_admission_mode"],
         "COPY_RECEIPT_MODE")
    resolved = parse(read(DESTINATION / "receipt_binding_frozen.json",
                          exact_pin(receipt["frozen_receipt_binding"], SMALL_CAP), SMALL_CAP))
    result_pin = exact_pin(resolved["target_result"], RESULT_CAP)
    compare(receipt["result"], result_pin)
    if b["target_result"] is not None:
        compare(result_pin, b["target_result"])
    need(resolved["receipt_pins"] == receipt["saved_receipts"] and
         resolved["construction_actual"] == b["construction_actual"] and
         resolved["receipt_admission_mode"] == b["receipt_admission_mode"] and
         resolved["all_available_whole_pins_agree"] is True,
         "EXACT_RESOLVED_RECEIPT_BINDING")
    publication = PartsPublisher(DESTINATION / "publication", token,
                                 b["recovery_actual"]["candidate_sha"])
    save(publication.evidence / "publication_claim.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "Root_reservation": b["Root_publication_reservation"],
        "copy_receipt": copy_receipt_pin, "subject_calls": 0})

    def perform():
        source = publication.api("GET", "/git/commits/" + publication.candidate)
        need(source["sha"] == publication.candidate and
             [x["sha"] for x in source["parents"]] == [b["recovery_actual"]["source_parent"]],
             "RECOVERY_PUBLICATION_PARENT")
        publication.target_absent(source["tree"]["sha"])
        names = ["actual_binding.raw.json", "artifact_metadata.raw.json",
                 "artifact_selector_frozen.json", "whole_archive_verified.json",
                 "archive_index.json", "selected_members.json", "copy_receipt.json",
                 "metadata_attempt.json", "archive_API_attempt.json", "signed_redirect_attempt.json",
                 "recovered/construction_result.json", "recovered/node_receipt.json",
                 "recovered/execution_receipt.json", "copy_claim.json",
                 "receipt_binding_frozen.json", "construction_sources/driver.raw",
                 "construction_sources/coordinator.raw", "construction_sources/plan.raw"]
        rows = []
        for name in names:
            path = DESTINATION / name
            q = file_pin(path)
            need(q["bytes"] <= (RESULT_CAP if name.endswith("/construction_result.json") else SMALL_CAP),
                 "RECOVERY_FILE_CAP")
            rows.append({"path": name, "absolute": str(path), **q})
        need(len(rows) == 18 and sum(x["bytes"] for x in rows) <= BUNDLE_CAP,
             "RECOVERY_BUNDLE_CAP")
        files, cache = publication.capture_parts(rows)
        for git, item in sorted(cache.items()):
            raw = read(Path(item["local_path"]), item, 1048576)
            result = publication.api("POST", "/git/blobs",
                {"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"})
            need(result["sha"] == git, "PART_GIT_IDENTITY")
        manifest = {"schema": "p196.original196.whole_result_recovery.parts_manifest.v1",
            "status": "COMPLETE_BYTE_CUSTODY_PENDING_INDEPENDENT_REVIEW",
            "scope_id": SCOPE, "binding": binding_pin,
            "construction_actual": b["construction_actual"], "recovery_actual": b["recovery_actual"],
            "artifact": receipt["artifact"], "copy_receipt": copy_receipt_pin,
            "result_prefix": RESULT_PREFIX, "files": files,
            "whole_result": result_pin, "part_bytes": 1048576,
            "receipt_admission_mode": b["receipt_admission_mode"],
            "frozen_receipt_binding": receipt["frozen_receipt_binding"],
            "recovery_numeric_job_id_binding": "PENDING_ROOT_PROVIDER_METADATA",
            "result_JSON_parsed": False, "result_semantics_admitted": False,
            "multipart_whole_Git_is_computed_only": True,
            "whole_ZIP_location": "Always-uploaded rescue artifact, not claimed as Git part custody.",
            "all_subject_original_decoder_calls": 0, "ref_mutations": 0,
            "old_scopes_reentered": False, "proof_acceptance": False, "P196": "UNRESOLVED"}
        raw = encode(manifest)
        need(len(raw) <= SMALL_CAP, "COMPLETE_RESULT_MANIFEST_CAP")
        q = write_new(publication.evidence / "recovery_manifest.json", raw)
        result = publication.api("POST", "/git/blobs",
                                {"content": raw.decode("utf-8"), "encoding": "utf-8"})
        need(result["sha"] == q["git_blob"], "MANIFEST_GIT_IDENTITY")
        entries = [{"path": RESULT_PREFIX + "/parts/" + git + ".raw",
                    "mode": "100644", "type": "blob", "sha": git} for git in sorted(cache)]
        entries.append({"path": RESULT_PREFIX + "/recovery_manifest.json",
                        "mode": "100644", "type": "blob", "sha": q["git_blob"]})
        tree = publication.api("POST", "/git/trees", {"base_tree": source["tree"]["sha"], "tree": entries})
        need(type(tree["sha"]) is str and HEX40.fullmatch(tree["sha"]), "RESULT_TREE")
        commit = publication.api("POST", "/git/commits", {
            "message": "Preserve original196 whole construction result bytes; no semantic acceptance",
            "tree": tree["sha"], "parents": [publication.candidate]})
        need(HEX40.fullmatch(commit["sha"]) and commit["tree"]["sha"] == tree["sha"] and
             [x["sha"] for x in commit["parents"]] == [publication.candidate], "RESULT_COMMIT")
        pointer = {"kind": "ORIGINAL196_WHOLE_RESULT_RECOVERY_POINTER",
            "status": "IMMUTABLE_CUSTODY_CREATED_READBACK_PENDING", "commit": commit["sha"],
            "tree": tree["sha"], "parent": publication.candidate, "prefix": RESULT_PREFIX,
            "manifest": q, "calls": publication.calls, "subject_calls": 0,
            "proof_acceptance": False}
        save(publication.evidence / "publication_receipt.json", pointer)
        return pointer
    try:
        return deadline_call(480, perform)
    except BaseException as error:
        save(publication.evidence / "publication_failure.json", {
            "state": "FAILED_OR_UNKNOWN_CLOSED_NO_RETRY", "error_class": type(error).__name__,
            "calls": publication.calls, "subject_calls": 0, "ref_mutations": 0})
        raise
