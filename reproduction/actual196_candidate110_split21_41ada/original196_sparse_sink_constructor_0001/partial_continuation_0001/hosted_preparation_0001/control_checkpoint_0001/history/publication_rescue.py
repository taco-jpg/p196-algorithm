"""Distinct rescue-ZIP byte custody and publication. No constructor or prior-copy entry."""
import base64
import hashlib
import os
from pathlib import Path
import time
import urllib.request
import zipfile

RESCUE_PRIMITIVE_SHA = "811de08371b12e64a2b3a10590c0da163c6157d6414970a7f1880b7ee1cb7987"
PRIOR_VALIDATOR_SHA = "f64e97b78c031eca2ebdcc00f0a5de1d76c00b0fe0af5e4e01c39f40d5d2e63f"
for filename, expected in (("rescue_archive_parts.py", RESCUE_PRIMITIVE_SHA),
                           ("whole_result_recovery.py", PRIOR_VALIDATOR_SHA)):
    if hashlib.sha256((Path(__file__).parent / filename).read_bytes()).hexdigest() != expected:
        raise RuntimeError("FROZEN_RESCUE_SOURCE_IDENTITY")
from cohort_common import inventory
from rescue_archive_parts import (need, integer, HEX40, HEX64, parse, encode, pin, read,
    file_pin, compare, write_new, save, new_directory, absolute_plain, regular,
    NoRedirect, fetch_metadata_once, download_once, zip_inventory, copy_verified_zip_member,
    PartsPublisher, PART_BYTES, RESULT_PREFIX, safe_error)
from whole_result_recovery import (exact_pin, actual, deadline_call, validate_receipts,
                                  FROZEN_CONSTRUCTION_SOURCES)

SCOPE = "original196-publication-rescue-0001"
BRANCH = "research/41ada-original196-publication-rescue-0001"
WORKFLOW = ".github/workflows/research-41ada-original196-publication-rescue-0001.yml"
JOB = "rescue-publication"
DESTINATION = Path("/tmp/p196_original196_publication_rescue_0001")
SMALL_CAP = 1024 * 1024
MANIFEST_CAP = 4 * 1024 * 1024
BUNDLE_CAP = 576 * 1024 * 1024
BUNDLE_FILES = 1088
RESULT_CAP = 128 * 1024 * 1024
STATE = {"phase": "NOT_ENTERED", "phase_ordinal": 0, "copy_calls": None,
         "manifest": None, "publication_calls": None}

CONSTRUCTION_ACTUAL = {"candidate_sha": "d73c9adf90e652aef38f9a7d6d8652e1d0003af7", "source_parent": "bd28431809d0b4caf13dca9d82b361ba07f0fc81", "run_id": 52339558976, "job_id": 161879082584, "attempt": 1, "event": "push", "branch": "research/41ada-original196-sparse-sink-construction-0001", "workflow_path": ".github/workflows/research-41ada-original196-sparse-sink-construction-0001.yml", "job_name": "construct-original196"}
CONSTRUCTION_ENVIRONMENT = {"candidate_sha": "d73c9adf90e652aef38f9a7d6d8652e1d0003af7", "run_id": "52339558976", "attempt": "1", "event": "push", "branch": "research/41ada-original196-sparse-sink-construction-0001", "repository": "taco-jpg/p196-algorithm", "logical_job": "construct-original196"}
ORIGINAL_ARTIFACT = {"id": 18069390520, "name": "p196-original196-sparse-sink-construction-0001-52339558976-1", "bytes": 4727758, "sha256": "0e7181c41b67f4f641480a0a8abe7858a7357cac9641e734b0c79a9c7c29dcfc"}
FAILED_RECOVERY_ACTUAL = {"candidate_sha": "1373ae26eebb2d6d290f18fde1ed03d2a130755e", "source_parent": "407525ba41087f3bafbfd0b686bdc409088a6c7d", "run_id": 52345560648, "job_id": 161899623549, "attempt": 1, "event": "push", "branch": "research/41ada-original196-whole-result-recovery-0001", "workflow_path": ".github/workflows/research-41ada-original196-whole-result-recovery-0001.yml", "job_name": "recover-whole-result"}
RESCUE_ARTIFACT = {"id": 18070567678, "name": "p196-original196-whole-result-recovery-0001-52345560648-1", "bytes": 13189120, "sha256": "51dbff3c7e11499591670c349d3a4c7b966d8d2717a2a9cd9d8a10d27f72da51"}
PRIOR_INPUTS = {"schema": "p196.original196.whole_result_recovery.inputs.v1", "receipt_admission_mode": "WHOLE_ZIP_RECEIPT_BOOTSTRAP", "construction_actual": {"candidate_sha": "d73c9adf90e652aef38f9a7d6d8652e1d0003af7", "source_parent": "bd28431809d0b4caf13dca9d82b361ba07f0fc81", "run_id": 52339558976, "job_id": 161879082584, "attempt": 1, "event": "push", "branch": "research/41ada-original196-sparse-sink-construction-0001", "workflow_path": ".github/workflows/research-41ada-original196-sparse-sink-construction-0001.yml", "job_name": "construct-original196"}, "construction_environment": {"candidate_sha": "d73c9adf90e652aef38f9a7d6d8652e1d0003af7", "run_id": "52339558976", "attempt": "1", "event": "push", "branch": "research/41ada-original196-sparse-sink-construction-0001", "repository": "taco-jpg/p196-algorithm", "logical_job": "construct-original196"}, "artifact": {"id": 18069390520, "name": "p196-original196-sparse-sink-construction-0001-52339558976-1", "bytes": 4727758, "sha256": "0e7181c41b67f4f641480a0a8abe7858a7357cac9641e734b0c79a9c7c29dcfc"}, "target_result": None, "receipt_pins": {"node_receipt.json": None, "execution_receipt.json": None}, "source_only": False, "status": "ROOT_EXPLICITLY_SELECTED_WHOLE_ZIP_RECEIPT_BOOTSTRAP", "automatic_fallback": False, "result_semantics_admitted": False}
PRIOR_INPUT_PIN = {"bytes": 1433, "sha256": "d3808aa813887d4ceabfb26d38afcdc15e4317cf095dd34acda0100ee3cd1261", "git_blob": "c04de2cc52c83a7005509ba482d3ad168fd38769"}
PRIOR_COPY_RESERVATION = {"schema": "p196.original196.whole_result_recovery.Root_reservation.v1", "status": "ROOT_RESERVED_SINGLE_ORIGINAL196_WHOLE_RESULT_COPY", "authorized": True, "scope_id": "original196-whole-result-recovery-0001", "repository": "taco-jpg/p196-algorithm", "source_parent": "407525ba41087f3bafbfd0b686bdc409088a6c7d", "branch": "research/41ada-original196-whole-result-recovery-0001", "workflow_path": ".github/workflows/research-41ada-original196-whole-result-recovery-0001.yml", "job_name": "recover-whole-result", "attempt": 1, "event": "push", "actual_candidate_sha": None, "actual_run_id": None, "actual_job_id": None, "runtime_projection": "EXACT_GITHUB_CONTEXT_AND_LOCAL_SOLE_PARENT", "receipt_admission_mode": "WHOLE_ZIP_RECEIPT_BOOTSTRAP", "bootstrap_authorized": True, "retry_budget": 0, "one_shot": True, "control_index_sha256": "8dff0120b621b93336b2532f36e9b80cdc450fe34ffb269675e07f788aff258b", "recovery_inputs": {"bytes": 1433, "sha256": "d3808aa813887d4ceabfb26d38afcdc15e4317cf095dd34acda0100ee3cd1261", "git_blob": "c04de2cc52c83a7005509ba482d3ad168fd38769"}, "review_pins": {"independent": {"bytes": 53623, "sha256": "ccfee0877a95d4ac54334bc8cd0e3862c670b0fc2492786f3062712f7f723e4a", "git_blob": "d884be3ea1444b03ee31d87c12fac6cb3645659b"}, "Root": {"bytes": 5035, "sha256": "f9947bc6819a2fdec457bb70920f3b218653835ab4d5a3d664d96ce3fb903965", "git_blob": "cdf6ca2f015c50c2b1f06f5418db49bc530c5b0b"}}, "Root_reservation_commit": "0bf19432b7d954d8a4a5e977741ec9712546e3c1", "reservation_role": "COPY", "Root_publication_reservation": {"bytes": 1778, "sha256": "c9b07203bb771d64ae19d86efd54914399b386b832f7bd2825057164a2d9db62", "git_blob": "0187ce4338bb1b395ec2c007750c469f26b24db8"}, "calls": {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1}, "seconds": 600}
PRIOR_COPY_PIN = {"bytes": 1956, "sha256": "d4ce49034796b5f39179d36180b3acb0640ed044013f65abc6176b065154370b", "git_blob": "458e12a25ac9f0efb0bd06d9f0de4f6ad0fea1be"}
PRIOR_PUBLICATION_RESERVATION = {"schema": "p196.original196.whole_result_recovery.Root_reservation.v1", "status": "ROOT_RESERVED_SINGLE_ORIGINAL196_WHOLE_RESULT_PUBLICATION", "authorized": True, "scope_id": "original196-whole-result-recovery-0001", "repository": "taco-jpg/p196-algorithm", "source_parent": "407525ba41087f3bafbfd0b686bdc409088a6c7d", "branch": "research/41ada-original196-whole-result-recovery-0001", "workflow_path": ".github/workflows/research-41ada-original196-whole-result-recovery-0001.yml", "job_name": "recover-whole-result", "attempt": 1, "event": "push", "actual_candidate_sha": None, "actual_run_id": None, "actual_job_id": None, "runtime_projection": "EXACT_GITHUB_CONTEXT_AND_LOCAL_SOLE_PARENT", "receipt_admission_mode": "WHOLE_ZIP_RECEIPT_BOOTSTRAP", "bootstrap_authorized": True, "retry_budget": 0, "one_shot": True, "control_index_sha256": "8dff0120b621b93336b2532f36e9b80cdc450fe34ffb269675e07f788aff258b", "recovery_inputs": {"bytes": 1433, "sha256": "d3808aa813887d4ceabfb26d38afcdc15e4317cf095dd34acda0100ee3cd1261", "git_blob": "c04de2cc52c83a7005509ba482d3ad168fd38769"}, "review_pins": {"independent": {"bytes": 53623, "sha256": "ccfee0877a95d4ac54334bc8cd0e3862c670b0fc2492786f3062712f7f723e4a", "git_blob": "d884be3ea1444b03ee31d87c12fac6cb3645659b"}, "Root": {"bytes": 5035, "sha256": "f9947bc6819a2fdec457bb70920f3b218653835ab4d5a3d664d96ce3fb903965", "git_blob": "cdf6ca2f015c50c2b1f06f5418db49bc530c5b0b"}}, "Root_reservation_commit": "0bf19432b7d954d8a4a5e977741ec9712546e3c1", "reservation_role": "PUBLICATION", "calls": {"metadata_GET": 16, "blob_POST": 256, "tree_POST": 1, "commit_POST": 1}, "seconds": 480}
PRIOR_PUBLICATION_PIN = {"bytes": 1778, "sha256": "c9b07203bb771d64ae19d86efd54914399b386b832f7bd2825057164a2d9db62", "git_blob": "0187ce4338bb1b395ec2c007750c469f26b24db8"}
PRIOR_PLAN_PIN = {"bytes": 7510, "sha256": "760ae93a4e2801ce38d5250c99a1259ec2ac471f37e5e7fca0afcf1138190edb", "git_blob": "289850b72ef9a44181a5bb0348126a9bfb58e209"}
PRIOR_INDEX_PIN = {"bytes": 1497, "sha256": "8dff0120b621b93336b2532f36e9b80cdc450fe34ffb269675e07f788aff258b", "git_blob": "e54bde514f496690829ac1578eecba4721d61163"}


def phase(name, detail=None):
    STATE["phase"] = name
    STATE["phase_ordinal"] += 1
    if DESTINATION.is_dir() and not DESTINATION.is_symlink():
        save(DESTINATION / "phases" / ("%03d_%s.json" % (STATE["phase_ordinal"], name)),
             {"phase": name, "ordinal": STATE["phase_ordinal"], "detail": detail,
              "automatic_retry": False, "subject_calls": 0})


def checked_binding(raw, expected):
    exact_pin(expected, SMALL_CAP)
    compare(pin(raw), expected)
    b = parse(raw)
    need(type(b) is dict and b.get("schema") ==
         "p196.original196.publication_rescue.actual_binding.v1" and
         b.get("status") == "ROOT_BOUND_SINGLE_RESCUE_ZIP_PUBLICATION" and
         b.get("scope_id") == SCOPE and b.get("repository") == "taco-jpg/p196-algorithm" and
         b.get("source_only") is False, "BOUND_RESCUE_SCOPE")
    need(b.get("receipt_admission_mode") == "VERIFIED_RESCUE_ZIP_ONLY" and
         b.get("rescue_artifact") == RESCUE_ARTIFACT and
         b.get("failed_recovery_actual") == FAILED_RECOVERY_ACTUAL and
         b.get("construction_actual") == CONSTRUCTION_ACTUAL and
         b.get("construction_environment") == CONSTRUCTION_ENVIRONMENT and
         b.get("original_artifact") == ORIGINAL_ARTIFACT, "EXACT_TWO_HISTORICAL_SCOPES")
    r = actual(b["current_actual"], True)
    need(r["candidate_sha"] not in
         (CONSTRUCTION_ACTUAL["candidate_sha"], FAILED_RECOVERY_ACTUAL["candidate_sha"]) and
         r["run_id"] not in (CONSTRUCTION_ACTUAL["run_id"], FAILED_RECOVERY_ACTUAL["run_id"]) and
         r["branch"] == BRANCH and r["workflow_path"] == WORKFLOW and r["job_name"] == JOB,
         "DISTINCT_NEW_RESCUE_ACTUAL")
    expected_environment = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": b["repository"],
        "GITHUB_SHA": r["candidate_sha"], "GITHUB_RUN_ID": str(r["run_id"]),
        "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
        "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_REF_NAME": BRANCH,
        "GITHUB_JOB": JOB,
        "GITHUB_WORKFLOW_REF": b["repository"] + "/" + WORKFLOW + "@refs/heads/" + BRANCH}
    need(all(os.environ.get(k) == v for k, v in expected_environment.items()),
         "EXACT_RESCUE_RUNTIME")
    need(b.get("automatic_fallback") is False and
         b.get("original_artifact_fetch_allowed") is False and
         b.get("nested_original_ZIP_open_allowed") is False and
         b.get("result_JSON_parsed") is False and b.get("result_semantics_admitted") is False and
         b.get("proof_acceptance") is False and b.get("old_scopes_reentered") is False and
         b.get("current_numeric_job_id_binding") == "PENDING_ROOT_PROVIDER_METADATA",
         "OPAQUE_RESCUE_BOUNDARIES")
    for key, status, calls, seconds in (
        ("Root_copy_reservation", "ROOT_RESERVED_SINGLE_ORIGINAL196_RESCUE_ZIP_COPY",
         {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1}, 600),
        ("Root_publication_reservation", "ROOT_RESERVED_SINGLE_ORIGINAL196_RESCUE_PUBLICATION",
         {"metadata_GET": 16, "blob_POST": 4096, "tree_POST": 1, "commit_POST": 1}, 900)):
        q = b[key]
        need(type(q) is dict and q.get("schema") ==
             "p196.original196.publication_rescue.Root_reservation.v1" and
             q.get("status") == status and q.get("scope_id") == SCOPE and
             q.get("authorized") is True and q.get("one_shot") is True and
             q.get("retry_budget") == 0 and q.get("actual") == r and
             q.get("receipt_admission_mode") == "VERIFIED_RESCUE_ZIP_ONLY" and
             q.get("calls") == calls and q.get("seconds") == seconds and
             type(q.get("Root_reservation_commit")) is str and
             HEX40.fullmatch(q["Root_reservation_commit"]),
             "SEPARATE_CURRENT_ROOT_RESERVATION")
    need(b["Root_copy_reservation"]["Root_reservation_commit"] ==
         b["Root_publication_reservation"]["Root_reservation_commit"],
         "CURRENT_CHECKPOINT_TWO_ROLES")
    return b


def old_expected_binding():
    r = dict(FAILED_RECOVERY_ACTUAL, job_id=None)
    return {
        "schema": "p196.original196.whole_result_recovery.actual_binding.v1",
        "status": "ROOT_BOUND_SINGLE_WHOLE_RESULT_RECOVERY",
        "scope_id": "original196-whole-result-recovery-0001",
        "source_only": False, "repository": "taco-jpg/p196-algorithm",
        "construction_operations": CONSTRUCTION_ACTUAL["source_parent"],
        "construction_actual": CONSTRUCTION_ACTUAL, "recovery_actual": r,
        "recovery_numeric_job_id_binding": "PENDING_ROOT_PROVIDER_METADATA",
        "artifact": ORIGINAL_ARTIFACT, "construction_environment": CONSTRUCTION_ENVIRONMENT,
        "target_result": PRIOR_INPUTS["target_result"], "receipt_pins": PRIOR_INPUTS["receipt_pins"],
        "receipt_admission_mode": "WHOLE_ZIP_RECEIPT_BOOTSTRAP", "bootstrap_authorized": True,
        "automatic_fallback": False,
        "Root_copy_reservation": dict(PRIOR_COPY_RESERVATION, actual=r),
        "Root_publication_reservation": dict(PRIOR_PUBLICATION_RESERVATION, actual=r),
        "result_semantics_admitted": False, "proof_acceptance": False,
        "old_scopes_reentered": False, "control_index": PRIOR_INDEX_PIN,
        "recovery_plan": PRIOR_PLAN_PIN, "review_pins": PRIOR_COPY_RESERVATION["review_pins"],
        "Root_input_pin": PRIOR_INPUT_PIN, "Root_copy_pin": PRIOR_COPY_PIN,
        "Root_publication_pin": PRIOR_PUBLICATION_PIN}


def prior_copy_admission(b, file_rows):
    """Receipt-only validation. The construction result and nested original ZIP stay opaque."""
    by_name = {r["member"]: r for r in file_rows}
    matches = [name for name in by_name
               if name == "copy_receipt.json" or name.endswith("/copy_receipt.json")]
    need(len(matches) == 1, "UNIQUE_COMPLETE_PRIOR_COPY_RECEIPT_REQUIRED")
    copy_name = matches[0]
    parent = copy_name.rsplit("/", 1)[0] + "/" if "/" in copy_name else ""
    def member(name):
        key = parent + name
        need(key in by_name, "MISSING_PRIOR_COPY_MEMBER")
        row = by_name[key]
        return DESTINATION / "rescued" / key, {
            field: row[field] for field in ("bytes", "sha256", "git_blob")}
    def metadata(name):
        path, q = member(name)
        need(0 < q["bytes"] <= SMALL_CAP, "BOUNDED_PRIOR_METADATA")
        return parse(read(path, q, SMALL_CAP)), q
    prior, prior_pin = metadata("actual_binding.raw.json")
    need(encode(prior) == encode(old_expected_binding()),
         "EXACT_TYPED_PRIOR_RUNTIME_AND_ROOT_AUTHORITIES")
    receipt, receipt_pin = metadata("copy_receipt.json")
    need(receipt.get("schema") == "p196.original196.whole_result_recovery.copy_receipt.v1" and
         receipt.get("status") == "COMPLETE_WHOLE_RESULT_BYTE_CUSTODY_PENDING_INDEPENDENT_REVIEW" and
         receipt.get("binding") == prior_pin and
         receipt.get("construction_actual") == CONSTRUCTION_ACTUAL and
         receipt.get("recovery_actual") == prior["recovery_actual"] and
         receipt.get("artifact") == ORIGINAL_ARTIFACT and
         receipt.get("receipt_admission_mode") == "WHOLE_ZIP_RECEIPT_BOOTSTRAP" and
         receipt.get("attempts") ==
           {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1} and
         all(receipt.get(k) is False for k in
             ("result_JSON_parsed", "result_semantics_admitted", "old_scopes_reentered")) and
         all(receipt.get(k) == 0 for k in
             ("constructor_calls", "exporter_calls", "proof_calls", "original_calls", "decoder_calls")),
         "COMPLETE_PRIOR_COPY_RECEIPT_FIELDS")
    driver, driver_pin = metadata("recovered/node_receipt.json")
    execution, execution_pin = metadata("recovered/execution_receipt.json")
    result_pin = validate_receipts(prior, driver, execution)
    result_path, observed_result = member("recovered/construction_result.json")
    compare(observed_result, result_pin)
    compare(file_pin(result_path), result_pin)
    need(receipt["result"] == {
        "path": "construction_result.json",
        "absolute": "/tmp/p196_original196_whole_result_recovery_0001/recovered/construction_result.json",
        **result_pin}, "EXACT_PRIOR_RESULT_DESCRIPTOR")
    need(receipt["saved_receipts"] == {
        "node_receipt.json": driver_pin, "execution_receipt.json": execution_pin},
        "EXACT_PRIOR_RECEIPT_PINS")
    resolved, resolved_pin = metadata("receipt_binding_frozen.json")
    compare(resolved_pin, exact_pin(receipt["frozen_receipt_binding"], SMALL_CAP))
    need(resolved.get("schema") == "p196.original196.recovery.frozen_receipt_binding.v1" and
         resolved.get("receipt_admission_mode") == "WHOLE_ZIP_RECEIPT_BOOTSTRAP" and
         resolved.get("artifact") == ORIGINAL_ARTIFACT and
         resolved.get("target_result") == result_pin and
         resolved.get("receipt_pins") == receipt["saved_receipts"] and
         resolved.get("Root_supplied_target_result") == PRIOR_INPUTS["target_result"] and
         resolved.get("Root_supplied_receipt_pins") == PRIOR_INPUTS["receipt_pins"] and
         resolved.get("construction_actual") == CONSTRUCTION_ACTUAL and
         resolved.get("construction_environment") == CONSTRUCTION_ENVIRONMENT and
         resolved.get("all_available_whole_pins_agree") is True and
         resolved.get("whole_ZIP_verified_before_receipt_read") is True and
         resolved.get("result_JSON_parsed") is False and
         resolved.get("result_semantics_admitted") is False, "EXACT_PRIOR_FROZEN_BINDING")
    selected, selected_pin = metadata("selected_members.json")
    need(selected.get("files") == receipt["selected_members"] and
         selected.get("frozen_construction_sources") == resolved["frozen_construction_sources"] and
         selected.get("result_payload_inspected") is False, "EXACT_PRIOR_SELECTION")
    sources = {}
    for role, expected in FROZEN_CONSTRUCTION_SOURCES.items():
        path, observed = member("construction_sources/" + role + ".raw")
        required = {key: expected[key] for key in ("bytes", "sha256", "git_blob")}
        compare(observed, required)
        compare(file_pin(path), required)
        source_row = resolved["frozen_construction_sources"][role]
        need(source_row.get("member") == expected["suffix"] or
             source_row.get("member", "").endswith("/" + expected["suffix"]),
             "PRIOR_SOURCE_MEMBER_SUFFIX")
        compare(source_row, required)
        sources[role] = observed
    archived, archive_record_pin = metadata("whole_archive_verified.json")
    need(archived.get("binding") == CONSTRUCTION_ACTUAL and
         archived.get("artifact") == ORIGINAL_ARTIFACT and
         archived.get("whole_identity_before_ZIP_open") is True and
         archived.get("subject_calls") == 0, "PRIOR_ORIGINAL_ARCHIVE_RECEIPT")
    archive_path, archive_pin = member("artifact.zip")
    compare(archive_pin, ORIGINAL_ARTIFACT)
    need(archived["archive"] == {
        "bytes": archive_pin["bytes"], "sha256": archive_pin["sha256"],
        "computed_git_blob": archive_pin["git_blob"]}, "PRIOR_OPAQUE_ARCHIVE_WHOLE_PIN")
    for name in ("artifact_metadata.raw.json", "artifact_selector_frozen.json", "archive_index.json",
                 "copy_claim.json", "metadata_attempt.json", "archive_API_attempt.json",
                 "signed_redirect_attempt.json"):
        member(name)
    return {
        "status": "COMPLETE_PRIOR_COPY_VERIFIED_BYTES_ONLY",
        "copy_receipt_member": copy_name, "copy_receipt": receipt_pin,
        "actual_binding": prior_pin, "frozen_receipt_binding": resolved_pin,
        "selected_members": selected_pin, "original_archive_receipt": archive_record_pin,
        "original_archive_opaque_file": archive_pin, "original_archive_opened": False,
        "result_member": parent + "recovered/construction_result.json", "result": result_pin,
        "driver_receipt": driver_pin, "execution_receipt": execution_pin,
        "prior_reported_result_status": driver["result_status"],
        "construction_sources": sources,
        "construction_actual": CONSTRUCTION_ACTUAL, "failed_recovery_actual": FAILED_RECOVERY_ACTUAL,
        "prior_recovery_numeric_job_id": "Root provider metadata; saved runtime job_id was null",
        "prior_URLerror_stage": "UNKNOWN",
        "prior_publication_POST_outcomes": "NOT_RECLASSIFIED; exact available ledgers preserved",
        "result_JSON_parsed": False, "result_semantics_admitted": False,
        "proof_acceptance": False}


def copy_rescue_once(binding_raw, binding_pin, token):
    b = checked_binding(binding_raw, binding_pin)
    root = new_directory(DESTINATION)
    write_new(root / "actual_binding.raw.json", binding_raw)
    save(root / "copy_claim.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding_pin,
        "artifact": RESCUE_ARTIFACT, "Root_reservation": b["Root_copy_reservation"],
        "original_artifact_requests": 0, "subject_calls": 0})
    counters = {"metadata_GET": 0, "archive_API_GET": 0, "signed_redirect_GET": 0}
    STATE["copy_calls"] = counters
    def perform():
        phase("RESCUE_METADATA")
        opener = urllib.request.build_opener(NoRedirect())
        frozen = fetch_metadata_once(opener, FAILED_RECOVERY_ACTUAL, RESCUE_ARTIFACT,
                                     root, token, counters)
        phase("RESCUE_ARCHIVE")
        archive = download_once(opener, FAILED_RECOVERY_ACTUAL, frozen, root, token, counters)
        phase("COMPLETE_RESCUE_ZIP_VERIFIED")
        archive_pin = file_pin(archive)
        with zipfile.ZipFile(archive, "r") as zf:
            members, index = zip_inventory(zf)
            write_new(root / "archive_index.json", encode({
                "schema": "p196.original196.publication_rescue.zip_inventory.v1",
                "artifact": frozen, "whole_ZIP": archive_pin, "members": index,
                "only_new_rescue_ZIP_opened": True, "nested_ZIPs_opened": False}))
            rows = []
            phase("EXTRACT_RESCUE_BYTES")
            for name, info in sorted(members.items()):
                if info.is_dir():
                    continue
                q = copy_verified_zip_member(zf, info, root / "rescued" / name)
                rows.append({"member": name, **q})
            compare(file_pin(archive), archive_pin)
        need(len(rows) <= 1024 and sum(x["bytes"] for x in rows) <= 544 * 1024 * 1024,
             "COMPLETE_RESCUE_EXTRACTION_CAPS")
        inventory_pin = save(root / "extracted_files.json", {
            "schema": "p196.original196.publication_rescue.extracted_files.v1",
            "status": "COMPLETE_VERIFIED_RESCUE_BYTES",
            "artifact": frozen, "whole_ZIP": archive_pin, "files": rows,
            "regular_files": len(rows), "total_bytes": sum(x["bytes"] for x in rows),
            "all_regular_members_preserved": True})
        phase("PRIOR_COPY_RECEIPTS_ONLY")
        try:
            admission = prior_copy_admission(b, rows)
        except Exception as error:
            if isinstance(error, (TimeoutError, MemoryError)):
                raise
            admission = {
                "status": "DIAGNOSTICS_ONLY_PRIOR_COPY_NOT_ADMITTED",
                **safe_error(error), "whole_result_admitted": False,
                "all_available_regular_files_preserved": True,
                "prior_URLerror_stage": "UNKNOWN",
                "prior_publication_POST_outcomes": "UNKNOWN_UNLESS_SEPARATE_SAVED_EVIDENCE_REVIEW",
                "original_artifact_requests": 0, "nested_original_ZIP_opened": False,
                "automatic_recovery_or_constructor_retry": False,
                "result_JSON_parsed": False, "result_semantics_admitted": False,
                "proof_acceptance": False}
        admission_pin = save(root / "prior_copy_admission.json", admission)
        phase("RESCUE_COPY_COMPLETE", {"admission": admission["status"]})
        need(counters == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1},
             "EXACT_RESCUE_COPY_CALLS")
        receipt = {
            "schema": "p196.original196.publication_rescue.copy_receipt.v1",
            "status": "COMPLETE_RESCUE_BYTES_PENDING_INDEPENDENT_REVIEW",
            "binding": binding_pin, "current_actual": b["current_actual"],
            "failed_recovery_actual": FAILED_RECOVERY_ACTUAL,
            "construction_actual": CONSTRUCTION_ACTUAL, "artifact": frozen,
            "whole_ZIP": archive_pin, "extracted_inventory": inventory_pin,
            "admission": admission_pin, "admission_status": admission["status"],
            "attempts": counters, "subject_calls": 0, "old_scopes_reentered": False,
            "original_artifact_requests": 0, "nested_ZIPs_opened": False,
            "result_JSON_parsed": False, "result_semantics_admitted": False,
            "proof_acceptance": False}
        save(root / "copy_receipt.json", receipt)
        return receipt
    try:
        return deadline_call(600, perform)
    except BaseException as error:
        save(root / "copy_failure.json", {
            "state": "FAILED_OR_UNKNOWN_CLOSED_NO_RETRY", **safe_error(error),
            "phase": STATE["phase"], "calls": counters, "archive_and_available_bytes_retained": True,
            "automatic_retry": False, "original_artifact_requests": 0, "subject_calls": 0})
        raise


def prepare_publication_once(binding_raw, binding_pin, copy_receipt_pin, token):
    b = checked_binding(binding_raw, binding_pin)
    receipt = parse(read(DESTINATION / "copy_receipt.json", copy_receipt_pin, SMALL_CAP))
    need(receipt.get("status") == "COMPLETE_RESCUE_BYTES_PENDING_INDEPENDENT_REVIEW" and
         receipt.get("binding") == binding_pin and
         receipt.get("current_actual") == b["current_actual"] and
         receipt.get("artifact") == RESCUE_ARTIFACT, "EXACT_NEW_COPY_BEFORE_PLAN")
    publication = PartsPublisher(DESTINATION / "publication", token,
                                 b["current_actual"]["candidate_sha"])
    STATE["publication_calls"] = publication.calls
    save(publication.evidence / "prepare_claim.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "Root_reservation": b["Root_publication_reservation"],
        "copy_receipt": copy_receipt_pin, "metadata_or_POST_calls": 0, "seconds": 600})
    def perform():
        phase("LOCAL_PART_PLAN")
        base_rows = inventory(DESTINATION)
        rows = [{"path": r["path"], "absolute": str(DESTINATION / r["path"]),
                 **{k: r[k] for k in ("bytes", "sha256", "git_blob")}}
                for r in base_rows if not r["path"].startswith("publication/")]
        inventory_pin = save(publication.evidence / "source_inventory.json", {
            "schema": "p196.original196.publication_rescue.prepublication_inventory.v1",
            "files": [{k: v for k, v in r.items() if k != "absolute"} for r in rows],
            "publication_network_ledger_excluded_because_not_yet_created": True,
            "later_publication_ledgers_retained_by_always_upload": True})
        for name in ("prepare_claim.json", "source_inventory.json"):
            path = publication.evidence / name
            rows.append({"path": "current_publication/" + name, "absolute": str(path), **file_pin(path)})
        rows.sort(key=lambda r: r["path"])
        need(len(rows) <= BUNDLE_FILES and
             sum(not r["path"].startswith("rescued/") for r in rows) <= 64 and
             len({r["path"] for r in rows}) == len(rows) and
             sum(r["bytes"] for r in rows) <= BUNDLE_CAP, "COMPLETE_PUBLICATION_BUNDLE_CAPS")
        files, cache = publication.capture_parts(rows)
        need(len(cache) + 1 <= 3393, "DERIVED_PART_AND_MANIFEST_BOUND")
        manifest = {
            "schema": "p196.original196.publication_rescue.parts_manifest.v1",
            "status": "COMPLETE_LOCAL_BYTE_PLAN_PENDING_IMMUTABLE_PUBLICATION",
            "scope_id": SCOPE, "binding": binding_pin,
            "current_actual": b["current_actual"], "failed_recovery_actual": FAILED_RECOVERY_ACTUAL,
            "construction_actual": CONSTRUCTION_ACTUAL, "rescue_artifact": RESCUE_ARTIFACT,
            "copy_receipt": copy_receipt_pin, "admission": receipt["admission"],
            "admission_status": receipt["admission_status"], "result_prefix": RESULT_PREFIX,
            "files": files, "total_files": len(files), "total_bytes": sum(r["bytes"] for r in rows),
            "part_bytes": PART_BYTES, "unique_parts": len(cache), "planned_blob_POSTs": len(cache) + 1,
            "source_inventory": inventory_pin, "manifest_frozen_before_any_publication_network": True,
            "all_regular_rescue_files_included": True,
            "whole_rescue_ZIP_included_as_opaque_file": True,
            "previous_call_ledgers_retained_unchanged": True,
            "previous_unknown_POST_outcomes_preserved": True,
            "later_current_publication_ledger_location": "Always-uploaded complete rescue directory",
            "multipart_whole_Git_is_computed_only": True,
            "current_numeric_job_id_binding": "PENDING_ROOT_PROVIDER_METADATA",
            "subject_calls": 0, "original_artifact_requests": 0, "old_scopes_reentered": False,
            "result_JSON_parsed": False, "result_semantics_admitted": False,
            "proof_acceptance": False, "P196": "UNRESOLVED"}
        raw_manifest = encode(manifest)
        q = write_new(publication.evidence / "recovery_manifest.json", raw_manifest)
        STATE["manifest"] = q
        need(len(raw_manifest) <= MANIFEST_CAP, "WHOLE_MANIFEST_CAP_BEFORE_NETWORK")
        need(publication.calls == {"GET": 0, "blob": 0, "tree": 0, "commit": 0},
             "NO_PUBLICATION_NETWORK_BEFORE_COMPLETE_PLAN")
        ready = {"schema": "p196.original196.publication_rescue.plan_ready.v1",
            "status": "COMPLETE_PLAN_BEFORE_NETWORK", "binding": binding_pin,
            "manifest": q, "copy_receipt": copy_receipt_pin, "files": len(files),
            "unique_parts": len(cache), "planned_blob_POSTs": len(cache) + 1,
            "admission_status": receipt["admission_status"], "publication_calls": dict(publication.calls)}
        ready_pin = save(publication.evidence / "plan_ready.json", ready)
        print("PUBLICATION_RESCUE_LOCAL_PLAN_READY " + q["sha256"] + " " + str(q["bytes"]),
              flush=True)
        return {"ready": ready, "ready_pin": ready_pin, "manifest": manifest,
                "manifest_pin": q, "cache": cache, "publication": publication}
    try:
        return deadline_call(600, perform)
    except BaseException as error:
        save(publication.evidence / "preparation_failure.json", {
            "state": "FAILED_CLOSED_NO_PUBLICATION_RETRY", **safe_error(error),
            "phase": STATE["phase"], "manifest": STATE["manifest"],
            "publication_calls": dict(publication.calls), "all_available_bytes_retained": True})
        raise


def publish_prepared_once(binding_raw, binding_pin, prepared):
    b = checked_binding(binding_raw, binding_pin)
    publication = prepared["publication"]
    need(publication.evidence == DESTINATION / "publication" and
         publication.candidate == b["current_actual"]["candidate_sha"] and
         publication.calls == {"GET": 0, "blob": 0, "tree": 0, "commit": 0},
         "EXACT_UNENTERED_PREPARED_PUBLICATION")
    ready = parse(read(publication.evidence / "plan_ready.json", prepared["ready_pin"], SMALL_CAP))
    raw_manifest = read(publication.evidence / "recovery_manifest.json",
                        prepared["manifest_pin"], MANIFEST_CAP)
    need(ready == prepared["ready"] and ready["manifest"] == prepared["manifest_pin"] and
         parse(raw_manifest) == prepared["manifest"] and
         ready["binding"] == binding_pin, "SAME_COMPLETE_PRENETWORK_MANIFEST")
    save(publication.evidence / "network_claim.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding_pin,
        "Root_reservation": b["Root_publication_reservation"],
        "manifest": prepared["manifest_pin"], "part_bytes": PART_BYTES,
        "planned_blob_POSTs": ready["planned_blob_POSTs"]})
    publication.deadline = time.monotonic() + 900
    def perform():
        phase("PUBLICATION_PARENT")
        source = publication.api("GET", "/git/commits/" + publication.candidate,
                                 context={"phase": "CURRENT_PARENT", "manifest": prepared["manifest_pin"]})
        need(source["sha"] == publication.candidate and
             [x["sha"] for x in source["parents"]] == [b["current_actual"]["source_parent"]],
             "EXACT_NEW_RESCUE_CANDIDATE_PARENT")
        publication.target_absent(source["tree"]["sha"])
        phase("PUBLICATION_PARTS")
        for git, item in sorted(prepared["cache"].items()):
            raw = read(Path(item["local_path"]), item, PART_BYTES)
            result = publication.api("POST", "/git/blobs",
                {"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"},
                {"phase": "PART", "part": {k: item[k] for k in ("bytes", "sha256", "git_blob")},
                 "manifest": prepared["manifest_pin"]})
            need(result["sha"] == git, "PUBLISHED_PART_IDENTITY")
        phase("PUBLICATION_MANIFEST")
        q = prepared["manifest_pin"]
        result = publication.api("POST", "/git/blobs",
             {"content": raw_manifest.decode("utf-8"), "encoding": "utf-8"},
             {"phase": "COMPLETE_FROZEN_MANIFEST", "manifest": q})
        need(result["sha"] == q["git_blob"], "PUBLISHED_MANIFEST_IDENTITY")
        entries = [{"path": RESULT_PREFIX + "/parts/" + git + ".raw",
                    "mode": "100644", "type": "blob", "sha": git}
                   for git in sorted(prepared["cache"])]
        entries.append({"path": RESULT_PREFIX + "/recovery_manifest.json",
                        "mode": "100644", "type": "blob", "sha": q["git_blob"]})
        phase("PUBLICATION_TREE")
        tree = publication.api("POST", "/git/trees",
            {"base_tree": source["tree"]["sha"], "tree": entries},
            {"phase": "TREE", "manifest": q, "entries": len(entries)})
        need(type(tree.get("sha")) is str and HEX40.fullmatch(tree["sha"]), "RESULT_TREE")
        phase("PUBLICATION_COMMIT")
        commit = publication.api("POST", "/git/commits", {
            "message": "Preserve exact original196 rescue bytes and closed ledgers; no semantic acceptance",
            "tree": tree["sha"], "parents": [publication.candidate]},
            {"phase": "COMMIT", "tree": tree["sha"], "manifest": q})
        need(type(commit.get("sha")) is str and HEX40.fullmatch(commit["sha"]) and
             commit["tree"]["sha"] == tree["sha"] and
             [x["sha"] for x in commit["parents"]] == [publication.candidate], "RESULT_COMMIT")
        pointer = {"kind": "ORIGINAL196_PUBLICATION_RESCUE_POINTER",
            "status": "IMMUTABLE_RESCUE_CUSTODY_CREATED_READBACK_PENDING",
            "commit": commit["sha"], "tree": tree["sha"], "parent": publication.candidate,
            "prefix": RESULT_PREFIX, "manifest": q, "calls": dict(publication.calls),
            "copy_calls": STATE["copy_calls"], "admission_status": ready["admission_status"],
            "subject_calls": 0, "result_semantics_admitted": False, "proof_acceptance": False}
        save(publication.evidence / "publication_receipt.json", pointer)
        phase("PUBLICATION_COMPLETE")
        return pointer
    try:
        return deadline_call(900, perform)
    except BaseException as error:
        failure = {"state": "FAILED_OR_UNKNOWN_CLOSED_NO_RETRY", **safe_error(error),
            "phase": STATE["phase"], "manifest": prepared["manifest_pin"],
            "calls": dict(publication.calls), "last_request": publication.last_request,
            "last_complete_response": publication.last_response,
            "prior_POST_outcomes_not_reclassified": True, "subject_calls": 0,
            "ref_mutations": 0, "all_available_local_plan_parts_and_ledgers_retained": True}
        save(publication.evidence / "publication_failure.json", failure)
        raise
