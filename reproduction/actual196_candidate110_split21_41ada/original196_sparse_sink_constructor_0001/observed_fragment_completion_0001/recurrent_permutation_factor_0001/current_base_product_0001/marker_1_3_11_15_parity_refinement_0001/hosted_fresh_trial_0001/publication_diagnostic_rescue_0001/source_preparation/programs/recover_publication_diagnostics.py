#!/usr/bin/env python3
"""One separately reserved diagnostic recovery of a closed publication attempt.
No Git API, old publisher, constructor, trial, Lean or reference mutation.
"""
import argparse
import base64
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import urllib.request
import zipfile
from cohort_common import (CohortError, HEX40, need, parse, encode, pin, file_pin,
                           compare, read, write_new, save, at)
from product_archive_parts import (absolute_plain, new_directory, NoRedirect,
    fetch_metadata_once, download_once, zip_inventory, copy_member,
    copy_verified_zip_member)

REPO = "taco-jpg/p196-algorithm"
SCOPE = "original196_marker_1_3_11_15_publication_diagnostic_rescue0001"
PACKAGE_PREFIX = "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_permutation_factor_0001/current_base_product_0001/marker_1_3_11_15_parity_refinement_0001/hosted_fresh_trial_0001/publication_diagnostic_rescue_0001/source_preparation"
OUTPUT = Path("/tmp/p196_original196_marker_publication_diagnostics0001")
ORIGINAL = {
    "repository": "taco-jpg/p196-algorithm",
    "candidate_sha": "e82012ecb74f2a828bd00798c1fdbfbcfb8ff193",
    "candidate_tree": "6d44ccddf2aeef4bf7d909851ab76f6193fc52de",
    "run_id": 52486562802,
    "attempt": 1,
    "event": "push",
    "branch": "research/41ada-original196-recurrent-product-continuation-hosted-0001",
    "workflow_path": ".github/workflows/research-41ada-original196-recurrent-product-continuation-hosted-0001.yml",
    "subject_job_id": 162373970438,
    "subject_job_key": "run-marker-1-3-11-15-parity",
    "export_job_id": 162374195481,
    "export_job_key": "publish-marker-1-3-11-15-parity"
}
ARTIFACT = {
    "id": 18130566202,
    "name": "p196-original196-marker-1-3-11-15-parity-product-hosted-0001-publication-rescue-52486562802-1",
    "bytes": 7666091,
    "sha256": "7374be652767c03dfc3a704e1b0af07ed407d0e3d4e90d0ff66f89a50dfccd26"
}
PRIMARY_RESPONSE = {
    "bytes": 533,
    "git_blob": "88a68e786b5b0608f0a28bbbc3a4ac3b2068522b",
    "sha256": "411eac9edefe5b6b4bfc98bd0e9271b8f379a9e7c7cc4ad6d5c050e71e3117a1"
}
SUBJECT_MANIFEST = {
    "bytes": 205464,
    "git_blob": "97d54ab3d3c6cb7b061a2be9dcd2a15ee99c1691",
    "sha256": "47892e7e59924d7ed33995a17c0edad1ed2108f6d765546a1ec066af66364922"
}
PUBLICATION_DIRECTORY = "p196-original196-marker-1-3-11-15-parity-product-hosted-0001-publication"
PRIMARY_RELATIVE = "publication/requests/0001/response.raw"
SUBJECT_MANIFEST_RELATIVE = "subject_snapshot_manifest.json"
JOB_KEY = "recover-publication-diagnostics"
MAX_SECONDS = 600
MAX_METADATA = 262144
MAX_FILES = 16
MAX_FILE_BYTES = 32768
MAX_DIAGNOSTIC_BYTES = 131072
MAX_STDOUT_BYTES = 262144
MAX_STDOUT_LINE_BYTES = 65536
PROGRAM_PATHS = ("programs/recover_publication_diagnostics.py",
                 "programs/product_archive_parts.py", "programs/cohort_common.py")
AUTHORITY_PATHS = {"independent": "activation/independent_source.json",
                  "Root": "activation/Root_source.json",
                  "reservation": "activation/Root_reservation.json"}
MAXIMA = {"worker": 1, "artifact_metadata_GET": 1, "archive_API_GET": 1,
          "signed_redirect_GET": 1, "primary_diagnostic_JSON_parse": 1,
          "Git_API_GET": 0, "Git_blob_POST": 0, "Git_tree_POST": 0,
          "Git_commit_POST": 0, "ref_mutation": 0, "old_publisher": 0,
          "original": 0, "subject": 0, "constructor": 0, "trial": 0,
          "compiler": 0, "kernel": 0, "retry": 0}

def safe_error(error):
    value = str(error) if isinstance(error, CohortError) else type(error).__name__
    return value if re.fullmatch(r"[A-Za-z0-9_]{1,160}", value) else "ERROR_TEXT_OMITTED"

def timeout(_signum, _frame):
    raise TimeoutError("DIAGNOSTIC_RECOVERY_TOTAL_DEADLINE")

def strict_equal(actual, expected):
    return encode(actual) == encode(expected)

def limits():
    return {"seconds": MAX_SECONDS, "diagnostic_files": MAX_FILES,
            "diagnostic_file_bytes": MAX_FILE_BYTES,
            "diagnostic_total_bytes": MAX_DIAGNOSTIC_BYTES,
            "metadata_bytes": MAX_METADATA, "stdout_total_bytes": MAX_STDOUT_BYTES,
            "stdout_line_bytes": MAX_STDOUT_LINE_BYTES, "retry_budget": 0}

def phase(context, name):
    context["phase"] = name
    save(OUTPUT / "phases" / ("%03d.json" % context["phase_sequence"]),
         {"phase": name, "elapsed_seconds": time.monotonic() - context["start"],
          "archive_calls": dict(context["archive_calls"]),
          "primary_diagnostic_JSON_parses": context["primary_diagnostic_JSON_parses"],
          "Git_API_calls": 0, "old_scopes_reentered": False})
    context["phase_sequence"] += 1

def emit(context, value):
    raw = (json.dumps(value, separators=(",", ":"), sort_keys=True,
                      ensure_ascii=True, allow_nan=False) + "\n").encode("ascii")
    need(len(raw) <= MAX_STDOUT_LINE_BYTES and
         context["stdout_bytes"] + len(raw) <= MAX_STDOUT_BYTES,
         "DIAGNOSTIC_STDOUT_BOUND")
    context["stdout_records"] += 1
    write_new(OUTPUT / "stdout_records" / ("%03d.json" % context["stdout_records"]), raw)
    context["stdout_bytes"] += len(raw)
    sys.stdout.write(raw.decode("ascii"))
    sys.stdout.flush()

def admit(args, context):
    phase(context, "SOURCE_AND_AUTHORITY_ADMISSION")
    package = absolute_plain(args.package)
    need(package == Path(os.environ["GITHUB_WORKSPACE"]) / PACKAGE_PREFIX,
         "EXACT_DIAGNOSTIC_PACKAGE_PATH")
    plan_pin = parse(args.plan_pin.encode("utf-8"))
    plan_raw = read(package / "rescue_plan.json", plan_pin, MAX_METADATA)
    plan = p = parse(plan_raw)
    need(encode(p) == plan_raw and
         p["schema"] == "p196.original196_marker_publication_diagnostic_rescue0001.plan.v1" and
         p["scope_id"] == SCOPE and p["source_only"] is True and
         p["execution_authorized"] is False and
         strict_equal(p["original_binding"], ORIGINAL) and
         strict_equal(p["artifact"], ARTIFACT) and
         strict_equal(p["primary_response"], PRIMARY_RESPONSE) and
         strict_equal(p["subject_manifest"], SUBJECT_MANIFEST) and
         p["output_root"] == str(OUTPUT) and
         strict_equal(p["limits"], limits()) and strict_equal(p["maxima"], MAXIMA),
         "EXACT_FROZEN_DIAGNOSTIC_PLAN")
    need([x["path"] for x in p["programs"]] == list(PROGRAM_PATHS), "EXACT_THREE_PROGRAMS")
    for record in p["programs"]:
        compare(file_pin(at(package, record["path"])), record)
    contract_raw = read(package / "source_contract.json", p["source_contract"], MAX_METADATA)
    contract = parse(contract_raw)
    need(encode(contract) == contract_raw and
         contract["schema"] == "p196.original196_marker_publication_diagnostic_rescue0001.source_contract.v1" and
         strict_equal(contract["original_binding"], ORIGINAL) and
         strict_equal(contract["artifact"], ARTIFACT) and
         strict_equal(contract["primary_response"], PRIMARY_RESPONSE) and
         strict_equal(contract["subject_manifest"], SUBJECT_MANIFEST) and
         strict_equal(contract["maxima"], MAXIMA), "EXACT_DIAGNOSTIC_SOURCE_CONTRACT")
    activation_pin = parse(args.activation_pin.encode("utf-8"))
    activation_raw = read(package / "activation/activation.json", activation_pin, MAX_METADATA)
    a = parse(activation_raw)
    need(encode(a) == activation_raw and set(a) ==
         {"schema", "scope_id", "status", "source_publication", "original_binding",
          "artifact", "primary_response", "subject_manifest", "plan", "branch",
          "workflow_path", "job_key", "attempt", "authorities", "Root_reservation_commit"},
         "CANONICAL_ACTIVATION_FIELDS")
    need(a["schema"] == "p196.original196_marker_publication_diagnostic_rescue0001.activation.v1" and
         a["scope_id"] == SCOPE and a["status"] == "ROOT_RESERVED_DIAGNOSTIC_RECOVERY_ONCE" and
         strict_equal(a["plan"], plan_pin) and strict_equal(a["original_binding"], ORIGINAL) and
         strict_equal(a["artifact"], ARTIFACT) and
         strict_equal(a["primary_response"], PRIMARY_RESPONSE) and
         strict_equal(a["subject_manifest"], SUBJECT_MANIFEST) and
         a["branch"] == ORIGINAL["branch"] and a["workflow_path"] == ORIGINAL["workflow_path"] and
         a["job_key"] == JOB_KEY and type(a["attempt"]) is int and a["attempt"] == 1,
         "EXACT_CURRENT_DIAGNOSTIC_ACTIVATION")
    publication = a["source_publication"]
    need(type(publication) is dict and set(publication) == {"commit", "tree"} and
         all(type(v) is str and HEX40.fullmatch(v) for v in publication.values()) and
         type(a["Root_reservation_commit"]) is str and HEX40.fullmatch(a["Root_reservation_commit"]),
         "CURRENT_SOURCE_AND_RESERVATION_COMMITS")
    need(set(a["authorities"]) == set(AUTHORITY_PATHS), "EXACT_AUTHORITY_ROLES")
    authorities = {}
    for role, name in AUTHORITY_PATHS.items():
        record = a["authorities"][role]
        need(set(record) == {"path", "bytes", "sha256", "git_blob"} and record["path"] == name,
             "AUTHORITY_PATH_AND_WHOLE_PIN")
        raw = read(at(package, name), record, MAX_METADATA)
        authorities[role] = parse(raw)
        write_new(OUTPUT / "authorities" / (role + ".json"), raw)
    shared = {"scope_id": SCOPE, "reviewed_commit": publication["commit"],
              "reviewed_tree": publication["tree"], "source_only": True,
              "source_executed": False, "all_current_fields_pass": True,
              "worker_sha256": p["programs"][0]["sha256"],
              "byte_library_sha256": p["programs"][1]["sha256"],
              "common_sha256": p["programs"][2]["sha256"],
              "plan_sha256": plan_pin["sha256"],
              "artifact_id": ARTIFACT["id"], "artifact_sha256": ARTIFACT["sha256"],
              "primary_response_sha256": PRIMARY_RESPONSE["sha256"],
              "subject_manifest_sha256": SUBJECT_MANIFEST["sha256"],
              "original_candidate": ORIGINAL["candidate_sha"],
              "worker_job_key": JOB_KEY, "original_scopes_reentered": False,
              "Git_API_calls": 0, "result_JSON_parses": 0}
    roles = {
        "independent": ("p196.independent.original196_marker_publication_diagnostic_rescue0001.source_review.v1",
                        "PASS_CURRENT_PUBLICATION_DIAGNOSTIC_RESCUE_SOURCE"),
        "Root": ("p196.root.original196_marker_publication_diagnostic_rescue0001.source_adoption.v1",
                 "ROOT_ACCEPTED_CURRENT_PUBLICATION_DIAGNOSTIC_RESCUE_SOURCE_PENDING_EXECUTION")}
    for role, (schema, status) in roles.items():
        value = authorities[role]
        need(value.get("schema") == schema and value.get("status") == status and
             all(k in value and strict_equal(value[k], v) for k, v in shared.items()) and
             value.get("unresolved_source_findings") == [], "GENUINE_CURRENT_SOURCE_AUTHORITY")
    needed = {"schema": "p196.root.original196_marker_publication_diagnostic_rescue0001.reservation.v1",
              "status": "ROOT_RESERVED_UNENTERED", "scope_id": SCOPE,
              "reviewed_commit": publication["commit"], "plan_sha256": plan_pin["sha256"],
              "original_binding": ORIGINAL, "artifact": ARTIFACT,
              "primary_response": PRIMARY_RESPONSE, "subject_manifest": SUBJECT_MANIFEST,
              "maxima": MAXIMA, "used": {key: 0 for key in MAXIMA},
              "original_scopes_closed": True, "Git_publication_authorized": False}
    need(all(k in authorities["reservation"] and strict_equal(authorities["reservation"][k], v)
             for k, v in needed.items()), "DISTINCT_DIAGNOSTIC_RESERVATION")
    candidate, run_id = os.environ.get("GITHUB_SHA", ""), os.environ.get("GITHUB_RUN_ID", "")
    need(HEX40.fullmatch(candidate) and candidate != ORIGINAL["candidate_sha"] and
         run_id.isdigit() and int(run_id) > 0 and int(run_id) != ORIGINAL["run_id"],
         "DISTINCT_REAL_WORKER_CANDIDATE_AND_RUN")
    env = {"GITHUB_REPOSITORY": REPO, "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
           "GITHUB_JOB": JOB_KEY, "GITHUB_REF": "refs/heads/" + a["branch"],
           "GITHUB_WORKFLOW_REF": REPO + "/" + a["workflow_path"] + "@refs/heads/" + a["branch"]}
    need(all(os.environ.get(key) == value for key, value in env.items()),
         "REAL_DIAGNOSTIC_WORKER_ENVIRONMENT")
    token = os.environ.pop("GH_TOKEN", "")
    need(token and "\n" not in token and "\r" not in token, "ARTIFACT_READ_TOKEN_REQUIRED")
    local = subprocess.run(["git", "rev-parse", "HEAD", "HEAD^@", "HEAD^{tree}", "HEAD^1^{tree}"],
        cwd=os.environ["GITHUB_WORKSPACE"], capture_output=True, text=True, check=True,
        timeout=10).stdout.splitlines()
    need(len(local) == 4 and local[0] == candidate and local[1] == publication["commit"] and
         HEX40.fullmatch(local[2]) and local[3] == publication["tree"],
         "LOCAL_WORKER_DIRECT_CHILD_OF_REVIEWED_SOURCE")
    worker = {"candidate": candidate, "candidate_tree": local[2], "parent": local[1],
              "run_id": int(run_id), "attempt": 1, "event": "push", "branch": a["branch"],
              "workflow_path": a["workflow_path"], "job_key": JOB_KEY,
              "numeric_job_id": None, "numeric_job_binding_pending_Root": True}
    write_new(OUTPUT / "rescue_plan.json", plan_raw)
    write_new(OUTPUT / "activation.json", activation_raw)
    save(OUTPUT / "preflight.json", {"status": "EXACT_DIAGNOSTIC_SOURCE_AND_AUTHORITY_PASS",
         "worker": worker, "original": ORIGINAL, "artifact": ARTIFACT,
         "primary_response": PRIMARY_RESPONSE, "subject_manifest": SUBJECT_MANIFEST,
         "activation": activation_pin, "plan": plan_pin, "maxima": MAXIMA,
         "Root_reservation_commit": a["Root_reservation_commit"],
         "old_scopes_reentered": False, "Git_API_calls": 0, "subject_calls": 0})
    return worker, token, plan_pin, a["Root_reservation_commit"]

def recover(context, worker, token, plan_pin, reservation):
    phase(context, "ONE_EXACT_PUBLICATION_RESCUE_ARTIFACT")
    download = new_directory(OUTPUT / "download")
    counters = context["archive_calls"]
    need(counters == {"metadata_GET": 0, "archive_API_GET": 0, "signed_redirect_GET": 0},
         "ARCHIVE_SCOPE_ALREADY_CLOSED")
    opener = urllib.request.build_opener(NoRedirect())
    selected = fetch_metadata_once(opener, ORIGINAL, ARTIFACT, download, token, counters)
    need(strict_equal(selected, ARTIFACT), "EXACT_FROZEN_RESCUE_ARTIFACT")
    archive = download_once(opener, ORIGINAL, selected, download, token, counters)
    need(counters == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1},
         "EXACT_ARCHIVE_TRANSPORT_COUNTS")
    archive_pin = file_pin(archive)
    compare(archive_pin, ARTIFACT)
    del token
    phase(context, "WHOLE_ZIP_VERIFIED_BEFORE_MEMBER_ACCESS")
    receipts, skipped = [], []
    primary_json = None
    primary_json_status = "NOT_ENTERED"
    with zipfile.ZipFile(archive, "r") as zf:
        members, inventory = zip_inventory(zf)
        save(OUTPUT / "ZIP_inventory.json",
             {"records": inventory, "whole_archive": archive_pin,
              "whole_archive_verified_before_open": True})
        suffix = PUBLICATION_DIRECTORY + "/" + PRIMARY_RELATIVE
        matches = [name for name, info in members.items()
                   if not info.is_dir() and (name == suffix or name.endswith("/" + suffix))]
        need(len(matches) == 1, "UNIQUE_EXACT_PUBLICATION_RESPONSE_MEMBER")
        primary_member = matches[0]
        evidence_prefix = primary_member[:-len(PRIMARY_RELATIVE)]
        need(evidence_prefix.endswith(PUBLICATION_DIRECTORY + "/"),
             "EXACT_PUBLICATION_EVIDENCE_DIRECTORY")
        info = members[primary_member]
        need(info.file_size == PRIMARY_RESPONSE["bytes"], "PRIMARY_RESPONSE_EXACT_SIZE")
        temporary = new_directory(OUTPUT / "member_temporary")
        primary_path = OUTPUT / "diagnostics" / PRIMARY_RELATIVE
        observed = copy_member(zf, info, primary_path, PRIMARY_RESPONSE,
                               temporary / "primary_response.partial")
        primary_raw = read(primary_path, PRIMARY_RESPONSE, PRIMARY_RESPONSE["bytes"])
        save(OUTPUT / "primary_whole_verified_before_parse_or_emit.json",
             {"member": primary_member, "pin": observed, "archive": archive_pin,
              "diagnostic_JSON_parses_before_this_receipt": 0,
              "stdout_records_before_this_receipt": context["stdout_records"]})
        need(context["primary_diagnostic_JSON_parses"] == 0, "PRIMARY_PARSE_SCOPE_ALREADY_CLOSED")
        context["primary_diagnostic_JSON_parses"] = 1
        save(OUTPUT / "primary_parse_entry.json",
             {"status": "CLOSED_ON_ENTRY", "calls": 1, "pin": observed})
        try:
            primary_json = parse(primary_raw)
            primary_json_status = "PARSED_EXACT_WHOLE_PRIMARY_RESPONSE"
        except TimeoutError:
            raise
        except Exception as error:
            primary_json_status = "PRIMARY_RAW_PRESERVED_JSON_PARSE_FAILED"
            save(OUTPUT / "primary_parse_failure.json",
                 {"error_class": type(error).__name__, "raw_retained": True, "retry": False})
        primary_record = {"kind": "ORIGINAL196_MARKER_PUBLICATION_DIAGNOSTIC_FILE",
                          "ordinal": 1, "path": PRIMARY_RELATIVE, "archive_member": primary_member,
                          "whole": observed, "base64": base64.b64encode(primary_raw).decode("ascii"),
                          "primary_response": True, "original": ORIGINAL,
                          "semantic_result_acceptance": False}
        emit(context, primary_record)
        receipts.append({"ordinal": 1, "path": PRIMARY_RELATIVE,
                         "archive_member": primary_member, "whole": observed})
        manifest_member = evidence_prefix + SUBJECT_MANIFEST_RELATIVE
        need(manifest_member in members and not members[manifest_member].is_dir() and
             members[manifest_member].file_size == SUBJECT_MANIFEST["bytes"],
             "EXACT_SUBJECT_MANIFEST_MEMBER")
        manifest_pin = copy_member(zf, members[manifest_member],
            OUTPUT / SUBJECT_MANIFEST_RELATIVE, SUBJECT_MANIFEST,
            temporary / "subject_manifest.partial")
        save(OUTPUT / "subject_manifest_whole_verified_unparsed.json",
             {"member": manifest_member, "whole": manifest_pin,
              "subject_manifest_JSON_parses": 0, "payload_JSON_parses": 0})
        priority = ["publication/requests/0001/intent.json",
                    "publication/requests/0001/response_receipt.json",
                    "failure.json", "snapshot_import_receipt.json",
                    "prepublication_claim.json", "publication/network_claim.json",
                    "publication/plan_ready.json", "snapshot_import_claim.json",
                    "current_control_binding.json"]
        available = {name[len(evidence_prefix):]: info for name, info in members.items()
                     if name.startswith(evidence_prefix) and not info.is_dir()}
        phase_candidates = sorted(name for name in available
                                  if re.fullmatch(r"phases/[0-9]{4}[.]json", name))
        priority += phase_candidates[:32]
        total = len(primary_raw)
        for relative_name in priority:
            info = available.get(relative_name)
            if info is None:
                skipped.append({"path": relative_name, "reason": "ABSENT"})
                continue
            if info.file_size > MAX_FILE_BYTES:
                skipped.append({"path": relative_name, "reason": "WHOLE_FILE_EXCEEDS_DIAGNOSTIC_CAP"})
                continue
            if len(receipts) >= MAX_FILES or total + info.file_size > MAX_DIAGNOSTIC_BYTES:
                skipped.append({"path": relative_name, "reason": "DIAGNOSTIC_BUDGET_EXHAUSTED"})
                continue
            destination = OUTPUT / "diagnostics" / relative_name
            observed = copy_verified_zip_member(zf, info, destination)
            raw = read(destination, observed, MAX_FILE_BYTES)
            ordinal = len(receipts) + 1
            receipt = {"ordinal": ordinal, "path": relative_name,
                       "archive_member": evidence_prefix + relative_name, "whole": observed}
            save(OUTPUT / "diagnostic_receipts" / ("%03d.json" % ordinal),
                 {**receipt, "whole_verified_before_emit": True, "JSON_parsed": False})
            emit(context, {"kind": "ORIGINAL196_MARKER_PUBLICATION_DIAGNOSTIC_FILE",
                 **receipt, "base64": base64.b64encode(raw).decode("ascii"),
                 "primary_response": False, "semantic_result_acceptance": False})
            receipts.append(receipt)
            total += len(raw)
    phase(context, "DIAGNOSTIC_RECOVERY_COMPLETE")
    result = {"kind": "ORIGINAL196_MARKER_PUBLICATION_DIAGNOSTIC_RESULT",
              "schema": "p196.original196_marker_publication_diagnostic_rescue0001.result.v1",
              "status": "EXACT_PRIMARY_RESPONSE_AND_BOUNDED_DIAGNOSTICS_RECOVERED",
              "scope_id": SCOPE, "worker": worker, "original": ORIGINAL,
              "archive": archive_pin, "artifact": ARTIFACT, "plan": plan_pin,
              "Root_reservation_commit": reservation, "primary_response": PRIMARY_RESPONSE,
              "primary_JSON_status": primary_json_status, "primary_response_JSON": primary_json,
              "subject_manifest": manifest_pin, "subject_manifest_JSON_parses": 0,
              "files": receipts, "file_count": len(receipts), "diagnostic_bytes": total,
              "skipped": skipped, "archive_calls": dict(counters),
              "primary_diagnostic_JSON_parses": context["primary_diagnostic_JSON_parses"],
              "result_JSON_parses": 0, "subject_calls": 0, "constructor_calls": 0,
              "trial_calls": 0, "compiler_calls": 0, "old_publisher_calls": 0,
              "Git_API_calls": 0, "ref_mutations": 0, "old_scopes_reentered": False,
              "Root_FULL": False, "mathematical_acceptance": False}
    save(OUTPUT / "recovery_receipt.json", result)
    emit(context, result)
    return 0

def main():
    context = {"phase": "BOOTSTRAP", "phase_sequence": 0, "start": time.monotonic(),
               "archive_calls": {"metadata_GET": 0, "archive_API_GET": 0, "signed_redirect_GET": 0},
               "primary_diagnostic_JSON_parses": 0, "stdout_bytes": 0, "stdout_records": 0}
    try:
        new_directory(OUTPUT)
        save(OUTPUT / "worker_entry.json", {"scope_id": SCOPE, "status": "CLOSED_ON_ENTRY",
             "worker_calls": 1, "retry_budget": 0, "original_scopes_reentered": False})
        signal.signal(signal.SIGALRM, timeout)
        signal.setitimer(signal.ITIMER_REAL, MAX_SECONDS)
        parser = argparse.ArgumentParser()
        parser.add_argument("--package", required=True)
        parser.add_argument("--plan-pin", required=True)
        parser.add_argument("--activation-pin", required=True)
        args = parser.parse_args()
        worker, token, plan_pin, reservation = admit(args, context)
        result = recover(context, worker, token, plan_pin, reservation)
        signal.setitimer(signal.ITIMER_REAL, 0)
        return result
    except BaseException as error:
        signal.setitimer(signal.ITIMER_REAL, 0)
        failure = {"kind": "ORIGINAL196_MARKER_PUBLICATION_DIAGNOSTIC_FAILURE",
                   "status": "INCOMPLETE_CLOSED_NO_RETRY", "scope_id": SCOPE,
                   "phase": context["phase"], "error_class": type(error).__name__,
                   "error_code": safe_error(error), "archive_calls": context["archive_calls"],
                   "primary_diagnostic_JSON_parses": context["primary_diagnostic_JSON_parses"],
                   "stdout_records_retained": context["stdout_records"],
                   "whole_returned_bytes_retained": True, "old_scopes_reentered": False,
                   "Git_API_calls": 0, "old_publisher_calls": 0, "subject_calls": 0,
                   "trial_calls": 0, "compiler_calls": 0, "ref_mutations": 0,
                   "Root_FULL": False, "always_upload_required": True}
        try:
            save(OUTPUT / "worker_failure.json", failure)
            emit(context, failure)
        except BaseException:
            pass
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
