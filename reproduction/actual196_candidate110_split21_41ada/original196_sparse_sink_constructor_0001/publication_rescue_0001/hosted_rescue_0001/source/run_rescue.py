#!/usr/bin/env python3
"""One separately reserved artifact copy and immutable publication; no subject execution."""
import hashlib
import json
import os
from pathlib import Path
import resource
import stat
import subprocess
import sys

SCOPE = "original196-publication-rescue-0001"
REPOSITORY = "taco-jpg/p196-algorithm"
WORKSPACE = Path("/home/runner/work/p196-algorithm/p196-algorithm")
PACKAGE = WORKSPACE / "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/publication_rescue_0001/hosted_rescue_0001"
BRANCH = "research/41ada-original196-publication-rescue-0001"
WORKFLOW = ".github/workflows/research-41ada-original196-publication-rescue-0001.yml"
JOB = "rescue-publication"
EVIDENCE = Path("/tmp/p196_original196_publication_rescue_0001_caller")
RECOVERY = Path("/tmp/p196_original196_publication_rescue_0001")
SMALL = 1048576
ENTERED = False


def need(ok, code):
    if not ok:
        raise RuntimeError(code)


def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}


def hex40(x):
    return type(x) is str and len(x) == 40 and all(c in "0123456789abcdef" for c in x)


def hex64(x):
    return type(x) is str and len(x) == 64 and all(c in "0123456789abcdef" for c in x)


def read_regular(path, cap):
    path = Path(path)
    need(path.is_absolute() and all(not p.is_symlink() for p in [path, *path.parents]),
         "NO_SYMLINK_INPUT")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        key = lambda q: (q.st_dev, q.st_ino, q.st_size, q.st_mtime_ns, q.st_ctime_ns)
        need(stat.S_ISREG(before.st_mode) and before.st_size <= cap, "BOUNDED_REGULAR_INPUT")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(cap + 1)
        need(len(raw) == before.st_size and key(before) == key(os.fstat(fd)) == key(path.lstat()),
             "STABLE_COMPLETE_INPUT")
        return raw
    finally:
        os.close(fd)


def exact(raw, expected):
    need(type(expected) is dict and set(expected) == {"bytes", "sha256", "git_blob"} and
         pin(raw) == expected, "WHOLE_INPUT_IDENTITY")
    return raw


def parsed(raw):
    def unique(pairs):
        out = {}
        for key, value in pairs:
            need(key not in out, "DUPLICATE_METADATA_KEY")
            out[key] = value
        return out
    def constant(_):
        raise RuntimeError("NONFINITE_METADATA")
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=unique, parse_constant=constant)


def encode(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2,
                       allow_nan=False) + "\n").encode("utf-8")


def save(name, value):
    need("/" not in name and name and not name.startswith("."), "OWNED_RECEIPT_NAME")
    raw = encode(value)
    need(len(raw) <= SMALL, "CALLER_RECEIPT_CAP")
    path = EVIDENCE / name
    with path.open("xb") as output:
        output.write(raw)
        output.flush()
        os.fsync(output.fileno())
    return pin(raw)


def metadata_head():
    result = subprocess.run(["git", "rev-parse", "HEAD", "HEAD^@"], cwd=WORKSPACE,
                            capture_output=True, timeout=10, check=True,
                            env={key: os.environ[key] for key in ("PATH", "LANG", "LC_ALL") if key in os.environ})
    need(len(result.stdout) <= 1024 and len(result.stderr) <= 4096, "GIT_METADATA_OUTPUT_BOUND")
    values = result.stdout.decode("ascii", errors="strict").splitlines()
    need(len(values) == 2 and all(hex40(value) for value in values), "EXACT_CANDIDATE_SOLE_PARENT")
    return values


def main():
    global ENTERED
    need(len(sys.argv) == 1 and Path(__file__).absolute() == PACKAGE / "source/run_rescue.py" and
         os.environ.get("GITHUB_WORKSPACE") == str(WORKSPACE), "EXACT_RESCUE_CALLER_PATH")
    for path in [EVIDENCE, RECOVERY]:
        need(not path.exists() and not path.is_symlink(), "NO_CURRENT_SCOPE_REENTRY")
    EVIDENCE.mkdir(mode=0o700)
    ENTERED = True
    index_raw = read_regular(PACKAGE / "control_index.json", SMALL)
    index_sha = os.environ.get("P196_RESCUE_CONTROL_INDEX_SHA256")
    need(hex64(index_sha) and pin(index_raw)["sha256"] == index_sha, "FROZEN_CONTROL_INDEX")
    index = parsed(index_raw)
    need(index.get("schema") == "p196.original196.publication_rescue.control_index.v1" and
         index.get("scope_id") == SCOPE and
         index.get("package_prefix") == str(PACKAGE.relative_to(WORKSPACE)), "CONTROL_INDEX_SCOPE")
    expected_names = {
        "source/run_rescue.py", "source/publication_rescue.py", "source/rescue_archive_parts.py",
        "source/whole_result_recovery.py", "source/archive_parts.py",
        "source/cohort_common.py", "rescue_plan.json"}
    need(type(index.get("files")) is list and len(index["files"]) == len(expected_names) and
         {row["path"] for row in index["files"]} == expected_names, "EXACT_CURRENT_CONTROL_SET")
    controls = {}
    for row in index["files"]:
        need(set(row) == {"path", "bytes", "sha256", "git_blob"}, "CONTROL_ROW")
        expected = {key: row[key] for key in ("bytes", "sha256", "git_blob")}
        raw = exact(read_regular(PACKAGE / row["path"], SMALL), expected)
        controls[row["path"]] = {"raw": raw, "pin": expected}
    plan = parsed(controls["rescue_plan.json"]["raw"])
    need(plan.get("schema") == "p196.original196.publication_rescue.hosted_plan.v1" and
         plan.get("scope_id") == SCOPE and plan.get("source_only") is True and
         plan.get("automatic_fallback") is False and
         plan.get("original_artifact_fetch_allowed") is False and
         plan.get("nested_original_ZIP_open_allowed") is False, "REVIEWED_RESCUE_ONLY_PLAN")
    head, parent = metadata_head()
    run = os.environ.get("GITHUB_RUN_ID", "")
    need(run.isdigit() and not run.startswith("0") and
         os.environ.get("GITHUB_ACTIONS") == "true" and
         os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
         os.environ.get("GITHUB_SHA") == head and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_REF_NAME") == BRANCH and os.environ.get("GITHUB_JOB") == JOB and
         os.environ.get("GITHUB_WORKFLOW_REF") ==
           REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH, "EXACT_CURRENT_RESCUE_RUNTIME")
    runtime = {"candidate_sha": head, "source_parent": parent, "run_id": int(run),
               "job_id": None, "attempt": 1, "event": "push", "branch": BRANCH,
               "workflow_path": WORKFLOW, "job_name": JOB}
    copy_raw = read_regular(PACKAGE / "Root_copy_reservation.json", SMALL)
    expected_copy_sha = os.environ.get("P196_RESCUE_COPY_RESERVATION_SHA256")
    need(hex64(expected_copy_sha) and pin(copy_raw)["sha256"] == expected_copy_sha,
         "FROZEN_ROOT_COPY_RESERVATION")
    copy = parsed(copy_raw)
    publish_raw = exact(read_regular(PACKAGE / "Root_publication_reservation.json", SMALL),
                        copy["Root_publication_reservation"])
    publication = parsed(publish_raw)
    inputs_raw = exact(read_regular(PACKAGE / "Root_rescue_inputs.json", SMALL),
                       copy["rescue_inputs"])
    inputs = parsed(inputs_raw)
    need(inputs.get("schema") == "p196.original196.publication_rescue.inputs.v1" and
         inputs.get("status") == "ROOT_SELECTED_DISTINCT_VERIFIED_RESCUE_ZIP_ONLY" and
         inputs.get("source_only") is False and
         inputs.get("receipt_admission_mode") == "VERIFIED_RESCUE_ZIP_ONLY" and
         inputs.get("automatic_fallback") is False and
         all(inputs.get(key) == plan[key] for key in
             ("rescue_artifact", "failed_recovery_actual", "construction_actual",
              "construction_environment", "original_artifact")) and
         inputs.get("result_semantics_admitted") is False,
         "EXPLICIT_CURRENT_RESCUE_INPUTS")
    need(type(copy.get("review_pins")) is dict and
         set(copy["review_pins"]) == {"independent", "Root"}, "EXACT_REVIEW_AUTHORITY_SET")
    review_pins = {}
    for role, filename in (("independent", "independent_review.json"),
                           ("Root", "Root_operations_adoption.json")):
        raw = exact(read_regular(PACKAGE / filename, SMALL), copy["review_pins"][role])
        review = parsed(raw)
        contract = plan["review_contracts"][role]
        need(review.get("schema") == contract["schema"] and review.get("status") == contract["status"] and
             review.get("reviewed_commit") == parent and review.get("source_only") is True and
             review.get("rescue_plan_sha256") == controls["rescue_plan.json"]["pin"]["sha256"] and
             review.get("control_index_sha256") == index_sha and
             review.get("all_current_fields_pass") is True and
             all(review.get(key) == value for key, value in
                 plan["review_contracts"]["shared_values"].items()),
             "CURRENT_TOP_LEVEL_RESCUE_SOURCE_REVIEW")
        review_pins[role] = pin(raw)
    for value, status in (
        (copy, "ROOT_RESERVED_SINGLE_ORIGINAL196_RESCUE_ZIP_COPY"),
        (publication, "ROOT_RESERVED_SINGLE_ORIGINAL196_RESCUE_PUBLICATION")):
        need(value.get("schema") == "p196.original196.publication_rescue.Root_reservation.v1" and
             value.get("status") == status and value.get("authorized") is True and
             value.get("scope_id") == SCOPE and value.get("repository") == REPOSITORY and
             value.get("source_parent") == parent and value.get("branch") == BRANCH and
             value.get("workflow_path") == WORKFLOW and value.get("job_name") == JOB and
             value.get("attempt") == 1 and value.get("event") == "push" and
             value.get("actual_candidate_sha") is None and value.get("actual_run_id") is None and
             value.get("actual_job_id") is None and
             value.get("runtime_projection") == "EXACT_GITHUB_CONTEXT_AND_LOCAL_SOLE_PARENT" and
             value.get("receipt_admission_mode") == "VERIFIED_RESCUE_ZIP_ONLY" and
             value.get("original_artifact_fetch_allowed") is False and
             value.get("retry_budget") == 0 and value.get("one_shot") is True and
             value.get("control_index_sha256") == index_sha and
             value.get("rescue_inputs") == pin(inputs_raw) and
             value.get("review_pins") == review_pins and
             hex40(value.get("Root_reservation_commit")), "GENUINE_CURRENT_ROOT_RESERVATION")
    need(copy["Root_reservation_commit"] == publication["Root_reservation_commit"],
         "SAME_CHECKPOINT_DISTINCT_CURRENT_ROLES")
    need(copy["calls"] == {"metadata_GET": 1, "archive_API_GET": 1, "signed_redirect_GET": 1} and
         copy["seconds"] == 600 and
         publication["calls"] ==
           {"metadata_GET": 16, "blob_POST": 4096, "tree_POST": 1, "commit_POST": 1} and
         publication["seconds"] == 900, "EXACT_CURRENT_CALL_ALLOWANCES")
    binding = {
        "schema": "p196.original196.publication_rescue.actual_binding.v1",
        "status": "ROOT_BOUND_SINGLE_RESCUE_ZIP_PUBLICATION", "scope_id": SCOPE,
        "source_only": False, "repository": REPOSITORY, "current_actual": runtime,
        "current_numeric_job_id_binding": "PENDING_ROOT_PROVIDER_METADATA",
        **{key: plan[key] for key in ("rescue_artifact", "failed_recovery_actual",
           "construction_actual", "construction_environment", "original_artifact")},
        "receipt_admission_mode": "VERIFIED_RESCUE_ZIP_ONLY",
        "Root_copy_reservation": dict(copy, actual=runtime),
        "Root_publication_reservation": dict(publication, actual=runtime),
        "automatic_fallback": False, "original_artifact_fetch_allowed": False,
        "nested_original_ZIP_open_allowed": False,
        "result_JSON_parsed": False, "result_semantics_admitted": False,
        "proof_acceptance": False, "old_scopes_reentered": False,
        "control_index": pin(index_raw), "rescue_plan": controls["rescue_plan.json"]["pin"],
        "review_pins": review_pins, "Root_input_pin": pin(inputs_raw),
        "Root_copy_pin": pin(copy_raw), "Root_publication_pin": pin(publish_raw)}
    raw_binding = encode(binding)
    save("preflight.json", {
        "status": "CURRENT_SOURCE_AND_DISTINCT_RESCUE_RESERVATIONS_BOUND",
        "actual": runtime, "provider_numeric_job_id": None,
        "provider_job_id_binding": "PENDING_ROOT_PROVIDER_METADATA",
        "binding": pin(raw_binding),
        "controls": {name: item["pin"] for name, item in controls.items()},
        "subject_calls": 0, "archive_calls": 0, "ref_mutations": 0})
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_STACK, (262144 * 1024, 262144 * 1024))
    os.umask(0o077)
    token = os.environ.pop("GH_TOKEN", None)
    need(type(token) is str and token and "\n" not in token and "\r" not in token, "SCOPED_TOKEN")
    from publication_rescue import (copy_rescue_once, prepare_publication_once,
                                    publish_prepared_once)
    binding_pin = pin(raw_binding)
    save("entry_claim.json", {
        "state": "ATTEMPTED_CLOSED_NO_RETRY", "binding": binding_pin,
        "copy_entry_limit": 1, "local_preparation_entry_limit": 1,
        "publication_entry_limit": 1, "automatic_fallback": False,
        "original_artifact_requests": 0, "subject_calls": 0})
    receipt = copy_rescue_once(raw_binding, binding_pin, token)
    receipt_raw = read_regular(RECOVERY / "copy_receipt.json", SMALL)
    need(parsed(receipt_raw) == receipt, "EXACT_SAVED_RESCUE_COPY_RECEIPT")
    prepared = prepare_publication_once(raw_binding, binding_pin, pin(receipt_raw), token)
    pointer = publish_prepared_once(raw_binding, binding_pin, prepared)
    save("final_pointer.json", pointer)
    print(json.dumps(pointer, separators=(",", ":"), ensure_ascii=True), flush=True)
    return 0


if __name__ == "__main__":
    try:
        raise SystemExit(main())
    except BaseException as error:
        if isinstance(error, SystemExit) and error.code == 0:
            raise
        state = {}
        if "publication_rescue" in sys.modules:
            state = getattr(sys.modules["publication_rescue"], "STATE", {})
        reason = getattr(error, "reason", None)
        errno = getattr(reason, "errno", getattr(error, "errno", None))
        failure = {
            "kind": "ORIGINAL196_PUBLICATION_RESCUE_FAILURE",
            "status": "FAILED_OR_UNKNOWN_CLOSED_NO_RETRY",
            "error_class": type(error).__name__,
            "reason_class": None if reason is None else type(reason).__name__,
            "errno": errno if type(errno) is int else None,
            "phase": state.get("phase", "CALLER_PREFLIGHT"),
            "prepared_manifest": state.get("manifest"),
            "copy_calls": state.get("copy_calls"),
            "publication_calls": state.get("publication_calls"),
            "automatic_retry": False, "all_available_raw_evidence_retained": True,
            "prior_POST_outcomes_not_reclassified": True,
            "proof_acceptance": False, "constructor_calls": 0, "compiler_calls": 0,
            "original_calls": 0, "observer_calls": 0, "decoder_calls": 0, "ref_mutations": 0}
        if ENTERED:
            try:
                save("caller_failure.json", failure)
            except BaseException:
                pass
        print(json.dumps(failure, separators=(",", ":"), ensure_ascii=True),
              file=sys.stderr, flush=True)
        raise SystemExit(1)
