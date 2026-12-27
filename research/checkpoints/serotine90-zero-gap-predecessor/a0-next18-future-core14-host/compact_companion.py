#!/usr/bin/env python3
"""Optional bounded companion from the completed primary; no native or provider action."""
from pathlib import Path
from datetime import datetime
import ast
import importlib.util
import json
import os
import re
import stat
import sys
import time

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
HOST = {"bytes":72839,"computed_git_blob":"afb0b6254f534a9f9161515a27b141c6a74e9e94","sha256":"e3e6e91b27ccc3ec4618ddae172f9090ed58dc7d5848aede34338aa49a036428"}
MAX_SELECTED_BYTES = 1610612736
MAX_FILES = 1024
MAX_JSON_BYTES = 8388608
MAX_WALL_SECONDS = 240
COMPANION_DIRECTORY = "p196-a0-next18-future-core14-companion"
PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")
REQUIRED = ("retained/compact320.zip", "receipts/source-preflight.json",
            "receipts/current-job-binding.json", "metadata/current-jobs.original.json",
            "receipts/accepted-a0-parent-authentication.json", "receipts/host-result.json")

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def verified_module(path, expected, name):
    import hashlib
    for parent in reversed([path.parent, *path.parent.parents]):
        before = parent.lstat()
        if not stat.S_ISDIR(before.st_mode) or parent.is_symlink():
            raise RuntimeError("Unsafe local source parent")
    before = path.lstat()
    if not stat.S_ISREG(before.st_mode) or path.is_symlink() or before.st_size != expected["bytes"]:
        raise RuntimeError("Wrong exact helper type or size")
    raw = path.read_bytes()
    actual = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
              "computed_git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode() + raw).hexdigest()}
    fields = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns", "st_nlink")
    after = path.lstat()
    if actual != {k: expected[k] for k in actual} or any(getattr(before, k) != getattr(after, k) for k in fields):
        raise RuntimeError("Local helper identity or epoch changed")
    ast.parse(raw.decode("utf-8", errors="strict"), filename=str(path))
    info = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(info)
    exec(compile(raw, str(path), "exec"), module.__dict__)
    return module




def step_outputs(values):
    path = Path(os.environ["GITHUB_OUTPUT"])
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "Unsafe step-output file")
    fd = os.open(path, os.O_WRONLY | os.O_APPEND | os.O_NOFOLLOW)
    try:
        opened = os.fstat(fd)
        need((before.st_dev, before.st_ino) == (opened.st_dev, opened.st_ino), "Step-output file changed")
        body = ""
        for key, value in values.items():
            need(re.fullmatch("[a-z_]+", key) is not None, "Unsafe output key")
            value = str(value)
            if "\n" in value:
                delimiter = "P196_A0_NEXT18_COMPACT_PATHS"
                need(delimiter not in value and "\r" not in value, "Unsafe multiline output")
                body += key + "<<" + delimiter + "\n" + value + "\n" + delimiter + "\n"
            else:
                need("\r" not in value, "Unsafe output value")
                body += key + "=" + value + "\n"
        with os.fdopen(fd, "wb", closefd=False) as stream:
            stream.write(body.encode("utf-8"))
            stream.flush()
            os.fsync(stream.fileno())
    finally:
        os.close(fd)

def select_companion():
    started = time.monotonic()
    def remaining():
        need(time.monotonic() - started < MAX_WALL_SECONDS, "Companion selection deadline exhausted")
    need(os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success", "Primary artifact upload did not succeed")
    artifact_id = os.environ.get("PRIMARY_ARTIFACT_ID", "")
    digest = os.environ.get("PRIMARY_ARTIFACT_DIGEST", "")
    need(re.fullmatch("[1-9][0-9]*", artifact_id) is not None
         and re.fullmatch("[0-9a-f]{64}", digest) is not None,
         "Exact successful primary action outputs are unavailable")
    host = verified_module(HERE / "a0_next18_host.py", HOST, "a0_next18_companion_frozen_host")
    spec, spec_raw = host.load_spec()
    host.require_future_parent_ready(spec)
    h = host.h
    tmp = host.root_directory(os.environ["RUNNER_TEMP"])
    workspace = host.root_directory(os.environ["GITHUB_WORKSPACE"])
    need(HERE == workspace / host.safe_relative(spec["workflow"]["packet_directory"]), "Wrong companion source directory")
    current = h.current_environment(spec)
    out = host.root_directory(str(tmp / spec["paths"]["output_directory"]))
    companion = tmp / COMPANION_DIRECTORY
    need(not companion.exists() and not companion.is_symlink(), "Companion manifest directory already exists")
    binding_path = out / spec["paths"]["binding"]
    binding, binding_raw, binding_record = host.read_json(binding_path, MAX_JSON_BYTES)
    expected_counts = {"current_job_metadata_requests": 1, "parent_archive_endpoint_requests": 1,
                       "parent_storage_transfers": 1}
    need(binding["schema"] == "p196-a0-next18-future-core14-complete-custody-v1"
         and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
         and binding["source_commit"] == current["source_commit"]
         and str(binding["run_id"]) == str(current["run_id"])
         and str(binding["attempt"]) == "1"
         and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
         and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
         and binding["fallback_upload_paths"] == []
         and binding["accepted_a0_parent_artifact"] == spec["parent"]["artifact"]
         and binding["whole_accepted_a0_member"] == spec["paths"]["archive"]
         and binding["whole_accepted_a0_verified"] is True
         and binding["six_objects_installed_into_next18"] == 0
         and binding["accepted_A0_native_reruns"] == 0
         and binding["retained_compact320_member"] == spec["paths"]["compact_archive"]
         and binding["retained_compact320_verified"] is True
         and binding["historical_compact320_artifact"] == spec["compact_parent"]["artifact"]
         and binding["native_acceptance_claimed_by_collector"] is False
         and binding["collector_provider_requests"] == 0 and binding["collector_native_processes"] == 0
         and binding["selected_scope"] == spec["component"]["unchanged_scope"],
         "Primary binding is incomplete, unverified, or belongs to another current host")
    files = binding["files"]
    need(type(files) is dict and len(files) == binding["copied_files"]
         and 0 < len(files) <= spec["limits"]["collection_file_limit"], "Invalid complete primary file table")
    for name, record in files.items():
        host.safe_relative(name)
        need(len(name) <= 512 and re.fullmatch("[A-Za-z0-9_.@/-]+", name) is not None,
             "Primary member is not an exact literal upload path")
        need(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
             and type(record["bytes"]) is int and record["bytes"] >= 0
             and re.fullmatch("[0-9a-f]{64}", record["sha256"]) is not None
             and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]) is not None,
             "Invalid complete primary byte record")
    # Keep the optional selector and five-minute upload inside the unchanged 60-minute job.
    jobs_name = "metadata/current-jobs.original.json"
    need(jobs_name in files, "Original job-start observation is unavailable")
    jobs, _, jobs_record = host.read_json(out / host.safe_relative(jobs_name), MAX_JSON_BYTES)
    host.expected_record(jobs_record, files[jobs_name], "original job metadata for optional deadline")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong original current-job count")
    job_meta = jobs["jobs"][0]
    need(job_meta["head_sha"] == current["source_commit"] and job_meta["run_id"] == current["run_id"]
         and job_meta["name"] == spec["workflow"]["job_name"],
         "Wrong original job-start identity")
    job_started = datetime.fromisoformat(job_meta["started_at"].replace("Z", "+00:00")).timestamp()
    job_elapsed = time.time() - job_started
    need(0 <= job_elapsed and 3600 - job_elapsed >= MAX_WALL_SECONDS + 300 + 60,
         "Insufficient unchanged job budget for optional selection and upload")
    parent_prefix = spec["companion"]["preserved_parent_snapshot_prefix"]
    need(parent_prefix == spec["paths"]["parent_snapshot"] + "/"
         and parent_prefix == "parentA0/", "Wrong exact parent snapshot prefix")
    parent_manifest_name = parent_prefix + spec["parent"]["manifest_member"]
    need(parent_manifest_name in files, "Original parent manifest is absent")
    parent_manifest, _, parent_manifest_record = host.read_json(
        out / host.safe_relative(parent_manifest_name), MAX_JSON_BYTES)
    host.expected_record(parent_manifest_record, spec["parent"]["manifest_record"], "original parent manifest")
    host.expected_record(parent_manifest_record, files[parent_manifest_name], "sealed parent manifest")
    parent_files = parent_manifest["files"]
    need(type(parent_files) is dict
         and len(parent_files) == spec["parent"]["selected_existing_files"]
         and parent_manifest["complete_artifact_regular_files"] == spec["parent"]["regular_files"],
         "Original parent selected-member count differs")
    compact_parent_name = spec["parent"]["output_prefix"] + spec["parent"]["compact_member"]
    need(compact_parent_name in parent_files, "Original exact compact320 row is absent")
    expected_parent_names = {parent_manifest_name} | {
        parent_prefix + name for name in parent_files if name != compact_parent_name}
    actual_parent_names = {name for name in files if name.startswith(parent_prefix)}
    need(actual_parent_names == expected_parent_names,
         "Complete already-selected parent snapshot must be retained without omissions or additions")
    for name, record in parent_files.items():
        host.safe_relative(name)
        if name == compact_parent_name:
            host.expected_record(files[spec["paths"]["compact_archive"]], record,
                                 "exact separate local compact320")
        else:
            host.expected_record(files[parent_prefix + name], record, "unchanged complete parent snapshot")
    selected_names = sorted(name for name in files
                            if name == spec["paths"]["compact_archive"] or name.startswith(PREFIXES)
                            or name.startswith(parent_prefix))
    need(all(name in selected_names for name in REQUIRED), "Required original compact or host evidence is absent")
    need(spec["paths"]["archive"] not in selected_names and spec["paths"]["partial"] not in selected_names
         and not any(name.startswith(("input/", "parent26-input/")) for name in selected_names),
         "Whole parent archive and expanded local inputs remain only in primary custody")
    need(len(selected_names) + 2 <= MAX_FILES, "Complete companion file count exceeds its bound")
    total = binding_record["bytes"] + sum(files[name]["bytes"] for name in selected_names)
    need(total < MAX_SELECTED_BYTES, "Complete companion exceeds its byte cap; no truncation")
    selected = {}
    physical = []
    root_prefix = out.name + "/"
    for name in selected_names:
        remaining()
        path = out / host.safe_relative(name)
        record = host.file_record(path, files[name]["bytes"], tick=remaining)
        host.expected_record(record, files[name], "companion original member " + name)
        selected[root_prefix + name] = record
        physical.append(str(path))
    selected[root_prefix + spec["paths"]["binding"]] = binding_record
    physical.append(str(binding_path))
    def original_json(name):
        need(name in selected_names, "A required original JSON is outside the complete selection")
        value, raw, record = host.read_json(out / host.safe_relative(name), MAX_JSON_BYTES)
        host.expected_record(record, files[name], "companion original JSON " + name)
        return value
    source = original_json("receipts/source-preflight.json")
    result = original_json("receipts/host-result.json")
    validation = original_json("receipts/accepted-a0-parent-authentication.json")
    job = original_json("receipts/current-job-binding.json")
    need(source["schema"] == "p196-a0-next18-future-core14-source-gate-v1"
         and source["status"] == "EXACT_SOURCE_GATE_PASSED"
         and source["source_commit"] == current["source_commit"]
         and source["run_id"] == current["run_id"] and source["attempt"] == 1
         and source["workflow_name"] == spec["workflow"]["name"]
         and source["job_key"] == spec["workflow"]["job_key"],
         "Original source/workflow observation differs")
    need(result["schema"] == "p196-a0-next18-future-core14-host-result-v1"
         and all(result[k] == source[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
         and result["job_id"] == job["job_id"]
         and type(result["job_id"]) is int and result["job_id"] > 0
         and result["request_counts"] == expected_counts
         and result["accepted_a0_complete_byte_authority_validated"] is True
         and result["native_scope"] == spec["component"]["unchanged_scope"]
         and result["canonical_ledger_written"] is False
         and result["provider_requests_by_component"] == 0,
         "Original host result does not bind this complete current transport")
    need(validation["schema"] == "p196-next18-accepted-a0-companion-authentication-v1"
         and validation["status"] == "WHOLE_ACCEPTED_A0_COMPANION_AND_ALL_SELECTED_ORIGINALS_AUTHENTICATED"
         and all(validation[k] == spec["parent"][k] for k in
                 ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
         and validation["current_compact_artifact"] == spec["parent"]["artifact"]
         and validation["primary_artifact"] == spec["parent"]["primary_artifact"]
         and validation["authenticated_regular_files"] == spec["parent"]["regular_files"]
         and validation["authenticated_uncompressed_bytes"] == spec["parent"]["total_uncompressed_bytes"]
         and validation["original_host_status"] == "A0_CORE_ONE_MODULE_TWO_FULL_ENDPOINTS14_ACCEPTED"
         and validation["original_native_scope"] == spec["parent"]["producer_scope"]
         and validation["base_objects_to_restore"] == 25 and validation["base_files_to_restore"] == 60
         and validation["accepted_A0_objects_to_restore"] == 1
         and validation["parent_objects"] == 26 and validation["parent_context_files"] == 63
         and validation["accepted_A0_compiles"] == validation["accepted_A0_replays"]
             == validation["accepted_A0_full_audits"] == validation["six_objects_installed_into_next18"] == 0
         and validation["complete_parent_snapshot_retained"] is True
         and validation["historical_archive_endpoint_requests"] == 0
         and validation["native_acceptance_claimed"] is False and validation["new_mathematical_credit"] == 0,
         "Exact accepted-A0 authority or strict parent26 boundary differs")
    host.expected_record(binding["observed_accepted_a0_validation"],
                         files["receipts/accepted-a0-parent-authentication.json"], "original accepted-A0 pointer")
    for record, expected in (
            (validation["manifest_record"], spec["parent"]["manifest_record"]),
            (validation["primary_binding_record"], spec["parent"]["primary_binding_record"]),
            (validation["whole_current_compact_record"], files[spec["paths"]["archive"]]),
            (result["whole_accepted_a0_record"], files[spec["paths"]["archive"]]),
            (validation["root_admission_record"], host.projected(spec["accepted_a0"]["root_admission_record"])),
            (validation["independent_review_record"], host.projected(spec["accepted_a0"]["independent_review_record"])),
            (validation["accepted_A0_object_record"], host.projected(spec["accepted_a0"]["object_record"]))):
        host.expected_record(host.projected(record), expected, "whole parent or accepted-A0 authority record")
    need(type(validation["original_input_records"]) is dict
         and len(validation["original_input_records"]) == 37,
         "Complete accepted-A0 native31, two bindings, object and authority set differs")
    for relative, item in spec["accepted_a0"]["evidence_members"].items():
        host.expected_record(validation["original_input_records"][relative], host.projected(item["record"]),
                             "unchanged accepted-A0 helper input " + relative)
    expected_sources = {row["path"] for row in spec["source_files"]} | {
        row["path"] for row in spec["parent_review_files"]} | {
        spec["workflow"]["controller_path"], spec["workflow"]["spec_path"],
        spec["workflow"]["inactive_path"], spec["workflow"]["companion_path"]}
    need(set(source["source_records"]) == expected_sources and len(expected_sources) == 18,
         "Wrong exact next18 source and genuine parent-review input set")
    compact_record = selected[root_prefix + spec["paths"]["compact_archive"]]
    need(compact_record["bytes"] == spec["compact_parent"]["artifact"]["bytes"]
         and compact_record["sha256"] == spec["compact_parent"]["artifact"]["sha256"],
         "Companion compact320 differs from exact admitted bytes")
    for record in (binding["retained_compact320_record"], result["retained_compact320_record"],
                   validation["retained_compact_record"]):
        host.expected_record(host.projected(record), compact_record, "original compact byte correspondence")
    for path, expected in source["source_records"].items():
        name = "source/" + path
        need(name in selected_names, "Selected current source body is absent")
        host.expected_record(files[name], expected, "original source snapshot " + path)

    def optional_original(name, observed_field):
        expected = binding[observed_field]
        if expected is None:
            need(name not in files, "Missing observation points at an existing original receipt")
            return None
        need(name in selected_names and expected == files[name], "Original optional receipt pointer differs")
        value = original_json(name)
        need(all(value[k] == result[k] for k in
                 ("source_commit", "base_commit", "run_id", "job_id", "attempt")),
             "Original component receipt has another execution identity")
        return value
    attempt = optional_original("child/evidence/attempt-result.json", "observed_attempt")
    acceptance = optional_original("child/evidence/next18-acceptance.json", "observed_next18_acceptance")
    success = result["status"] == "A0_NEXT_ONE_MODULE_TWO_FULL_ENDPOINTS18_ACCEPTED"
    need(success or result["status"] == "FAILED_NO_FULL_NEXT18_ACCEPTANCE",
         "Unrecognized original host outcome")
    if success:
        need(result["failure"] is None and result["native_failure"] is None
             and result["component_started"] is True
             and attempt is not None and acceptance is not None
             and attempt["status"] == result["status"] == acceptance["status"],
             "Original successful host lacks its full attempt/acceptance receipts")
    else:
        need(result["failure"] is not None, "Original failed host lacks its failure qualification")
    if attempt is not None:
        need(attempt["schema"] == "p196-a0-next18-attempt-v1"
             and attempt["canonical_ledger_written"] is False
             and attempt["provider_requests_by_component"] == 0,
             "Wrong original attempt receipt")
    if acceptance is not None:
        need(acceptance["schema"] == "p196-a0-next18-scoped-acceptance-v1",
             "Wrong original scoped acceptance schema")
    selector_record = host.file_record(HERE / "compact_companion.py", 128 * 1024, tick=remaining)
    manifest = {
        "schema": "p196-a0-next18-future-core14-compact-companion-v1",
        "status": "COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION",
        "source_commit": result["source_commit"], "base_commit": result["base_commit"],
        "run_id": result["run_id"], "job_id": result["job_id"], "attempt": result["attempt"],
        "workflow_name": spec["workflow"]["name"], "job_name": spec["workflow"]["job_name"],
        "primary_upload": {"outcome": "success", "artifact_id": int(artifact_id),
                           "archive_sha256": digest, "archive_bytes": None,
                           "authority": "Original successful upload-artifact action outputs"},
        "primary_binding_member": root_prefix + spec["paths"]["binding"],
        "primary_binding_record": binding_record,
        "primary_payload_files": binding["copied_files"],
        "original_accepted_a0_parent": spec["parent"]["artifact"],
        "excluded_whole_accepted_a0_record": files[spec["paths"]["archive"]],
        "whole_primary_artifact_retained": True, "recursive_history_copies": 0,
        "selected_existing_files": len(selected), "selected_existing_bytes": total,
        "complete_artifact_regular_files": len(selected) + 1, "files": selected,
        "complete_primary_member_table_is_included": True,
        "complete_parent_snapshot_prefix": parent_prefix,
        "complete_parent_snapshot_records": {name: files[name] for name in sorted(expected_parent_names)},
        "preserved_parent_manifest_record": parent_manifest_record,
        "parent_snapshot_is_exact_prior_companion_without_separate_compact_member": True,
        "original340_SixthOne_source_audit_object_and_originals_remain_in_parent_snapshot": True,
        "six_objects_installed_into_next18": 0, "accepted_A0_native_reruns": 0,
        "original_parent_scope": spec["parent"]["producer_scope"],
        "original_parent_root_admission_record": spec["accepted_a0"]["root_admission_record"],
        "original_parent_independent_review_record": spec["accepted_a0"]["independent_review_record"],
        "accepted_A0_object_record": spec["accepted_a0"]["object_record"],
        "next18_prior_debits": spec["component"]["prior_debits"],
        "selection_rule": {"single_member": spec["paths"]["compact_archive"],
                           "whole_prefixes": list(PREFIXES),
                           "whole_authenticated_parent_snapshot_prefix": parent_prefix,
                           "plus_original_primary_binding": spec["paths"]["binding"],
                           "exclude_all_other_primary_members": True},
        "manifest_member": COMPANION_DIRECTORY + "/selection.json",
        "upload_root_contract": "RUNNER_TEMP; exact paths, no suffix matching",
        "source_output_prefix": root_prefix,
        "compact320_record": compact_record, "compact320_artifact": spec["compact_parent"]["artifact"],
        "observed_original_outcome": {
            "host_status": result["status"], "failure": result["failure"],
            "native_failure": result["native_failure"], "component_started": result["component_started"],
            "attempt_status": None if attempt is None else attempt["status"],
            "scoped_acceptance_status": None if acceptance is None else acceptance["status"],
            "qualification": "HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NEXT18_REVIEW" if success
                             else "HOST_FAILED; retained original receipts do not override that outcome"},
        "native_scope": spec["component"]["unchanged_scope"],
        "parent_context": {"objects": 26, "files": 63},
        "selector": {"repository_path": spec["workflow"]["packet_directory"] + "/compact_companion.py",
                     "record": selector_record, "frozen_host_record": HOST},
        "caps": {"selected_files_including_manifest": MAX_FILES,
                 "selected_bytes_including_manifest": MAX_SELECTED_BYTES,
                 "selection_wall_seconds": MAX_WALL_SECONDS},
        "no_truncation": True, "copies": 0, "hardlinks": 0, "provider_requests": 0,
        "native_processes": 0, "new_ledger_entries": 0, "native_acceptance_claimed_by_selector": False,
        "qualification": "Exact bounded current subset plus the entire authenticated parentA0 snapshot and local compact320. Whole parent ZIP and expanded inputs stay in primary custody. Original accepted A0 and original340 SixthOne evidence remain unchanged outside current native work; no accepted object is recompiled or replayed. Current next18 acceptance requires genuine original31, both current host bindings and separate review."}
    raw = h.json_bytes(manifest)
    need(len(raw) <= MAX_JSON_BYTES and total + len(raw) <= MAX_SELECTED_BYTES,
         "Complete manifest plus selection exceeds the bound; companion omitted")
    # Verify the sealed primary binding remained unchanged throughout selection.
    remaining()
    final_binding = host.file_record(binding_path, binding_record["bytes"], tick=remaining)
    host.expected_record(final_binding, binding_record, "unchanged original complete primary binding")
    companion.mkdir(mode=0o700)
    manifest_path = companion / "selection.json"
    manifest_record = host.new_bytes(manifest_path, raw, companion, readonly=True)
    physical.append(str(manifest_path))
    remaining()
    return {
        "paths": "\n".join(physical),
        "selected": "true",
        "summary": {
            "status": "COMPANION_SELECTION_COMPLETE",
            "manifest_record": manifest_record,
            "manifest_member": manifest["manifest_member"],
            "selected_existing_files": len(selected),
            "regular_files_including_manifest": len(selected) + 1,
            "selected_existing_bytes": total,
            "total_bytes_including_manifest": total + len(raw),
            "primary_artifact_id": int(artifact_id), "primary_archive_sha256": digest,
            "original_host_status": result["status"],
            "native_acceptance": False, "provider_requests": 0, "native_processes": 0}}

def main():
    try:
        result = select_companion()
        step_outputs({"selected": "true", "paths": result["paths"]})
        print("A0_NEXT18_COMPACT " + json.dumps(result["summary"],
              sort_keys=True, separators=(",", ":")), flush=True)
    except BaseException as error:
        print("A0_NEXT18_COMPACT " + json.dumps({
            "status": "COMPANION_OMITTED", "reason": {"type": type(error).__name__, "message": str(error)},
            "primary_artifact_preserved": True, "native_acceptance_changed": False,
            "provider_requests": 0, "native_processes": 0},
            sort_keys=True, separators=(",", ":")), flush=True)
        try:
            step_outputs({"selected": "false"})
        except BaseException:
            pass
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
