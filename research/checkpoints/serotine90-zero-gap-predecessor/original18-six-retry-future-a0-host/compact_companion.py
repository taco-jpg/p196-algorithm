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
HOST = {"bytes":72714,"computed_git_blob":"85f3c51ff5ee207818c04dbf5cb62d9afaa74800","sha256":"e51e04df9322eb4f9f28c46887befcf94020be7c69155ae11a47af932e4d0330"}
MAX_SELECTED_BYTES = 1610612736
MAX_FILES = 1024
MAX_JSON_BYTES = 8388608
MAX_WALL_SECONDS = 240
COMPANION_DIRECTORY = "p196-original18-six-retry-future-a0-companion"
PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")
REQUIRED = ("retained/compact320.zip", "receipts/source-preflight.json",
            "receipts/current-job-binding.json", "metadata/current-jobs.original.json",
            "receipts/future-a0-compact-authentication.json", "receipts/host-result.json",
            "receipts/parent-a0-original-bindings-export.json")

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
                delimiter = "P196_ORIGINAL18_SIX_RETRY_COMPACT_PATHS"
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
    host = verified_module(HERE / "six_retry_host.py", HOST, "original18_six_retry_companion_frozen_host")
    spec, spec_raw = host.load_spec()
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
    need(binding["schema"] == "p196-original18-six-retry-future-a0-complete-custody-v1"
         and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
         and binding["source_commit"] == current["source_commit"]
         and str(binding["run_id"]) == str(current["run_id"])
         and str(binding["attempt"]) == "1"
         and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
         and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
         and binding["fallback_upload_paths"] == []
         and binding["future_a0_parent_artifact"] == spec["parent"]["artifact"]
         and binding["whole_future_a0_member"] == spec["paths"]["archive"]
         and binding["whole_future_a0_verified"] is True
         and binding["A0_native_objects_installed_into_six"] == 0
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
    parent_metadata = spec["companion"]["preserved_parent_metadata"]
    need(type(parent_metadata) is list and len(parent_metadata) == 2
         and all(name in files for name in parent_metadata), "Exact parent provenance is absent")
    selected_names = sorted(name for name in files
                            if name == spec["paths"]["compact_archive"] or name.startswith(PREFIXES)
                            or name in parent_metadata)
    need(all(name in selected_names for name in REQUIRED), "Required original compact or host evidence is absent")
    need(spec["paths"]["archive"] not in selected_names and spec["paths"]["partial"] not in selected_names,
         "Recursive whole A0 custody is not a compact member")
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
    validation = original_json("receipts/future-a0-compact-authentication.json")
    job = original_json("receipts/current-job-binding.json")
    need(source["schema"] == "p196-original18-six-retry-future-a0-source-gate-v1"
         and source["status"] == "EXACT_SOURCE_GATE_PASSED"
         and source["source_commit"] == current["source_commit"]
         and source["run_id"] == current["run_id"] and source["attempt"] == 1
         and source["workflow_name"] == spec["workflow"]["name"]
         and source["job_key"] == spec["workflow"]["job_key"],
         "Original source/workflow observation differs")
    need(result["schema"] == "p196-original18-six-retry-future-a0-host-result-v1"
         and all(result[k] == source[k] for k in ("source_commit", "base_commit", "run_id", "attempt"))
         and result["job_id"] == job["job_id"]
         and type(result["job_id"]) is int and result["job_id"] > 0
         and result["request_counts"] == expected_counts
         and result["future_a0_complete_byte_authority_validated"] is True
         and result["native_scope"] == spec["component"]["unchanged_scope"]
         and result["canonical_ledger_written"] is False
         and result["provider_requests_by_component"] == 0
         and result["A0_objects_installed_into_six"] == 0
         and all(job[k] == result[k] for k in ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
         and job_meta["id"] == result["job_id"],
         "Original host result does not bind this complete current transport")
    need(validation["schema"] == "p196-six-retry-future-a0-compact-authentication-v1"
         and validation["status"] == "WHOLE_A0_COMPANION_ALL_SELECTED_MEMBERS_AND_CARRIED320_AUTHENTICATED"
         and all(validation[k] == spec["parent"][k] for k in
                 ("source_commit", "base_commit", "run_id", "job_id", "attempt"))
         and validation["current_compact_artifact"] == spec["parent"]["artifact"]
         and validation["authenticated_regular_files"] == spec["parent"]["regular_files"]
         and validation["authenticated_uncompressed_bytes"] == spec["parent"]["total_uncompressed_bytes"]
         and validation["A0_objects_installed_into_six"] == validation["A0_endpoint_credit"] == 0
         and validation["strict_retained_objects"] == 28
         and validation["strict_retained_context_files"] == 71
         and validation["strict_selected_input_modules"] == spec["strict_input_selection"]["retained_modules"]
         and validation["strict_selected_context_paths"] == spec["strict_input_selection"]["retained_context_paths"]
         and validation["original_observed_outcome"]["host_status"] == spec["parent"]["observed_host_status"]
         and validation["whole_prior332_reconstructed"] is False
         and validation["native_acceptance_claimed"] is False,
         "Original A0-companion byte-authentication receipt differs")
    host.expected_record(binding["observed_future_a0_validation"],
                         files["receipts/future-a0-compact-authentication.json"],
                         "complete parent validation pointer")
    need(parent_metadata == [
        spec["paths"]["parent_snapshot"] + "/" + spec["parent"]["manifest_member"],
        spec["paths"]["parent_snapshot"] + "/" + spec["parent"]["output_prefix"]
            + spec["parent"]["primary_binding_member"]],
        "Only the two direct-parent provenance records may enter the companion")
    host.expected_record(files[parent_metadata[0]], spec["parent"]["manifest_record"],
                         "fixed direct-parent manifest")
    host.expected_record(files[parent_metadata[1]], spec["parent"]["primary_binding_record"],
                         "fixed direct-parent binding")
    host.expected_record(validation["manifest_record"], files[parent_metadata[0]], "parent manifest validation")
    host.expected_record(validation["primary_binding_record"], files[parent_metadata[1]], "parent binding validation")
    host.expected_record(validation["whole_current_compact_record"], files[spec["paths"]["archive"]],
                         "preserved whole one-time A0 companion")
    exported = original_json("receipts/parent-a0-original-bindings-export.json")
    need(exported["schema"] == "p196-six-retry-parent-a0-bindings-export-v1"
         and exported["status"] == "ALL_PRESENT_SELECTED_PARENT_ORIGINALS_EXPORTED"
         and exported["provider_requests"] == exported["native_processes"] == exported["reconstructed_records"] == 0
         and exported["native_acceptance_claimed"] is False,
         "Original parent host-binding export is incomplete")
    for name, record in exported["files"].items():
        need(name in files and name in spec["parent_raw_export"]["fixed_members"],
             "Parent raw export is not an original fixed member")
        host.expected_record(record, files[name], "complete primary parent raw export")
    for pointer, relative in (
            ("observed_parent_validation", "child/evidence/compact25-validation.json"),
            ("observed_accepted28_validation", "child/evidence/accepted28-validation.json"),
            ("observed_original329_cost_validation", "child/evidence/prior-original329-cost-validation.json")):
        if binding[pointer] is None:
            need(relative not in files, "Absent six input-validation pointer has an original member")
        else:
            need(relative in selected_names, "Current six input-validation receipt omitted")
            host.expected_record(binding[pointer], files[relative], "current six validation pointer")
    compact_record = selected[root_prefix + spec["paths"]["compact_archive"]]
    need(compact_record["bytes"] == spec["compact_parent"]["artifact"]["bytes"]
         and compact_record["sha256"] == spec["compact_parent"]["artifact"]["sha256"],
         "Companion compact320 differs from exact admitted bytes")
    for record in (binding["retained_compact320_record"], result["retained_compact320_record"],
                   validation["retained_compact_record"]):
        host.expected_record(host.projected(record), compact_record, "original compact byte correspondence")
    expected_sources = {row["path"] for row in spec["source_files"]} | {
        spec["workflow"]["controller_path"], spec["workflow"]["spec_path"],
        spec["workflow"]["inactive_path"], spec["workflow"]["companion_path"]}
    need(set(source["source_records"]) == expected_sources and len(expected_sources) == 46,
         "Wrong complete current six host/source input set")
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
    acceptance = optional_original("child/evidence/original18-six-acceptance.json", "observed_six_acceptance")
    success = result["status"] == "SIX_NEW_MODULES_EIGHT_FULL_ENDPOINTS114_ACCEPTED"
    need(success or result["status"] == "FAILED_NO_FULL_SIX_MODULE_ACCEPTANCE",
         "Unrecognized original host outcome")
    if success:
        need(result["failure"] is None and result["native_failure"] is None
             and result["component_started"] is True
             and attempt is not None and acceptance is not None
             and attempt["status"] == result["status"] == acceptance["status"]
             and binding["observed_accepted28_validation"] is not None
             and binding["observed_original329_cost_validation"] is not None,
             "Original successful host lacks its full attempt/acceptance receipts")
    else:
        need(result["failure"] is not None, "Original failed host lacks its failure qualification")
    if attempt is not None:
        need(attempt["schema"] == "p196-original18-six-return-oldest-attempt-v1"
             and attempt["canonical_ledger_written"] is False
             and attempt["provider_requests_by_component"] == 0,
             "Wrong original attempt receipt")
    if acceptance is not None:
        need(acceptance["schema"] == "p196-original18-six-return-oldest-scoped-acceptance-v1",
             "Wrong original scoped acceptance schema")
    selector_record = host.file_record(HERE / "compact_companion.py", 128 * 1024, tick=remaining)
    manifest = {
        "schema": "p196-original18-six-retry-future-a0-compact-companion-v1",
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
        "original_parent_future_a0": spec["parent"]["artifact"],
        "excluded_whole_future_a0_record": files[spec["paths"]["archive"]],
        "whole_primary_artifact_retained": True,
        "recursive_history_copies": 0,
        "selected_existing_files": len(selected),
        "selected_existing_bytes": total,
        "complete_artifact_regular_files": len(selected) + 1,
        "files": selected,
        "complete_primary_member_table_is_included": True,
        "preserved_parent_manifest_and_binding": {name: files[name] for name in parent_metadata},
        "parentA0_full_payloads_in_companion": False,
        "A0_objects_installed_into_six": 0,
        "original_external_A0_outcome": validation["original_observed_outcome"],
        "original_parent_bindings_export": files["receipts/parent-a0-original-bindings-export.json"],
        "strict_six_input_objects": 28, "strict_six_input_files": 71,
        "current_supplier_validation_record": binding["observed_accepted28_validation"],
        "prior_original329_cost_validation_record": binding["observed_original329_cost_validation"],
        "prior_original329_budget_contract": spec["component"]["prior_budget"],
        "selection_rule": {"single_member": spec["paths"]["compact_archive"],
                           "whole_prefixes": list(PREFIXES),
                           "extra_exact_parent_provenance": parent_metadata,
                           "plus_original_primary_binding": spec["paths"]["binding"],
                           "exclude_all_other_primary_members": True},
        "manifest_member": COMPANION_DIRECTORY + "/selection.json",
        "upload_root_contract": "RUNNER_TEMP; exact paths, no suffix matching",
        "source_output_prefix": root_prefix,
        "compact320_record": compact_record,
        "compact320_artifact": spec["compact_parent"]["artifact"],
        "observed_original_outcome": {
            "host_status": result["status"], "failure": result["failure"],
            "native_failure": result["native_failure"],
            "component_started": result["component_started"],
            "attempt_status": None if attempt is None else attempt["status"],
            "scoped_acceptance_status": None if acceptance is None else acceptance["status"],
            "qualification": "HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW" if success
                             else "HOST_FAILED; retained original receipts do not override that outcome"},
        "native_scope": spec["component"]["unchanged_scope"],
        "selector": {"repository_path": spec["workflow"]["packet_directory"] + "/compact_companion.py",
                     "record": selector_record, "frozen_host_record": HOST},
        "caps": {"selected_files_including_manifest": MAX_FILES,
                 "selected_bytes_including_manifest": MAX_SELECTED_BYTES,
                 "selection_wall_seconds": MAX_WALL_SECONDS},
        "no_truncation": True, "copies": 0, "hardlinks": 0,
        "provider_requests": 0, "native_processes": 0, "new_ledger_entries": 0,
        "native_acceptance_claimed_by_selector": False,
        "qualification": "Exact bounded subset of completed primary custody. Whole A0 companion and all authenticated parent originals remain in the primary. The companion preserves compact320, every current six source/context/stream and exactly two direct-parent provenance records; it excludes recursive whole carriers and expanded input. Native success or failure and conservative prior329 costs stay unchanged. Future reuse requires full artifact/manifest authentication and genuine outcome review."}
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
        print("ORIGINAL18_SIX_RETRY_COMPACT " + json.dumps(result["summary"],
              sort_keys=True, separators=(",", ":")), flush=True)
    except BaseException as error:
        print("ORIGINAL18_SIX_RETRY_COMPACT " + json.dumps({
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
