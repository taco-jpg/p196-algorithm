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
HOST = {"bytes":97094,"computed_git_blob":"a444c2b56ec61c2c4995eebad6e7cb92a74c3aa4","sha256":"3803fb4a400d7b8987f96b2934fb75819885ecfa60738548ab43cd3f3017d662"}
MAX_SELECTED_BYTES = 1610612736
MAX_FILES = 1024
MAX_JSON_BYTES = 8388608
MAX_WALL_SECONDS = 240
COMPANION_DIRECTORY = "p196-original18-remaining5-post-next18-companion"
PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")
REQUIRED = ("retained/compact320.zip", "receipts/source-preflight.json",
            "receipts/current-job-binding.json", "metadata/current-jobs.original.json",
            "receipts/post-next18-compact-authentication.json", "receipts/host-result.json")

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
                delimiter = "P196_REMAINING5_COMPACT_PATHS"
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
    need(os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success", "Primary upload did not succeed")
    artifact_id = os.environ.get("PRIMARY_ARTIFACT_ID", "")
    digest = os.environ.get("PRIMARY_ARTIFACT_DIGEST", "")
    need(re.fullmatch("[1-9][0-9]*", artifact_id) is not None
         and re.fullmatch("[0-9a-f]{64}", digest) is not None,
         "Exact successful primary action outputs are unavailable")
    host = verified_module(HERE / "remaining5_host.py", HOST, "remaining5_companion_frozen_host")
    spec, _ = host.load_spec()
    host.require_future_parent_ready(spec)
    h = host.h
    tmp = host.root_directory(os.environ["RUNNER_TEMP"])
    workspace = host.root_directory(os.environ["GITHUB_WORKSPACE"])
    need(HERE == workspace / host.safe_relative(spec["workflow"]["packet_directory"]),
         "Wrong companion source directory")
    current = h.current_environment(spec)
    out = host.root_directory(str(tmp / spec["paths"]["output_directory"]))
    companion = tmp / COMPANION_DIRECTORY
    need(COMPANION_DIRECTORY == spec["paths"]["companion_directory"]
         and not companion.exists() and not companion.is_symlink(), "Existing companion directory")
    binding_path = out / spec["paths"]["binding"]
    binding, binding_raw, binding_record = host.read_json(binding_path, MAX_JSON_BYTES)
    counts = {"current_job_metadata_requests":1, "parent_archive_endpoint_requests":1,
              "parent_storage_transfers":1}
    need(binding["schema"] == "p196-original18-remaining5-post-next18-complete-custody-v1"
         and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
         and binding["source_commit"] == current["source_commit"]
         and str(binding["run_id"]) == str(current["run_id"]) and str(binding["attempt"]) == "1"
         and binding["request_counts_known"] is True and binding["request_counts"] == counts
         and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
         and binding["fallback_upload_paths"] == []
         and binding["post_next18_parent_artifact"] == spec["parent"]["artifact"]
         and binding["whole_post_next18_member"] == spec["paths"]["archive"]
         and binding["whole_post_next18_verified"] is True
         and binding["retained_compact320_member"] == spec["paths"]["compact_archive"]
         and binding["retained_compact320_verified"] is True
         and binding["historical_compact320_artifact"] == spec["compact_parent"]["artifact"]
         and binding["A0_native_objects_installed_into_remaining5"] == binding["next18_objects_installed_into_remaining5"] == 0
         and binding["historical_archive_endpoint_requests"] == binding["recursive_history_copies"] == 0
         and binding["native_acceptance_claimed_by_collector"] is False
         and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
         and binding["selected_scope"] == spec["component"]["unchanged_scope"],
         "Primary custody is incomplete or belongs to another current host")
    files = binding["files"]
    need(type(files) is dict and len(files) == binding["copied_files"]
         and 0 < len(files) <= spec["limits"]["collection_file_limit"], "Invalid complete primary table")
    for name, record in files.items():
        host.safe_relative(name)
        need(len(name) <= 768 and re.fullmatch("[A-Za-z0-9_.@/-]+", name) is not None,
             "Primary member is not an exact upload path")
        host.complete_record(record, name)
    def original(name):
        need(name in files, "Required original metadata is absent: "+name)
        value, _, record = host.read_json(out / host.safe_relative(name), MAX_JSON_BYTES)
        host.expected_record(record, files[name], "original metadata "+name)
        return value
    jobs = original("metadata/current-jobs.original.json")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong original current-job count")
    job_meta = jobs["jobs"][0]
    need(job_meta["head_sha"] == current["source_commit"] and job_meta["run_id"] == current["run_id"]
         and job_meta["name"] == spec["workflow"]["job_name"], "Wrong original job-start identity")
    job_started = datetime.fromisoformat(job_meta["started_at"].replace("Z", "+00:00")).timestamp()
    job_elapsed = time.time() - job_started
    need(0 <= job_elapsed and 3600-job_elapsed >= MAX_WALL_SECONDS+300+60,
         "Insufficient unchanged job budget for optional selection and upload")
    parent_prefix = spec["paths"]["parent_snapshot"]+"/"
    need(spec["companion"]["current_prefixes"] == list(PREFIXES)
         and spec["companion"]["preserved_parent_prefix"] == parent_prefix
         and spec["companion"]["maximum_bytes"] == MAX_SELECTED_BYTES
         and spec["companion"]["maximum_files"] == MAX_FILES,
         "Wrong bounded complete snapshot selection")
    selected_names = sorted(name for name in files if name == spec["paths"]["compact_archive"]
                            or name.startswith(PREFIXES) or name.startswith(parent_prefix))
    need(all(name in selected_names for name in REQUIRED), "Missing required original custody evidence")
    need(spec["paths"]["archive"] not in selected_names and spec["paths"]["partial"] not in selected_names
         and not any(name.startswith("input/") for name in selected_names),
         "Recursive parent archive or expanded input cannot enter the companion")
    parent_binding_name = parent_prefix+spec["parent"]["output_prefix"]+spec["parent"]["primary_binding_member"]
    parent_binding = original(parent_binding_name)
    host.expected_record(files[parent_binding_name],spec["parent"]["primary_binding_record"],
                         "complete original next18 primary binding")
    need(parent_binding["schema"] == spec["parent"]["expected_primary_schema"]
         and parent_binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
         and len(parent_binding["files"]) == parent_binding["copied_files"] == spec["parent"]["primary_payload_files"],
         "Wrong complete original primary payload table")
    prior_prefix = spec["parent"]["output_prefix"]
    prior_compact = spec["parent"]["compact_member"]
    prior_selected = sorted(name for name in parent_binding["files"] if name == prior_compact
        or name.startswith(tuple(spec["parent"]["selection_prefixes"]))
        or name.startswith(spec["parent"]["parent_snapshot_prefix"]))
    expected_parent = {parent_prefix+prior_prefix+name:parent_binding["files"][name]
                       for name in prior_selected if name != prior_compact}
    expected_parent[parent_binding_name] = spec["parent"]["primary_binding_record"]
    need({name for name in files if name.startswith(parent_prefix)} == set(expected_parent),
         "Complete original selected primary snapshot was truncated or expanded")
    for name,record in expected_parent.items():
        host.expected_record(files[name],record,"unchanged complete primary snapshot "+name)
    compact_record = files[spec["paths"]["compact_archive"]]
    host.expected_record(compact_record,parent_binding["files"][prior_compact],"retained original compact320")
    result = original("receipts/host-result.json")
    source = original("receipts/source-preflight.json")
    job = original("receipts/current-job-binding.json")
    validated = original("receipts/post-next18-compact-authentication.json")
    need(source["schema"] == "p196-original18-remaining5-post-next18-source-gate-v1"
         and source["status"] == "EXACT_SOURCE_GATE_PASSED"
         and result["schema"] == "p196-original18-remaining5-post-next18-host-result-v1"
         and validated["schema"] == "p196-remaining5-post-next18-compact-authentication-v1"
         and validated["status"] == "WHOLE_NEXT18_PRIMARY_ALL_PAYLOADS_COMPLETE_PARENTA0_AND_ACCEPTED340_AUTHENTICATED",
         "Wrong original current host receipts")
    for value in (source, result, job):
        need(value["source_commit"] == current["source_commit"]
             and value["run_id"] == current["run_id"] and value["attempt"] == 1,
             "Original current execution differs")
    need(result["job_id"] == job["job_id"] == job_meta["id"]
         and result["base_commit"] == source["base_commit"] == job["base_commit"]
         and result["request_counts"] == counts
         and result["post_next18_complete_byte_authority_validated"] is True
         and result["A0_new_objects_installed_into_remaining5"] == result["next18_objects_installed_into_remaining5"] == 0
         and result["native_scope"] == spec["component"]["unchanged_scope"]
         and result["accepted_prefix_recompilations"] == result["accepted_prefix_replays"] == 0
         and result["canonical_ledger_written"] is False,
         "Wrong current execution, source or unchanged native scope")
    host.expected_record(binding["observed_post_next18_validation"],
                         files["receipts/post-next18-compact-authentication.json"], "validation pointer")
    host.expected_record(result["whole_post_next18_record"], files[spec["paths"]["archive"]],
                         "whole excluded current carrier pointer")
    host.expected_record(result["retained_compact320_record"], compact_record, "carried compact pointer")
    for name in ("source_commit","base_commit","run_id","job_id","attempt"):
        need(validated[name] == spec["parent"][name], "Wrong original parent execution")
    need(validated["current_primary_artifact"] == spec["parent"]["artifact"]
         and validated["all_selected_parent_bytes_preserved"] is True
         and validated["authenticated_all_primary_payloads"] == spec["parent"]["primary_payload_files"]
         and validated["authenticated_regular_files"] == spec["parent"]["regular_files"]
         and validated["post_upload_manifest_was_not_in_primary"] is True
         and validated["post_upload_manifest_synthesized"] is False
         and validated["whole_original340_reconstructed"] is False
         and validated["accepted_prefix_compile_replay_audit"] == 0
         and validated["A0_objects_installed"] == validated["failed_source_objects_installed"] == validated["next18_objects_installed"] == 0
         and validated["retained_A0_companion_artifact"] == spec["retained_a0"]["artifact"]
         and validated["retained_A0_archive_live_hash_claimed"] is False
         and validated["retained_A0_archive_reconstructed"] is False
         and validated["native_acceptance_claimed"] is False,
         "Parent validation does not authorize another native scope")
    inner_name = "receipts/retained-a0-snapshot-authentication.json"
    inner = original(inner_name)
    host.expected_record(validated["retained_A0_snapshot_validation_record"], files[inner_name],
                         "original retained-A0 validation")
    need(inner["schema"] == "p196-remaining5-retained-a0-snapshot-authentication-v1"
         and inner["status"] == "ALL_ORIGINAL_A0_SELECTED_BYTES_AND_ACCEPTED340_AUTHENTICATED_IN_CURRENT_NEXT18_CARRIER"
         and inner["historical_A0_companion_artifact"] == spec["retained_a0"]["artifact"]
         and inner["historical_A0_archive_live_hash_claimed"] is False
         and inner["historical_A0_archive_reconstructed"] is False,
         "Historical A0 bytes were reconstructed or relabelled as a live ZIP")
    history = spec["accepted340_carriage"]
    object_member = (parent_prefix+spec["parent"]["output_prefix"]+spec["parent"]["parent_snapshot_prefix"]
                     +spec["retained_a0"]["output_prefix"]+history["context_object"])
    need(object_member in selected_names, "Admitted340 object is absent from the complete snapshot")
    for actual in (files[object_member],validated["accepted340_object"],
                   result["accepted340_authenticated_original_object"]):
        host.expected_record(actual,history["object"],"preserved accepted340 object")
    need(validated["accepted340_execution"] == history["execution"]
         and validated["accepted340_root_admission"] == history["root_admission"]
         and validated["accepted340_independent_review"] == history["independent_review"],
         "Accepted340 provenance changed")
    attempt_name = "child/evidence/attempt-result.json"
    acceptance_name = "child/evidence/original18-remaining5-acceptance.json"
    attempt = original(attempt_name) if attempt_name in files else None
    acceptance = original(acceptance_name) if acceptance_name in files else None
    success = result["status"] == "FIVE_REMAINING_MODULES_SEVEN_FULL_ENDPOINTS96_ACCEPTED"
    if success:
        need(result["failure"] is None and result["native_failure"] is None
             and result["component_started"] is True
             and attempt is not None and acceptance is not None
             and attempt["status"] == acceptance["status"] == result["status"]
             and acceptance["fresh_module_count"] == 5 and acceptance["fresh_full_endpoint_count"] == 7
             and acceptance["fresh_explicit_arguments"] == 96
             and acceptance["final_context_objects"] == 34 and acceptance["final_context_files"] == 89,
             "Reported native success lacks its complete original receipts")
    else:
        need(result["status"] == "FAILED_NO_FULL_FIVE_MODULE_ACCEPTANCE" and result["failure"] is not None,
             "Original host failure cannot be relabelled as native acceptance")
    for value in (attempt, acceptance):
        if value is not None:
            need(all(value[k] == result[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                 "Current original attempt/acceptance execution differs")
    for pointer, name in (("observed_attempt",attempt_name),("observed_remaining5_acceptance",acceptance_name)):
        need(binding[pointer] == files.get(name), "Complete original optional receipt pointer differs")
    observation = {"host_status":result["status"],"failure":result["failure"],
        "native_failure":result["native_failure"],"component_started":result["component_started"],
        "attempt_status":None if attempt is None else attempt["status"],
        "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
        "qualification":"HOST_REPORTED_SUCCESS_PENDING_ORIGINAL_NATIVE_REVIEW" if success
                        else "HOST_FAILED; retained original receipts do not override that outcome"}
    need(len(selected_names)+2 <= MAX_FILES, "Complete companion file count exceeds its bound")
    total = binding_record["bytes"]+sum(files[name]["bytes"] for name in selected_names)
    need(total < MAX_SELECTED_BYTES, "Complete companion exceeds its byte cap; no truncation")
    selected, physical = {}, []
    root_prefix = out.name+"/"
    for name in selected_names:
        remaining()
        path = out / host.safe_relative(name)
        record = host.file_record(path,files[name]["bytes"],tick=remaining)
        host.expected_record(record,files[name],"companion original member "+name)
        selected[root_prefix+name] = record
        physical.append(str(path))
    again = host.file_record(binding_path,binding_record["bytes"],tick=remaining)
    host.expected_record(again,binding_record,"whole original primary binding")
    selected[root_prefix+spec["paths"]["binding"]] = binding_record
    physical.append(str(binding_path))
    selector_path = workspace / host.safe_relative(spec["workflow"]["companion_path"])
    selector_record = host.file_record(selector_path,256*1024,tick=remaining)
    need(source["source_records"][spec["workflow"]["companion_path"]] == selector_record
         and source["source_records"][spec["workflow"]["controller_path"]] == HOST,
         "Companion or frozen host changed after source preflight")
    manifest_member = COMPANION_DIRECTORY+"/selection.json"
    manifest = {
        "schema":spec["companion"]["schema"],"status":"COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION",
        **{k:result[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
        "workflow_name":spec["workflow"]["name"],"job_name":spec["workflow"]["job_name"],
        "primary_upload":{"outcome":"success","artifact_id":int(artifact_id),"archive_sha256":digest,
                          "archive_bytes":None,"authority":"Original successful upload-artifact action outputs"},
        "primary_binding_member":root_prefix+spec["paths"]["binding"],"primary_binding_record":binding_record,
        "primary_payload_files":len(files),"original_parent_next18":spec["parent"]["artifact"],
        "excluded_whole_next18_record":files[spec["paths"]["archive"]],
        "whole_primary_artifact_retained":True,"recursive_history_copies":0,
        "selected_existing_files":len(selected),"selected_existing_bytes":total,
        "complete_artifact_regular_files":len(selected)+1,"files":selected,
        "complete_primary_member_table_is_included":True,
        "preserved_parent_snapshot_prefix":parent_prefix,
        "preserved_parent_snapshot_records":expected_parent,
        "parent_recursive_history_in_companion":False,
        "accepted340_execution":history["execution"],"accepted340_object":history["object"],
        "accepted340_root_admission":history["root_admission"],
        "accepted340_independent_review":history["independent_review"],
        "accepted340_object_member":root_prefix+object_member,
        "accepted_prefix_compile_replay_audit":0,"A0_objects_installed":0,"next18_objects_installed":0,
        "retained_A0_companion_artifact":spec["retained_a0"]["artifact"],
        "retained_A0_archive_live_hash_claimed":False,"retained_A0_archive_reconstructed":False,
        "original_parent_observed_outcome":validated["original_observed_outcome"],
        "prior_remaining5_budget":spec["component"]["prior_budget"],
        "selection_rule":{"single_member":spec["paths"]["compact_archive"],"whole_prefixes":list(PREFIXES),
                          "whole_authenticated_parent_snapshot":parent_prefix,
                          "plus_original_primary_binding":spec["paths"]["binding"],
                          "exclude_all_other_primary_members":True},
        "manifest_member":manifest_member,"upload_root_contract":"RUNNER_TEMP; exact paths, no suffix matching",
        "source_output_prefix":root_prefix,"compact320_record":compact_record,
        "compact320_artifact":spec["compact_parent"]["artifact"],
        "observed_original_outcome":observation,"native_scope":spec["component"]["unchanged_scope"],
        "selector":{"repository_path":spec["workflow"]["companion_path"],"record":selector_record,
                    "frozen_host_record":HOST},
        "caps":{"selected_files_including_manifest":MAX_FILES,
                "selected_bytes_including_manifest":MAX_SELECTED_BYTES,"selection_wall_seconds":MAX_WALL_SECONDS},
        "no_truncation":True,"copies":0,"hardlinks":0,"provider_requests":0,"native_processes":0,
        "new_ledger_entries":0,"native_acceptance_claimed_by_selector":False}
    # Keep action input small. Each directory root is included only with its complete matched set.
    upload_relative = [out.name+"/"+prefix.rstrip("/") for prefix in (*PREFIXES,parent_prefix)
                       if any(name.startswith(prefix) for name in selected_names)]
    upload_relative.extend([out.name+"/"+spec["paths"]["compact_archive"],
                            out.name+"/"+spec["paths"]["binding"],manifest_member])
    need(len(upload_relative) == len(set(upload_relative)) <= spec["companion"]["maximum_upload_roots"] == 9,
         "Wrong bounded exact upload root set")
    upload_paths = [str(tmp/host.safe_relative(name)) for name in upload_relative]
    need(len(("\n".join(upload_paths)+"\n").encode("utf-8")) <= spec["companion"]["maximum_upload_path_bytes"] == 4096,
         "Upload path input exceeds its small exact bound")
    manifest["upload_selection"] = {
        "schema":"p196-small-exact-prefix-upload-selection-v1",
        "runner_temp_relative_roots":upload_relative,
        "matched_regular_files":len(selected)+1,"maximum_roots":9,"maximum_path_utf8_bytes":4096,
        "complete_matched_set_must_equal_manifest_files":True,"include_hidden_files":True,
        "no_glob_or_suffix_matching":True,"no_per_file_action_argument_list":True}
    raw = h.json_bytes(manifest)
    need(total+len(raw) <= MAX_SELECTED_BYTES and len(selected)+1 <= MAX_FILES,
         "Whole companion including manifest exceeds cap; omit rather than truncate")
    remaining()
    companion.mkdir(mode=0o700)
    manifest_path = companion / "selection.json"
    manifest_record = host.new_bytes(manifest_path,raw,companion,readonly=True)
    physical.append(str(manifest_path))
    matched = set()
    for value in upload_paths:
        root = Path(value)
        need(not root.is_symlink(),"Redirected upload root")
        if root.is_dir():
            for directory,dirs,names in os.walk(root,followlinks=False):
                remaining()
                for name in dirs:
                    child = Path(directory)/name
                    need(child.is_dir() and not child.is_symlink(),"Redirected upload directory")
                for name in names:
                    child = Path(directory)/name
                    need(child.is_file() and not child.is_symlink(),"Nonregular upload member")
                    matched.add(str(child))
        else:
            need(root.is_file(),"Missing exact upload file")
            matched.add(str(root))
    need(matched == set(physical) and len(matched) == len(selected)+1,
         "Directory upload matches an extra, missing or unselected original")
    need(all(str(Path(name).parent).startswith(str(tmp)) for name in physical),
         "Companion upload path escaped runner storage")
    remaining()
    step_outputs({"selected":"true","paths":"\n".join(upload_paths),
                  "manifest_git_blob":manifest_record["computed_git_blob"],
                  "manifest_sha256":manifest_record["sha256"],
                  "manifest_bytes":manifest_record["bytes"],
                  "files":len(selected)+1,"bytes":total+len(raw)})
    print("REMAINING5_NEXT18_COMPACT "+json.dumps({
        "status":"SELECTED_COMPLETE_COMPANION","manifest_member":manifest_member,
        "manifest_record":manifest_record,"selected_existing_files":len(selected),
        "complete_artifact_regular_files":len(selected)+1,"selected_existing_bytes":total,
        "complete_uncompressed_bytes":total+len(raw),"original_outcome":observation,
        "primary_artifact_id":int(artifact_id),"provider_requests":0,"native_processes":0,
        "native_acceptance":False},sort_keys=True,separators=(",",":")),flush=True)
    return manifest

def main():
    try:
        select_companion()
    except BaseException as error:
        step_outputs({"selected":"false"})
        print("REMAINING5_NEXT18_COMPACT "+json.dumps({
            "status":"OMITTED_NO_PARTIAL_COMPANION_SELECTION","failure":{"type":type(error).__name__,"message":str(error)},
            "primary_retained":True,"native_acceptance_changed":False,
            "provider_requests":0,"native_processes":0},sort_keys=True,separators=(",",":")),flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
