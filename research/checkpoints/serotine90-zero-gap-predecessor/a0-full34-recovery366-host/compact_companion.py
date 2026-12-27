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
HOST = {"bytes":130023,"computed_git_blob":"0df9eed1c7f2bbc55cb9832428393ec73e3f04b5","sha256":"d40e9d06a3d29aca613ba8e6e0cb9529f860585f991f3a7a5e9cbac69588b2ee"}
MAX_SELECTED_BYTES = 1610612736
MAX_FILES = 2048
MAX_JSON_BYTES = 8388608
MAX_WALL_SECONDS = 240
COMPANION_DIRECTORY = "p196-a0-full34-recovery366-companion"
PREFIXES = ("source/", "metadata/", "receipts/", "child/context/", "child/evidence/")
REQUIRED = ("retained/compact320.zip", "receipts/source-preflight.json",
            "receipts/current-job-binding.json", "metadata/current-jobs.original.json",
            "receipts/current366-parent-validation.json", "receipts/accepted349-input-materialization.json",
            "receipts/host-result.json")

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
                delimiter = "P196_FULL34_COMPACT_PATHS"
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
        need(time.monotonic()-started < MAX_WALL_SECONDS,"Companion selection deadline")
    host = verified_module(HERE/"a0_full34_host.py",HOST,"full34_companion_host")
    h = host.h
    spec,_ = host.load_spec()
    host.require_future_parent_ready(spec)
    tmp,workspace = host.root_directory(os.environ["RUNNER_TEMP"]),host.root_directory(os.environ["GITHUB_WORKSPACE"])
    need(os.environ.get("PRIMARY_UPLOAD_OUTCOME") == "success","Complete primary upload must succeed first")
    artifact_id,digest = os.environ.get("PRIMARY_ARTIFACT_ID",""),os.environ.get("PRIMARY_ARTIFACT_DIGEST","")
    need(re.fullmatch("[1-9][0-9]*",artifact_id) is not None,"Missing actual primary upload artifact ID")
    if digest.startswith("sha256:"):
        digest = digest[7:]
    need(re.fullmatch("[0-9a-f]{64}",digest) is not None,"Missing actual primary upload digest")
    out = host.root_directory(str(tmp/spec["paths"]["output_directory"]))
    companion = tmp/COMPANION_DIRECTORY
    need(not companion.exists() and not companion.is_symlink(),"Companion is single-use")
    binding_path = out/spec["paths"]["binding"]
    binding,_,binding_record = host.read_json(binding_path,MAX_JSON_BYTES)
    need(binding["schema"] == "p196-a0-full34-recovery366-complete-custody-v1"
         and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
         and binding["source_commit"] == os.environ.get("GITHUB_SHA")
         and str(binding["run_id"]) == os.environ.get("GITHUB_RUN_ID")
         and str(binding["attempt"]) == os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and binding["request_counts_known"] is True
         and binding["request_counts"] == {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
         and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
         and binding["fallback_upload_paths"] == []
         and binding["whole_current366_verified"] is True
         and binding["whole_current366_member"] == spec["paths"]["archive"]
         and binding["current366_parent_artifact"] == spec["parent"]["artifact"]
         and binding["retained_compact320_verified"] is True
         and binding["retained_compact320_member"] == spec["paths"]["compact_archive"]
         and binding["audit_objects_installed_into_full34"] == binding["remaining3_objects_installed_into_full34"] == binding["accepted_dependency_native_runs"] == 0
         and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
         and binding["native_acceptance_claimed_by_collector"] is False,
         "Incomplete or mismatched current primary custody")
    files = binding["files"]
    need(type(files) is dict and len(files) == binding["copied_files"]
         and len(files) <= spec["limits"]["collection_file_limit"],"Wrong current complete inventory")
    for name,record in files.items():
        host.safe_relative(name)
        host.complete_record(record,name)
    for name in REQUIRED:
        need(name in files,"Required original current member is absent: "+name)
    def original(name):
        value,_,record = host.read_json(out/host.safe_relative(name),MAX_JSON_BYTES)
        host.expected_record(record,files[name],"complete current original "+name)
        return value
    source,result,validated = [original(name) for name in (
        "receipts/source-preflight.json","receipts/host-result.json","receipts/current366-parent-validation.json")]
    need(source["schema"] == "p196-a0-full34-recovery366-source-gate-v1"
         and source["status"] == "EXACT_SOURCE_GATE_PASSED"
         and result["schema"] == "p196-a0-full34-recovery366-host-result-v1"
         and validated["schema"] == "p196-full34-current366-primary-authentication-v1"
         and validated["status"] == "WHOLE_FAILED366_VIRTUAL362_356_352_EXACT_ACCEPTED349_AUTHENTICATED",
         "Wrong exact source/result/parent reader schemas")
    for key in ("source_commit","base_commit","run_id","attempt"):
        need(source[key] == result[key],"Current producer execution mismatch")
    need(result["source_commit"] == binding["source_commit"]
         and str(result["run_id"]) == str(binding["run_id"]) and result["attempt"] == 1
         and result["request_counts"] == binding["request_counts"]
         and result["current366_complete_byte_authority_validated"] is True
         and result["audit_complete_byte_authority_validated"] is True
         and result["audit_objects_installed_into_full34"] == result["remaining3_objects_installed_into_full34"] == result["accepted_dependency_native_runs"] == 0
         and result["canonical_ledger_written"] is False
         and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
         and result["native_scope"] == spec["component"]["unchanged_scope"],
         "Current custody/native scope differs")
    known = spec["accepted_next18"]
    need(result["accepted_next18_root"] == known["root_admission_record"]
         and result["accepted_next18_peer"] == known["independent_review_record"]
         and result["accepted_next18_object"] == known["object_record"]
         and validated["accepted_next18_execution"] == known["execution"]
         and validated["current_primary_artifact"] == spec["parent"]["artifact"]
         and validated["audit_objects_installed"] == validated["remaining3_objects_installed"] == validated["accepted_dependency_native_runs"] == 0,
         "Known accepted349 mathematical parent changed")
    host.expected_record(files[spec["paths"]["archive"]],validated["whole_current_primary_record"],"whole current parent")
    host.expected_record(files[spec["paths"]["compact_archive"]],validated["retained_compact_record"],"current local compact320")
    host.expected_record(host.projected(result["whole_current366_record"]),files[spec["paths"]["archive"]],"host whole parent")
    compact_record = files[spec["paths"]["compact_archive"]]
    need({k:compact_record[k] for k in ("bytes","sha256")} ==
         {k:spec["compact_parent"]["artifact"][k] for k in ("bytes","sha256")},"Changed compact320")
    parent_prefix = spec["paths"]["parent_snapshot"]+"/"
    expected_parent = {parent_prefix+name:record for name,record in validated["materialized_original_records"].items()}
    need({name for name in files if name.startswith(parent_prefix)} == set(expected_parent),
         "The full selected audit and retained356 snapshot is missing or expanded")
    for name,record in expected_parent.items():
        host.expected_record(files[name],record,"complete selected parent snapshot "+name)
    need(binding["observed_current366_validation"] == files["receipts/current366-parent-validation.json"]
         and binding["observed_accepted349_input"] == files["receipts/accepted349-input-materialization.json"],
         "Original materialization pointers differ")
    attempt_name,acceptance_name = "child/evidence/attempt-result.json","child/evidence/full34-acceptance.json"
    attempt = original(attempt_name) if attempt_name in files else None
    acceptance = original(acceptance_name) if acceptance_name in files else None
    success = result["status"] == spec["output_raw_contract"]["native_success_status"]
    if success:
        need(result["failure"] is None and result["native_failure"] is None and result["component_closed"] is True
             and attempt is not None and acceptance is not None
             and attempt["status"] == acceptance["status"] == result["status"]
             and acceptance["fresh_module_count"] == 2 and acceptance["fresh_full_endpoint_count"] == 2
             and acceptance["fresh_explicit_arguments"] == 34
             and acceptance["final_context_objects"] == 29 and acceptance["final_context_files"] == 72,
             "Reported full34 success lacks its genuine original receipts")
    else:
        need(result["status"] == "FAILED_NO_FULL34_ACCEPTANCE" and result["failure"] is not None,
             "Failure cannot be relabelled as full34 acceptance")
    for value in (attempt,acceptance):
        if value is not None:
            need(all(value[k] == result[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                 "Current original native execution differs")
    need(binding["observed_attempt"] == files.get(attempt_name)
         and binding["observed_full34_acceptance"] == files.get(acceptance_name),"Original native pointers differ")
    observation = {"host_status":result["status"],"failure":result["failure"],"native_failure":result["native_failure"],
        "attempt_status":None if attempt is None else attempt["status"],
        "scoped_acceptance_status":None if acceptance is None else acceptance["status"],
        "qualification":"HOST_REPORTED_SUCCESS_PENDING_FULL_ORIGINAL_REVIEW" if success else "HOST_FAILED_NO_FULL34_ADMISSION"}
    selected_names = sorted(name for name in files if name == spec["paths"]["compact_archive"]
                            or name.startswith(PREFIXES) or name.startswith(parent_prefix))
    need(spec["paths"]["archive"] not in selected_names
         and spec["paths"]["derived_next18_archive"] not in selected_names
         and not any(name.startswith(("original/","derived/","input/","accepted27-input/")) for name in selected_names),
         "Whole archive or expanded input accidentally entered compact selection")
    total = binding_record["bytes"]+sum(files[name]["bytes"] for name in selected_names)
    need(total < MAX_SELECTED_BYTES and len(selected_names)+2 <= MAX_FILES,
         "Omit entire optional companion rather than truncate")
    selected,physical = {},[]
    root_prefix = out.name+"/"
    for name in selected_names:
        remaining()
        path = out/host.safe_relative(name)
        record = host.file_record(path,files[name]["bytes"],tick=remaining)
        host.expected_record(record,files[name],"selected original "+name)
        selected[root_prefix+name] = record
        physical.append(str(path))
    host.expected_record(host.file_record(binding_path,binding_record["bytes"],tick=remaining),
                         binding_record,"unchanged complete primary binding")
    selected[root_prefix+spec["paths"]["binding"]] = binding_record
    physical.append(str(binding_path))
    selector_record = host.file_record(workspace/host.safe_relative(spec["workflow"]["companion_path"]),256*1024,tick=remaining)
    need(source["source_records"][spec["workflow"]["companion_path"]] == selector_record
         and source["source_records"][spec["workflow"]["controller_path"]] == HOST,"Selector/host changed")
    manifest_member = COMPANION_DIRECTORY+"/selection.json"
    manifest = {
        "schema":spec["companion"]["schema"],"status":"COMPLETE_BOUND_PRIMARY_SUBSET_NO_NEW_NATIVE_ADMISSION",
        **{k:result[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
        "workflow_name":spec["workflow"]["name"],"job_name":spec["workflow"]["job_name"],
        "primary_upload":{"outcome":"success","artifact_id":int(artifact_id),"archive_sha256":digest,
                          "archive_bytes":None,"authority":"Original successful upload-artifact action outputs"},
        "primary_binding_member":root_prefix+spec["paths"]["binding"],"primary_binding_record":binding_record,
        "primary_payload_files":len(files),"whole_primary_artifact_retained":True,
        "original_failed366_artifact":spec["parent"]["artifact"],
        "retained_audit_artifact":spec["retained_audit"]["artifact"],
        "original_failed366_outcome":result["original_failed366_outcome"],
        "excluded_whole_current366_record":files[spec["paths"]["archive"]],
        "original_audit_outcome":result["original_audit_outcome"],
        "original_remaining3_outcome":result["original_remaining3_outcome"],
        "accepted_next18_execution":known["execution"],"accepted_next18_object":known["object_record"],
        "accepted_next18_root":known["root_admission_record"],"accepted_next18_peer":known["independent_review_record"],
        "accepted_parent_native_runs":0,"audit_objects_installed_into_full34":0,"remaining3_objects_installed_into_full34":0,
        "derived349_copy_retirement":result["derived_next18_retirement"],
        "whole349_is_retained_inside_primary_parent_archive":True,"whole349_is_in_this_companion":False,
        "selected_existing_files":len(selected),"selected_existing_bytes":total,"files":selected,
        "selection_rule":{"single_member":spec["paths"]["compact_archive"],"whole_prefixes":list(PREFIXES),
                          "whole_authenticated_parent_snapshot":parent_prefix,
                          "plus_original_primary_binding":spec["paths"]["binding"],"exclude_all_other_primary_members":True},
        "manifest_member":manifest_member,"source_output_prefix":root_prefix,
        "upload_root_contract":"RUNNER_TEMP; exact literal roots and expansion equality",
        "compact320_record":compact_record,"compact320_artifact":spec["compact_parent"]["artifact"],
        "observed_original_outcome":observation,"native_scope":spec["component"]["unchanged_scope"],
        "selector":{"repository_path":spec["workflow"]["companion_path"],"record":selector_record,"frozen_host_record":HOST},
        "caps":{"selected_files_including_manifest":MAX_FILES,"selected_bytes_including_manifest":MAX_SELECTED_BYTES,
                "selection_wall_seconds":MAX_WALL_SECONDS},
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
    print("FULL34_RECOVERY366_COMPACT "+json.dumps({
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
        print("FULL34_RECOVERY366_COMPACT "+json.dumps({
            "status":"OMITTED_NO_PARTIAL_COMPANION_SELECTION","failure":{"type":type(error).__name__,"message":str(error)},
            "primary_retained":True,"native_acceptance_changed":False,
            "provider_requests":0,"native_processes":0},sort_keys=True,separators=(",",":")),flush=True)
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
