#!/usr/bin/env python3
"""One future complete critical primary; virtual385/382/378/376; only the accepted Foundation pair for PREFIX9."""
from pathlib import Path
import ast
import base64
import importlib.util
import json
import os
import re
import shutil
import stat
import sys
import time
import zipfile
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "52ac455a2458dccebb4364d733180cb525342066"
TRANSPORT = {"bytes":80530,"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","sha256":"1d0908a8bb77914fab811c0dc7954345f9b13844c4b0d734df4f7c4896b2f12f"}
RUNTIME_HELPER = {"bytes":63641,"computed_git_blob":"9508f5a49a780be7e3a6f3bc698c6cf46ebae62c","sha256":"ecd676641210abc33ee21981c1dfbf8a614ca1e5c703d9b765788466def6a250"}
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "ancestry3_custody_transport")
r95 = verified_module(HERE/"helpers/exact_r95.py", RUNTIME_HELPER, "ancestry3_exact_runtime")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record
def complete_record(record, label):
    require(type(record) is dict and set(record) == {"bytes", "sha256", "computed_git_blob"}
            and type(record["bytes"]) is int and record["bytes"] >= 0
            and type(record["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", record["sha256"])
            and type(record["computed_git_blob"]) is str
            and re.fullmatch("[0-9a-f]{40}", record["computed_git_blob"]),
            "Unbound or incomplete byte record: " + label)
    return record


def original_json(raw, label):
    def unique(pairs):
        value = {}
        for key, item in pairs:
            require(key not in value, "Duplicate key in " + label)
            value[key] = item
        return value
    value = json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=unique)
    require(type(value) is dict, "Expected original object: " + label)
    return value

def native_pin(record):
    value = complete_record(projected(record), "native byte projection")
    return {"bytes": value["bytes"], "sha256": value["sha256"],
            "git_blob": value["computed_git_blob"]}

def load_spec():
    spec, raw, record = read_json(HERE/"host-spec.json", 8*1024*1024)
    require(record["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-prefix-nine-post-critical-recovery-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact PREFIX9 closure host spec")
    require(spec["source_implementation_complete"] is True,
            "Inactive incomplete PREFIX9 source draft; no metadata or archive request is permitted")
    c = spec["component"]
    require(c["source_selection_status"] == "EXACT_REVIEWED_PREFIX9_NATIVE_LITERAL",
            "Inactive: exact PREFIX9 component is not bound")
    require(c["controller"]["computed_git_blob"] == "714eb79bcd6438b1aff8f230c2793a0b723431e0"
            and c["scope"]["computed_git_blob"] == "435deef41835354427d9a2412f093e309d5006c5"
            and c["inactive_binding"]["computed_git_blob"] == "44f8d72e75c1d494155c6a8085d444ca4ad36ddd"
            and c["class_name"] == "PrefixNineCompleteClosure", "Literal reviewed PREFIX9 closure component differs")
    require(spec["counts"] == {"new_modules":10,"full_endpoints":27,"explicit_arguments":175,"native_stages":30,"compiler_observations":2,"success_native_originals":193,"retained_parent_objects":1,"retained_parent_context_files":2,"initial_objects":1,"initial_context_files":22,"final_objects":11,"final_context_files":32,"restored_project_objects":1,"Foundation_restoration":1,"other_parent_project_objects":0,"old25_restoration":0,"old31_restoration":0,"accepted_dependency_native_runs":0,"current_carrier_requests":1,"historical_endpoint_requests":0,"compact_disk_copies":1,"retained385_disk_copies":0,"retained382_disk_copies":0,"retained378_disk_copies":0,"retained376_disk_copies":0}, "Changed strict PREFIX9 scope")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800
            and spec["native_limits"]["virtual_memory_bytes"] == 8589934592
            and spec["native_limits"]["per_audit_wall_seconds"] == 60
            and spec["native_limits"]["threads"] == 1, "Changed finite native controls")
    require(spec["runtime"]["manifest_sha256"] ==
            "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime"]["zip_sha256"] ==
            "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
            "Another runtime is not authorized")
    f = spec["foundation"]
    require(native_pin(f["source_record"])["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and native_pin(f["object_record"])["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and f["source_copy_count"] == f["object_copy_count"] == 1
            and f["other_parent_project_files"] == f["accepted_dependency_native_runs"] == 0
            and len(f["context"]) == len(spec["compact320"]["foundation_members"]) == 2,
            "Only the accepted Foundation source/object pair may be copied")
    p = spec["producer"]
    require(p["host"]["computed_git_blob"] == "87c136d33c3abeecda996620f6e0ad76cbe92203"
            and p["spec"]["computed_git_blob"] == "2274947371eea72022898e8610eee7705e14880f"
            and p["workflow"]["computed_git_blob"] == "f55f0110401a983375cb064e9ee33133526c4b66"
            and p["selector"]["computed_git_blob"] == "8c742785f74958b282a58c90c81f0ad21bd3f3fe"
            and len(p["source_records"]) == p["selected_source_files"] == 21
            and p["source_snapshot_mode"] == "REPOSITORY_RELATIVE_UNDER_SOURCE",
            "Only the reviewed recovery372 runtime companion producer is selected")
    require(p["compact_record"] == {"bytes":622486777,
            "computed_git_blob":"23b23a543042e4c1725fe5554f66bb1b58b9f63f",
            "sha256":"5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3"}
            and spec["compact320"]["whole_record"] == p["compact_record"]
            and spec["compact320"]["archive_files"] == 212
            and spec["compact320"]["selected_files"] == 211,
            "Exact compact320 custody changed")
    limits = spec["limits"]
    require(limits["parent_max_archive_bytes"] == 4311744512 and limits["parent_expanded_bytes"] == 4303355904
            and limits["parent_payload_files_max"] == 4096 and limits["parent_regular_files_max"] == 4097
            and limits["parent_zip_entries"] == 16384
            and limits["retained378_expanded_bytes"] == 2147483648
            and limits["retained378_regular_files"] == 107 and limits["retained378_zip_entries"] == 1024
            and limits["selected_parent_snapshot_bytes"] == 67108864
            and limits["selected_current_snapshot_bytes"] == 134217728
            and limits["retained382_expanded_bytes"] == 2147483648
            and limits["retained382_regular_files"] == 85 and limits["retained382_zip_entries"] == 1024
            and limits["retained_companion_max_archive_bytes"] == limits["retained_companion_expanded_bytes"] == 1073741824
            and limits["retained_companion_regular_files"] == 3 and limits["retained_companion_zip_entries"] == 16
            and limits["compact_regular_files"] == 212 and limits["compact_expanded_bytes"] == 1610612736
            and limits["runtime_total_file_bytes"] == 8589934592
            and limits["prepare_wall_seconds"] == 1800 and limits["overall_host_wall_seconds"] == 3300
            and limits["download_wall_seconds"] == 600 and limits["collection_wall_seconds"] == 300
            and limits["collection_total_bytes"] == 8589934592 and limits["collection_file_limit"] == 8192
            and limits["minimum_free_bytes_before_intake"] == 25769803776,
            "Changed finite host or disk boundaries")
    require(len(spec["source_files"]) == spec["source_file_count"]
            and 0 < spec["source_file_count"] <= 64
            and len({row["path"] for row in spec["source_files"]}) == spec["source_file_count"]
            and spec["source_preflight_count"] == spec["source_file_count"]+3
            and spec["component_source_files_pending"] is False
            and len(c["source_input_map"]) == 20
            and spec["output_raw_contract"]["native_members"] == 193
            and spec["output_raw_contract"]["separate_host_binding_members"] == 2
            and all(value is None for value in spec["future"].values()),
            "Source closure or current execution placeholders differ")
    cp = spec["current_parent_producer"]
    require(cp["host"]["computed_git_blob"] == "53e42c027008371ea6428dce71867be309f89df0"
            and cp["spec"]["computed_git_blob"] == "8d547cee32be8085cacaac0bd487c0607027f446"
            and cp["workflow"]["computed_git_blob"] == "69007cc67d820603818f9594b749bb5922843d19"
            and len(cp["source_records"]) == cp["selected_source_files"] == 32
            and cp["source_snapshot_mode"] == "FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"
            and cp["whole_retained385_member"] == "original/current385-primary.zip"
            and cp["native_prior_costs"] == spec["retained_critical_native_prior"]
            and cp["native_prior_costs"] == {"attempts":2,"wall_seconds":171,"cpu_seconds":144}
            and cp["payload_byte_cap"] == 4294967296 and cp["payload_file_cap"] == 4096
            and cp["historical_native_costs_apply_to_prefix9"] is False
            and cp["mathematical_native_admission_required"] is False,
            "Future carrier must retain the exact reviewed ancestry custody without becoming a proof prerequisite")
    require(limits["retained385_regular_files"] == 250
            and limits["retained385_zip_entries"] == 1024
            and limits["retained385_expanded_bytes"] == 2147483648,
            "Changed bounded virtual385 custody")
    policy = spec["runtime_companion"]
    require(policy["state"] == "OPTIONAL_POST_PRIMARY_ONLY"
            and policy["schema"] == "p196-prefix-nine-runtime-companion-selection-v1"
            and policy["directory"] == "p196-prefix-nine-runtime-companion"
            and policy["manifest_member"] == "selection.json"
            and policy["max_files"] == 3 and policy["max_total_bytes"] == 1073741824
            and policy["selection_wall_seconds"] == 180 and policy["upload_wall_seconds"] == 300
            and policy["required_primary_upload_success"] is True
            and policy["whole_ancestor_archives_included"] is False
            and policy["job_wall_seconds"] == 5400 and policy["job_margin_seconds"] == 60
            and policy["read_current_job_metadata_only"] is True
            and policy["current_artifact"] is None and policy["current_manifest_record"] is None,
            "Optional runtime output must stay bounded and separate from native acceptance")
    return spec, raw

def expected_parent_native_members(spec):
    names = {"critical-ancestry3-foundation-validation.json",
             "critical-ancestry3-acceptance.json","attempt-result.json"}
    for phase in ("before-native","after-native"):
        prefix = "compiler-"+phase
        names.add(prefix+".json")
        names.update("stages/"+prefix+"/"+leaf
                     for leaf in ("started.json","process-result.json","stdout.bin","stderr.bin"))
    for name in spec["current_parent_producer"]["native_output_contract"]["native_stage_prefixes"]:
        names.update("stages/"+name+"/"+leaf
                     for leaf in ("started.json","process-result.json","stdout.bin","stderr.bin"))
        names.update(("stage-inputs/"+name+".json","stage-results/"+name+".json"))
    require(len(names) == 67,"Literal parent native membership must remain67")
    return names

def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_CRITICAL_PRIMARY_FOR_PREFIX_NINE",
            "Inactive: genuine future primary and complete Root/peer custody authority remain required")
    p = spec["parent"]
    for key in ("source_commit","base_commit"):
        require(type(p[key]) is str and re.fullmatch("[0-9a-f]{40}",p[key]),"Unbound future parent source/base")
    require(type(p["run_id"]) is int and p["run_id"] > 0
            and type(p["job_id"]) is int and p["job_id"] > 0 and p["attempt"] == 1
            and p["terminal_conclusion"] in ("success","failure"),
            "A genuine observed parent outcome is required")
    art = p["artifact"]
    require(set(art) == {"id","bytes","sha256"} and type(art["id"]) is int and art["id"] > 0
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"])
            and art["id"] not in (17987990899,17985147567,17982840804,17981385223)
            and p["artifact_name"] == "critical-ancestry3-recovery385-"+str(p["run_id"])+"-1",
            "Only one newly observed primary is eligible; all older endpoints remain closed")
    roles = ("retained385","retained382","retained378","retained_companion")
    require(p["source_commit"] not in {spec[key]["source_commit"] for key in roles}
            and p["run_id"] not in {spec[key]["run_id"] for key in roles}
            and type(p["payload_files"]) is int and 0 < p["payload_files"] <= spec["limits"]["parent_payload_files_max"]
            and p["regular_files"] == p["payload_files"]+1 <= spec["limits"]["parent_regular_files_max"]
            and p["archive_prefix"] == "p196-critical-ancestry3-recovery385-evidence/",
            "Unbound inventory or current/historical role conflation")
    for key in ("primary_binding_record","activation_record","root_parent_authority_record",
                "root_custody_review_record","independent_custody_review_record","retained385_record"):
        complete_record(p[key],key)
    require(p["primary_binding_record"]["bytes"] <= spec["limits"]["primary_binding_bytes"]
            and type(p["component_started"]) is bool and type(p["component_closed"]) is bool
            and (not p["component_closed"] or p["component_started"])
            and type(p["host_result_status"]) is str and p["host_result_status"]
            and type(p["native_original_records"]) is dict
            and set(p["native_original_records"]) <= expected_parent_native_members(spec)
            and type(p["separate_original_records"]) is dict
            and set(p["separate_original_records"]) <=
                {"receipts/current-component-binding.json","receipts/foundation-copy.original.json"},
            "Complete observed originals and absence semantics must be bound")
    for name,record in list(p["native_original_records"].items())+list(p["separate_original_records"].items()):
        safe_relative(name)
        complete_record(record,"future parent original "+name)
    require(p["retained385_record"]["bytes"] == spec["retained385"]["artifact"]["bytes"]
            and p["retained385_record"]["sha256"] == spec["retained385"]["artifact"]["sha256"]
            and p["archive_body_held"] is False and p["parent_native_admission_required"] is False
            and p["parent_project_objects_to_install"] == 0
            and spec["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0},
            "PREFIX9 uses only the accepted Foundation pair and its own zero prior native charge")
    safe_relative(p["root_parent_authority_file"])
    require_retained385(spec)

def validate_parent_authority(spec,raw):
    p,producer = spec["parent"],spec["current_parent_producer"]
    a = original_json(raw,"future critical custody authority")
    require(a["schema"] == "p196-prefix-nine-critical-parent-custody-authority-v1"
            and a["state"] == "ROOT_REVIEWED_COMPLETE_CRITICAL_PRIMARY_FOR_PREFIX_NINE_FOUNDATION_COPY",
            "A NULL source template cannot authorize a future primary")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")}
    execution["terminal_outcome"] = p["terminal_conclusion"].upper()
    fields = ("primary_binding_record","payload_files","regular_files","activation_record",
              "root_custody_review_record","independent_custody_review_record",
              "host_result_status","component_started","component_closed",
              "native_original_records","separate_original_records","retained385_record")
    require(a["execution"] == execution and a["artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and all(a[key] == p[key] for key in fields)
            and a["complete_custody"] is True and a["retained385_fully_authenticated"] is True
            and a["current_primary_body_held"] is False and a["archive_acquisition_authorized"] is True
            and a["new_project_objects_to_install"] == 0 and a["parent_native_admission_required"] is False
            and a["prefix9_native_admission_claimed"] is False,
            "Observed parent custody cannot supply another theorem or historical native charge")
    require(a["producer"] == {key:producer[key] for key in ("host","spec","workflow")}
            and a["source_records"] == producer["source_records"]
            and a["retained385_artifact"] == spec["retained385"]["artifact"]
            and a["retained385_binding_record"] == spec["retained385"]["primary_binding_record"]
            and a["retained382_artifact"] == spec["retained382"]["artifact"]
            and a["retained378_artifact"] == spec["retained378"]["artifact"]
            and a["retained_companion_record"] == spec["retained378_producer"]["whole_companion_record"],
            "Future authority must bind the exact literal producer and every closed ancestor")
    originals = a["originals"]
    wanted = {"terminal_jobs","artifacts","custody_marker","root_custody_review","independent_custody_review"}
    require(type(originals) is dict and set(originals) == wanted,
            "Exactly five complete genuine future custody originals are required")
    values = {}
    for name,row in originals.items():
        require(type(row) is dict and set(row) == {"body","record"} and type(row["body"]) is str,
                "Missing complete custody original "+name)
        body = row["body"].encode("utf-8")
        require(len(body) <= spec["limits"]["root_authority_bytes"],"Authority original size cap")
        expected_record(identity(body),row["record"],"Future authority "+name)
        if name == "custody_marker":
            line = body.decode("utf-8",errors="strict")
            pattern = r"^(?:\ufeff)?[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{1,9}Z ANCESTRY3_RECOVERY385_CUSTODY (\{[^\r\n]*\})\r?\n?$"
            match = re.fullmatch(pattern,line)
            require(match is not None,"Exact timestamped original parent custody marker required")
            values[name] = original_json(match.group(1).encode("utf-8"),name)
        else:
            values[name] = original_json(body,name)
    for name in ("root_custody_review","independent_custody_review"):
        expected_record(originals[name]["record"],p[name+"_record"],name)
    jobs = values["terminal_jobs"]
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,"Exactly one genuine future parent job")
    job = jobs["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"] and job["head_sha"] == p["source_commit"]
            and job["run_attempt"] == 1 and job["workflow_name"] == producer["workflow_identity"]["name"]
            and job["name"] == producer["workflow_identity"]["job_name"]
            and job["status"] == "completed" and job["conclusion"] == p["terminal_conclusion"],
            "Future terminal execution or observed outcome differs")
    meta = values["artifacts"]
    require(meta["total_count"] == 1 and len(meta["artifacts"]) == 1,
            "The literal primary-only ancestry producer must have one current artifact")
    art = meta["artifacts"][0]
    require(art["id"] == p["artifact"]["id"] and art["name"] == p["artifact_name"]
            and art["size_in_bytes"] == p["artifact"]["bytes"]
            and art["digest"] == "sha256:"+p["artifact"]["sha256"] and art["expired"] is False
            and art["workflow_run"]["id"] == p["run_id"]
            and art["workflow_run"]["head_sha"] == p["source_commit"],
            "Future original artifact identity differs")
    mark = values["custody_marker"]
    require(mark["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and mark["binding_record"] == p["primary_binding_record"] and mark["files"] == p["payload_files"]
            and mark["unverified_files"] == mark["custody_errors"] == 0
            and mark["whole_current385_verified"] is True and mark["exact_runtime_archive_verified"] is True
            and mark["request_counts"] == {"current_job_metadata_requests":1,
                "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
            and mark["fallback_upload_paths"] == [] and mark["native_acceptance"] is False,
            "Future complete-custody observation differs")
    return a

def validate_retained385_authority(spec,raw,root_raw,peer_raw):
    p,cp = spec["retained385"],spec["retained385_producer"]
    a = original_json(raw,"genuine385 recovery authority")
    require(a["schema"] == "p196-critical-ancestry3-recovery385-root-authority-v1"
            and a["state"] == "ROOT_REVIEWED_FAILED_385_CUSTODY_NO_NATIVE_ADMISSION",
            "A source placeholder is not complete actual385 authority")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")}
    execution["terminal_outcome"] = "FAILURE"
    require(a["execution"] == execution and a["artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and projected(a["primary_binding_record"]) == p["primary_binding_record"]
            and a["payload_files"] == 249 and a["regular_files"] == 250
            and a["archive_prefix"] == p["archive_prefix"]
            and a["native_original_records"] == p["native_original_records"]
            and a["separate_original_records"] == p["separate_original_records"],
            "Actual385 execution and complete observed bytes differ")
    require({key:projected(value) for key,value in a["producer"].items()} ==
            {**{key:cp[key] for key in ("host","spec","workflow")},"activation":p["activation_record"]},
            "Actual385 source producer and activation differ")
    expected_record(identity(root_raw),p["root_failure_review_record"],"Root385 failure review")
    expected_record(identity(peer_raw),p["independent_failure_review_record"],"Independent385 failure review")
    require(projected(a["root_failure_review_record"]) == p["root_failure_review_record"]
            and projected(a["independent_failure_review_record"]) == p["independent_failure_review_record"]
            and a["charged_prior_native_costs"] == spec["retained_critical_native_prior"]
            and a["previous_charged_native_costs"] == spec["retained_prior_before385"]
            and a["current_charged_native_costs"] == {"attempts":1,"wall_seconds":17,"cpu_seconds":3}
            and a["measured_cost_lexemes"] == {"wall_seconds":"16.754325733",
                "measured_child_cpu_seconds":"2.8510519999999997"},
            "Genuine385 review authority, exact measures or conservative cumulative charge differs")
    require(a["charged_cost_derivation"] == {
                "method":"EXACT_POSITIVE_DECIMAL_CEILING_PLUS_GENUINE_PRIOR",
                "wall_interval":["16","16.754325733","17"],
                "cpu_interval":["2","2.8510519999999997","3"],
                "previous_authority":spec["retained378"]["root_recovery_authority_record"],
                "previous_failed382_added_native_attempts":0,
                "previous_failed382_qualification":"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",
                "charged_integers_are_measurements":False}
            and a["native_group_caps"] == spec["native_group_caps"]
            and a["remaining_native_budget"] == {"wall_seconds":1029,"cpu_seconds":1056}
            and a["new_proof_credit"] == a["new_project_object_credit"] == 0
            and a["accepted_endpoint_count"] == 306 and a["native_admission"] is False
            and a["current_primary_requests"] == 0 and a["current_primary_body_held"] is False
            and a["primary_binding_body_held"] is False and a["host_result_body_held"] is False,
            "Current385 cannot increase caps, infer unheld bytes or admit a failed module")
    require(projected(a["retained382_record"]) == p["retained382_record"]
            and a["retained382_member"] == cp["whole_retained382_member"]
            and a["retained382_artifact_id"] == spec["retained382"]["artifact"]["id"]
            and a["retained382_endpoint_state"] == "CONSUMED_ONCE_CLOSED"
            and a["retained_historical_endpoints_closed"] == [17985147567,17982840804,17981385223]
            and projected(a["retained382_authority"]) == spec["retained382"]["root_recovery_authority_record"]
            and projected(a["retained378_authority_record"]) == spec["retained378"]["root_recovery_authority_record"]
            and projected(a["retained378_record"]) == cp["retained378_record"]
            and projected(a["retained_companion_record"]) == spec["retained378_producer"]["whole_companion_record"]
            and a["retained_companion_artifact_id"] == 17981385223
            and a["failed_source"] == cp["failed_source"] == "b2ed91291823b22dc8068c14bb5c4e02bb35d2ec"
            and a["failed_stage"] == cp["failed_stage"] == "01-compile",
            "New385 and virtual382/378/376 roles or failed source differ")
    names = {"terminal_jobs","artifacts","source_marker","failure_marker","custody_marker",
        "root_failure_review","independent_failure_review","attempt_result","first_compile_stage",
        "first_compile_process","first_compile_stdout","first_compile_stderr","current_binding","foundation_copy"}
    require(set(a["originals"]) == names,"Exactly14 complete genuine385 originals required")
    values = {}
    markers = {"source_marker":"ANCESTRY3_RECOVERY382_SOURCE",
               "failure_marker":"ANCESTRY3_RECOVERY382_HOST_FAILURE",
               "custody_marker":"ANCESTRY3_RECOVERY382_CUSTODY"}
    for name,row in a["originals"].items():
        require(type(row) is dict and set(row) == {"body","record"} and type(row["body"]) is str,
                "Missing whole original385 "+name)
        body = row["body"].encode("utf-8")
        require(len(body) <= spec["limits"]["root_authority_bytes"],"Bounded original385 authority body")
        expected_record(identity(body),projected(row["record"]),"Original385 "+name)
        if name in markers:
            pattern = r"^(?:\ufeff)?[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{1,9}Z " + re.escape(markers[name]) + r" (\{[^\r\n]*\})\r?\n?$"
            match = re.fullmatch(pattern,body.decode("utf-8",errors="strict"))
            require(match is not None,"Exact preserved timestamped385 marker required")
            values[name] = original_json(match.group(1).encode("utf-8"),name)
        elif name not in ("first_compile_stdout","first_compile_stderr"):
            values[name] = original_json(body,name)
    expected_record(a["originals"]["root_failure_review"]["record"],identity(root_raw),"Whole Root385 review")
    expected_record(a["originals"]["independent_failure_review"]["record"],identity(peer_raw),"Whole peer385 review")
    root = values["root_failure_review"]
    require(root["status"] == "GENUINE_FIRST_MODULE_OMEGA_FAILURE_NO_NEW_ADMISSION"
            and root["execution"] == execution and root["native_admission"] is False
            and root["fresh_objects"] == [] and root["new_endpoint_credit"] == 0,
            "Exact Root385 report is not failed-only")
    jobs = values["terminal_jobs"]
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,"One original385 job required")
    job = jobs["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
            and job["head_sha"] == p["source_commit"] and job["run_attempt"] == 1
            and job["status"] == "completed" and job["conclusion"] == "failure",
            "Original385 terminal execution differs")
    meta = values["artifacts"]
    require(meta["total_count"] == 1 and len(meta["artifacts"]) == 1,"One original385 primary")
    art = meta["artifacts"][0]
    require(art["id"] == p["artifact"]["id"] and art["name"] == p["artifact_name"]
            and art["size_in_bytes"] == p["artifact"]["bytes"] and art["expired"] is False
            and art["digest"] == "sha256:"+p["artifact"]["sha256"]
            and art["workflow_run"]["id"] == p["run_id"]
            and art["workflow_run"]["head_sha"] == p["source_commit"],"Original385 artifact differs")
    source,failure,custody = (values[k] for k in ("source_marker","failure_marker","custody_marker"))
    require(source["status"] == "EXACT_SOURCE_GATE_PASSED" and source["source_commit"] == p["source_commit"]
            and source["selected_files"] == 27 and source["explicit_arguments"] == 27
            and source["provider_requests"] == 0
            and failure == {"type":"RuntimeError","message":"Ancestry3 native gate failed; present original stages remain retained"},
            "Original385 source or outer native-failure observation differs")
    require(custody["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and custody["binding_record"] == p["primary_binding_record"] and custody["files"] == 249
            and custody["custody_errors"] == custody["unverified_files"] == 0
            and custody["whole_current382_verified"] is True and custody["exact_runtime_archive_verified"] is True
            and custody["fallback_upload_paths"] == [] and custody["native_acceptance"] is False
            and custody["request_counts"] == {"current_job_metadata_requests":1,
                "parent_archive_endpoint_requests":1,"parent_storage_transfers":1},
            "Original385 complete-custody observation differs")
    joins = {"attempt_result":"attempt-result.json","first_compile_stage":"stage-results/01-compile.json",
        "first_compile_process":"stages/01-compile/process-result.json",
        "first_compile_stdout":"stages/01-compile/stdout.bin","first_compile_stderr":"stages/01-compile/stderr.bin"}
    for name,member in joins.items():
        expected_record(a["originals"][name]["record"],p["native_original_records"][member],"Whole native385 "+name)
    for name,member in (("current_binding","receipts/current-component-binding.json"),
                        ("foundation_copy","receipts/foundation-copy.original.json")):
        expected_record(a["originals"][name]["record"],p["separate_original_records"][member],"Whole separate385 "+name)
    attempt,stage,process = (values[k] for k in ("attempt_result","first_compile_stage","first_compile_process"))
    require(attempt["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
            and attempt["last_started_stage"] == "01-compile"
            and attempt["accepted_fresh_modules"] == attempt["present_fresh_objects"] == {}
            and len(attempt["completed_stage_records"]) == 1
            and attempt["completed_stage_records"][0]["status"] == "FAILED"
            and attempt["prior_native_costs"] == spec["retained_prior_before385"]
            and attempt["native_group_caps"] == spec["native_group_caps"]
            and stage["status"] == "FAILED" and stage["process"] is None and stage["context_after"] is None
            and process["returncode"] == 1 and process["timed_out"] is False,
            "Genuine385 first compile failure/unknown post-stage epoch must stay exact")
    for key,lexeme in (("current_wall_seconds","16.754325733"),
                       ("current_measured_child_cpu_seconds","2.8510519999999997")):
        require(re.search(r'"'+key+r'"\s*:\s*'+re.escape(lexeme)+r'(?=\s*[,}])',
                          a["originals"]["attempt_result"]["body"]) is not None,
                "Exact current385 measured decimal lexeme not preserved")
    for value in (values["current_binding"],values["foundation_copy"]):
        require(all(value[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                and value["current_native_prior_attempts"] == 1,"Original385 binding/copy prior differs")
        expected_record(projected(value["current_carrier_record"]),p["retained382_record"],
                        "Original385 physical carrier was382")
    return a

def require_retained385(spec):
    p = spec["retained385"]
    require(p["source_commit"] == "afa7084c7d15263648989f1bfa33cac1fe71ca31"
            and p["base_commit"] == "e80406cae33ab1d325c892db9ed9522a3578b4cd"
            and p["run_id"] == 52138890328 and p["job_id"] == 161222895195
            and p["attempt"] == 1 and p["terminal_conclusion"] == "failure",
            "Wrong exact failed385 execution")
    require(p["artifact"] == {"id":17987990899,"bytes":1831189599,
                "sha256":"56caf08088701e50303cf454bbbbafc1c66286c7aebc935aa51086164da951e0"}
            and p["artifact_name"] == "critical-ancestry3-recovery382-52138890328-1"
            and p["payload_files"] == 249 and p["regular_files"] == 250
            and p["archive_prefix"] == "p196-critical-ancestry3-recovery382-evidence/",
            "Only the new385 primary may be acquired; every older endpoint is closed")
    for key in ("primary_binding_record","activation_record","root_recovery_authority_record",
                "root_failure_review_record","independent_failure_review_record","retained382_record"):
        complete_record(p[key],key)
    require(p["primary_binding_record"]["computed_git_blob"] ==
                "f63d2048ad17d8e24a91968ccf9eddc55b5747ae"
            and p["primary_binding_record"]["bytes"] == 75911
            and p["retained382_record"]["bytes"] == spec["retained382"]["artifact"]["bytes"]
            and p["retained382_record"]["sha256"] == spec["retained382"]["artifact"]["sha256"]
            and type(p["native_original_records"]) is dict and len(p["native_original_records"]) == 13
            and type(p["separate_original_records"]) is dict
            and set(p["separate_original_records"]) ==
                {"receipts/current-component-binding.json","receipts/foundation-copy.original.json"},
            "Complete current385 byte authority remains unbound")
    for name,row in list(p["native_original_records"].items())+list(p["separate_original_records"].items()):
        safe_relative(name)
        complete_record(row,"genuine385 original "+name)
    require(p["archive_body_held"] is False and p["binding_body_held"] is False
            and p["host_result_body_held"] is False and p["native_admission"] is False
            and p["fresh_objects_accepted"] == p["fresh_endpoints_accepted"] == 0
            and p["new_native_attempts"] == 1
            and spec["retained_critical_native_prior"] == {"attempts":2,"wall_seconds":171,"cpu_seconds":144},
            "Failed385 cannot grant acceptance or reset cumulative native costs")
    for key in ("root_recovery_authority_file","root_failure_review_file","independent_failure_review_file"):
        safe_relative(p[key])
    require_retained382(spec)

def require_retained382(spec):
    p = spec["retained382"]
    require(p["source_commit"] == "be76349951d439fa5634f42cbaede6ced1f0ae8c"
            and type(p["base_commit"]) is str and re.fullmatch("[0-9a-f]{40}",p["base_commit"])
            and p["run_id"] == 52132763856 and p["job_id"] == 161203250398 and p["attempt"] == 1
            and p["terminal_conclusion"] == "failure",
            "Wrong exact failed382 execution")
    require(p["artifact"] == {"id":17985147567,"bytes":1225176904,
                "sha256":"c200f58bee53364567f26693a80199392397671993f1790c490cf248671d3819"}
            and p["artifact_name"] == "critical-ancestry3-recovery378-52132763856-1"
            and p["payload_files"] == 84 and p["regular_files"] == 85
            and p["archive_prefix"] == "p196-critical-ancestry3-recovery378-evidence/"
            and p["primary_binding_record"] == {"bytes":28372,
                "computed_git_blob":"55352a46b5dd3dc81ca2de9fa0a22d1c00967ed5",
                "sha256":"2dfd2e342ff755a3efeedd8a8cbbb1368b0f2f96fdd5e9fd6ae8be01750d14b3"},
            "Only the new382 complete primary may be acquired")
    for key in ("root_recovery_authority_record","root_failure_review_record","independent_failure_review_record"):
        complete_record(p[key],key)
    complete_record(spec["retained382_producer"]["sources"]["activation"],"observed382 activation")
    safe_relative(p["root_recovery_authority_file"])
    require(p["archive_body_held"] is False and p["binding_body_held"] is False
            and p["host_result_body_held"] is False and p["native_admission"] is False
            and p["fresh_objects_accepted"] == p["fresh_endpoints_accepted"] == p["new_native_attempts"] == 0
            and p["new_native_attempts_basis"] == "SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"
            and spec["retained_prior_before385"] == {"attempts":1,"wall_seconds":154,"cpu_seconds":141},
            "Unobserved payload bodies or cumulative native costs must not be invented")
    require_retained378(spec)

def validate_retained382_authority(spec,raw):
    p,cp = spec["retained382"],spec["retained382_producer"]
    a = original_json(raw,"new382 recovery authority")
    require(a["schema"] == "p196-critical-ancestry3-recovery382-root-authority-v1"
            and a["state"] == "ROOT_REVIEWED_FAILED_382_CUSTODY_NO_NEW_NATIVE_ATTEMPT",
            "An inactive source template is not genuine382 custody authority")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")}
    execution["terminal_outcome"] = "FAILURE"
    require(a["execution"] == execution and a["artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and a["primary_binding_record"] == p["primary_binding_record"]
            and a["payload_files"] == 84 and a["regular_files"] == 85
            and a["archive_prefix"] == p["archive_prefix"] and a["producer"] == cp["sources"]
            and a["root_failure_review_record"] == p["root_failure_review_record"]
            and a["independent_failure_review_record"] == p["independent_failure_review_record"],
            "Root382 source, primary or exact review authority differs")
    require(a["retained378_artifact"] == spec["retained378"]["artifact"]
            and a["retained378_binding_record"] == spec["retained378"]["primary_binding_record"]
            and a["retained378_member"] == cp["whole_retained378_member"]
            and a["prior_native_costs"] == spec["retained_prior_before385"]
            and a["new_native_attempts"] == 0
            and a["new_native_attempt_qualification"] == "SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER"
            and a["archive_body_held"] is False and a["binding_body_held"] is False
            and a["host_result_body_held"] is False and a["current_primary_requests"] == 0
            and a["native_admission"] is False,
            "Past failure cannot reset costs, invent body custody or grant proof credit")
    wanted = {"terminal_jobs","artifacts","source_marker","failure_marker","custody_marker",
              "root_failure_review","independent_failure_review"}
    require(set(a["originals"]) == wanted,"Seven complete382 authority originals required")
    originals = {}
    for name,row in a["originals"].items():
        require(type(row) is dict and set(row) == {"body","record"} and type(row["body"]) is str,
                "Missing whole382 original "+name)
        body = row["body"].encode("utf-8")
        require(len(body) <= spec["limits"]["root_authority_bytes"],"Original authority size cap")
        expected_record(identity(body),row["record"],"Root382 whole original "+name)
        marker_names = {"source_marker":"ANCESTRY3_RECOVERY378_SOURCE",
                        "failure_marker":"ANCESTRY3_RECOVERY378_HOST_FAILURE",
                        "custody_marker":"ANCESTRY3_RECOVERY378_CUSTODY"}
        if name in marker_names:
            line = body.decode("utf-8",errors="strict")
            pattern = r"^(?:\ufeff)?[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}\.[0-9]{1,9}Z " + re.escape(marker_names[name]) + r" (\{[^\r\n]*\})\r?\n?$"
            match = re.fullmatch(pattern,line)
            require(match is not None,"Exact preserved single original382 marker line required")
            originals[name] = original_json(match.group(1).encode("utf-8"),"Root382 marker "+name)
        else:
            originals[name] = original_json(body,"Root382 "+name)
    for name in ("root_failure_review","independent_failure_review"):
        expected_record(a["originals"][name]["record"],p[name+"_record"],"Original authority "+name)
    jobs = originals["terminal_jobs"]
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,"Exact one original382 job")
    job = jobs["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
            and job["head_sha"] == p["source_commit"] and job["run_attempt"] == 1
            and job["status"] == "completed" and job["conclusion"] == "failure",
            "Original382 terminal execution differs")
    meta = originals["artifacts"]
    require(meta["total_count"] == 1 and len(meta["artifacts"]) == 1,"One original382 artifact")
    art = meta["artifacts"][0]
    require(art["id"] == p["artifact"]["id"] and art["name"] == p["artifact_name"]
            and art["size_in_bytes"] == p["artifact"]["bytes"]
            and art["digest"] == "sha256:"+p["artifact"]["sha256"] and art["expired"] is False
            and art["workflow_run"]["id"] == p["run_id"]
            and art["workflow_run"]["head_sha"] == p["source_commit"],"Original382 artifact/source differs")
    source,failure,custody = (originals[k] for k in ("source_marker","failure_marker","custody_marker"))
    require(source["status"] == "EXACT_SOURCE_GATE_PASSED" and source["source_commit"] == p["source_commit"]
            and source["selected_files"] == 26 and source["provider_requests"] == 0
            and failure == {"type":"KeyError","message":"'computed_git_blob'"},
            "Original382 source/error observations differ")
    require(custody["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and custody["binding_record"] == p["primary_binding_record"] and custody["files"] == 84
            and custody["unverified_files"] == custody["custody_errors"] == 0
            and custody["whole_current378_verified"] is True
            and custody["exact_runtime_archive_verified"] is False
            and custody["request_counts"] == {"current_job_metadata_requests":1,
                "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
            and custody["fallback_upload_paths"] == [] and custody["native_acceptance"] is False,
            "Original382 complete custody differs")
    return a

def require_retained378(spec):
    p = spec["retained378"]
    require(p["source_commit"] == "01e4f5675d348f8bebfaace5f9beb3c1348305b2"
            and p["base_commit"] == "a9ebddc965e633fd8a1cb03eb2e14853e5468c0a"
            and p["run_id"] == 52125243745 and p["job_id"] == 161179168473
            and p["attempt"] == 1 and p["terminal_conclusion"] == "failure",
            "Only the genuine failed378 execution is selected")
    require(p["artifact"] == {"id":17982840804,"bytes":1221232920,
            "sha256":"73d5793430abad5f0c33aefce4548fd73d3fe76e07403bcef63ece7c06009202"}
            and p["artifact_name"] == "critical-ancestry3-runtime-52125243745-1"
            and p["payload_files"] == 106 and p["regular_files"] == 107
            and p["archive_prefix"] == "p196-critical-ancestry3-runtime-companion-evidence/",
            "No closed companion or historical primary endpoint is permitted")
    require(p["primary_binding_record"] == {"bytes":31784,
            "computed_git_blob":"ae0a55699eef3b18476b2b25ecba56866a8b17e7",
            "sha256":"edd0eecdc5edf039287e9a2b846fc1ddc12ea944e1db9d83f165e77eda93b9f9"},
            "Wrong reported current378 complete binding")
    for key in ("root_recovery_authority_record","root_failure_review_record",
                "independent_failure_review_record"):
        complete_record(p[key],key)
    require(p["root_recovery_authority_record"]["computed_git_blob"] ==
            "b901a450ee3c69af6663bf69816abe8f1a882f0f"
            and p["root_failure_review_record"]["computed_git_blob"] ==
            "c662b3cccf87f877080ff78a0b4c9fcaa10ee962"
            and p["independent_failure_review_record"]["computed_git_blob"] ==
            "4a6b1c8829efc53f38fe5251bb3c200544932b1b",
            "Genuine completed failed-only authority differs")
    for key in ("root_recovery_authority_file","root_failure_review_file",
                "independent_failure_review_file"):
        safe_relative(p[key])
    require(p["archive_body_held"] is False and p["native_admission"] is False
            and p["fresh_objects_accepted"] == p["fresh_endpoints_accepted"] == 0,
            "A failed parent grants no new proof or object credit")
    old = spec["retained_companion"]
    require(old["artifact"]["id"] == 17981385223 and old["artifact"]["bytes"] == 622667940
            and old["artifact"]["sha256"] ==
            "6eed7fd0379bfab3565953467bc2acf56e48343e7c197b10c5deadecf47100a4"
            and spec["retained378_producer"]["whole_companion_member"] ==
            "original/current-runtime-companion.zip"
            and spec["retained_prior_before385"] == {"attempts":1,"wall_seconds":154,"cpu_seconds":141},
            "Closed companion/local route or cumulative charge differs")
    require(p["artifact"]["bytes"] <= spec["limits"]["parent_max_archive_bytes"],
            "Current primary exceeds its bounded route")

def validate_retained378_authority(spec, raw, root_review_raw, peer_review_raw):
    p = spec["retained378"]
    a = original_json(raw,"Root failed378 recovery authority")
    require(a["schema"] == "p196-critical-ancestry3-recovery378-root-authority-v1"
            and a["state"] == "ROOT_REVIEWED_FAILED_378_CUSTODY_NO_NATIVE_ADMISSION",
            "A source template is not actual current378 authority")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")}
    execution["terminal_outcome"] = "FAILURE"
    require(a["execution"] == execution and a["artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and a["primary_binding_record"] == p["primary_binding_record"]
            and a["payload_files"] == 106 and a["regular_files"] == 107
            and a["archive_prefix"] == p["archive_prefix"]
            and a["producer"] == spec["retained378_producer"]["sources"],
            "Root current378 source/artifact/binding differs")
    require(a["root_failure_review_record"] == p["root_failure_review_record"]
            and a["independent_failure_review_record"] == p["independent_failure_review_record"],
            "Wrong exact Root/peer failure authority")
    expected_record(identity(root_review_raw),p["root_failure_review_record"],"Root failed378 review")
    expected_record(identity(peer_review_raw),p["independent_failure_review_record"],"Independent failed378 review")
    root = original_json(root_review_raw,"Root failed378 review")
    peer = original_json(peer_review_raw,"Independent failed378 review")
    require(root["status"] == "ROOT_AND_INDEPENDENT412_REVIEWED_EXACT_OOM_NO_NEW_ADMISSION"
            and root["execution"] == execution
            and root["fresh_objects"] == root["fresh_endpoints"] == 0
            and root["accepted_before"] == root["accepted_after"] == 306
            and peer["status"] == "INDEPENDENT412_PASS_GENUINE_FIRST_COMPILE_OOM_NO_ADMISSION"
            and peer["execution"] == execution and peer["mathematical_admission"] is False
            and peer["accepted_counter_before"] == peer["accepted_counter_after"] == 306,
            "Historical current378 authority is failed-only")
    require(a["native_original_records"] == spec["retained378_producer"]["native_original_records"]
            and a["separate_original_records"] == spec["retained378_producer"]["separate_original_records"]
            and len(a["native_original_records"]) == 13 and len(a["separate_original_records"]) == 2,
            "Missing exact original failed prefix")
    require(a["retained_companion_record"] == spec["retained378_producer"]["whole_companion_record"]
            and a["retained_companion_member"] == spec["retained378_producer"]["whole_companion_member"]
            and a["measured_cost_lexemes"] == {"wall_seconds":"153.95206555099998",
                "measured_child_cpu_seconds":"140.23218999999997"}
            and a["charged_prior_native_costs"] == spec["retained_prior_before385"]
            and a["current_primary_requests"] == 0 and a["current_primary_body_held"] is False
            and a["primary_binding_body_held"] is False and a["host_result_body_held"] is False
            and a["new_proof_credit"] == a["new_project_object_credit"] == 0
            and a["accepted_endpoint_count"] == 306,
            "Wrong retained custody or measured-versus-charged prior costs")
    require(a["charged_cost_derivation"] == {"method":"EXACT_POSITIVE_DECIMAL_CEILING",
                "wall_interval":["153","153.95206555099998","154"],
                "cpu_interval":["140","140.23218999999997","141"],
                "charged_integers_are_measurements":False}
            and a["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and a["remaining_native_budget"] == {"wall_seconds":1046,"cpu_seconds":1059}
            and a["retained_companion_artifact_id"] == 17981385223
            and a["retained_companion_endpoint_state"] == "CONSUMED_ONCE_CLOSED",
            "Cumulative caps, exact ceilings or closed endpoint state differs")
    required = {"terminal_jobs","artifacts","custody_marker","attempt","failed_process","failed_stage"}
    require(set(a["originals"]) == required,"Exactly six complete current378 originals required")
    originals = {}
    for name,row in a["originals"].items():
        require(type(row) is dict and set(row) == {"record","body"} and type(row["body"]) is str,
                "Missing whole current378 original "+name)
        body = row["body"].encode("utf-8")
        require(len(body) <= spec["limits"]["small_json_bytes"],"Original authority byte bound")
        expected_record(identity(body),row["record"],"Original current378 "+name)
        originals[name] = original_json(body,"current378 "+name)
    jobrows = originals["terminal_jobs"]
    require(jobrows["total_count"] == 1 and len(jobrows["jobs"]) == 1,"Exact failed current378 job")
    job = jobrows["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"] and job["head_sha"] == p["source_commit"]
            and job["run_attempt"] == 1 and job["status"] == "completed" and job["conclusion"] == "failure",
            "Root terminal original differs")
    meta = originals["artifacts"]
    require(meta["total_count"] == 1 and len(meta["artifacts"]) == 1,"One genuine current378 primary")
    art = meta["artifacts"][0]
    require(art["id"] == p["artifact"]["id"] and art["name"] == p["artifact_name"]
            and art["size_in_bytes"] == p["artifact"]["bytes"] and art["digest"] == "sha256:"+p["artifact"]["sha256"]
            and art["workflow_run"]["id"] == p["run_id"] and art["workflow_run"]["head_sha"] == p["source_commit"]
            and art["expired"] is False,"Root original artifact bytes/source differs")
    custody = originals["custody_marker"]
    require(custody["status"] == "COMPLETE_OUTPUT_INVENTORY" and custody["binding_record"] == p["primary_binding_record"]
            and custody["files"] == 106 and custody["custody_errors"] == custody["unverified_files"] == 0
            and custody["fallback_upload_paths"] == [] and custody["whole_current_companion_verified"] is True
            and custody["exact_runtime_archive_verified"] is True and custody["native_acceptance"] is False
            and custody["request_counts"] == {"current_job_metadata_requests":1,
                "parent_archive_endpoint_requests":1,"parent_storage_transfers":1},
            "Wrong original failed378 complete-custody report")
    rawpins = spec["retained378_producer"]["native_original_records"]
    for label,member in (("attempt","attempt-result.json"),("failed_process","stages/01-compile/process-result.json"),
                         ("failed_stage","stage-results/01-compile.json")):
        expected_record(a["originals"][label]["record"],rawpins[member],"Whole native authority "+label)
    attempt,process,stage = (originals[key] for key in ("attempt","failed_process","failed_stage"))
    require(attempt["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
            and attempt["last_started_stage"] == "01-compile"
            and attempt["accepted_fresh_modules"] == attempt["present_fresh_objects"] == {}
            and len(attempt["completed_stage_records"]) == 1
            and attempt["completed_stage_records"][0]["status"] == "FAILED"
            and attempt["prior_native_costs"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
            and attempt["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and process["returncode"] == 1 and process["timed_out"] is False
            and stage["status"] == "FAILED" and stage["process"] is None and stage["context_after"] is None,
            "Root authority must retain exact failed-stage nulls/no acceptance")
    for key,lexeme in (("current_wall_seconds","153.95206555099998"),
                       ("current_measured_child_cpu_seconds","140.23218999999997")):
        require(re.search(r'"'+key+r'"\s*:\s*'+re.escape(lexeme)+r'(?=\s*[,}])',
                          a["originals"]["attempt"]["body"]) is not None,
                "Exact measured cost lexeme not preserved")
    return a

def validate_retained_companion_authority(spec, raw):
    p, producer = spec["retained_companion"], spec["producer"]
    value = original_json(raw, "Root runtime-companion authority")
    require(value["schema"] == "p196-critical-ancestry3-runtime-companion-root-authority-v1"
            and value["state"] == "ROOT_ADMITTED_COMPLETE_RUNTIME_CUSTODY_ONLY",
            "A template is not actual Root runtime authority")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")}
    require(value["producer_execution"] == execution
            and value["producer_source"] == {key:producer[key] for key in ("host","spec","workflow","selector")}
            and value["companion_artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and value["primary_artifact"] == p["primary_artifact"]
            and value["manifest_record"] == p["manifest_record"]
            and value["primary_binding_record"] == p["primary_binding_record"]
            and value["primary_payload_files"] == p["primary_payload_files"]
            and value["companion_selected"] is True and value["primary_upload_success"] is True
            and value["companion_upload_success"] is True
            and value["project_objects_to_install"] == 1 and value["native_admission_claimed"] is False,
            "Root runtime authority differs from the bound actual originals")
    complete_record(value["original_log_record"], "closed producer log reference")
    originals = value["originals"]
    require(set(originals) == {"terminal_jobs","artifacts","primary_custody_marker","selector_marker"},
            "Exact four original observation records required")
    observed = {}
    for name, row in originals.items():
        require(set(row) == {"record","body"} and type(row["body"]) is str,
                "Missing whole original observation: " + name)
        complete_record(row["record"], name)
        body = row["body"].encode("utf-8")
        require(len(body) <= spec["limits"]["small_json_bytes"], "Original observation bound")
        expected_record(identity(body), row["record"], name)
        observed[name] = original_json(body, name)
    jobs = observed["terminal_jobs"]
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Wrong original producer job count")
    job = jobs["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
            and job["run_attempt"] == 1 and job["head_sha"] == p["source_commit"]
            and job["workflow_name"] == producer["workflow_identity"]["name"]
            and job["name"] == producer["workflow_identity"]["job_name"]
            and job["head_branch"] == spec["branch"] and job["status"] == "completed"
            and job["conclusion"] == p["terminal_conclusion"], "Original producer job/source differs")
    for title in ("Upload whole primary with exact compact25 and current full93 custody",
                  "Select exact runtime companion after complete primary custody",
                  "Upload complete runtime-only companion"):
        rows = [row for row in job["steps"] if row["name"] == title]
        require(len(rows) == 1 and rows[0]["conclusion"] == "success",
                "Runtime companion was not actually selected and uploaded")
    metadata = observed["artifacts"]
    require(type(metadata["artifacts"]) is list and metadata["total_count"] == len(metadata["artifacts"])
            and 2 <= metadata["total_count"] <= 16
            and len({row["id"] for row in metadata["artifacts"]}) == metadata["total_count"],
            "Incomplete original artifact metadata")
    for kind, prefix in (("artifact","companion_artifact_name_prefix"),
                         ("primary_artifact","primary_artifact_name_prefix")):
        expected = p[kind]
        rows = [row for row in metadata["artifacts"] if row["id"] == expected["id"]]
        require(len(rows) == 1, "Missing actual producer artifact")
        row = rows[0]
        require(row["size_in_bytes"] == expected["bytes"] and row["digest"] == "sha256:"+expected["sha256"]
                and row["name"] == producer[prefix]+str(p["run_id"])+"-1"
                and row["expired"] is False and row["workflow_run"]["id"] == p["run_id"]
                and row["workflow_run"]["head_sha"] == p["source_commit"],
                "Actual original artifact identity/source differs")
    custody = observed["primary_custody_marker"]
    require(custody["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and custody["binding_record"] == p["primary_binding_record"]
            and custody["files"] == p["primary_payload_files"]
            and custody["unverified_files"] == custody["custody_errors"] == 0
            and custody["fallback_upload_paths"] == []
            and custody["whole_current372_verified"] is True
            and custody["retained_compact320_verified"] is True
            and custody["request_counts"] == {"current_job_metadata_requests":1,
                "parent_archive_endpoint_requests":1,"parent_storage_transfers":1},
            "Original primary custody is incomplete")
    selection = observed["selector_marker"]
    require(selection["status"] == "SELECTED_COMPLETE_RUNTIME_COMPANION"
            and selection["primary_artifact_id"] == p["primary_artifact"]["id"]
            and selection["manifest_record"] == p["manifest_record"]
            and selection["primary_binding_record"] == p["primary_binding_record"]
            and selection["compact_record"] == producer["compact_record"]
            and selection["complete_artifact_regular_files"] == 3
            and type(selection["complete_uncompressed_bytes"]) is int
            and 0 < selection["complete_uncompressed_bytes"] <= spec["limits"]["parent_expanded_bytes"]
            and selection["provider_requests"] == selection["native_processes"] == 0
            and selection["native_acceptance"] is False and selection["primary_retained"] is True,
            "Original selector did not produce the exact complete runtime companion")
    return value

def source_preflight(spec, raw):
    require_parent(spec)
    workspace, tmp = root_directory(os.environ["GITHUB_WORKSPACE"]), root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong exact host directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"], "Parent/current source conflation")
    activation, _, activation_record = read_json(workspace/w["activation_path"], 65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields and activation["schema"] == "p196-prefix-nine-post-critical-recovery-activation-v1"
            and activation["state"] == "ROOT_BOUND_CRITICAL_PRIMARY_FOR_PREFIX_NINE",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}", activation[key]),
                "Unbound current clean base/review/clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong actual activation")
    own, own_raw = file_record(HERE/"prefix9_host.py", 256*1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Changed selected host")
    ast.parse(own_raw.decode("utf-8"), filename="prefix9_host.py")
    wr, inactive = file_record(workspace/w["inactive_path"], 256*1024, True)
    ar, active = file_record(workspace/w["active_path"], 256*1024, True)
    require(wr == ar and active == inactive and wr["computed_git_blob"] == activation["workflow_git_blob"],
            "Active workflow differs from reviewed bytes")
    require(h.git(workspace,["rev-list","--parents","-n","1","HEAD"]).decode().strip().split()
            == [source["source_commit"],activation["base_commit"]], "Wrong exact clean base")
    delta = h.git(workspace,["diff","--name-status","-z",activation["base_commit"],source["source_commit"]]).decode().split("\0")
    require(delta[-1] == "" and len(delta) == 5
            and {delta[j+1]:delta[j] for j in (0,2)} ==
                {w["active_path"]:"A",w["activation_path"]:"M"}, "Only two activation paths may change")
    require(h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b"", "Dirty selected checkout")
    template = dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None)
    require(json.loads(h.git(workspace,["show",activation["base_commit"]+":"+w["activation_path"]])) == template,
            "Clean base lacks exact inactive activation")
    records = {w["controller_path"]:own,w["spec_path"]:identity(raw),w["inactive_path"]:wr}
    for row in spec["source_files"]:
        path = workspace/safe_relative(row["path"])
        record, body = file_record(path, 16*1024*1024, True)
        expected_record(record, projected(row), row["path"])
        if path.suffix == ".py":
            ast.parse(body.decode("utf-8"), filename=str(path))
        require(row["path"] not in records, "Overlapping source role")
        records[row["path"]] = record
    parent = spec["retained378"]
    authority_path = parent["root_recovery_authority_file"]
    require(authority_path in records, "Exact Root recovery authority must be a selected native authority input")
    record, authority_raw = file_record(workspace/safe_relative(authority_path),
                                         spec["limits"]["root_authority_bytes"], True)
    expected_record(record,parent["root_recovery_authority_record"],"Root failed378 recovery authority")
    root_record,root_raw = file_record(workspace/safe_relative(parent["root_failure_review_file"]),
                                      spec["limits"]["root_authority_bytes"],True)
    peer_record,peer_raw = file_record(workspace/safe_relative(parent["independent_failure_review_file"]),
                                      spec["limits"]["root_authority_bytes"],True)
    expected_record(root_record,parent["root_failure_review_record"],"Final Root failed378 review")
    expected_record(peer_record,parent["independent_failure_review_record"],"Independent failed378 review")
    require(parent["root_failure_review_file"] in records and parent["independent_failure_review_file"] in records,
            "Root and peer originals must be exact preflight source inputs")
    validate_retained378_authority(spec,authority_raw,root_raw,peer_raw)
    records[authority_path] = record
    current = spec["retained382"]
    current_authority_path = current["root_recovery_authority_file"]
    require(current_authority_path in records,"New382 Root authority must be an exact selected source")
    current_record,current_raw = file_record(workspace/safe_relative(current_authority_path),
                                             spec["limits"]["root_authority_bytes"],True)
    expected_record(current_record,current["root_recovery_authority_record"],"Exact new382 Root authority")
    validate_retained382_authority(spec,current_raw)
    prior = spec["retained385"]
    for key in ("root_recovery_authority_file","root_failure_review_file","independent_failure_review_file"):
        require(prior[key] in records,"Every retained385 authority body must be an exact source input")
    prior_record,prior_raw = file_record(workspace/safe_relative(prior["root_recovery_authority_file"]),
                                        spec["limits"]["root_authority_bytes"],True)
    prior_root_record,prior_root_raw = file_record(workspace/safe_relative(prior["root_failure_review_file"]),
                                                  spec["limits"]["root_authority_bytes"],True)
    prior_peer_record,prior_peer_raw = file_record(workspace/safe_relative(prior["independent_failure_review_file"]),
                                                  spec["limits"]["root_authority_bytes"],True)
    expected_record(prior_record,prior["root_recovery_authority_record"],"Exact retained385 authority")
    expected_record(prior_root_record,prior["root_failure_review_record"],"Exact retained385 Root review")
    expected_record(prior_peer_record,prior["independent_failure_review_record"],"Exact retained385 peer review")
    validate_retained385_authority(spec,prior_raw,prior_root_raw,prior_peer_raw)
    future = spec["parent"]
    future_authority_path = future["root_parent_authority_file"]
    require(future_authority_path in records,"Future Root/peer parent authority must be in the exact source closure")
    future_record,future_raw = file_record(workspace/safe_relative(future_authority_path),
                                           spec["limits"]["root_authority_bytes"],True)
    expected_record(future_record,future["root_parent_authority_record"],"Exact future parent authority")
    validate_parent_authority(spec,future_raw)
    retained = spec["retained_companion"]
    require(retained["root_runtime_authority_file"] in records,
            "The original companion runtime authority is retained as an exact source input")
    retained_record,retained_raw = file_record(workspace/safe_relative(retained["root_runtime_authority_file"]),
                                              spec["limits"]["root_authority_bytes"],True)
    expected_record(retained_record,retained["root_runtime_authority_record"],"Original companion authority")
    validate_retained_companion_authority(spec,retained_raw)
    require(len(records) == spec["source_preflight_count"] == len(spec["source_files"])+3,
            "Exact supplied source plus host/spec/workflow/current recovery authority closure required")
    for path, record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+path])),
                        record, "clean-base original "+path)
    cfg = spec["component"]
    require(cfg["source_selection_status"] == "EXACT_REVIEWED_PREFIX9_NATIVE_LITERAL",
            "Inactive: repaired component source authority must be bound before metadata or intake")
    review_path = workspace/safe_relative(cfg["native_source_review_file"])
    review, _, review_record = read_json(review_path, spec["limits"]["small_json_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"new repaired component source authority")
    require(review_path.relative_to(workspace).as_posix() in records,
            "The exact repaired component source authority must be in the source closure")
    require(review["schema"] == "p196-prefix-nine-independent-component-source-review-v1"
            and review["status"] == "PASS_SOURCE_ONLY_FULL10_27_175_30_NO_CORRECTION"
            and review["selected"] == {"controller":cfg["controller"],"scope":cfg["scope"],
                                        "inactive":cfg["inactive_binding"]}
            and review["concrete_blockers"] == []
            and review["source_review_scope"]["selected_runtime_files"] == 30
            and review["source_review_scope"]["full_statements"] == 27
            and review["source_review_scope"]["explicit_arguments"] == 175
            and review["source_review_scope"]["native_stages"] == 30
            and review["source_review_scope"]["full_success_native_originals"] == 193
            and review["native_acceptance"] is None,
            "Wrong exact PREFIX9 independent source authority")
    import_path = workspace/safe_relative(cfg["root_dependency_review_file"])
    import_review,_,import_record = read_json(import_path,spec["limits"]["small_json_bytes"])
    expected_record(import_record,cfg["root_dependency_review_record"],"Exact Root PREFIX9 dependency receipt")
    require(import_path.relative_to(workspace).as_posix() in records
            and import_review["schema"] == "p196-root179-prefix9-priority-dependency-review-v1"
            and import_review["status"] == "EXACT_SELECTED_IMPORT_CLOSURE_NO_ANCESTRY_OR_UNIFORM_PREREQUISITE"
            and import_review["scope"] == cfg["scope"]
            and import_review["initial_context"] == ["Std","P196.Foundations.LychrelDigitSums"]
            and import_review["forbidden_edges"] == [] and import_review["native_invocations"] == 0
            and import_review["mathematical_native_admission"] is False,
            "PREFIX9 may not acquire an ancestry or uniform mathematical prerequisite")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                cfg["controller"], "literal_prefix9")
    scope, scope_raw = component.load_spec()
    expected_record(identity(scope_raw), cfg["scope"], "literal PREFIX9 closure scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["native_group_caps"] == spec["native_group_caps"]
            and scope["prior_native_costs"] == spec["native_prior_debits"]
            and scope["counts"] == cfg["native_counts"] and scope["infrastructure"] == []
            and scope["foundation_context"] == spec["foundation"]["context"]
            and scope["foundation_authority"]["record"] == spec["foundation"]["authority_record"]
            and scope["paths"]["foundation_copy_receipt"] == spec["foundation"]["copy_receipt_input"]
            and scope["paths"]["work_directory"] == spec["paths"]["child_work_directory"],
            "Strict Foundation pair or native controls changed")
    require({row["path"]:native_pin(row) for row in scope["fixed_input_files"]} ==
            {row["input_path"]:native_pin(row["record"]) for row in cfg["source_input_map"]},
            "Twenty literal new source/audit inputs differ")
    require(len(import_review["module_rows"]) == len(scope["targets"]) == 10
            and all(row["module"] == target["module"] and native_pin(row["source"]) == native_pin(target["source"])
                    and row["imports"] == target["imports"]
                    for row,target in zip(import_review["module_rows"],scope["targets"])),
            "Exact Root dependency rows must match all ten literal target sources and imports")
    for row in scope["authority_files"]+scope["helpers"]:
        relative = cfg["directory"]+"/"+row["path"]
        require(relative in records, "Missing literal native authority/helper source")
        expected_record(records[relative],projected(row["record"]),"native authority/helper "+relative)
    for member,row in spec["compact320"]["foundation_members"].items():
        require(member == "parent-context/"+row["context_path"]
                and row["input_path"] == scope["paths"]["foundation_context"]+"/"+row["context_path"]
                and native_pin(row["record"]) == scope["foundation_context"][row["context_path"]],
                "Current copy member/path/authority differs")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-prefix-nine-post-critical-recovery-source-gate-v1",status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records,activation_record=activation_record,provider_requests_before_source_gate=0,
                  planned_foundation_objects=1,restored_project_objects=0,Foundation_restoration=0,
                  old25_restoration=0,old31_restoration=0)
    return workspace,tmp,source,component,scope,scope_raw


class PrefixNineRuntimeHost(h.RemainingFourHost):
    """Reuse only literal bounded metadata/download/ZIP methods, not historical initialization."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parent","parent-current","parent378","parent382","parent385","retained","metadata","receipts","source","runtime-cache"):
            (self.out/name).mkdir(mode=0o700)
        self.inputs = tmp/spec["paths"]["inputs_directory"]
        self.runtime = tmp/spec["paths"]["runtime_directory"]
        require(not self.inputs.exists() and not self.inputs.is_symlink()
                and not self.runtime.exists() and not self.runtime.is_symlink(),
                "Owned runtime or input directory already exists")
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,
                       "parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.retained378_record = None
        self.retained378_primary_binding_record = None
        self.retained378_authenticated = False
        self.retained_companion_record = None
        self.current_primary_binding_record = None
        self.current_parent_authenticated = False
        self.retained385_record = None
        self.retained385_primary_binding_record = None
        self.retained385_authenticated = False
        self.retained382_record = None
        self.retained382_primary_binding_record = None
        self.retained382_authenticated = False
        self.manifest_record = None
        self.primary_binding_record = None
        self.compact_record = None
        self.runtime_archive_record = None
        self.runtime_materialization_record = None
        self.foundation_copy_record = None
        self.foundation_stage_records = {}
        self.compact_authenticated = False
        self.parent_authenticated = False
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_PREFIX_NINE_COMPLETE_CLOSURE_ACCEPTANCE"
        new_json(self.out/"receipts/source-preflight.json", source, self.out)
        for relative, expected in source["source_records"].items():
            actual, original = file_record(workspace/safe_relative(relative), expected["bytes"], True)
            expected_record(actual, expected, relative)
            new_bytes(self.out/"source"/relative.replace("/","__"), original, self.out, readonly=True)
        self.event("EXACT_SOURCE_AND_AUTHORITY_BOUND_BEFORE_ANY_REQUEST")

    def remaining(self):
        elapsed = time.monotonic()-self.started
        left = self.spec["limits"]["overall_host_wall_seconds"]-elapsed
        if not self.native_phase:
            left = min(left,self.spec["limits"]["prepare_wall_seconds"]-elapsed)
        require(left > 0, "Ancestry3 host finite wall budget exhausted")
        return left

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-prefix-nine-post-critical-recovery-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"accepted_dependency_native_runs":0,**extra},self.out)

    def small_unpinned_member(self, archive, info, maximum, label):
        require(0 <= info.file_size <= maximum, "Bounded original member too large")
        self.remaining()
        raw = archive.read(info)
        self.remaining()
        require(len(raw) == info.file_size, "Incomplete original member")
        return original_json(raw,label),raw,identity(raw)

    def authenticate_current_parent(self,path):
        p,producer = self.spec["parent"],self.spec["current_parent_producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                       self.spec["limits"]["parent_expanded_bytes"])
            require(len(members) == p["regular_files"] and prefix+"artifact-bindings.json" in members,
                    "Future primary must contain the exact complete payload and binding")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],p["primary_binding_record"])
            b = original_json(raw,"future critical primary binding")
            require(b["schema"] == producer["collector_schema"] and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"] and str(b["run_id"]) == str(p["run_id"])
                    and str(b["attempt"]) == "1" and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Future complete custody is partial or conflates native admission")
            require(b["current385_parent_artifact"] == self.spec["retained385"]["artifact"]
                    and b["whole_current385_verified"] is True
                    and b["whole_current385_member"] == producer["whole_retained385_member"]
                    and b["original_current385_binding"] == self.spec["retained385"]["primary_binding_record"]
                    and b["retained382_artifact"] == self.spec["retained382"]["artifact"]
                    and b["retained382_member"] == self.spec["retained385_producer"]["whole_retained382_member"]
                    and b["retained382_virtual"] is True and b["retained382_disk_copies"] == 0
                    and b["original_retained382_binding"] == self.spec["retained382"]["primary_binding_record"]
                    and b["retained378_artifact"] == self.spec["retained378"]["artifact"]
                    and b["retained378_member"] == self.spec["retained382_producer"]["whole_retained378_member"]
                    and b["retained378_virtual"] is True and b["retained378_disk_copies"] == 0
                    and b["original_retained378_binding"] == self.spec["retained378"]["primary_binding_record"]
                    and b["retained_companion_artifact"] == self.spec["retained_companion"]["artifact"]
                    and b["retained_companion_member"] == self.spec["retained378_producer"]["whole_companion_member"]
                    and b["retained_companion_record"] == self.spec["retained378_producer"]["whole_companion_record"]
                    and b["retained_companion_virtual"] is True and b["retained_companion_disk_copies"] == 0,
                    "Future current and virtual385/382/378/376 roles differ")
            require(b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == "runtime-cache/exact-r95.zip"
                    and b["runtime_archive_record"] == self.spec["retained378_producer"]["runtime_archive_record"]
                    and b["original_companion_manifest"] == self.spec["retained_companion"]["manifest_record"]
                    and b["original_producer_primary_binding"] == self.spec["retained_companion"]["primary_binding_record"]
                    and b["producer_primary_artifact"] == self.spec["retained_companion"]["primary_artifact"]
                    and b["selected_scope"] == producer["selected_scope"]
                    and b["foundation_input_objects_supplied"] in (0,1)
                    and b["foundation_input_files_supplied"] == 2*b["foundation_input_objects_supplied"]
                    and set(b["relocated_once"]) == {"input","child"}
                    and all(type(v) is bool for v in b["relocated_once"].values())
                    and all(b[key] == 0 for key in ("other_parent_project_objects_supplied","old25_restoration",
                        "old31_restoration","accepted_dependency_native_runs","historical_archive_endpoint_requests",
                        "compact_disk_copies","provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Future runtime or protected copy scope differs")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["payload_files"]
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "Future payload and ZIP binding are not a bijection")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"future primary "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Future payload length or binding self-entry differs")
            require(sum(row["bytes"] for row in files.values()) <= producer["payload_byte_cap"]
                    and sum(row["bytes"] for row in files.values())+len(raw) <= self.spec["limits"]["parent_expanded_bytes"],
                    "Future payload exceeds fixed producer and consumer caps")
            whole = producer["whole_retained385_member"]
            expected_record(files[whole],p["retained385_record"],"Whole closed385 inside future primary")
            for role in ("retained385","retained382","retained378"):
                member = {"retained385":"parent-current/artifact-bindings.original.json",
                          "retained382":"parent382/artifact-bindings.original.json",
                          "retained378":"parent378/artifact-bindings.original.json"}[role]
                expected_record(files[member],self.spec[role]["primary_binding_record"],"Original "+role+" binding")
            expected_record(files["parent/selection.original.json"],self.spec["retained_companion"]["manifest_record"],
                            "Original closed376 manifest")
            expected_record(files["parent/primary-artifact-bindings.original.json"],
                            self.spec["retained_companion"]["primary_binding_record"],"Original closed376 binding")
            expected_record(files[b["runtime_archive_member"]],self.spec["retained378_producer"]["runtime_archive_record"],
                            "Future exact R95 ZIP")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 32,"Complete future32 flattened source snapshots differ")
            for relative,record in producer["source_records"].items():
                expected_record(files["source/"+relative.replace("/","__")],record,"Future source "+relative)
            possible_raw = expected_parent_native_members(self.spec)
            actual_raw = {name for name in possible_raw if "child/evidence/"+name in files}
            require(actual_raw == set(p["native_original_records"]),
                    "Every present protocol-native original must match the observed authority table")
            separate_names = {"receipts/current-component-binding.json","receipts/foundation-copy.original.json"}
            require({name for name in separate_names if name in files} == set(p["separate_original_records"]),
                    "Present and absent original binding/copy records must match observed authority")
            for name,record in p["native_original_records"].items():
                expected_record(files["child/evidence/"+name],record,"Genuine parent native original "+name)
            for name,record in p["separate_original_records"].items():
                expected_record(files[name],record,"Genuine parent binding/copy original "+name)
            observed = {
                "observed_current385_validation":"receipts/current385-parent-validation.json",
                "observed_retained382_validation":"receipts/current382-parent-validation.json",
                "observed_current378_validation":"receipts/current378-parent-validation.json",
                "observed_parent_validation":"receipts/runtime-companion-validation.json",
                "observed_compact_runtime_selection":"receipts/compact320-foundation-runtime-view.json",
                "observed_runtime_materialization":"receipts/runtime-materialization.json",
                "observed_foundation_copy_original":"receipts/foundation-copy.original.json",
                "observed_attempt":"child/evidence/attempt-result.json",
                "observed_ancestry3_acceptance":"child/evidence/critical-ancestry3-acceptance.json",
                "observed_original_component_binding_export":"receipts/component-binding-export.json"}
            required = {"receipts/source-preflight.json","receipts/current-job-binding.json",
                        "receipts/host-result.json","metadata/current-jobs.original.json",
                        "receipts/current385-parent-validation.json","receipts/current382-parent-validation.json",
                        "receipts/current378-parent-validation.json","receipts/runtime-companion-validation.json",
                        "receipts/compact320-foundation-runtime-view.json","receipts/runtime-materialization.json"}
            require(required <= set(files),"Required complete parent custody receipts are missing")
            for key,member in observed.items():
                if member in files:
                    expected_record(b[key],files[member],"Future observed original "+key)
                else:
                    require(b[key] is None,"An absent original cannot be synthesized in the binding")
            selected = {name for name in files if name.startswith(("source/","receipts/","metadata/","child/evidence/"))}
            require(required <= selected and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <= self.spec["limits"]["selected_current_snapshot_bytes"],
                    "Current evidence selection exceeds the finite snapshot cap")
            for name,record in sorted(files.items()):
                self.remaining()
                destination = self.out/"parent-current"/safe_relative(name) if name in selected else None
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if name == whole:
                    self.retained385_record = actual
            self.current_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["current_primary_binding"],raw,self.out,readonly=True)
            def read_selected(name):
                record,body = file_record(self.out/"parent-current"/safe_relative(name),
                                         self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
                expected_record(record,files[name],"Preserved parent original "+name)
                return original_json(body,name)
            source = read_selected("receipts/source-preflight.json")
            require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and all(source[key] == p[key] for key in ("source_commit","base_commit","run_id","attempt"))
                    and source["source_records"] == producer["source_records"]
                    and source["activation_record"] == p["activation_record"],
                    "Future source and activation snapshot differs")
            job = read_selected("receipts/current-job-binding.json")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job[key] == p[key] for key in ("source_commit","run_id","job_id","attempt")),
                    "Future current-job execution differs")
            expected_record(projected(job["raw_metadata_record"]),files["metadata/current-jobs.original.json"],
                            "Future original current-job metadata")
            result = read_selected("receipts/host-result.json")
            require(result["schema"] == producer["result_schema"] and result["status"] == p["host_result_status"]
                    and all(result[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and result["component_started"] is p["component_started"]
                    and result["component_closed"] is p["component_closed"]
                    and result["request_counts"] == b["request_counts"]
                    and result["current385_authenticated"] is True and result["retained382_authenticated"] is True
                    and result["retained378_authenticated"] is True and result["retained_companion_authenticated"] is True
                    and result["compact_authenticated"] is True
                    and result["charged_prior_native_costs"] == producer["native_prior_costs"],
                    "Future original host result differs from the bound custody observations")
            require((result["failure"] is None) ==
                    (result["status"] != "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"),
                    "Future failure qualification is internally inconsistent")
            expected_record(projected(result["whole_current385_record"]),self.retained385_record,
                            "Future host physical385 record")
            expected_record(projected(result["current_primary_binding_record"]),
                            self.spec["retained385"]["primary_binding_record"],"Future host original385 binding")
            for role in ("retained382","retained378"):
                record = projected(result[role+"_record"])
                complete_record(record,"reported "+role)
                require(record["bytes"] == self.spec[role]["artifact"]["bytes"]
                        and record["sha256"] == self.spec[role]["artifact"]["sha256"],"Reported ancestor differs")
                expected_record(projected(result[role+"_primary_binding_record"]),
                                self.spec[role]["primary_binding_record"],"Reported "+role+" binding")
            expected_record(projected(result["retained_companion_record"]),
                            self.spec["retained378_producer"]["whole_companion_record"],"Future host virtual376")
            expected_record(projected(result["compact_record"]),self.spec["compact320"]["whole_record"],"Future compact320")
            expected_record(projected(result["runtime_archive_record"]),
                            self.spec["retained378_producer"]["runtime_archive_record"],"Future exact R95")
            for name in p["separate_original_records"]:
                value = read_selected(name)
                require(all(value[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                        and value["root_input_review"] == value["current_host_source_review"] == source["root_host_review"]
                        and value["current_native_prior_attempts"] == 2,"Parent binding/copy execution or cost differs")
                expected_record(projected(value["current_carrier_record"]),self.retained385_record,
                                "Parent native custody was physical385, not a virtual inner ZIP")
            if "receipts/foundation-copy.original.json" in p["separate_original_records"]:
                copy = read_selected("receipts/foundation-copy.original.json")
                require(copy["schema"] == "p196-critical-ancestry3-foundation-copy-v1"
                        and copy["copied_files"] == self.spec["foundation"]["context"]
                        and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                        and copy["other_parent_project_objects_installed"] == 0 and copy["native_acceptance_claimed"] is False,
                        "Parent Foundation copy must retain its original strict project selection")
                expected_record(projected(result["foundation_copy_receipt_record"]),
                                p["separate_original_records"]["receipts/foundation-copy.original.json"],"Parent original copy")
            else:
                require(result["foundation_copy_receipt_record"] is None,"Missing parent copy cannot be synthesized")
            if p["terminal_conclusion"] == "success":
                require(set(p["native_original_records"]) == possible_raw and p["component_started"] is True
                        and p["component_closed"] is True and result["failure"] is None and result["native_failure"] is None,
                        "A claimed successful producer must retain its complete protocol originals")
            self.current_parent_authenticated = True
            self.event("WHOLE_CURRENT_PRIMARY_AND_BOUND_ORIGINAL_CUSTODY_AUTHENTICATED")
            with archive.open(members[prefix+whole],"r") as stream:
                view = h.TimedSeekReader(stream,self.retained385_record["bytes"],self.remaining)
                self.authenticate_retained385(view)
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),self.archive_record,
                        "Whole current primary after virtual ancestry recovery")
        require(self.current_parent_authenticated and self.retained385_authenticated
                and self.retained382_authenticated and self.retained378_authenticated
                and self.parent_authenticated and self.compact_authenticated,
                "Every custody layer must authenticate independently")
        new_json(self.out/"receipts/current-critical-parent-validation.json",{
            "schema":"p196-prefix-nine-current-critical-parent-validation-v1",
            "status":"WHOLE_CURRENT_PRIMARY_AND_ALL_VIRTUAL_ANCESTORS_AUTHENTICATED_NO_PARENT_PROOF_IMPORT",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},"job_id":self.job_id},
            "parent_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "parent_terminal_conclusion":p["terminal_conclusion"],"parent_host_result_status":p["host_result_status"],
            "parent_artifact":p["artifact"],"whole_current_primary_record":self.archive_record,
            "current_primary_binding_record":self.current_primary_binding_record,
            "payload_files":p["payload_files"],"regular_files":p["regular_files"],"all_payloads_authenticated":True,
            "root_parent_authority_record":p["root_parent_authority_record"],
            "root_custody_review_record":p["root_custody_review_record"],
            "independent_custody_review_record":p["independent_custody_review_record"],
            "retained385_record":self.retained385_record,"retained385_primary_binding_record":self.retained385_primary_binding_record,
            "retained385_virtual":True,"retained385_disk_copies":0,
            "retained382_record":self.retained382_record,"retained382_primary_binding_record":self.retained382_primary_binding_record,
            "retained382_virtual":True,"retained382_disk_copies":0,
            "retained378_record":self.retained378_record,"retained378_virtual":True,"retained378_disk_copies":0,
            "retained_companion_record":self.retained_companion_record,"retained_companion_virtual":True,
            "retained_companion_disk_copies":0,"native_original_records":p["native_original_records"],
            "separate_original_records":p["separate_original_records"],"parent_native_admission_required":False,
            "parent_project_objects_installed":0,"prefix9_prior_native_costs":self.spec["native_prior_debits"],
            "historical_archive_endpoint_requests":0,"provider_requests_by_reader":0,
            "native_processes_by_reader":0,"prefix9_native_acceptance_claimed":False},self.out)

    def authenticate_retained385(self,view):
        p,producer = self.spec["retained385"],self.spec["retained385_producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(view,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["retained385_zip_entries"],
                                       self.spec["limits"]["retained385_expanded_bytes"])
            require(len(members) == p["regular_files"]
                    and prefix+"artifact-bindings.json" in members,
                    "Current385 primary must contain its complete declared payload and binding")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],
                                     p["primary_binding_record"])
            b = original_json(raw,"genuine failed385 primary binding")
            require(b["schema"] == producer["collector_schema"]
                    and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"] and str(b["run_id"]) == str(p["run_id"])
                    and str(b["attempt"]) == "1" and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Current385 current inventory is partial or invents native admission")
            require(b["current382_parent_artifact"] == self.spec["retained382"]["artifact"]
                    and b["whole_current382_verified"] is True
                    and b["whole_current382_member"] == producer["whole_retained382_member"]
                    and b["original_current382_binding"] == self.spec["retained382"]["primary_binding_record"]
                    and b["retained378_artifact"] == self.spec["retained378"]["artifact"]
                    and b["retained378_member"] == self.spec["retained382_producer"]["whole_retained378_member"]
                    and b["retained378_virtual"] is True and b["retained378_disk_copies"] == 0
                    and b["original_retained378_binding"] == self.spec["retained378"]["primary_binding_record"]
                    and b["retained_companion_artifact"] == self.spec["retained_companion"]["artifact"]
                    and b["retained_companion_member"] == self.spec["retained378_producer"]["whole_companion_member"]
                    and b["retained_companion_record"] == self.spec["retained378_producer"]["whole_companion_record"]
                    and b["retained_companion_virtual"] is True and b["retained_companion_disk_copies"] == 0,
                    "Current385 current primary and closed382/378/376 roles differ")
            require(b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == "runtime-cache/exact-r95.zip"
                    and b["runtime_archive_record"] == self.spec["retained378_producer"]["runtime_archive_record"]
                    and b["original_companion_manifest"] == self.spec["retained_companion"]["manifest_record"]
                    and b["original_producer_primary_binding"] == self.spec["retained_companion"]["primary_binding_record"]
                    and b["producer_primary_artifact"] == self.spec["retained_companion"]["primary_artifact"]
                    and b["selected_scope"] == producer["selected_scope"]
                    and b["foundation_input_objects_supplied"] == 1 and b["foundation_input_files_supplied"] == 2
                    and b["relocated_once"] == {"input":True,"child":True}
                    and all(b[key] == 0 for key in ("other_parent_project_objects_supplied",
                        "old25_restoration","old31_restoration","accepted_dependency_native_runs",
                        "historical_archive_endpoint_requests","compact_disk_copies",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Current385 producer context, runtime or complete-success custody differs")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["payload_files"]
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "Current385 complete payload/ZIP binding is not a bijection")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current385 primary "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Current385 payload length or binding self-entry differs")
            require(sum(record["bytes"] for record in files.values()) <= producer["payload_byte_cap"]
                    and sum(record["bytes"] for record in files.values())+len(raw) <=
                        self.spec["limits"]["retained385_expanded_bytes"],
                    "Current385 payload exceeds the literal producer cap")
            whole = producer["whole_retained382_member"]
            expected_record(files[whole],p["retained382_record"],"Whole closed382 inside current385 primary")
            expected_record(files["parent382/artifact-bindings.original.json"],
                            self.spec["retained382"]["primary_binding_record"],"Original closed382 binding")
            expected_record(files["parent378/artifact-bindings.original.json"],
                            self.spec["retained378"]["primary_binding_record"],"Original closed378 binding")
            expected_record(files["parent/selection.original.json"],
                            self.spec["retained_companion"]["manifest_record"],"Original closed376 manifest")
            expected_record(files["parent/primary-artifact-bindings.original.json"],
                            self.spec["retained_companion"]["primary_binding_record"],"Original closed376 binding")
            expected_record(files[b["runtime_archive_member"]],
                            self.spec["retained378_producer"]["runtime_archive_record"],"Current385 exact R95 ZIP")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 27,"Complete current38527 flattened source snapshots differ")
            for relative,record in producer["source_records"].items():
                expected_record(files["source/"+relative.replace("/","__")],record,"Current385 source "+relative)
            for member,record in p["native_original_records"].items():
                expected_record(files["child/evidence/"+member],record,"Current385 genuine native original "+member)
            for member,record in p["separate_original_records"].items():
                expected_record(files[member],record,"Current385 genuine binding/copy original "+member)
            for row in self.spec["compact320"]["foundation_members"].values():
                expected_record(files["input/"+row["input_path"]],row["record"],"Current385 original Foundation input")
            expected_record(files["input/foundation-copy.original.json"],
                            p["separate_original_records"]["receipts/foundation-copy.original.json"],
                            "Current385 original Foundation-copy input")
            observed = {
                "observed_current382_validation":"receipts/current382-parent-validation.json",
                "observed_current378_validation":"receipts/current378-parent-validation.json",
                "observed_parent_validation":"receipts/runtime-companion-validation.json",
                "observed_compact_runtime_selection":"receipts/compact320-foundation-runtime-view.json",
                "observed_runtime_materialization":"receipts/runtime-materialization.json",
                "observed_foundation_copy_original":"receipts/foundation-copy.original.json",
                "observed_attempt":"child/evidence/attempt-result.json",
                "observed_original_component_binding_export":"receipts/component-binding-export.json"}
            require(b["observed_ancestry3_acceptance"] is None
                    and "child/evidence/critical-ancestry3-acceptance.json" not in files,
                    "Failed385 must not expose a fresh acceptance body")
            required = set(observed.values())|{"receipts/source-preflight.json","receipts/current-job-binding.json",
                "receipts/host-result.json","metadata/current-jobs.original.json"}|set(p["separate_original_records"])
            require(required <= set(files),"Complete current385 parent original receipts are required")
            for key,member in observed.items():
                expected_record(b[key],files[member],"Current385 observed original "+key)
            selected = {name for name in files if name.startswith(("source/","receipts/","metadata/","child/evidence/"))}
            require(required <= selected and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <=
                        self.spec["limits"]["selected_current_snapshot_bytes"],
                    "Bounded current evidence selection cannot copy another whole archive")
            for name,record in sorted(files.items()):
                self.remaining()
                destination = self.out/"parent385"/safe_relative(name) if name in selected else None
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if name == whole:
                    self.retained382_record = actual
            self.retained385_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["retained385_primary_binding"],raw,self.out,readonly=True)
            def read_selected(name):
                record,body = file_record(self.out/"parent385"/safe_relative(name),
                                         self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
                expected_record(record,files[name],"Preserved current385 current original "+name)
                return original_json(body,name)
            source = read_selected("receipts/source-preflight.json")
            require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and source["source_commit"] == p["source_commit"] and source["base_commit"] == p["base_commit"]
                    and source["run_id"] == p["run_id"] and source["attempt"] == 1
                    and source["source_records"] == producer["source_records"]
                    and source["activation_record"] == p["activation_record"],
                    "Current385 source/activation/complete snapshot differs")
            job = read_selected("receipts/current-job-binding.json")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and all(job[key] == p[key] for key in ("source_commit","run_id","job_id","attempt")),
                    "Current385 original current-job execution differs")
            expected_record(projected(job["raw_metadata_record"]),files["metadata/current-jobs.original.json"],
                            "Current385 original current-job metadata")
            result = read_selected("receipts/host-result.json")
            require(result["schema"] == producer["result_schema"]
                    and result["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
                    and all(result[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and result["failure"] == {"type":"RuntimeError",
                        "message":"Ancestry3 native gate failed; present original stages remain retained"}
                    and result["native_failure"] is not None
                    and result["component_started"] is True and result["component_closed"] is True
                    and result["request_counts"] == b["request_counts"]
                    and result["current382_authenticated"] is True and result["retained378_authenticated"] is True
                    and result["retained_companion_authenticated"] is True and result["compact_authenticated"] is True
                    and result["charged_prior_native_costs"] == producer["native_prior_costs"]
                    and result["measured_prior_cost_lexemes"] == self.spec["retained378_producer"]["measured_cost_lexemes"],
                    "Current385 original result must preserve the genuine first-compile failure")
            expected_record(projected(result["whole_current382_record"]),self.retained382_record,
                            "Current385 host whole closed382 original")
            complete_record(projected(result["retained378_record"]),"Current385 reported whole closed378")
            require(result["retained378_record"]["bytes"] == self.spec["retained378"]["artifact"]["bytes"]
                    and result["retained378_record"]["sha256"] == self.spec["retained378"]["artifact"]["sha256"],
                    "Current385 reported closed378 original differs")
            expected_record(projected(result["current_primary_binding_record"]),
                            self.spec["retained382"]["primary_binding_record"],"Current385 host closed382 binding")
            expected_record(projected(result["retained378_primary_binding_record"]),
                            self.spec["retained378"]["primary_binding_record"],"Current385 host closed378 binding")
            expected_record(projected(result["retained_companion_record"]),
                            self.spec["retained378_producer"]["whole_companion_record"],"Current385 host closed376")
            expected_record(projected(result["compact_record"]),self.spec["compact320"]["whole_record"],
                            "Current385 host exact compact320")
            expected_record(projected(result["runtime_archive_record"]),
                            self.spec["retained378_producer"]["runtime_archive_record"],"Current385 host exact runtime")
            expected_record(projected(result["foundation_copy_receipt_record"]),
                            p["separate_original_records"]["receipts/foundation-copy.original.json"],
                            "Current385 host exact original Foundation copy")
            binding = read_selected("receipts/current-component-binding.json")
            copy = read_selected("receipts/foundation-copy.original.json")
            for value in (binding,copy):
                require(all(value[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                        and value["root_input_review"] == value["current_host_source_review"] == source["root_host_review"]
                        and value["current_native_prior_attempts"] == 1,
                        "Current385 binding/copy actual execution and historical native debit differ")
                expected_record(projected(value["current_carrier_record"]),self.retained382_record,
                                "Current385 native carrier must be whole physical382")
            require(binding["schema"] == "p196-critical-ancestry3-run-binding-v1"
                    and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_ANCESTRY3"
                    and copy["schema"] == "p196-critical-ancestry3-foundation-copy-v1"
                    and copy["copied_files"] == self.spec["foundation"]["context"]
                    and copy["current_carrier_fully_authenticated"] is True
                    and copy["compact_fully_authenticated"] is True
                    and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                    and copy["other_parent_project_objects_installed"] == 0
                    and copy["native_acceptance_claimed"] is False,
                    "Current385 current binding/copy widens the accepted Foundation source/object pair")
            expected_record(projected(binding["foundation_copy_receipt_record"]),
                            p["separate_original_records"]["receipts/foundation-copy.original.json"],
                            "Current385 binding joins exact whole original copy")
            attempt = read_selected("child/evidence/attempt-result.json")
            stage = read_selected("child/evidence/stage-results/01-compile.json")
            process = read_selected("child/evidence/stages/01-compile/process-result.json")
            require(attempt["schema"] == "p196-critical-ancestry3-attempt-v1"
                    and attempt["status"] == result["status"]
                    and attempt["failure"] == result["native_failure"]
                    and attempt["last_started_stage"] == "01-compile"
                    and attempt["accepted_fresh_modules"] == attempt["present_fresh_objects"] == {}
                    and len(attempt["completed_stage_records"]) == 1
                    and attempt["completed_stage_records"][0]["status"] == "FAILED"
                    and attempt["prior_native_costs"] == producer["native_prior_costs"]
                    and attempt["native_group_caps"] == producer["native_group_caps"]
                    and attempt["raw_export_errors"] == []
                    and stage["status"] == "FAILED" and stage["process"] is None and stage["context_after"] is None
                    and process["returncode"] == 1 and process["timed_out"] is False,
                    "Current385 genuine first-compile failure and unknown post-stage epoch must stay exact")
            require(all(attempt[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")),
                    "Current385 native original changed execution")
            require(set(p["native_original_records"]) == {
                "attempt-result.json","compiler-before-native.json",
                "critical-ancestry3-foundation-validation.json",
                "stage-inputs/01-compile.json","stage-results/01-compile.json",
                "stages/01-compile/started.json","stages/01-compile/process-result.json",
                "stages/01-compile/stdout.bin","stages/01-compile/stderr.bin",
                "stages/compiler-before-native/started.json","stages/compiler-before-native/process-result.json",
                "stages/compiler-before-native/stdout.bin","stages/compiler-before-native/stderr.bin"},
                    "Exactly the observed13 failed-prefix originals are permitted")
            export = read_selected("receipts/component-binding-export.json")
            require(export["schema"] == producer["host_binding_export"]["schema"]
                    and export["status"] == "BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED"
                    and export["source_commit"] == p["source_commit"] and str(export["run_id"]) == str(p["run_id"])
                    and str(export["attempt"]) == "1" and export["files"] == p["separate_original_records"]
                    and export["missing_originals"] == export["export_errors"] == []
                    and export["native_raw_members_added"] == export["original_bytes_rewritten"]
                    == export["missing_originals_synthesized"] == export["provider_requests"]
                    == export["native_processes"] == 0,"Current385 parent original-binding export differs")
            self.retained385_authenticated = True
            self.event("VIRTUAL385_AND_COMPLETE_GENUINE_FAILED_ORIGINALS_AUTHENTICATED")
            with archive.open(members[prefix+whole],"r") as stream:
                view = h.TimedSeekReader(stream,self.retained382_record["bytes"],self.remaining)
                self.authenticate_retained382(view)
        expected_record(projected(result["retained378_record"]),self.retained378_record,
                        "Current385 reported378 joins the complete newly streamed virtual378")
        require(self.retained385_authenticated and self.retained382_authenticated
                and self.retained378_authenticated and self.parent_authenticated and self.compact_authenticated,
                "Current and every virtual ancestor must be independently authenticated")
        new_json(self.out/"receipts/current385-parent-validation.json",{
            "schema":"p196-critical-ancestry3-recovery385-parent-validation-v1",
            "status":"WHOLE_FAILED385_PRIMARY_ALL249_PAYLOADS_AND_VIRTUAL_ANCESTORS_AUTHENTICATED_NO_ADMISSION",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "producer_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "producer_terminal_conclusion":"failure","parent_artifact":p["artifact"],
            "whole_current385_record":self.retained385_record,"retained385_virtual":True,"retained385_disk_copies":0,
            "current_primary_binding_record":self.retained385_primary_binding_record,
            "payload_files":249,"regular_files":250,"all_payloads_authenticated":True,
            "root_recovery_authority_record":p["root_recovery_authority_record"],
            "root_failure_review_record":p["root_failure_review_record"],
            "independent_failure_review_record":p["independent_failure_review_record"],
            "retained382_member":producer["whole_retained382_member"],"retained382_record":self.retained382_record,
            "retained382_primary_binding_record":self.retained382_primary_binding_record,
            "retained382_virtual":True,"retained382_disk_copies":0,
            "retained378_record":self.retained378_record,
            "retained378_primary_binding_record":self.retained378_primary_binding_record,
            "retained378_virtual":True,"retained378_disk_copies":0,
            "retained_companion_record":self.retained_companion_record,
            "retained_companion_virtual":True,"retained_companion_disk_copies":0,
            "native_original_records":p["native_original_records"],
            "separate_original_records":p["separate_original_records"],
            "original_stage_process":None,"original_stage_context_after":None,
            "previous_charged_native_costs":self.spec["retained_prior_before385"],
            "measured_prior_cost_lexemes":producer["measured_cost_lexemes"],
            "charged_prior_native_costs":self.spec["retained_critical_native_prior"],
            "charged_integers_are_measurements":False,"parent_objects_accepted":0,"parent_endpoints_accepted":0,
            "historical_archive_endpoint_requests":0,"provider_requests_by_reader":0,
            "native_processes_by_reader":0,"native_acceptance_claimed":False},self.out)

    def authenticate_retained382(self,view):
        p,producer = self.spec["retained382"],self.spec["retained382_producer"]
        retained = self.spec["retained378"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(view,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["retained382_zip_entries"],
                                       self.spec["limits"]["retained382_expanded_bytes"])
            require(len(members) == p["regular_files"] == 85
                    and prefix+"artifact-bindings.json" in members,
                    "Exact new382 primary requires84 payloads plus its binding")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],
                                     p["primary_binding_record"])
            b = original_json(raw,"complete new382 primary binding")
            require(b["schema"] == "p196-critical-ancestry3-recovery378-complete-custody-v1"
                    and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"] and str(b["run_id"]) == str(p["run_id"])
                    and str(b["attempt"]) == "1" and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "New382 custody is partial or invents native acceptance")
            require(b["current378_parent_artifact"] == retained["artifact"]
                    and b["whole_current378_verified"] is True
                    and b["whole_current378_member"] == producer["whole_retained378_member"]
                    and b["original_current378_binding"] == retained["primary_binding_record"]
                    and b["selected_scope"] == producer["selected_scope"]
                    and b["retained_companion_artifact"] == self.spec["retained_companion"]["artifact"]
                    and b["retained_companion_member"] == self.spec["retained378_producer"]["whole_companion_member"]
                    and b["retained_companion_record"] == self.spec["retained378_producer"]["whole_companion_record"]
                    and b["retained_companion_virtual"] is True and b["retained_companion_disk_copies"] == 0,
                    "New382 versus local378/376 custody roles differ")
            require(b["exact_runtime_archive_verified"] is False
                    and all(b[key] is None for key in ("runtime_archive_member","runtime_archive_record",
                        "observed_current378_validation","original_companion_manifest",
                        "original_producer_primary_binding","observed_parent_validation",
                        "observed_compact_runtime_selection","observed_runtime_materialization",
                        "observed_foundation_copy_original","observed_attempt","observed_ancestry3_acceptance"))
                    and b["relocated_once"] == {"input":False,"child":False}
                    and all(b[key] == 0 for key in ("foundation_input_objects_supplied","foundation_input_files_supplied",
                        "other_parent_project_objects_supplied","old25_restoration","old31_restoration",
                        "accepted_dependency_native_runs","historical_archive_endpoint_requests","compact_disk_copies",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Genuine382 failed before current Foundation/runtime/native materialization")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == 84
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "New382 complete archive/binding bijection differs")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current382 "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Current382 member length/self-binding differs")
            require(sum(record["bytes"] for record in files.values())+len(raw) <=
                    self.spec["limits"]["retained382_expanded_bytes"],"New382 expansion bound")
            whole_name = producer["whole_retained378_member"]
            require(whole_name in files and files[whole_name]["bytes"] == retained["artifact"]["bytes"]
                    and files[whole_name]["sha256"] == retained["artifact"]["sha256"],
                    "New382 lacks the exact closed378 whole original")
            expected_record(files[producer["retained378_binding_member"]],retained["primary_binding_record"],
                            "Retained378 original binding")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 26,"Original382 complete flattened26-source set differs")
            for relative,record in producer["source_records"].items():
                expected_record(files["source/"+relative.replace("/","__")],record,
                                "Original382 source "+relative)
            for member,record in self.spec["retained378_producer"]["native_original_records"].items():
                expected_record(files["parent378/child/evidence/"+member],record,
                                "Retained378 original native diagnostic "+member)
            for member,record in self.spec["retained378_producer"]["separate_original_records"].items():
                expected_record(files["parent378/"+member],record,"Retained378 original binding/copy "+member)
            required = {"receipts/source-preflight.json","receipts/current-job-binding.json",
                "receipts/host-result.json","receipts/component-binding-export.json",
                "metadata/current-jobs.original.json",producer["retained378_binding_member"]}
            require(required <= set(files)
                    and not any(name.startswith(("child/","input/","runtime-cache/","foundation-stage/"))
                                for name in files)
                    and "receipts/current-component-binding.json" not in files
                    and "receipts/foundation-copy.original.json" not in files,
                    "New382 must preserve its pre-native absence boundary")
            selected = set(files)-{whole_name}
            require(all(name.startswith(("source/","receipts/","metadata/","parent378/")) for name in selected)
                    and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <=
                        self.spec["limits"]["selected_parent_snapshot_bytes"],
                    "New382 bounded diagnostic snapshot cannot introduce another archive copy")
            for name,record in sorted(files.items()):
                self.remaining()
                destination = self.out/"parent382"/safe_relative(name) if name in selected else None
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if name == whole_name:
                    self.retained378_record = actual
            self.retained382_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["retained382_primary_binding"],raw,self.out,readonly=True)
            def read_selected(name):
                record,body = file_record(self.out/"parent382"/safe_relative(name),
                                         self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
                expected_record(record,files[name],"Preserved382 "+name)
                return original_json(body,name)
            source = read_selected("receipts/source-preflight.json")
            require(source["schema"] == "p196-critical-ancestry3-recovery378-source-gate-v1"
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and source["source_commit"] == p["source_commit"] and source["base_commit"] == p["base_commit"]
                    and source["run_id"] == p["run_id"] and source["attempt"] == 1
                    and source["source_records"] == producer["source_records"]
                    and source["activation_record"] == producer["sources"]["activation"],
                    "Original382 source preflight differs")
            job = read_selected("receipts/current-job-binding.json")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["job_id"] == p["job_id"] and job["attempt"] == 1,
                    "Original382 source/current-job differs")
            expected_record(projected(job["raw_metadata_record"]),files["metadata/current-jobs.original.json"],
                            "Original382 metadata")
            result = read_selected("receipts/host-result.json")
            require(result["schema"] == "p196-critical-ancestry3-recovery378-host-result-v1"
                    and result["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
                    and all(result[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and result["failure"] == {"type":"KeyError","message":"'computed_git_blob'"}
                    and result["native_failure"] is None
                    and result["component_started"] is False and result["component_closed"] is False
                    and result["request_counts"] == b["request_counts"],
                    "Authenticated382 original is not the reported pre-native KeyError")
            require(result["current378_authenticated"] is False
                    and result["retained_companion_authenticated"] is False
                    and result["compact_authenticated"] is False
                    and all(result[key] is None for key in ("manifest_record","primary_binding_record",
                        "compact_record","runtime_archive_record","runtime_materialization_record",
                        "foundation_copy_receipt_record"))
                    and result["foundation_stage_records"] == {}
                    and result["foundation_input_objects_supplied"] == result["foundation_input_files_supplied"] == 0
                    and result["charged_prior_native_costs"] == self.spec["retained_prior_before385"]
                    and result["measured_prior_cost_lexemes"] == self.spec["retained378_producer"]["measured_cost_lexemes"],
                    "Original382 absence, measured378 provenance or unchanged cumulative debit differs")
            expected_record(projected(result["whole_current378_record"]),self.retained378_record,
                            "Original382 whole closed378")
            expected_record(projected(result["current_primary_binding_record"]),retained["primary_binding_record"],
                            "Original382 retained378 binding")
            expected_record(projected(result["retained_companion_record"]),
                            self.spec["retained378_producer"]["whole_companion_record"],
                            "Original382 streamed closed376 identity")
            export = read_selected("receipts/component-binding-export.json")
            require(export["schema"] == producer["host_binding_export"]["schema"]
                    and export["status"] == "PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE"
                    and export["source_commit"] == p["source_commit"] and str(export["run_id"]) == str(p["run_id"])
                    and str(export["attempt"]) == "1" and export["files"] == {}
                    and export["missing_originals"] == ["receipts/current-component-binding.json",
                                                       "receipts/foundation-copy.original.json"]
                    and export["export_errors"] == [] and export["raw_original_bytes_read"] == 0
                    and export["native_raw_members_added"] == export["original_bytes_rewritten"]
                    == export["missing_originals_synthesized"] == export["provider_requests"]
                    == export["native_processes"] == 0,
                    "Original382 has no current original binding/copy to synthesize")
            expected_record(b["observed_original_component_binding_export"],
                            files["receipts/component-binding-export.json"],"Original382 export report")
            self.retained382_authenticated = True
            self.event("WHOLE_CURRENT382_PRIMARY_AND_ALL84_PAYLOADS_AUTHENTICATED")
            with archive.open(members[prefix+whole_name],"r") as stream:
                view = h.TimedSeekReader(stream,self.retained378_record["bytes"],self.remaining)
                self.authenticate_retained378(view)
        require(self.current_parent_authenticated,"Whole current future primary must precede virtual382")
        require(self.retained382_record["bytes"] == p["artifact"]["bytes"]
                and self.retained382_record["sha256"] == p["artifact"]["sha256"],
                "Virtual382 must be the exact previously streamed member")
        require(self.retained382_authenticated and self.retained378_authenticated
                and self.parent_authenticated and self.compact_authenticated,
                "Physical382 and all virtual retained views are required")
        new_json(self.out/"receipts/current382-parent-validation.json",{
            "schema":"p196-critical-ancestry3-recovery382-parent-validation-v1",
            "status":"WHOLE_FAILED382_PRIMARY_VIRTUAL378_AND376_AUTHENTICATED_NO_NEW_PARENT_ADMISSION",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "producer_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "producer_terminal_conclusion":"failure","parent_artifact":p["artifact"],
            "whole_current382_record":self.retained382_record,
            "current_physical_carrier_record":self.archive_record,"retained382_virtual":True,
            "retained382_disk_copies":0,
            "current_primary_binding_record":self.retained382_primary_binding_record,
            "payload_files":84,"regular_files":85,"all_payloads_authenticated":True,
            "retained378_member":producer["whole_retained378_member"],"retained378_record":self.retained378_record,
            "retained378_primary_binding_record":self.retained378_primary_binding_record,
            "retained378_virtual":True,"retained378_disk_copies":0,
            "retained_companion_record":self.retained_companion_record,
            "retained_companion_virtual":True,"retained_companion_disk_copies":0,
            "root_recovery_authority_record":p["root_recovery_authority_record"],
            "root_failure_review_record":p["root_failure_review_record"],
            "independent_failure_review_record":p["independent_failure_review_record"],
            "original382_native_frames":0,"original382_component_bindings":0,
            "original382_new_native_attempts":0,
            "original382_new_native_attempts_basis":"SOURCE_ORDER_DEDUCTION_NOT_MEASURED_COUNTER",
            "charged_prior_native_costs":self.spec["retained_prior_before385"],
            "measured_prior_cost_lexemes":self.spec["retained378_producer"]["measured_cost_lexemes"],
            "charged_integers_are_measurements":False,"parent_objects_accepted":0,"parent_endpoints_accepted":0,
            "historical_archive_endpoint_requests":0,"provider_requests_by_reader":0,
            "native_processes_by_reader":0,"native_acceptance_claimed":False},self.out)

    def authenticate_retained378(self, view):
        p = self.spec["retained378"]
        producer = self.spec["retained378_producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(view,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["retained378_zip_entries"],
                                       self.spec["limits"]["retained378_expanded_bytes"])
            require(len(members) == p["regular_files"] == 107
                    and prefix+"artifact-bindings.json" in members,
                    "Exact current378 primary requires106 payloads plus binding")
            _, raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],
                                      p["primary_binding_record"])
            b = original_json(raw,"complete current378 primary binding")
            require(b["schema"] == "p196-critical-ancestry3-runtime-companion-complete-custody-v1"
                    and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"] and str(b["run_id"]) == str(p["run_id"])
                    and str(b["attempt"]) == "1" and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Current378 inventory is not complete failed-only custody")
            old = self.spec["retained_companion"]
            require(b["current_companion_artifact"] == old["artifact"]
                    and b["whole_current_companion_verified"] is True
                    and b["whole_current_companion_member"] == producer["whole_companion_member"]
                    and b["original_companion_manifest"] == old["manifest_record"]
                    and b["original_producer_primary_binding"] == old["primary_binding_record"]
                    and b["producer_primary_artifact"] == old["primary_artifact"]
                    and b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == producer["runtime_archive_member"]
                    and b["runtime_archive_record"] == producer["runtime_archive_record"]
                    and b["selected_scope"] == producer["selected_scope"],
                    "Current versus retained companion/runtime roles differ")
            require(b["foundation_input_objects_supplied"] == 1 and b["foundation_input_files_supplied"] == 2
                    and all(b[key] == 0 for key in ("other_parent_project_objects_supplied",
                        "old25_restoration","old31_restoration","accepted_dependency_native_runs",
                        "historical_archive_endpoint_requests","compact_disk_copies",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes"))
                    and b["relocated_once"] == {"input":True,"child":True},
                    "Current378 widens Foundation restoration or loses original custody")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["payload_files"] == 106
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "Current378 archive and complete binding are not a bijection")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current378 "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Current378 leaf length or binding self-entry differs")
            require(sum(record["bytes"] for record in files.values())+len(raw) <=
                    self.spec["limits"]["retained378_expanded_bytes"],"Current378 finite expansion cap")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 22,
                    "Complete actual378 flattened22-source snapshot differs")
            for relative,expected in producer["source_records"].items():
                expected_record(files["source/"+relative.replace("/","__")],expected,
                                "Actual378 original source "+relative)
            expected_record(files[producer["whole_companion_member"]],producer["whole_companion_record"],
                            "Original retained closed companion")
            expected_record(files[producer["runtime_archive_member"]],producer["runtime_archive_record"],
                            "Original retained exact R95 archive")
            required = {"receipts/source-preflight.json","receipts/current-job-binding.json",
                "receipts/host-result.json","receipts/component-binding-export.json",
                "receipts/runtime-companion-validation.json","receipts/compact320-foundation-runtime-view.json",
                "receipts/runtime-materialization.json","metadata/current-jobs.original.json"}
            original_paths = {}
            for member,expected in producer["native_original_records"].items():
                relative = "child/evidence/"+member
                require(relative in files,"Missing current378 genuine native original")
                expected_record(files[relative],expected,"Current378 native original "+member)
                original_paths[relative] = expected
            for relative,expected in producer["separate_original_records"].items():
                require(relative in files,"Missing current378 original binding/copy")
                expected_record(files[relative],expected,"Current378 separate original "+relative)
                original_paths[relative] = expected
            require(required <= set(files)
                    and "child/evidence/critical-ancestry3-acceptance.json" not in files
                    and b["observed_ancestry3_acceptance"] is None,
                    "Current378 failed parent cannot carry a fresh accepted batch")
            for key,member in (("observed_parent_validation","receipts/runtime-companion-validation.json"),
                ("observed_compact_runtime_selection","receipts/compact320-foundation-runtime-view.json"),
                ("observed_runtime_materialization","receipts/runtime-materialization.json"),
                ("observed_foundation_copy_original","receipts/foundation-copy.original.json"),
                ("observed_attempt","child/evidence/attempt-result.json"),
                ("observed_original_component_binding_export","receipts/component-binding-export.json")):
                expected_record(b[key],files[member],"Actual378 collector observation "+key)
            selected = required|set(original_paths)|source_names
            for name,expected in sorted(files.items()):
                self.remaining()
                destination = self.out/"parent378"/safe_relative(name) if name in selected else None
                observed = self.stream_member(archive,members[prefix+name],projected(expected),destination)
                if name == producer["whole_companion_member"]:
                    self.retained_companion_record = observed
            self.retained378_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["retained378_primary_binding"],raw,self.out,readonly=True)
            def read_selected(name):
                record,body = file_record(self.out/"parent378"/safe_relative(name),
                                         self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
                expected_record(record,files[name],"Preserved current378 "+name)
                return original_json(body,name)
            source = read_selected("receipts/source-preflight.json")
            require(source["schema"] == "p196-critical-ancestry3-runtime-companion-source-gate-v1"
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and source["source_commit"] == p["source_commit"]
                    and source["base_commit"] == p["base_commit"] and source["run_id"] == p["run_id"]
                    and source["attempt"] == 1 and source["source_records"] == producer["source_records"]
                    and source["activation_record"] == producer["sources"]["activation"],
                    "Exact actual378 source preflight/flattened snapshot differs")
            job = read_selected("receipts/current-job-binding.json")
            require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                    and job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["attempt"] == 1 and job["job_id"] == p["job_id"],
                    "Original current378 current-job/source binding differs")
            expected_record(job["raw_metadata_record"],files["metadata/current-jobs.original.json"],
                            "Original current378 job metadata")
            original_binding = read_selected("receipts/current-component-binding.json")
            original_copy = read_selected("receipts/foundation-copy.original.json")
            for value in (original_binding,original_copy):
                require(all(value[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")),
                        "Current378 separate originals changed execution")
                expected_record(projected(value["current_carrier_record"]),producer["whole_companion_record"],
                                "Original378 companion carrier role")
                require(value["current_native_prior_attempts"] == 0,"Original378 prior must remain0")
            expected_record(projected(original_binding["foundation_copy_receipt_record"]),
                            producer["separate_original_records"]["receipts/foundation-copy.original.json"],
                            "Original378 binding joins complete original copy")
            require(original_copy["copied_files"] == self.spec["foundation"]["context"]
                    and original_copy["compact_fully_authenticated"] is True
                    and original_copy["current_carrier_fully_authenticated"] is True
                    and original_copy["project_objects_installed"] == 1
                    and original_copy["project_files_installed"] == 2
                    and original_copy["other_parent_project_objects_installed"] == 0,
                    "Original378 copied only the accepted Foundation pair")
            attempt = read_selected("child/evidence/attempt-result.json")
            require(attempt["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
                    and attempt["last_started_stage"] == "01-compile"
                    and attempt["accepted_fresh_modules"] == attempt["present_fresh_objects"] == {}
                    and len(attempt["completed_stage_records"]) == 1
                    and attempt["completed_stage_records"][0]["status"] == "FAILED",
                    "Original378 failed first source, not an admitted prefix")
            stage = read_selected("child/evidence/stage-results/01-compile.json")
            process = read_selected("child/evidence/stages/01-compile/process-result.json")
            require(stage["process"] is None and stage["context_after"] is None and stage["status"] == "FAILED"
                    and process["returncode"] == 1 and process["timed_out"] is False,
                    "Genuine failed-stage nulls/process outcome differ")
            result = read_selected("receipts/host-result.json")
            require(result["schema"] == "p196-critical-ancestry3-runtime-companion-host-result-v1"
                    and result["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
                    and all(result[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and result["failure"] is not None and result["native_failure"] is not None
                    and result["component_started"] is True and result["component_closed"] is True
                    and result["request_counts"] == b["request_counts"]
                    and result["companion_authenticated"] is True and result["compact_authenticated"] is True,
                    "Authenticated original378 host result is not the genuine first-compile failure")
            expected_record(result["whole_companion_record"],producer["whole_companion_record"],
                            "Original host whole closed companion")
            expected_record(result["manifest_record"],old["manifest_record"],"Original host companion manifest")
            expected_record(result["primary_binding_record"],old["primary_binding_record"],"Original host retained primary binding")
            expected_record(result["runtime_archive_record"],producer["runtime_archive_record"],
                            "Original host exact R95 archive")
            expected_record(result["foundation_copy_receipt_record"],
                            producer["separate_original_records"]["receipts/foundation-copy.original.json"],
                            "Original host copy receipt")
            export = read_selected("receipts/component-binding-export.json")
            require(export["schema"] == self.spec["retained382_producer"]["host_binding_export"]["schema"]
                    and export["status"] == "BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED"
                    and export["source_commit"] == p["source_commit"] and str(export["run_id"]) == str(p["run_id"])
                    and str(export["attempt"]) == "1" and export["files"] == producer["separate_original_records"]
                    and export["missing_originals"] == export["export_errors"] == []
                    and export["native_raw_members_added"] == export["original_bytes_rewritten"]
                    == export["missing_originals_synthesized"] == export["provider_requests"]
                    == export["native_processes"] == 0,
                    "Original378 binding/copy export differs")
            self.retained378_authenticated = True
            self.event("WHOLE_CURRENT378_PRIMARY_AND_ALL106_PAYLOADS_AUTHENTICATED")
            whole_info = members[prefix+producer["whole_companion_member"]]
            with archive.open(whole_info,"r") as retained_stream:
                view = h.TimedSeekReader(retained_stream,producer["whole_companion_record"]["bytes"],self.remaining)
                self.authenticate_retained_companion(view)
        self.remaining()
        require(self.current_parent_authenticated and self.retained382_authenticated,
                "The current physical primary and virtual382 must precede virtual378")
        require(self.retained378_authenticated and self.parent_authenticated and self.compact_authenticated,
                "The complete physical primary and both virtual views are mandatory")
        new_json(self.out/"receipts/current378-parent-validation.json",{
            "schema":"p196-critical-ancestry3-recovery378-parent-validation-v1",
            "status":"WHOLE_FAILED378_PRIMARY_AND_RETAINED_COMPANION_AUTHENTICATED_NO_PARENT_ADMISSION",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "producer_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "producer_terminal_conclusion":"failure","parent_artifact":p["artifact"],
            "whole_current378_record":self.retained378_record,
            "current_physical_carrier_record":self.archive_record,
            "retained378_virtual":True,"retained378_disk_copies":0,
            "current_primary_binding_record":self.retained378_primary_binding_record,
            "payload_files":106,"regular_files":107,"all_payloads_authenticated":True,
            "retained_companion_member":producer["whole_companion_member"],
            "retained_companion_record":self.retained_companion_record,
            "retained_companion_virtual":True,"retained_companion_disk_copies":0,
            "root_recovery_authority_record":p["root_recovery_authority_record"],
            "root_failure_review_record":p["root_failure_review_record"],
            "independent_failure_review_record":p["independent_failure_review_record"],
            "native_original_records":producer["native_original_records"],
            "separate_original_records":producer["separate_original_records"],
            "original_stage_process":None,"original_stage_context_after":None,
            "original_native_prior_costs":{"attempts":0,"wall_seconds":0,"cpu_seconds":0},
            "measured_prior_cost_lexemes":producer["measured_cost_lexemes"],
            "charged_prior_native_costs":self.spec["retained_prior_before385"],
            "charged_integers_are_measurements":False,"parent_objects_accepted":0,"parent_endpoints_accepted":0,
            "historical_archive_endpoint_requests":0,"provider_requests_by_reader":0,
            "native_processes_by_reader":0,"native_acceptance_claimed":False},self.out)

    def authenticate_retained_companion(self, view):
        p, producer = self.spec["retained_companion"],self.spec["producer"]
        self.remaining()
        with zipfile.ZipFile(view,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["retained_companion_zip_entries"],
                                       self.spec["limits"]["retained_companion_expanded_bytes"])
            wanted = {producer["selection_member"],producer["compact_member"],producer["binding_member"]}
            require(set(members) == wanted and len(members) == 3,
                    "Companion must contain exactly three whole original files")
            _, manifest_raw = self.read_member(archive,members[producer["selection_member"]],p["manifest_record"])
            m = original_json(manifest_raw,"current companion selection")
            require(m["schema"] == producer["selection_schema"] and m["status"] == producer["selection_status"]
                    and m["source_commit"] == p["source_commit"] and m["run_id"] == p["run_id"]
                    and m["attempt"] == 1 and m["workflow_name"] == producer["workflow_identity"]["name"]
                    and m["job_key"] == producer["workflow_identity"]["job_key"]
                    and m["primary_artifact_id"] == p["primary_artifact"]["id"]
                    and m["primary_artifact_sha256"] == p["primary_artifact"]["sha256"]
                    and m["primary_binding_record"] == p["primary_binding_record"]
                    and m["selector_record"] == producer["selector"],
                    "Original companion source/primary/selector identity differs")
            require(m["files"] == {producer["compact_member"]:producer["compact_record"],
                                   producer["binding_member"]:p["primary_binding_record"]}
                    and m["payload_files"] == 2 and m["complete_artifact_regular_files"] == 3
                    and m["payload_bytes"] == sum(r["bytes"] for r in m["files"].values())
                    and m["payload_bytes"]+len(manifest_raw) <= self.spec["limits"]["retained_companion_expanded_bytes"]
                    and m["archive_manifest_member"] == producer["selection_member"] and m["archive_prefix"] == ""
                    and m["selection_wall_limit_seconds"] == 180 and m["selection_byte_limit"] == 1073741824
                    and m["provider_requests"] == m["native_processes"] == m["new_mathematical_credit"] == 0
                    and m["native_admission"] is False and m["whole_primary_unchanged"] is True
                    and m["partial_primary_claimed"] is False,
                    "Original companion is partial or asserts extra work")
            _, binding_raw = self.read_member(archive,members[producer["binding_member"]],p["primary_binding_record"])
            b = original_json(binding_raw,"complete producer primary binding")
            require(b["schema"] == producer["binding_schema"] and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"] and str(b["run_id"]) == str(p["run_id"])
                    and str(b["attempt"]) == "1" and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["whole_current372_verified"] is True
                    and b["current372_parent_artifact"] == producer["current_parent_descriptor"]
                    and b["retained_compact320_verified"] is True
                    and b["retained_compact320_member"] == producer["compact_member"]
                    and b["retained_compact320_record"] == producer["compact_record"]
                    and b["collector_provider_requests"] == b["collector_native_processes"] == 0
                    and b["native_acceptance_claimed_by_collector"] is False
                    and b["selected_scope"] == producer["scope"]
                    and b["optional_companion_selected"] is False,
                    "Wrong complete pre-companion primary custody")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["primary_payload_files"]
                    and len(files) <= 8192, "Primary inventory cardinality differs")
            for name, record in files.items():
                safe_relative(name)
                complete_record(projected(record),"original primary member "+name)
            require(sum(record["bytes"] for record in files.values()) <= producer["primary_inventory_max_bytes"],
                    "Original primary inventory exceeds producer bound")
            require(files[producer["compact_member"]] == producer["compact_record"],
                    "Primary/companion compact identity differs")
            require({name for name in files if name.startswith("source/")} ==
                    {"source/"+relative for relative in producer["source_records"]},
                    "Producer source snapshot is not the complete exact21 set")
            require(b["whole_current372_member"] == producer["whole_current_member"],
                    "Producer whole-current role differs")
            for relative, expected in producer["source_records"].items():
                member = "source/"+relative
                require(member in files, "Original primary lacks exact producer source "+relative)
                expected_record(files[member],expected,"producer source snapshot "+relative)
            require("receipts/source-preflight.json" in files
                    and "receipts/current-job-binding.json" in files,
                    "Producer source/current-job originals are not preserved")
            self.manifest_record, self.primary_binding_record = identity(manifest_raw),identity(binding_raw)
            new_bytes(self.out/self.spec["paths"]["manifest"],manifest_raw,self.out,readonly=True)
            new_bytes(self.out/self.spec["paths"]["primary_binding"],binding_raw,self.out,readonly=True)
            compact_info = members[producer["compact_member"]]
            self.compact_record = self.stream_member(archive,compact_info,producer["compact_record"],
                                                     self.out/self.spec["paths"]["compact_zip"])
            with archive.open(compact_info,"r") as compact_stream:
                view = h.TimedSeekReader(compact_stream,producer["compact_record"]["bytes"],self.remaining)
                with zipfile.ZipFile(view,"r") as compact_archive:
                    self.extract_runtime_and_foundation_only(compact_archive)
        self.remaining()
        require(self.current_parent_authenticated and self.retained382_authenticated and self.retained378_authenticated
                and self.retained_companion_record ==
                self.spec["retained378_producer"]["whole_companion_record"],
                "The physical new382, virtual378 and retained companion must be authenticated first")
        self.parent_authenticated = True
        new_json(self.out/"receipts/runtime-companion-validation.json",{
            "schema":"p196-critical-ancestry3-retained-companion-validation-v1",
            "status":"WHOLE_THREE_FILE_COMPANION_AND_EXACT212_COMPACT_AUTHENTICATED_FOUNDATION_PAIR_ONLY",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "producer_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "producer_terminal_conclusion":p["terminal_conclusion"],
            "parent_artifact":p["artifact"],"whole_parent_record":self.retained_companion_record,
            "current_physical_carrier_record":self.archive_record,"retained_companion_virtual":True,
            "manifest_record":self.manifest_record,"primary_artifact":p["primary_artifact"],
            "primary_binding_record":self.primary_binding_record,
            "root_runtime_authority_record":p["root_runtime_authority_record"],
            "compact_record":self.compact_record,"compact_member":producer["compact_member"],
            "compact_file_count":212,"compact_payloads_authenticated":211,
            "runtime_archive_record":self.runtime_archive_record,
            "project_objects_installed":0,"Foundation_restoration":0,"old31_restoration":0,
            "compact_disk_copies":1,"historical_archive_endpoint_requests":0,
            "accepted_dependency_native_runs":0,"native_acceptance_claimed":False},self.out)
        self.event("WHOLE_RETAINED_COMPANION_FOUNDATION_RUNTIME_SELECTION_AUTHENTICATED")

    def extract_runtime_and_foundation_only(self, archive):
        p = self.spec["compact320"]
        members = self.zip_members(archive,self.spec["limits"]["compact_zip_entries"],
                                   self.spec["limits"]["compact_expanded_bytes"])
        require(len(members) == p["archive_files"] == 212 and p["selection_member"] in members,
                "Exact complete compact320 inventory differs")
        selection, raw, selection_record = self.small_unpinned_member(
            archive,members[p["selection_member"]],self.spec["limits"]["small_json_bytes"],
            "fixed member of authenticated compact320")
        require(selection["schema"] == p["selection_schema"] and selection["status"] == p["selection_status"]
                and selection["failure"] is None and selection["source_commit"] == p["source_commit"]
                and selection["run_id"] == str(p["run_id"]) and selection["attempt"] == "1"
                and selection["parent_context_objects"] == 25 and selection["parent_context_files"] == 60
                and selection["primary_contains_whole317"] is True
                and selection["compact_contains_nested_history"] is False
                and selection["interoperability_success_claimed"] is False,
                "Wrong immutable compact320 origin")
        for key in ("new_mathematical_credit","copies","hardlinks","provider_requests","native_processes"):
            require(type(selection[key]) is int and selection[key] == 0,"Unexpected old compact action")
        rows = selection["selected_original_files"]
        require(type(rows) is dict and len(rows) == p["selected_files"] == selection["file_count"] == 211
                and set(members) == set(rows)|{p["selection_member"]},
                "Missing or extra original compact member")
        prefix = p["output_prefix"]
        relative_rows = {}
        roots = tuple(name+"/" for name in p["allowed_selected_roots"])
        for name, expected in rows.items():
            complete_record(projected(expected),"compact member "+name)
            require(name.startswith(prefix), "Wrong fixed compact upload prefix")
            relative = name[len(prefix):]
            safe_relative(relative)
            require(relative not in relative_rows and
                    (relative.startswith(roots) or relative == p["primary_binding_member"]),
                    "Unselected compact member")
            relative_rows[relative] = expected
        for name, count in p["required_fixed_counts"].items():
            require(sum(relative.startswith(name+"/") for relative in relative_rows) == count,
                    "Historical compact scope count differs")
        total = sum(row["bytes"] for row in rows.values())
        require(total == selection["selected_byte_total"]
                and selection["cap_bytes"] == self.spec["limits"]["compact_expanded_bytes"]
                and total+len(raw) <= self.spec["limits"]["compact_expanded_bytes"],
                "Complete compact byte accounting differs")
        require(p["runtime_member"] in relative_rows and p["primary_binding_member"] in relative_rows,
                "Compact lacks its exact runtime or original binding")
        binding_info = members[prefix+p["primary_binding_member"]]
        _, binding_raw = self.read_member(archive,binding_info,projected(p["primary_binding_record"]))
        binding = original_json(binding_raw,"original compact320 primary binding")
        require(binding["schema"] == p["binding_schema"] and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == p["source_commit"] and binding["run_id"] == str(p["run_id"])
                and binding["attempt"] == "1" and binding["whole317_verified"] is True
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {},
                "Wrong original compact primary source")
        selected_names = {name for name in binding["files"] if name.startswith(roots)}
        selected_names.add(p["primary_binding_member"])
        require(set(relative_rows) == selected_names, "Incomplete compact original selection")
        runtime_expected = projected(relative_rows[p["runtime_member"]])
        require(runtime_expected["sha256"] == self.spec["runtime"]["zip_sha256"]
                and 0 < runtime_expected["bytes"] <= self.spec["runtime"]["zip_max_bytes"],
                "Selected runtime archive differs from approved R95")
        selected_foundation = p["foundation_members"]
        require(len(selected_foundation) == 2
                and set(selected_foundation) <= set(relative_rows),
                "Exact compact lacks the one accepted Foundation pair")
        for relative,row in selected_foundation.items():
            expected_record(projected(relative_rows[relative]),row["record"],"selected Foundation "+relative)
            expected_record(projected(binding["files"][relative]),row["record"],"primary Foundation "+relative)
        require(not (self.out/"foundation-stage").exists()
                and not (self.out/"foundation-stage").is_symlink(),"Owned Foundation stage reused")
        for relative, expected in sorted(relative_rows.items()):
            self.remaining()
            if relative != p["primary_binding_member"]:
                expected_record(projected(binding["files"][relative]),projected(expected),
                                "old primary/selected compact "+relative)
            destination = None
            if relative == p["runtime_member"]:
                destination = self.out/self.spec["paths"]["runtime_zip"]
            elif relative in selected_foundation:
                destination = self.out/"foundation-stage"/safe_relative(selected_foundation[relative]["context_path"])
            observed = self.stream_member(archive,members[prefix+relative],projected(expected),destination)
            if relative == p["runtime_member"]:
                self.runtime_archive_record = observed
            elif relative in selected_foundation:
                self.foundation_stage_records[selected_foundation[relative]["context_path"]] = observed
        require(self.runtime_archive_record == runtime_expected, "Runtime original was not materialized exactly")
        require(self.foundation_stage_records == {row["context_path"]:row["record"]
                for row in selected_foundation.values()}, "Foundation stage must contain exactly the selected pair")
        self.compact_authenticated = True
        new_bytes(self.out/"parent/compact320-selection.original.json",raw,self.out,readonly=True)
        new_bytes(self.out/"parent/compact320-primary-binding.original.json",binding_raw,self.out,readonly=True)
        new_json(self.out/"receipts/compact320-foundation-runtime-view.json",{
            "schema":"p196-compact320-foundation-runtime-view-v1",
            "status":"ALL212_MEMBERS_AUTHENTICATED_ONLY_RUNTIME_AND_FOUNDATION_PAIR_MATERIALIZED",
            "whole_compact_record":p["whole_record"],"selection_record":selection_record,
            "original_primary_binding_record":identity(binding_raw),
            "runtime_member":p["runtime_member"],"runtime_archive_record":self.runtime_archive_record,
            "complete_regular_files":212,"payload_files":211,"foundation_stage_records":self.foundation_stage_records,
            "Foundation_pair_staged":True,"other_parent_project_objects_installed":0,
            "old25_restoration":0,"old31_restoration":0,"compact_disk_copies":1,
            "exact_compact_container_preserved":True,
            "provider_requests":0,"native_processes":0,"native_acceptance_claimed":False},self.out)

    def materialize_runtime(self):
        require(self.current_parent_authenticated and self.retained385_authenticated and self.retained382_authenticated and self.retained378_authenticated
                and self.parent_authenticated and self.runtime_archive_record is not None,
                "Complete companion authentication must precede runtime selection")
        runtime_path = self.out/self.spec["paths"]["runtime_zip"]
        expected_record(file_record(runtime_path,self.spec["runtime"]["zip_max_bytes"],tick=self.remaining),
                        self.runtime_archive_record,"whole approved runtime archive")
        adapter = object.__new__(r95.RuntimeBootstrap)
        adapter.spec = {"runtime":self.spec["runtime"],"limits":self.spec["limits"]}
        adapter.runtime, adapter.scope, adapter.g = self.runtime,self.scope,self.g
        adapter.archive_record = self.runtime_archive_record
        adapter.out = self.out
        adapter.counts = {"runtime_archive_endpoint_request_attempts":0}
        adapter.remaining = self.remaining
        adapter.event = self.event
        adapter.extract_runtime(runtime_path)
        self.runtime_materialization_record = adapter.runtime_receipt["record"]
        self.remaining()
        require(not (self.tmp/self.spec["paths"]["child_work_directory"]).exists(),
                "Project native work appeared before runtime preparation")

    def prepare_component_binding(self):
        require(self.current_parent_authenticated and self.retained385_authenticated and self.retained382_authenticated and self.retained378_authenticated
                and self.parent_authenticated and self.compact_authenticated
                and self.runtime_materialization_record is not None,
                "Complete carrier, compact and runtime must precede Foundation input binding")
        expected_files = {key:projected(value) for key,value in self.scope["foundation_context"].items()}
        staged = self.out/"foundation-stage"
        root_directory(str(staged))
        require(self.component.exact_paths(staged) == set(expected_files)
                and self.foundation_stage_records == expected_files,
                "The staged project selection is not exactly one Foundation pair")
        for relative, expected in expected_files.items():
            expected_record(file_record(staged/safe_relative(relative),expected["bytes"],tick=self.remaining),
                            expected,"original staged Foundation "+relative)
        require(not self.inputs.exists() and not self.inputs.is_symlink(),"Owned input directory reused")
        self.inputs.mkdir(mode=0o700)
        target = self.inputs/safe_relative(self.scope["paths"]["foundation_context"])
        require(not target.exists() and not target.is_symlink()
                and staged.stat().st_dev == self.inputs.stat().st_dev,
                "Unsafe original Foundation custody move")
        os.rename(staged,target)
        require(self.component.exact_paths(self.inputs) ==
                {self.scope["paths"]["foundation_context"]+"/"+name for name in expected_files},
                "Other historical project files entered the direct input")
        runtime_records, manifest_raw, manifest_record = self.g.runtime_inventory(self.scope,self.runtime,True)
        require(manifest_record["sha256"] == self.scope["runtime"]["manifest_sha256"]
                and sum(row.get("type") != "symlink" for row in runtime_records.values()) == 4672,
                "Complete exact R95 inventory is required")
        execution = {**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                     "job_id":self.job_id}
        copy = {"schema":self.spec["foundation"]["copy_receipt_schema"],
                "status":self.spec["foundation"]["copy_receipt_status"],**execution,
                "root_input_review":self.source["root_host_review"],
                "current_host_source_review":self.source["root_host_review"],
                "current_carrier_record":native_pin(self.archive_record),
                "compact_record":native_pin(self.compact_record),
                "foundation_authority":self.scope["foundation_authority"]["record"],
                "copied_files":self.scope["foundation_context"],
                "runtime_manifest_sha256":self.scope["runtime"]["manifest_sha256"],
                "runtime_manifest_record":projected(manifest_record),
                "runtime_archive_record":self.runtime_archive_record,
                "runtime_companion_authority_record":self.spec["retained_companion"]["root_runtime_authority_record"],
                "current_parent_authority_record":self.spec["parent"]["root_parent_authority_record"],
                "retained385_record":self.retained385_record,
                "retained385_primary_binding_record":self.retained385_primary_binding_record,
                "retained385_recovery_authority_record":self.spec["retained385"]["root_recovery_authority_record"],
                "retained385_virtual":True,
                "retained382_record":self.retained382_record,
                "retained382_primary_binding_record":self.retained382_primary_binding_record,
                "retained382_recovery_authority_record":self.spec["retained382"]["root_recovery_authority_record"],
                "retained382_virtual":True,
                "current_primary_binding_record":self.current_primary_binding_record,
                "retained378_record":self.retained378_record,
                "retained378_primary_binding_record":self.retained378_primary_binding_record,
                "retained378_recovery_authority_record":self.spec["retained378"]["root_recovery_authority_record"],
                "retained378_virtual":True,
                "retained_companion_record":self.retained_companion_record,
                "retained_companion_virtual":True,
                "companion_manifest_record":self.manifest_record,
                "original_producer_primary_binding_record":self.primary_binding_record,
                "current_carrier_fully_authenticated":True,"compact_fully_authenticated":True,
                "project_objects_installed":1,"project_files_installed":2,
                "other_parent_project_objects_installed":0,
                "accepted_dependency_compiles":0,"accepted_dependency_replays":0,
                "accepted_dependency_audits":0,"native_processes_by_reader":0,
                "historical_archive_endpoint_requests":0,"current_native_prior_attempts":0,
                "native_acceptance_claimed":False}
        raw = h.json_bytes(copy)
        require(len(raw) <= self.scope["limits"]["foundation_copy_receipt_bytes"],
                "Current copy receipt exceeds its native bound")
        new_bytes(self.inputs/safe_relative(self.scope["paths"]["foundation_copy_receipt"]),
                  raw,self.inputs,readonly=True)
        self.foundation_copy_record = identity(raw)
        new_bytes(self.out/"receipts/foundation-copy.original.json",raw,self.out,readonly=True)
        cfg = self.spec["component"]
        template_path = self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json"
        template, _, template_record = read_json(template_path,65536)
        expected_record(template_record,cfg["inactive_binding"],"literal inactive component binding")
        binding = dict(template)
        binding.update(schema=cfg["binding_schema"],state=cfg["active_state"],supplier_mode=cfg["supplier_mode"],
                       **execution,workflow_name=self.spec["workflow"]["name"],
                       job_name=self.spec["workflow"]["job_key"],root_input_review=self.source["root_host_review"],
                       current_host_source_review=self.source["root_host_review"],
                       input_root=str(self.inputs),runtime_root=str(self.runtime),
                       whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"]),
                       current_carrier_record=native_pin(self.archive_record),
                       foundation_copy_receipt_record=native_pin(self.foundation_copy_record),
                       current_native_prior_attempts=0)
        require(binding["foundation_authority"] == self.scope["foundation_authority"]["record"]
                and binding["provider_requests_by_component"] == binding["accepted_dependency_native_runs"] == 0
                and binding["current_native_prior_attempts"] == 0,
                "Current binding changes historical source authority or native work")
        self.component.check_binding(binding,self.scope)
        require(self.component.exact_paths(self.inputs) ==
                {self.scope["paths"]["foundation_context"]+"/"+name for name in expected_files} |
                {self.scope["paths"]["foundation_copy_receipt"]},
                "Current native input must contain exactly three files")
        binding_raw = h.json_bytes(binding)
        new_bytes(self.out/"receipts/current-component-binding.json",binding_raw,self.out,readonly=True)
        return binding,binding_raw

    def execute_component(self):
        binding, raw = self.prepare_component_binding()
        self.remaining()
        for relative, expected in self.source["source_records"].items():
            expected_record(file_record(self.workspace/safe_relative(relative),expected["bytes"],tick=self.remaining),
                            expected,"pre-native exact source "+relative)
        self.native_phase = True
        gate = self.component.PrefixNineCompleteClosure(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        protected = [self.out/self.spec["paths"]["archive"],self.out/self.spec["paths"]["runtime_zip"],
                     self.out/self.spec["paths"]["manifest"],self.out/self.spec["paths"]["primary_binding"],
                     self.out/"receipts/current-component-binding.json",
                     self.out/"receipts/foundation-copy.original.json",
                     self.out/self.spec["paths"]["current_primary_binding"],
                     self.out/"receipts/current378-parent-validation.json",
                     self.out/self.spec["paths"]["retained378_primary_binding"],
                     self.out/"receipts/current382-parent-validation.json",
                     self.out/self.spec["paths"]["retained382_primary_binding"],
                     self.out/"receipts/current385-parent-validation.json",
                     self.out/self.spec["paths"]["retained385_primary_binding"],
                     self.out/"receipts/current-critical-parent-validation.json",
                     self.out/self.spec["paths"]["compact_zip"]]
        protected += [self.workspace/safe_relative(name) for name in self.source["source_records"]]
        for path in protected:
            limit = max(self.spec["limits"]["parent_max_archive_bytes"],path.lstat().st_size)
            gate.protected_inputs[str(path)] = self.g.file_record(path,limit)
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "The native gate must install its one Foundation pair through the original checked prepare")
        self.component_started = True
        self.status = "RUNNING_TEN_FRESH_PREFIX9_MODULES"
        failure = None
        try:
            gate.run()
        except BaseException as error:
            failure = failure_record(error)
        finally:
            try:
                gate.close_receipt(failure)
                self.component_closed = True
            except BaseException as error:
                if failure is None:
                    failure = failure_record(error)
        self.native_failure = failure
        require(failure is None,"PREFIX9 closure native gate failed; present original stages remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        for phase in ("before-native","after-native"):
            name = "compiler-"+phase
            expected_raw.add(name+".json")
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
        for number in range(1,31):
            name = str(number).zfill(2)+"-"+("compile","replay","audit")[(number-1)%3]
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
            expected_raw.update(prefix+"/"+name+".json" for prefix in ("stage-inputs","stage-results"))
        require(len(expected_raw) == 193 and set(gate.raw_exporter.completed) == expected_raw
                and not gate.raw_exporter.missing_members and not gate.export_errors,
                "Complete literal193 native originals were not exported")
        self.status = gate.status
        self.remaining()
        expected_record(file_record(self.out/self.spec["paths"]["archive"],
                                    self.spec["parent"]["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"whole original future critical primary after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and the sole newly bound critical primary require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current_parent(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self, failure):
        supplied = self.foundation_copy_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-prefix-nine-post-critical-recovery-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_PREFIX_NINE_CLOSURE_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current_primary_record":self.archive_record,
            "current_primary_authenticated":self.current_parent_authenticated,
            "current_primary_binding_record":self.current_primary_binding_record,
            "retained385_record":self.retained385_record,
            "retained385_primary_binding_record":self.retained385_primary_binding_record,
            "retained385_authenticated":self.retained385_authenticated,
            "retained385_virtual":True,"retained385_disk_copies":0,
            "retained382_record":self.retained382_record,
            "retained382_primary_binding_record":self.retained382_primary_binding_record,
            "retained382_authenticated":self.retained382_authenticated,
            "retained382_virtual":True,"retained382_disk_copies":0,
            "retained378_record":self.retained378_record,
            "retained378_primary_binding_record":self.retained378_primary_binding_record,
            "retained378_authenticated":self.retained378_authenticated,
            "retained378_virtual":True,"retained378_disk_copies":0,
            "retained_companion_record":self.retained_companion_record,
            "retained_companion_authenticated":self.parent_authenticated,
            "retained_companion_virtual":True,"retained_companion_disk_copies":0,
            "prefix9_prior_native_costs":self.spec["native_prior_debits"],
            "historical_critical_native_prior":self.spec["retained_critical_native_prior"],
            "historical_measured_cost_lexemes":self.spec["retained385_producer"]["measured_cost_lexemes"],
            "manifest_record":self.manifest_record,"primary_binding_record":self.primary_binding_record,
            "compact_record":self.compact_record,"compact_authenticated":self.compact_authenticated,
            "compact_disk_copies":1 if self.compact_record is not None else 0,
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "foundation_copy_receipt_record":self.foundation_copy_record,
            "foundation_stage_records":self.foundation_stage_records,
            "foundation_input_objects_supplied":1 if supplied else 0,
            "foundation_input_files_supplied":2 if supplied else 0,
            "other_parent_project_objects_supplied":0,"old25_restoration":0,"old31_restoration":0,
            "accepted_dependency_native_runs":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_component":0,"native_scope":self.spec["counts"],
            "elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_binding(spec, out):
    """Export only present current binding and copy originals, separately from the literal193 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-prefix-nine-host-original-binding-copy-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "PREFIX9_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9300000000
            and cfg["maximum_files"] == 2
            and all(cfg[k] == 0 for k in ("native_raw_members_added", "original_bytes_rewritten",
                    "missing_originals_synthesized", "provider_requests", "native_processes")),
            "Wrong fixed original-binding export contract")
    root_directory(str(out))
    started = time.monotonic()
    emitted, total = 0, 0
    files, missing, errors = {}, [], []
    source = {"source_commit": os.environ.get("GITHUB_SHA"),
              "run_id": os.environ.get("GITHUB_RUN_ID"),
              "attempt": os.environ.get("GITHUB_RUN_ATTEMPT")}

    def remaining():
        require(time.monotonic() - started < cfg["wall_seconds"],
                "Original-binding export time bound exhausted")

    def emit(kind, value):
        nonlocal emitted
        remaining()
        line = cfg["prefix"] + "_" + kind + " " + json.dumps(
            value, sort_keys=True, separators=(",", ":"))
        size = len(line.encode("utf-8")) + 1
        require(emitted + size <= cfg["console_bytes"],
                "Original-binding console byte bound exhausted")
        print(line, flush=True)
        emitted += size

    for ordinal, member in enumerate(cfg["members"]):
        path = out / safe_relative(member)
        if not path.exists() and not path.is_symlink():
            missing.append(member)
            continue
        try:
            remaining()
            record, raw = file_record(path, cfg["per_file_bytes"], keep=True, tick=remaining)
            require(identity(raw) == record, "Original-binding complete byte identity differs")
            total += len(raw)
            require(total <= cfg["total_original_bytes"],
                    "Original-binding aggregate raw byte bound exhausted")
            chunks = max(1, (len(raw) + cfg["chunk_raw_bytes"] - 1) // cfg["chunk_raw_bytes"])
            transfer = cfg["first_transfer_id"] + ordinal
            header = {"schema": cfg["schema"], **source, "transfer_id": transfer,
                      "member": member, "record": record, "chunks": chunks,
                      "chunk_raw_bytes": cfg["chunk_raw_bytes"],
                      "native_acceptance_claimed": False}
            emit("BEGIN", header)
            for number in range(chunks):
                part = raw[number * cfg["chunk_raw_bytes"]:(number + 1) * cfg["chunk_raw_bytes"]]
                encoded = base64.b64encode(part).decode("ascii")
                require(len(encoded) <= cfg["chunk_base64_bytes"],
                        "Original-binding encoded chunk bound exhausted")
                emit("CHUNK", {"transfer_id": transfer, "member": member,
                               "index": number, "count": chunks, "base64": encoded})
            emit("COMPLETE", {**header, "status": "COMPLETE_ORIGINAL_BYTES"})
            files[member] = record
        except BaseException as error:
            errors.append({"member": member, **failure_record(error)})
    report = {"schema": cfg["schema"],
              "status": "BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED" if len(files) == 2 and not errors
                        else "PRESENT_ORIGINAL_BINDINGS_ONLY_NO_NATIVE_ACCEPTANCE",
              **source, "files": files, "missing_originals": missing, "export_errors": errors,
              "raw_original_bytes_read": total, "raw_frame_console_bytes": emitted,
              "caps": cfg, "native_raw_members_added": 0,
              "native_acceptance_claimed": False, "original_bytes_rewritten": 0,
              "missing_originals_synthesized": 0, "provider_requests": 0, "native_processes": 0}
    record = new_json(out / cfg["receipt"], report, out)
    emit("EXPORT", {"schema": cfg["schema"], "receipt": cfg["receipt"],
                    "record": record, "report": report})
    return report

def collect(spec):
    """Preserve the one current primary, exact compact/runtime and every available current original."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp/spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(),"Redirected output root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    require(not (out/spec["paths"]["binding"]).exists() and not (out/spec["paths"]["binding"]).is_symlink(),
            "Collection is single-use")
    files,unverified,errors,counts = {},{},[],None
    relocated,fallback = {"input":False,"child":False},[]
    def remaining():
        require(time.monotonic()-started < spec["limits"]["collection_wall_seconds"],"Collection deadline")
    try:
        events = sorted((out/"receipts").glob("request-event-*.json"))
        require(len(events) <= 64,"Unbounded current request event count")
        if events:
            observed,_,_ = read_json(events[-1],256*1024)
            names = ("current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers")
            require(observed["schema"] == "p196-prefix-nine-post-critical-recovery-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID") and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0,1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured new companion request counters")
            counts = {k:observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase":"small-request-counter",**failure_record(error)})
    try:
        exported = export_original_component_binding(spec,out)
        if exported["export_errors"]:
            errors.append({"phase":"current-binding-export","errors":exported["export_errors"]})
    except BaseException as error:
        errors.append({"phase":"current-binding-export",**failure_record(error)})
    for kind,current,selected in (("input","inputs_directory","input_output_directory"),
                                  ("child","child_work_directory","child_output_directory")):
        path,target = tmp/spec["paths"][current],out/spec["paths"][selected]
        if path.exists() or path.is_symlink():
            try:
                root_directory(str(path))
                require(not target.exists() and not target.is_symlink() and path.stat().st_dev == out.stat().st_dev,
                        "Unsafe original custody relocation")
                os.rename(path,target)
                relocated[kind] = True
            except BaseException as error:
                fallback.append(str(path))
                errors.append({"phase":kind+"-relocation",**failure_record(error)})
    total = 0
    try:
        for directory,dirs,names in os.walk(out,followlinks=False):
            remaining()
            for name in dirs:
                path = Path(directory)/name
                require(path.is_dir() and not path.is_symlink(),"Redirected evidence directory")
            for name in sorted(names):
                remaining()
                path = Path(directory)/name
                member = path.relative_to(out).as_posix()
                safe_relative(member)
                require(member != spec["paths"]["binding"]
                        and len(files)+len(unverified) < spec["limits"]["collection_file_limit"],
                        "Wrong self-binding presence or bounded file count")
                if member in (spec["paths"]["archive"],spec["paths"]["partial"]):
                    maximum = spec["limits"]["parent_max_archive_bytes"]
                elif member == spec["paths"]["compact_zip"]:
                    maximum = spec["compact320"]["whole_record"]["bytes"]
                elif member == spec["paths"]["runtime_zip"]:
                    maximum = spec["runtime"]["zip_max_bytes"]
                else:
                    maximum = spec["limits"]["nonarchive_bytes"]
                try:
                    record = file_record(path,maximum,tick=remaining)
                    total += record["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"],"Finite current custody byte cap exceeded")
                    files[member] = record
                except BaseException as error:
                    unverified[member] = {"classification":"UNVERIFIED_DIAGNOSTIC_BYTES",
                        "observed_bytes":path.lstat().st_size,"retained_in_output":True,"error":failure_record(error)}
    except BaseException as error:
        errors.append({"phase":"whole-output-inventory",**failure_record(error)})
    art = spec["parent"]["artifact"]
    verified = False
    if spec["paths"]["archive"] in files:
        rec = files[spec["paths"]["archive"]]
        verified = rec["bytes"] == art["bytes"] and rec["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase":"whole-current-critical-primary","message":"Wrong complete versus partial original custody"})
    compact = files.get(spec["paths"]["compact_zip"])
    compact_verified = compact is not None and compact == spec["compact320"]["whole_record"]
    if compact is not None and not compact_verified:
        errors.append({"phase":"retained-exact-compact","message":"Wrong exact compact320 bytes"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime is not None and runtime["sha256"] == spec["runtime"]["zip_sha256"] \
                       and 0 < runtime["bytes"] <= spec["runtime"]["zip_max_bytes"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"retained-runtime-archive","message":"Wrong exact approved local runtime ZIP"})
    for member,key in ((spec["paths"]["manifest"],"manifest_record"),
                       (spec["paths"]["primary_binding"],"primary_binding_record")):
        if member in files and files[member] != spec["retained_companion"][key]:
            errors.append({"phase":"parent-original","member":member,"message":"Wrong exact original member"})
    if spec["paths"]["current_primary_binding"] in files:
        if files[spec["paths"]["current_primary_binding"]] != spec["parent"]["primary_binding_record"]:
            errors.append({"phase":"current-critical-binding-original","message":"Wrong exact current critical binding bytes"})
    if spec["paths"]["retained385_primary_binding"] in files:
        if files[spec["paths"]["retained385_primary_binding"]] != spec["retained385"]["primary_binding_record"]:
            errors.append({"phase":"retained385-binding-original","message":"Wrong exact virtual385 binding bytes"})
    if spec["paths"]["retained382_primary_binding"] in files:
        if files[spec["paths"]["retained382_primary_binding"]] != spec["retained382"]["primary_binding_record"]:
            errors.append({"phase":"retained382-binding-original","message":"Wrong exact virtual382 binding bytes"})
    if spec["paths"]["retained378_primary_binding"] in files:
        if files[spec["paths"]["retained378_primary_binding"]] != spec["retained378"]["primary_binding_record"]:
            errors.append({"phase":"retained378-binding-original","message":"Wrong exact virtual378 binding bytes"})
    foundation_supplied = False
    copy_member = "receipts/foundation-copy.original.json"
    if copy_member in files:
        try:
            copy, _, copy_record = read_json(out/copy_member,spec["native_limits"]["foundation_copy_receipt_bytes"])
            require(copy["schema"] == spec["foundation"]["copy_receipt_schema"]
                    and copy["status"] == spec["foundation"]["copy_receipt_status"]
                    and copy["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(copy["run_id"]) == os.environ.get("GITHUB_RUN_ID") and copy["attempt"] == 1
                    and copy["copied_files"] == spec["foundation"]["context"]
                    and copy["foundation_authority"] == spec["foundation"]["authority_record"]
                    and copy["current_carrier_fully_authenticated"] is True
                    and copy["compact_fully_authenticated"] is True
                    and copy["current_native_prior_attempts"] == 0
                    and copy["current_parent_authority_record"] == spec["parent"]["root_parent_authority_record"]
                    and copy["retained_companion_record"] == spec["retained378_producer"]["whole_companion_record"]
                    and copy["retained_companion_virtual"] is True
                    and copy["retained385_virtual"] is True
                    and copy["retained385_primary_binding_record"] == spec["retained385"]["primary_binding_record"]
                    and copy["retained385_recovery_authority_record"] == spec["retained385"]["root_recovery_authority_record"]
                    and copy["retained382_virtual"] is True
                    and copy["retained382_primary_binding_record"] == spec["retained382"]["primary_binding_record"]
                    and copy["retained378_virtual"] is True
                    and copy["retained378_primary_binding_record"] == spec["retained378"]["primary_binding_record"],
                    "Wrong genuine current Foundation copy original")
            expected_record(files[copy_member],copy_record,"collected Foundation copy receipt")
            require(spec["paths"]["archive"] in files,"Whole current critical primary is not retained")
            expected_record(projected(copy["current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Current copy binds the one whole physical critical primary")
            current_input_copy = spec["paths"]["input_output_directory"]+"/"+spec["foundation"]["copy_receipt_input"]
            require(current_input_copy in files, "Current Foundation copy input receipt is not preserved")
            expected_record(files[current_input_copy],copy_record,"current input/custody copy receipt")
            for row in spec["compact320"]["foundation_members"].values():
                member = spec["paths"]["input_output_directory"]+"/"+row["input_path"]
                require(member in files,"Current Foundation input file is not preserved")
                expected_record(files[member],row["record"],"current Foundation input "+member)
            foundation_supplied = True
        except BaseException as error:
            errors.append({"phase":"current-Foundation-copy-custody",**failure_record(error)})
    result = {"schema":"p196-prefix-nine-post-critical-recovery-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"request_counts":counts,"request_counts_known":counts is not None,
        "current_critical_parent_artifact":art,"whole_current_critical_verified":verified,
        "whole_current_critical_member":spec["paths"]["archive"] if verified else None,
        "original_current_critical_binding":files.get(spec["paths"]["current_primary_binding"]),
        "observed_current_critical_validation":files.get("receipts/current-critical-parent-validation.json"),
        "retained385_artifact":spec["retained385"]["artifact"],
        "retained385_member":spec["current_parent_producer"]["whole_retained385_member"],
        "retained385_virtual":True,"retained385_disk_copies":0,
        "original_retained385_binding":files.get(spec["paths"]["retained385_primary_binding"]),
        "observed_retained385_validation":files.get("receipts/current385-parent-validation.json"),
        "retained382_artifact":spec["retained382"]["artifact"],
        "retained382_member":spec["retained385_producer"]["whole_retained382_member"],
        "retained382_virtual":True,"retained382_disk_copies":0,
        "original_retained382_binding":files.get(spec["paths"]["retained382_primary_binding"]),
        "observed_retained382_validation":files.get("receipts/current382-parent-validation.json"),
        "retained378_artifact":spec["retained378"]["artifact"],
        "retained378_member":spec["retained382_producer"]["whole_retained378_member"],
        "retained378_virtual":True,"retained378_disk_copies":0,
        "original_retained378_binding":files.get(spec["paths"]["retained378_primary_binding"]),
        "observed_retained378_validation":files.get("receipts/current378-parent-validation.json"),
        "retained_companion_artifact":spec["retained_companion"]["artifact"],
        "retained_companion_member":spec["retained378_producer"]["whole_companion_member"],
        "retained_companion_record":spec["retained378_producer"]["whole_companion_record"],
        "retained_companion_virtual":True,"retained_companion_disk_copies":0,
        "original_companion_manifest":files.get(spec["paths"]["manifest"]),
        "original_producer_primary_binding":files.get(spec["paths"]["primary_binding"]),
        "producer_primary_artifact":spec["retained_companion"]["primary_artifact"],
        "retained_compact320_verified":compact_verified,
        "retained_compact320_member":spec["paths"]["compact_zip"] if compact_verified else None,
        "retained_compact320_record":compact,
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_parent_validation":files.get("receipts/runtime-companion-validation.json"),
        "observed_compact_runtime_selection":files.get("receipts/compact320-foundation-runtime-view.json"),
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_foundation_copy_original":files.get("receipts/foundation-copy.original.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_prefix9_acceptance":files.get("child/evidence/prefix-nine-complete-closure-acceptance.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "foundation_input_objects_supplied":1 if foundation_supplied else 0,
        "foundation_input_files_supplied":2 if foundation_supplied else 0,
        "other_parent_project_objects_supplied":0,"old25_restoration":0,"old31_restoration":0,
        "accepted_dependency_native_runs":0,"historical_archive_endpoint_requests":0,
        "compact_disk_copies":1 if compact is not None else 0,"provider_requests_by_component":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("PREFIX9_CUSTODY "+json.dumps({"status":result["status"],"binding_record":record,
        "files":len(files),"unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current_critical_verified":verified,"exact_runtime_archive_verified":runtime_verified,
        "retained_compact320_verified":compact_verified,"request_counts":counts,
        "fallback_upload_paths":fallback,"native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial current custody; all available originals remain uploaded")

def main():
    spec,raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace,tmp,source,component,scope,scope_raw = source_preflight(spec,raw)
    if args == ["preflight"]:
        print("PREFIX9_SOURCE "+json.dumps({"status":source["status"],
            "source_commit":source["source_commit"],"selected_files":len(source["source_records"]),
            "new_source_compiles":10,"same_object_replays":10,"full_audits":10,"full_endpoints":27,
            "explicit_arguments":175,"planned_foundation_objects":1,"restored_project_objects":0,"Foundation_restoration":0,
            "old31_restoration":0,"provider_requests":0},sort_keys=True),flush=True)
        return 0
    host = PrefixNineRuntimeHost(spec,raw,workspace,tmp,source,component,scope,scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("PREFIX9_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"PREFIX9 closure host failed; whole current primary and all present originals are preserved")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
