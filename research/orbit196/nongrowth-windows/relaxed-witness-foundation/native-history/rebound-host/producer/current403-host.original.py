#!/usr/bin/env python3
"""One future full28 carrier; preserve accepted395 and compile only the repaired actual196 full5 wrapper."""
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
SPEC_GIT = "96bb08b38b059c9d605946ce5e5dfeffbe0d7645"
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "last1_custody_transport")
r95 = verified_module(HERE/"helpers/exact_r95.py", RUNTIME_HELPER, "last1_exact_runtime")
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


def byte_context(value):
    require(type(value) is dict, "Context map must be an object")
    return {name:native_pin(row) for name,row in value.items()}


def load_spec():
    spec, raw, record = read_json(HERE/"host-spec.json",8*1024*1024)
    require(record["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-actual196-last1-after-full28-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm",
            "Wrong exact last1 host specification")
    require(spec["state"] in ("INACTIVE_SOURCE_ONLY_FUTURE_FULL28_AND_LAST1_COMPONENT_UNBOUND",
                             "ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"),
            "Unknown inactive or bound last1 source state")
    c = spec["counts"]
    require({key:c[key] for key in c if key != "direct_input_files"} == {
            "new_modules":1,"full_endpoints":1,"explicit_arguments":5,"native_stages":3,
            "compiler_observations":2,"success_native_originals":31,
            "retained_parent_objects":3,"retained_parent_context_files":8,
            "initial_objects":3,"initial_context_files":10,"final_objects":4,"final_context_files":11,
            "accepted_dependency_native_runs":0,"full28_target_objects_installed":0,
            "older_archive_extractions":0,"current_carrier_requests":1,"historical_endpoint_requests":0},
            "Only the repaired actual196 full5 wrapper belongs to this continuation")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"] == {"attempts":4,"wall_seconds":231,"cpu_seconds":157}
            and spec["runtime"]["manifest_sha256"] ==
                "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime_archive_record"] == {
                "bytes":563141676,"computed_git_blob":"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68",
                "sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
            "Exact R95 or ancestry cumulative4/231/157 differs")
    limits = spec["limits"]
    require(limits["parent_max_archive_bytes"] == limits["parent_expanded_bytes"] == 5368709120
            and limits["parent_regular_files"] == limits["parent_zip_entries"] == 4096
            and limits["selected_parent_snapshot_bytes"] == 134217728
            and limits["runtime_total_file_bytes"] == 8589934592
            and limits["prepare_wall_seconds"] == 1800 and limits["overall_host_wall_seconds"] == 3300
            and limits["download_wall_seconds"] == 600 and limits["collection_wall_seconds"] == 300
            and limits["collection_absolute_ceiling_bytes"] == 6442450944
            and limits["collection_file_limit"] == 4096
            and limits["minimum_free_bytes_before_intake"] == 17179869184,
            "Changed finite last1 current-carrier custody ceiling")
    producer = spec["producer"]
    require(producer["host"]["computed_git_blob"] == "370b1217e3700efbd092e22e9d20400907122165"
            and producer["spec"]["computed_git_blob"] == "8c8e9c1559b234d56fe4bebdcef3ac72221f2968"
            and producer["source_records"][producer["workflow"]["inactive_path"]]["computed_git_blob"] ==
                "f5350f5f923f00c4ad9d61b28b7c0aeb9a3f4cb7"
            and len(producer["source_records"]) == producer["selected_source_files"] == 27
            and producer["source_snapshot_mode"] == "FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"
            and producer["preserved_context_prefix"] == "parent395/context-original/"
            and producer["current_runtime_member"] == "runtime-cache/exact-r95.zip"
            and producer["preserved_original_stage03_member"] ==
                "parent395/child/evidence/stage-results/03-audit.json"
            and producer["full28_native_admission_required"] is False
            and producer["full28_native_costs_transferred"] is False,
            "Wrong literal full28 producer or preserved accepted395 route")
    a = spec["accepted395"]
    require(a["adoption_record"]["computed_git_blob"] == "b6ef1562475604b15296a2a87ff3b8bedb1c5e94"
            and a["root_prefix_record"]["computed_git_blob"] == "2ba3a2ccce435217f9ee0adb9286c77a28b735ab"
            and a["peer_record"]["computed_git_blob"] == "af23922a20851fa47e3fa306f581cc97a9296c45"
            and a["stage03_record"]["computed_git_blob"] == "12a0f751bd60210c800c74a6bd5bb51a3fc20384"
            and len(a["context"]) == a["accepted_files"] == 8 and a["accepted_objects"] == 3
            and sum(name.endswith(".olean") for name in a["context"]) == 3
            and all(value is None for value in spec["future"].values()),
            "Accepted395 authority or future execution placeholders differ")
    require(len(spec["source_files"]) == spec["source_file_count"] <= 128
            and len({r["path"] for r in spec["source_files"]}) == spec["source_file_count"]
            and spec["source_preflight_count"] == spec["source_file_count"]+3,
            "Incomplete selected source closure")
    return spec, raw


def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1"
            and spec["root_authority_source_pending"] is False
            and spec["component_source_files_pending"] is False,
            "Inactive: future whole full28 and final last1 source must be bound")
    p, c = spec["parent"],spec["component"]
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and type(art["id"]) is int and art["id"] > 0
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"]),
            "Unbound genuine future full28 current artifact")
    require(all(type(p[k]) is str and re.fullmatch("[0-9a-f]{40}",p[k])
                for k in ("source_commit","base_commit"))
            and all(type(p[k]) is int and p[k] > 0 for k in ("run_id","job_id"))
            and p["attempt"] == 1 and p["terminal_conclusion"] in ("success","failure")
            and type(p["artifact_name"]) is str and p["artifact_name"]
            and p["archive_prefix"] == spec["producer"]["archive_prefix"]
            and type(p["payload_files"]) is int and p["payload_files"] > 0
            and p["regular_files"] == p["payload_files"]+1
            and p["regular_files"] <= spec["limits"]["parent_regular_files"],
            "Future original full28 execution or complete inventory is unbound")
    for key in ("primary_binding_record","activation_record","runtime_authority_record"):
        complete_record(p[key],"future full28 "+key)
    require(p["archive_body_held"] is False and p["binding_body_held"] is False
            and p["native_acceptance_required"] is False,
            "Current399 transport admission must not install high/ray objects as last1 dependencies")
    require(c["class_name"] == "Actual196LastOne" and c["module_file"] == "actual196_last1.py"
            and c["binding_schema"] == "p196-actual196-last1-after395-run-binding-v1"
            and c["active_state"] == "ROOT_BOUND_AUTHENTICATED_ACCEPTED395_FOR_ACTUAL196_LAST_ONE"
            and c["supplier_mode"] == "RESTORE_THREE_ACCEPTED395_OBJECTS_BUILD_ACTUAL196_ONLY"
            and spec["paths"]["child_work_directory"] == "p196-actual196-last1-after395"
            and spec["counts"]["direct_input_files"] == 13,
            "Only the fixed repaired actual196 last1 direct interface is permitted")
    for key in ("controller","scope","inactive_binding","api_record","native_source_review_record"):
        complete_record(c[key],"exact last1 "+key)
    require(c["source_selection_status"] == "EXACT_REPAIRED_ACTUAL196_LAST1_COMPONENT_BOUND",
            "Final last1 source selection is not bound")
    budget = spec["output_budget"]
    require(budget["state"] == "BOUND_FROM_GENUINE_FUTURE_FULL28_ARCHIVE_SIZE"
            and budget["whole_parent_archive_bytes"] == art["bytes"]
            and budget["runtime_zip_bytes"] == spec["runtime_archive_record"]["bytes"]
            and budget["runtime_zip_copy_count"] == 1 and budget["accepted_context_copy_count"] == 2
            and budget["accepted_context_bytes"] == sum(r["bytes"] for r in spec["accepted395"]["context"].values())
            and budget["original_context_custody_bytes"] == 16559406
            and budget["new_fixed_source_audit_bytes"] == 4457
            and budget["current399_context_custody_bytes"] == spec["current399_context_custody"]["context_bytes"] == 15231996
            and budget["current399_context_copy_count"] == 1
            and budget["selected_parent_metadata_reserve_bytes"] == spec["limits"]["selected_parent_snapshot_bytes"]
            and budget["native_current_evidence_reserve_bytes"] == 268435456
            and type(budget["source_closure_bytes"]) is int and budget["source_closure_bytes"] > 0,
            "Output planning must use genuine current archive size and exact retained inputs")
    derived = (art["bytes"] + budget["runtime_zip_bytes"] + budget["original_context_custody_bytes"]
               + 2*budget["accepted_context_bytes"] + budget["new_fixed_source_audit_bytes"]
               + budget["selected_parent_metadata_reserve_bytes"] + budget["native_current_evidence_reserve_bytes"]
               + budget["source_closure_bytes"] + budget["current399_context_custody_bytes"])
    require(budget["derived_minimum_output_bytes"] == derived
            and type(budget["selected_collection_bound_bytes"]) is int
            and derived <= budget["selected_collection_bound_bytes"] ==
                spec["limits"]["collection_total_bytes"] <= spec["limits"]["collection_absolute_ceiling_bytes"]
            and budget["absolute_collection_ceiling_bytes"] == spec["limits"]["collection_absolute_ceiling_bytes"],
            "A fresh finite output bound must be selected before intake; old4GiB is not inherited")

def validate_completed395_authorities(spec, workspace):
    a = spec["accepted395"]
    values, originals = {}, {}
    for role in ("handoff","adoption","root_prefix","peer","stage03"):
        record, raw = file_record(workspace/safe_relative(a[role+"_file"]),
                                   spec["limits"]["root_authority_bytes"],True)
        expected_record(record,a[role+"_record"],"Existing accepted395 "+role)
        originals[role] = raw
        values[role] = original_json(raw,"existing accepted395 "+role)
    hand, root, peer, adoption, stage = (values[k] for k in ("handoff","root_prefix","peer","adoption","stage03"))
    require(hand["schema"] == "p196-root179-actual196-last1-after395-handoff-v1"
            and hand["status"] == "ONE_REPAIRED_FULL5_ENDPOINT_SELECTED_UNCOMPILED"
            and hand["accepted395_authority"]["body"].encode("utf-8") == originals["adoption"]
            and hand["original_stage03"]["body"].encode("utf-8") == originals["stage03"]
            and projected(hand["accepted395_authority"]["record"]) == a["adoption_record"]
            and projected(hand["original_stage03"]["record"]) == a["stage03_record"],
            "Literal last1 handoff does not retain the exact accepted395 originals")
    require(adoption["schema"] == "p196-root179-actual395-final-root-adoption-v1"
            and adoption["status"] == "ROOT_AND_PEER_ADMITTED_GENERIC_TRIPLE_ONLY"
            and projected(adoption["root_partial_admission"]) == a["root_prefix_record"]
            and projected(adoption["independent_review"]) == a["peer_record"]
            and projected(adoption["original_stage03_record"]) == a["stage03_record"]
            and root["execution"] == peer["execution"] == adoption["execution"]
            and root["accepted_module"] == peer["accepted_module"] == adoption["module"]
            and root["full_component_admission"] is False and peer["full_component_admission"] is False,
            "Completed generic prefix is distinct from the failed wrapper and full batch")
    for value in (hand,root,peer,adoption):
        require(byte_context(value["accepted_context"]) == byte_context(a["context"])
                and value.get("accepted_files",value.get("accepted_context_files")) == 8
                and value.get("accepted_objects",value.get("accepted_context_objects")) == 3,
                "The accepted395 source/object/audit projection must remain exactly eight files")
    require(root["cumulative_conservative_debit"] == peer["cumulative_conservative_debit"] ==
                adoption["cumulative_conservative_debit"] == spec["native_prior_debits"]
            and hand["prior_native_costs"] == spec["native_prior_debits"]
            and hand["native_group_caps"] == spec["native_group_caps"]
            and hand["full28_native_costs_included"] is False,
            "Only the ancestry4/231/157 debit belongs to the last1 cohort")
    require(stage["schema"] == "p196-original18-native-stage-v1" and stage["status"] == "PASS"
            and stage["kind"] == "audit" and stage["module"] == adoption["module"]
            and stage["context_before"] == stage["context_after"] and stage["error"] is None,
            "Accepted395 final original epoch is not an unchanged completed audit")
    original = byte_context(stage["context_after"])
    accepted = byte_context(a["context"])
    excluded = set(a["excluded_uncompiled_paths"])
    require(len(original) == 10 and set(original) == set(accepted)|excluded
            and len(excluded) == 2 and all(original[name] == row for name,row in accepted.items())
            and "P196/Direct196Nongrowth/Actual196NineColumnImageExclusion.olean" not in original
            and set(adoption["excluded_uncompiled_paths"]) == excluded
            and set(hand["excluded_uncompiled_original_paths"]) == excluded,
            "Only the two uncompiled wrapper texts may be omitted from the raw ten-file epoch")
    require(hand["source"]["record"]["computed_git_blob"] == "4dc4fec98b0b7776a426afaec55d3047883ed44a"
            and hand["audit"]["record"]["computed_git_blob"] == "7bce6088a565365d6685945c2973455cf070bc16"
            and hand["counts"]["fresh_modules"] == 1 and hand["counts"]["new_full_endpoints"] == 1
            and hand["counts"]["explicit_arguments"] == 5 and hand["counts"]["native_stages"] == 3,
            "Only repaired actual196 full5 and its unchanged imported audit are selected")
    return values, originals


def admitted_original_epoch(value):
    require(type(value) is dict and len(value) == 8,"Current399 original epoch must contain eight files")
    result = {}
    fields = {"bytes","ctime_ns","device","git_blob","inode","links","mode","mtime_ns","sha256","size"}
    for name,row in value.items():
        safe_relative(name)
        require(type(row) is dict and set(row) == fields,"Incomplete admitted current399 fingerprint")
        restored = dict(row)
        for key in fields-{"git_blob","sha256"}:
            item = row[key]
            if type(item) is dict:
                require(set(item) == {"$p196_json_number","source"}
                        and item["$p196_json_number"] == "unsafe-integer"
                        and type(item["source"]) is str
                        and re.fullmatch("[0-9]{1,32}",item["source"]),
                        "Only lossless original integer epoch tags may be restored")
                item = int(item["source"])
            require(type(item) is int and item >= 0,"Original epoch counter must be an exact nonnegative integer")
            restored[key] = item
        require(restored["size"] == restored["bytes"] and restored["links"] == 1,
                "Admitted original fingerprint shape differs")
        complete_record(projected(restored),"Current399 admitted epoch "+name)
        result[name] = restored
    return result


def validate_runtime_authority(spec, raw, workspace):
    p,producer,custody = spec["parent"],spec["producer"],spec["current399_context_custody"]
    a = original_json(raw,"genuine Root final399 adoption")
    require(a["schema"] == p["authority_schema"] == "p196-root179-actual399-final-adoption-v1"
            and a["status"] == p["authority_status"] == "ROOT_AND_INDEPENDENT_ADMITTED_HIGH_RAY28"
            and identity(raw) == p["runtime_authority_record"] == custody["root_record"]
            and custody["root_record"]["computed_git_blob"] == "013d2e9b0ca67af8319e961f829375a7b59cd75c",
            "Only the complete genuine final399 Root adoption supplies current custody authority")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")}
    execution["terminal_outcome"] = "SUCCESS"
    require(p["terminal_conclusion"] == "success" and a["execution"] == execution
            and a["current_output_artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and a["current_complete_binding_record"] == p["primary_binding_record"]
            and a["current_output_archive_requests"] == 0 and a["current_output_archive_body_held"] is False
            and a["prior_native_costs"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
            and a["ancestry395_costs_unchanged"] == spec["native_prior_debits"]
            and a["native_processes_by_adoption"] == 0 and a["proof_reruns"] == 0,
            "Current399 transport identity or separate ancestry/full28 cost roles differ")
    rows = custody["authority_files"]
    roles = {"root","peer","root_mathematical","host_boundary","original_acceptance","original_final_stage",
             "terminal_jobs","terminal_run","artifact_metadata","activation"}
    require(len(rows) == 10 and {r["role"] for r in rows} == roles
            and len({r["path"] for r in rows}) == 10,"Incomplete current399 authority source closure")
    values,originals,records = {},{},{}
    for row in rows:
        record,body = file_record(workspace/safe_relative(row["path"]),spec["limits"]["root_authority_bytes"],True)
        expected_record(record,row["record"],"Genuine current399 authority "+row["role"])
        values[row["role"]] = original_json(body,"current399 authority "+row["role"])
        originals[row["role"]],records[row["role"]] = body,record
    require(originals["root"] == raw,"Current399 Root authority bytes differ between source roles")
    for role,root_key,spec_key in (
            ("peer","independent_review","peer_record"),
            ("root_mathematical","root_review","root_mathematical_record"),
            ("host_boundary","outer_review","host_boundary_record"),
            ("original_acceptance","original_acceptance_record","original_acceptance_record"),
            ("original_final_stage","original_final_stage_record","original_final_stage_record")):
        require(records[role] == projected(a[root_key]) == custody[spec_key],
                "Root399 literal original/authority join differs: "+role)
    peer,host,stage,acceptance = (values[k] for k in
                                 ("peer","host_boundary","original_final_stage","original_acceptance"))
    require(peer["schema"] == "p196-actual399-high-ray28-independent-admission-review-v1"
            and peer["status"] == "INDEPENDENT1443_PASS_TWO_MODULES_TWO_FULL14_ENDPOINTS_ADMITTED_ROOT_FINAL_ADOPTION_PENDING"
            and peer["failed_count"] == 0 and peer["execution"] == a["execution"]
            and projected(peer["Root_review"]) == records["root_mathematical"]
            and peer["current_output_artifact"] == a["current_output_artifact"]
            and peer["current_complete_binding_record"] == p["primary_binding_record"],
            "Existing independent399 admission is not the selected source/objects/current carrier")
    require(host["schema"] == "p196-foundation-high-ray28-current395-actual-host-review-v1"
            and host["status"] == "MATCHED_CURRENT_HIGH_RAY28_OUTER_ORIGINALS_PENDING_NATIVE_AND_PEER_ADMISSION"
            and host["execution"] == execution and host["complete_custody"] is True
            and host["native_verifier_ready"] is True
            and host["current_primary_artifact"] == a["current_output_artifact"]
            and host["current_complete_binding_record"] == p["primary_binding_record"]
            and host["selected"]["host_source"] == producer["host"]
            and host["selected"]["host_spec"] == producer["spec"]
            and host["selected"]["host_workflow"] == producer["source_records"][producer["workflow"]["inactive_path"]],
            "Existing399 host boundary and literal writer do not match")
    marker = original_json(host["custody_marker"]["raw"].encode("utf-8"),"original399 custody marker")
    expected_record(identity(host["custody_marker"]["raw"].encode("utf-8")),
                    projected(host["custody_marker"]["record"]),"Original399 custody marker bytes")
    require(marker == host["custody_marker"]["value"]
            and marker["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and marker["binding_record"] == p["primary_binding_record"]
            and marker["files"] == p["payload_files"] and p["regular_files"] == marker["files"]+1
            and marker["custody_errors"] == marker["unverified_files"] == 0
            and marker["fallback_upload_paths"] == []
            and marker["whole_current395_verified"] is True and marker["exact_runtime_archive_verified"] is True
            and marker["request_counts"] == {"current_job_metadata_requests":1,
                "parent_archive_endpoint_requests":1,"parent_storage_transfers":1},
            "Recorded399 complete inventory or request-custody observations differ")
    require(byte_context(a["accepted_context"]) == byte_context(peer["accepted_context"]) ==
                byte_context(custody["context"])
            and a["accepted_context_files"] == peer["accepted_context_files"] == custody["context_files"] == 8
            and a["accepted_context_objects"] == peer["accepted_context_objects"] == custody["context_objects"] == 3
            and sum(name.endswith(".olean") for name in custody["context"]) == 3
            and custody["context_bytes"] == sum(r["bytes"] for r in custody["context"].values()) == 15231996
            and custody["source_prefix"] == "child/context/"
            and custody["output_prefix"] == "parent399/context-original/"
            and custody["native_objects_installed_into_last1"] == 0
            and custody["full28_costs_charged_to_ancestry"] is False,
            "The separately retained high/ray context must be exactly eight custody-only files")
    epoch = admitted_original_epoch(a["complete_original_final_epoch"])
    require(epoch == admitted_original_epoch(peer["original_final_context_epoch"])
            and stage["schema"] == "p196-original18-native-stage-v1"
            and stage["status"] == "PASS" and stage["kind"] == "audit" and stage["error"] is None
            and stage["context_before"] == stage["context_after"] == epoch
            and acceptance["schema"] == "p196-foundation-high-ray28-scoped-acceptance-v1"
            and acceptance["status"] == "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED"
            and acceptance["final_context_records"] == epoch
            and acceptance["final_context_objects"] == 3 and acceptance["final_context_files"] == 8
            and acceptance["fresh_module_count"] == acceptance["fresh_full_endpoint_count"] == 2
            and acceptance["fresh_explicit_arguments"] == 28
            and byte_context(epoch) == byte_context(custody["context"]),
            "Complete original399 final epoch and acceptance must retain their exact source/object identities")
    for key in ("source_commit","base_commit","run_id","job_id","attempt"):
        require(acceptance[key] == p[key],"Original399 acceptance execution differs: "+key)
    jobs,run,metadata,activation = (values[k] for k in ("terminal_jobs","terminal_run","artifact_metadata","activation"))
    require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1
            and jobs["jobs"][0]["id"] == p["job_id"] and jobs["jobs"][0]["run_id"] == p["run_id"]
            and jobs["jobs"][0]["head_sha"] == p["source_commit"]
            and jobs["jobs"][0]["status"] == "completed" and jobs["jobs"][0]["conclusion"] == "success"
            and jobs["jobs"][0]["name"] == producer["workflow"]["job_name"]
            and jobs["jobs"][0]["workflow_name"] == producer["workflow"]["name"]
            and run["id"] == p["run_id"] and run["head_sha"] == p["source_commit"] and run["run_attempt"] == p["attempt"]
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["name"] == producer["workflow"]["name"],
            "Original399 terminal execution metadata does not select this current carrier")
    require(metadata["total_count"] == 1 and len(metadata["artifacts"]) == 1,
            "Original399 artifact inventory must select its sole current primary")
    art = metadata["artifacts"][0]
    require(art["id"] == p["artifact"]["id"] and art["name"] == p["artifact_name"]
            and art["size_in_bytes"] == p["artifact"]["bytes"]
            and art["digest"] == "sha256:"+p["artifact"]["sha256"] and art["expired"] is False
            and art["workflow_run"]["id"] == p["run_id"] and art["workflow_run"]["head_sha"] == p["source_commit"]
            and records["activation"] == p["activation_record"]
            and activation["base_commit"] == p["base_commit"]
            and activation["controller_git_blob"] == producer["host"]["computed_git_blob"]
            and activation["spec_git_blob"] == producer["spec"]["computed_git_blob"]
            and activation["workflow_git_blob"] ==
                producer["source_records"][producer["workflow"]["inactive_path"]]["computed_git_blob"]
            and activation["parent_artifact_id"] == producer["old_parent_artifact"]["id"],
            "Original399 artifact or activation fields differ from the selected immutable producer")
    return a


def source_preflight(spec, raw):
    require_parent(spec)
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong exact last1 host directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"], "Parent/current source conflation")
    activation,_,activation_record = read_json(workspace/safe_relative(w["activation_path"]),65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-actual196-last1-after-full28-activation-v1"
            and activation["state"] == "ROOT_BOUND_FULL28_CARRIER_FOR_ACTUAL196_LAST1",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound current clean base, review or first-intake clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong exact actual activation")
    own,own_raw = file_record(HERE/"last1_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected host")
    ast.parse(own_raw.decode("utf-8"),filename="last1_host.py")
    wr,inactive = file_record(workspace/safe_relative(w["inactive_path"]),256*1024,True)
    ar,active = file_record(workspace/safe_relative(w["active_path"]),256*1024,True)
    require(wr == ar and active == inactive and wr["computed_git_blob"] == activation["workflow_git_blob"],
            "Active workflow differs from reviewed bytes")
    require(h.git(workspace,["rev-list","--parents","-n","1","HEAD"]).decode().strip().split() ==
            [source["source_commit"],activation["base_commit"]],"Wrong exact clean base")
    delta = h.git(workspace,["diff","--name-status","-z",
                  activation["base_commit"],source["source_commit"]]).decode().split("\0")
    require(delta[-1] == "" and len(delta) == 5
            and {delta[j+1]:delta[j] for j in (0,2)} ==
                {w["active_path"]:"A",w["activation_path"]:"M"},"Only two activation paths may change")
    require(h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b"",
            "Dirty selected checkout")
    inactive_value = dict(activation)
    inactive_value.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,
                          root_host_review=None,fresh_carrier_clearance=None)
    require(json.loads(h.git(workspace,["show",
                activation["base_commit"]+":"+w["activation_path"]])) == inactive_value,
            "Clean base lacks exact inactive activation")
    records = {w["controller_path"]:own,w["spec_path"]:identity(raw),w["inactive_path"]:wr}
    for row in spec["source_files"]:
        relative = safe_relative(row["path"])
        record,body = file_record(workspace/relative,16*1024*1024,True)
        expected_record(record,projected(row),row["path"])
        require(row["path"] not in records,"Overlapping source role")
        if relative.suffix == ".py":
            ast.parse(body.decode("utf-8"),filename=str(relative))
        records[row["path"]] = record
    require(len(records) == spec["source_preflight_count"],"Incomplete exact source closure")
    require(spec["output_budget"]["source_closure_bytes"] == sum(row["bytes"] for row in records.values()),
            "The bound output plan must include the exact complete source snapshot bytes")
    for name,record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+name])),
                        record,"clean-base original "+name)
    p = spec["parent"]
    require(p["runtime_authority_file"] in records,"Missing future full28 Root custody authority")
    authority_record,authority_raw = file_record(workspace/safe_relative(p["runtime_authority_file"]),
                                                 spec["limits"]["root_authority_bytes"],True)
    expected_record(authority_record,p["runtime_authority_record"],"Future full28 custody-only authority")
    authority = validate_runtime_authority(spec,authority_raw,workspace)
    accepted_values,accepted_originals = validate_completed395_authorities(spec,workspace)
    producer_record,producer_raw = file_record(HERE/"producer/full28-spec.original.json",
                                               spec["producer"]["spec"]["bytes"],True)
    expected_record(producer_record,spec["producer"]["spec"],"Literal frozen full28 producer spec")
    producer_spec = original_json(producer_raw,"literal frozen full28 producer specification")
    expected_sources = {row["path"]:projected(row) for row in producer_spec["source_files"]}
    expected_sources.update({producer_spec["workflow"]["controller_path"]:spec["producer"]["host"],
                             producer_spec["workflow"]["spec_path"]:spec["producer"]["spec"],
                             producer_spec["workflow"]["inactive_path"]:
                                spec["producer"]["source_records"][producer_spec["workflow"]["inactive_path"]]})
    require(expected_sources == spec["producer"]["source_records"]
            and producer_spec["workflow"] == spec["producer"]["workflow"]
            and producer_spec["paths"]["output_directory"]+"/" == p["archive_prefix"]
            and producer_spec["runtime"] == spec["runtime"]
            and producer_spec["counts"] == spec["producer"]["selected_scope"]
            and producer_spec["parent"]["runtime_authority_record"] ==
                spec["producer"]["old_parent_runtime_authority_record"]
            and producer_spec["parent_context_custody"]["output_prefix"] ==
                spec["producer"]["preserved_context_prefix"],
            "Frozen full28 writer source map or accepted395 preservation route changed")
    cfg = spec["component"]
    require(cfg["native_source_review_file"] in records and cfg["api_file"] in records,
            "Missing exact last1 source-authority or API file")
    review,_,review_record = read_json(workspace/safe_relative(cfg["native_source_review_file"]),
                                       spec["limits"]["root_authority_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"Last1 literal native source review")
    require(review["schema"] == cfg["native_source_review_schema"]
            and review["status"] == cfg["native_source_review_status"]
            and {key:projected(review["selected"][key]) for key in ("controller","scope","inactive")} ==
                {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]},
            "Wrong literal last1 native source selection")
    api,_,api_record = read_json(workspace/safe_relative(cfg["api_file"]),2*1024*1024)
    expected_record(api_record,cfg["api_record"],"Last1 exact native API")
    require(api["schema"] == "p196-actual196-last1-after395-native-api-v1"
            and api["status"] == "SOURCE_ONLY_COMPLETE_COMPONENT_CURRENT_EXECUTION_UNBOUND"
            and api["class_name"] == cfg["class_name"] and api["controller_file"] == cfg["module_file"]
            and {key:projected(api["selected"][key]) for key in ("controller","scope","inactive")} ==
                {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]}
            and api["binding"]["keys"] == cfg["binding_keys"]
            and api["counts"] == cfg["native_counts"]
            and api["output"]["native_success_count"] == 31
            and api["output"]["host_separate_export"] == spec["host_binding_export"]
            and api["host_input_validation"] == spec["host_input_validation_contract"]
            and api["direct_input_paths"] == cfg["direct_input_paths"],
            "Wrong literal last1 native API boundary")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                 cfg["controller"],"literal_actual196_last1")
    scope,scope_raw = component.load_spec()
    expected_record(identity(scope_raw),cfg["scope"],"Exact last1 native scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["native_group_caps"] == spec["native_group_caps"]
            and scope["prior_native_costs"] == spec["native_prior_debits"]
            and scope["counts"] == cfg["native_counts"]
            and scope["paths"]["work_directory"] == spec["paths"]["child_work_directory"]
            and len(scope["targets"]) == 1 and scope["infrastructure"] == []
            and [[x["explicit_arguments"] for x in row["full_statements"]] for row in scope["targets"]] == [[5]],
            "Last1 full5 scope, accepted context or cumulative ancestry budget changed")
    require(byte_context(scope["parent395"]["accepted_context"]) == byte_context(spec["accepted395"]["context"])
            and scope["parent395"]["execution"] == accepted_values["adoption"]["execution"]
            and scope["parent395"]["future_physical_carrier_equality_to_historical395"] is False
            and scope["direct_input_paths"] == cfg["direct_input_paths"]
            and scope["host_input_validation_contract"] == spec["host_input_validation_contract"]
            and scope["retry_history395"]["cumulative_charge"] == spec["native_prior_debits"]
            and scope["full28_native_costs_included"] is False,
            "Last1 direct input must restore exactly the admitted395 context with separate current carrier custody")
    for key,role in (("root_adoption_record","adoption"),("root_prefix_record","root_prefix"),
                     ("independent_review_record","peer"),("original_stage03_record","stage03")):
        require(native_pin(scope["parent395"][key]) == native_pin(spec["accepted395"][role+"_record"]),
                "Last1 native and outer accepted395 authority differs: "+role)
    target = scope["targets"][0]
    hand = accepted_values["handoff"]
    require(target["module"] == hand["module"]
            and native_pin(target["source"]) == native_pin(hand["source"]["record"])
            and native_pin(target["audit"]) == native_pin(hand["audit"]["record"])
            and target["full_statements"] == hand["targets"][0]["full_statements"]
            and target["imports"] == ["P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"],
            "Selected last1 source, full imported caller or mathematical signature differs")
    selected_texts = {target["source"]["path"]:native_pin(target["source"]),
                      target["audit"]["path"]:native_pin(target["audit"])}
    require(selected_texts == {row["component_path"]:native_pin(row["record"])
                              for row in cfg["source_input_map"]} and len(selected_texts) == 2,
            "Only the two selected repaired-wrapper source/audit texts are installed")
    for relative,record in selected_texts.items():
        path = cfg["directory"]+"/"+relative
        require(path in records,"Missing exact repaired-wrapper source or audit")
        expected_record(records[path],projected(record),path)
    for row in scope["helpers"]+scope["authority_files"]:
        path = cfg["directory"]+"/"+row["path"]
        require(path in records,"Missing exact component helper or historical authority")
        expected_record(records[path],projected(row["record"]),path)
    require(scope["output_contract"]["success_raw_members"] == 31
            and len(scope["output_contract"]["native_stage_prefixes"]) == 3,
            "Last1 exact31 output contract differs")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-actual196-last1-after-full28-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,activation_record=activation_record,
                  provider_requests_before_source_gate=0,planned_accepted_context_objects=3,
                  restored_project_objects=0,full28_target_objects_installed=0,
                  accepted_dependency_native_runs=0,historical_archive_extractions=0)
    return workspace,tmp,source,component,scope,scope_raw,authority,accepted_values,accepted_originals


class Actual196LastOneAfterFull28Host(h.RemainingFourHost):
    """One whole current full28 carrier; restore accepted395 and build only repaired actual196 full5."""
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw,authority,accepted_values,accepted_originals):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g = component,scope,scope_raw,component.g
        self.authority = authority
        self.accepted_values,self.accepted_originals = accepted_values,accepted_originals
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parentFull28","parent399","metadata","receipts","source","runtime-cache","input-staging"):
            (self.out/name).mkdir(mode=0o700)
        self.inputs = tmp/spec["paths"]["inputs_directory"]
        self.runtime = tmp/spec["paths"]["runtime_directory"]
        require(not self.inputs.exists() and not self.inputs.is_symlink()
                and not self.runtime.exists() and not self.runtime.is_symlink(),
                "Owned direct input or runtime already exists")
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.current_primary_binding_record = None
        self.current_parent_authenticated = False
        self.runtime_archive_record = None
        self.runtime_materialization_record = None
        self.original395_context_records = {}
        self.completed395_custody = None
        self.current399_context_records = {}
        self.completed399_custody = None
        self.current399_custody_record = None
        self.host_input_validation_record = None
        self.parent_validation_record = None
        self.input_manifest = {}
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_LAST1_ACCEPTANCE"
        _,producer_raw = file_record(HERE/"producer/full28-spec.original.json",
                                      spec["producer"]["spec"]["bytes"],True)
        expected_record(identity(producer_raw),spec["producer"]["spec"],"Literal parent writer")
        self.producer_spec = original_json(producer_raw,"literal parent writer")
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,expected in source["source_records"].items():
            actual,body = file_record(workspace/safe_relative(relative),expected["bytes"],True)
            expected_record(actual,expected,relative)
            new_bytes(self.out/"source"/relative.replace("/","__"),body,self.out,readonly=True)
        self.event("EXACT_SOURCE_ACCEPTED395_AND_FUTURE_FULL28_CUSTODY_BOUND_BEFORE_ANY_REQUEST")

    def remaining(self):
        elapsed = time.monotonic()-self.started
        left = self.spec["limits"]["overall_host_wall_seconds"]-elapsed
        if not self.native_phase:
            left = min(left,self.spec["limits"]["prepare_wall_seconds"]-elapsed)
        require(left > 0,"Last1 host finite wall budget exhausted")
        return left

    def event(self,state,**extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-actual196-last1-after-full28-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
             "accepted_dependency_native_runs":0,**extra},self.out)

    def read_parent_original(self,member,files):
        record,raw = file_record(self.out/"parentFull28"/safe_relative(member),
                                 self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
        expected_record(record,projected(files[member]),"Preserved full28 original "+member)
        return original_json(raw,member),raw


    def authenticate_current_full28(self,path):
        p,producer = self.spec["parent"],self.spec["producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                       self.spec["limits"]["parent_expanded_bytes"])
            require(len(members) == p["regular_files"] and prefix+"artifact-bindings.json" in members,
                    "Future full28 original inventory count or primary binding differs")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],p["primary_binding_record"])
            b = original_json(raw,"genuine full28 complete primary binding")
            require(b["schema"] == producer["collector_schema"] and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"]
                    and str(b["run_id"]) == str(p["run_id"]) and str(b["attempt"]) == str(p["attempt"])
                    and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Full28 whole inventory is incomplete or substitutes native admission")
            require(b["current395_parent_artifact"] == producer["old_parent_artifact"]
                    and b["whole_current395_verified"] is True
                    and b["whole_current395_member"] == producer["historical_whole_parent_member"]
                    and b["original_current395_binding"] == producer["old_parent_binding_record"]
                    and b["runtime_authority_record"] == producer["old_parent_runtime_authority_record"]
                    and b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == producer["current_runtime_member"]
                    and projected(b["runtime_archive_record"]) == self.spec["runtime_archive_record"]
                    and b["parent_context_custody_member_prefix"] == producer["preserved_context_prefix"]
                    and b["parent_context_custody_is_native_admission"] is False
                    and b["parent_native_acceptance_required"] is False
                    and b["selected_scope"] == producer["selected_scope"]
                    and all(b[key] == 0 for key in ("accepted_dependency_compiles",
                        "accepted_dependency_replays","accepted_dependency_audits","other_parent_project_objects_installed",
                        "historical_archive_extractions","historical_archive_endpoint_requests",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Literal full28 current395 custody, direct runtime or no-rerun roles differ")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["payload_files"]
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "The complete current payload and ZIP must be an exact bijection")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current full28 payload "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Current payload length or self-binding differs")
            require(sum(row["bytes"] for row in files.values()) <= producer["payload_byte_cap"]
                    and sum(row["bytes"] for row in files.values())+len(raw) <= self.spec["limits"]["parent_expanded_bytes"],
                    "Whole full28 payload exceeds its original finite producer bound")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 27,"Literal full28 source snapshots differ")
            for relative,record in producer["source_records"].items():
                expected_record(projected(files["source/"+relative.replace("/","__")]),record,
                                "Whole full28 exact source "+relative)
            context_members = {name:name[len(producer["preserved_context_prefix"]):]
                               for name in files if name.startswith(producer["preserved_context_prefix"])}
            epoch = byte_context(self.accepted_values["stage03"]["context_after"])
            require(set(context_members.values()) == set(epoch) and len(epoch) == 10,
                    "All ten exact original395 context files must remain available outside full28 native context")
            for member,name in context_members.items():
                expected_record(projected(files[member]),projected(epoch[name]),"Preserved original395 file "+name)
            require(byte_context(b["parent_context_custody_records"]) == epoch,
                    "Full28 binding does not preserve the complete original395 context epoch projection")
            current399 = self.spec["current399_context_custody"]
            current399_members = {name:name[len(current399["source_prefix"]):]
                                  for name in files if name.startswith(current399["source_prefix"])}
            require(set(current399_members.values()) == set(current399["context"])
                    and len(current399_members) == 8,
                    "The complete admitted current399 child context must contain exactly eight files")
            for member,name in current399_members.items():
                expected_record(projected(files[member]),current399["context"][name],
                                "Admitted current399 custody file "+name)
            runtime_member = producer["current_runtime_member"]
            expected_record(projected(files[runtime_member]),self.spec["runtime_archive_record"],
                            "Future carrier direct exact R95 ZIP")
            old_whole = files[producer["historical_whole_parent_member"]]
            require(old_whole["bytes"] == producer["old_parent_artifact"]["bytes"]
                    and old_whole["sha256"] == producer["old_parent_artifact"]["sha256"],
                    "Whole historical395 inside current full28 differs; it will not be extracted")
            required = {producer["source_member"],producer["result_member"],producer["validation_member"],
                producer["preserved_original_stage03_member"],producer["preserved_runtime_authority_member"],
                "receipts/current-job-binding.json","metadata/current-jobs.original.json",
                current399["acceptance_member"],current399["final_stage_member"]}
            require(required <= set(files),"Preserved full28 and completed395 original evidence is incomplete")
            # This original receipt was artifact-only at binding time. Its identity comes from
            # the authenticated whole current399 primary binding, never an invented prehash.
            expected_record(projected(files[producer["validation_member"]]),
                            projected(b["observed_current395_validation"]),
                            "Whole current399 binding selects its original runtime validation")
            expected_record(projected(files[current399["acceptance_member"]]),
                            current399["original_acceptance_record"],"Admitted current399 original acceptance")
            expected_record(projected(files[current399["final_stage_member"]]),
                            current399["original_final_stage_record"],"Admitted current399 original final stage")
            expected_record(projected(files[producer["preserved_original_stage03_member"]]),
                            self.spec["accepted395"]["stage03_record"],"Preserved original395 stage03")
            expected_record(projected(files[producer["preserved_runtime_authority_member"]]),
                            producer["old_parent_runtime_authority_record"],"Preserved original395 runtime authority")
            observed = {
                "observed_runtime_materialization":"receipts/runtime-materialization.json",
                "observed_current395_validation":producer["validation_member"],
                "observed_foundation_copy_original":"receipts/foundation-copy.original.json",
                "observed_current_component_binding":"receipts/current-component-binding.json",
                "observed_original_component_binding_export":"receipts/component-binding-export.json",
                "observed_attempt":"child/evidence/attempt-result.json",
                "observed_high_ray28_acceptance":"child/evidence/foundation-high-ray28-acceptance.json"}
            for key,member in observed.items():
                require((b[key] is None) == (member not in files),"Original optional full28 evidence presence differs")
                if b[key] is not None:
                    expected_record(projected(b[key]),projected(files[member]),"Original full28 observation "+key)
            selected = {name for name in files if name.startswith(
                ("source/","receipts/","metadata/","child/evidence/","parent395/source/",
                 "parent395/receipts/","parent395/metadata/","parent395/child/evidence/"))}
            require(required <= selected and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <= self.spec["limits"]["selected_parent_snapshot_bytes"],
                    "Bounded complete evidence snapshot cannot copy an older archive")
            for name,record in sorted(files.items()):
                self.remaining()
                destination = None
                if name == runtime_member:
                    destination = self.out/self.spec["paths"]["runtime_zip"]
                elif name in current399_members:
                    destination = self.out/safe_relative(current399["output_prefix"]+current399_members[name])
                elif name in context_members or name in selected:
                    destination = self.out/"parentFull28"/safe_relative(name)
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if name == runtime_member:
                    self.runtime_archive_record = actual
                if name in context_members:
                    self.original395_context_records[context_members[name]] = native_pin(actual)
                if name in current399_members:
                    self.current399_context_records[current399_members[name]] = native_pin(actual)
            self.current_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["current_primary_binding"],raw,self.out,readonly=True)
        require(byte_context(self.original395_context_records) == byte_context(self.accepted_values["stage03"]["context_after"])
                and self.runtime_archive_record == self.spec["runtime_archive_record"],
                "Complete original395 context and exact direct R95 were not streamed")
        self.validate_current399_custody(files,b)
        self.validate_preserved_full28(files,b)
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole current full28 after direct selection")
        self.current_parent_authenticated = True
        self.event("WHOLE_CURRENT_FULL28_ALL_MEMBERS_AUTHENTICATED_ACCEPTED395_CONTEXT_PRESERVED")

    def validate_current399_custody(self,files,b):
        cfg = self.spec["current399_context_custody"]
        require(byte_context(self.current399_context_records) == byte_context(cfg["context"])
                and len(self.current399_context_records) == 8
                and sum(name.endswith(".olean") for name in self.current399_context_records) == 3,
                "Complete current399 admitted context must survive as a separate custody copy")
        stage,stage_raw = self.read_parent_original(cfg["final_stage_member"],files)
        acceptance,acceptance_raw = self.read_parent_original(cfg["acceptance_member"],files)
        expected_record(identity(stage_raw),cfg["original_final_stage_record"],"Exact current399 final audit original")
        expected_record(identity(acceptance_raw),cfg["original_acceptance_record"],"Exact current399 acceptance original")
        epoch = admitted_original_epoch(self.authority["complete_original_final_epoch"])
        require(stage["context_before"] == stage["context_after"] == epoch
                and stage["status"] == "PASS" and stage["kind"] == "audit" and stage["error"] is None
                and acceptance["status"] == "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED"
                and acceptance["final_context_records"] == epoch
                and byte_context(epoch) == byte_context(self.current399_context_records)
                and acceptance["final_context_objects"] == 3 and acceptance["final_context_files"] == 8,
                "Separate custody must preserve the whole genuine current399 final snapshot")
        require(projected(b["observed_high_ray28_acceptance"]) == cfg["original_acceptance_record"],
                "Current399 complete inventory and original admitted acceptance differ")
        self.completed399_custody = {
            "status":"ADMITTED_CURRENT399_EIGHT_FILES_PRESERVED_OUTSIDE_LAST1",
            "root_adoption_record":cfg["root_record"],"independent_review_record":cfg["peer_record"],
            "root_host_review_record":cfg["host_boundary_record"],
            "original_acceptance_record":cfg["original_acceptance_record"],
            "original_final_stage_record":cfg["original_final_stage_record"],
            "original_acceptance_member":"parentFull28/"+cfg["acceptance_member"],
            "original_final_stage_member":"parentFull28/"+cfg["final_stage_member"],
            "context_member_prefix":cfg["output_prefix"],
            "accepted_context":byte_context(cfg["context"]),"accepted_files":8,"accepted_objects":3,
            "original_final_context_epoch":stage["context_after"],
            "complete_original_epoch_preserved":True,"custody_payload_bytes":cfg["context_bytes"],
            "all_eight_current_members_authenticated":True,"native_objects_installed_into_last1":0,
            "full28_native_costs_charged_to_ancestry":False,
            "new_mathematical_credit_by_host":0,"accepted_dependency_native_runs":0}
        self.current399_custody_record = new_json(self.out/"receipts/accepted399-context-custody.json",{
            "schema":"p196-actual196-last1-accepted399-context-custody-v1",
            "current_execution":{**{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "parent_execution":self.authority["execution"],"current_carrier_record":self.archive_record,
            "primary_binding_record":self.current_primary_binding_record,
            **self.completed399_custody},self.out)

    def validate_preserved_full28(self,files,b):
        p,producer = self.spec["parent"],self.spec["producer"]
        source,_ = self.read_parent_original(producer["source_member"],files)
        require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_records"] == producer["source_records"]
                and source["activation_record"] == p["activation_record"]
                and source["provider_requests_before_source_gate"] == 0
                and source["planned_accepted_context_objects"] == 1 and source["restored_project_objects"] == 0
                and source["other_parent_project_objects_installed"] == 0
                and source["accepted_dependency_native_runs"] == 0 and source["historical_archive_extractions"] == 0,
                "Original full28 exact source gate differs")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == p[key],"Original full28 source tuple differs: "+key)
        require(source["workflow_name"] == producer["workflow"]["name"]
                and source["job_key"] == producer["workflow"]["job_key"]
                and source["job_name"] == producer["workflow"]["job_name"]
                and source["workflow_path"] == producer["workflow"]["active_path"],
                "Literal full28 workflow identity differs")
        job,_ = self.read_parent_original("receipts/current-job-binding.json",files)
        jobs,_ = self.read_parent_original("metadata/current-jobs.original.json",files)
        require(job["schema"] == self.spec["transport"]["current_job_schema"]
                and job["job_id"] == p["job_id"] and job["source_commit"] == p["source_commit"]
                and job["run_id"] == p["run_id"] and job["attempt"] == p["attempt"]
                and projected(job["raw_metadata_record"]) == projected(files["metadata/current-jobs.original.json"])
                and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                "Full28 original current-job observation differs")
        observed = jobs["jobs"][0]
        require(observed["id"] == p["job_id"] and observed["run_id"] == p["run_id"]
                and observed["head_sha"] == p["source_commit"]
                and observed["name"] == producer["workflow"]["job_name"]
                and observed["workflow_name"] == producer["workflow"]["name"]
                and observed["status"] == "in_progress",
                "Original in-progress metadata is not the selected full28 job")
        result,_ = self.read_parent_original(producer["result_member"],files)
        require(result["schema"] == producer["result_schema"]
                and result["job_id"] == p["job_id"] and result["current395_authenticated"] is True
                and result["request_counts"] == b["request_counts"]
                and result["current_primary_binding_record"] == producer["old_parent_binding_record"]
                and result["runtime_authority_record"] == producer["old_parent_runtime_authority_record"]
                and result["runtime_archive_record"] == self.spec["runtime_archive_record"]
                and result["runtime_materialization_record"] == b["observed_runtime_materialization"]
                and result["parent_validation_record"] == b["observed_current395_validation"]
                and result["parent_context_custody_member_prefix"] == producer["preserved_context_prefix"]
                and byte_context(result["parent_context_custody_records"]) == byte_context(self.original395_context_records)
                and result["parent_context_custody_is_native_admission"] is False
                and result["parent_native_acceptance_required"] is False
                and result["charged_prior_native_costs"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
                and result["native_scope"] == producer["selected_scope"]
                and all(result[key] == 0 for key in ("other_parent_project_objects_installed",
                    "accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
                    "historical_archive_extractions","historical_archive_endpoint_requests","provider_requests_by_component")),
                "Original full28 host result changes the accepted395 custody or task boundary")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(result[key] == p[key],"Full28 original result tuple differs: "+key)
        require(result["whole_current395_record"]["bytes"] == producer["old_parent_artifact"]["bytes"]
                and result["whole_current395_record"]["sha256"] == producer["old_parent_artifact"]["sha256"],
                "Preserved whole395 role differs from the current physical full28 carrier")
        if result["failure"] is None:
            require(result["native_failure"] is None
                    and result["status"] == "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED",
                    "A completed original full28 host must have its genuine matching status")
        else:
            require(result["status"] == "FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE",
                    "An original full28 host failure must retain its explicit failure status")
        if p["terminal_conclusion"] == "success":
            require(result["failure"] is None,"A successful terminal job cannot hide an earlier host failure")
        # A failed terminal job can follow successful host execution; it supplies custody only here.
        validation,validation_raw = self.read_parent_original(producer["validation_member"],files)
        require(validation["schema"] == producer["validation_schema"]
                and validation["status"] == producer["validation_status"]
                and validation["parent_execution"] == producer["old_parent_execution"]
                and validation["parent_artifact"] == producer["old_parent_artifact"]
                and validation["primary_binding_record"] == producer["old_parent_binding_record"]
                and validation["runtime_authority_record"] == producer["old_parent_runtime_authority_record"]
                and validation["exact_runtime_zip_record"] == self.spec["runtime_archive_record"]
                and byte_context(validation["parent_context_custody_records"]) == byte_context(self.original395_context_records)
                and validation["parent_context_custody_member_prefix"] == producer["preserved_context_prefix"]
                and validation["parent_context_custody_is_native_admission"] is False
                and validation["all_current395_members_authenticated"] is True
                and validation["parent_native_acceptance_required"] is False
                and validation["native_acceptance_claimed"] is False
                and all(validation[key] == 0 for key in ("parent_target_objects_installed",
                    "historical_archive_extractions","historical_archive_endpoint_requests",
                    "accepted_dependency_native_runs","provider_requests_by_component","native_processes_by_reader")),
                "Full28 original completed395/runtime selection receipt differs")
        for key in ("source_commit","base_commit","run_id","job_id","attempt"):
            require(validation["current_execution"][key] == p[key],"Full28 receipt current execution differs")
        stage,stage_raw = self.read_parent_original(producer["preserved_original_stage03_member"],files)
        require(stage_raw == self.accepted_originals["stage03"],"Whole original395 stage03 bytes changed in transit")
        old_authority,old_authority_raw = self.read_parent_original(producer["preserved_runtime_authority_member"],files)
        expected_record(identity(old_authority_raw),producer["old_parent_runtime_authority_record"],
                        "Literal preserved8413 completed395 authority")
        old_prefix = old_authority["completed_prefix"]
        require(old_prefix["original_stage03_body"].encode("utf-8") == stage_raw
                and byte_context(old_prefix["accepted_context"]) == byte_context(self.spec["accepted395"]["context"])
                and projected(old_prefix["root_prefix_review_record"]) == self.spec["accepted395"]["root_prefix_record"]
                and projected(old_prefix["independent_review_record"]) == self.spec["accepted395"]["peer_record"]
                and old_prefix["cumulative_native_prior_costs"] == self.spec["native_prior_debits"],
                "Original completed395 authority and existing last1 mathematical parent differ")
        completed = validation["completed_prefix_custody"]
        require(completed == result["completed_prefix_custody"] == b["completed_prefix_custody"]
                and completed["status"] == "GENUINE_ROOT_AND_PEER_ACCEPTED395_PROJECTION_PRESERVED_OUTSIDE_HIGH_RAY28"
                and completed["runtime_authority_record"] == producer["old_parent_runtime_authority_record"]
                and projected(completed["root_prefix_review_record"]) == self.spec["accepted395"]["root_prefix_record"]
                and projected(completed["independent_review_record"]) == self.spec["accepted395"]["peer_record"]
                and projected(completed["original_stage03_record"]) == self.spec["accepted395"]["stage03_record"]
                and completed["original_stage03_member"] == producer["preserved_original_stage03_member"]
                and byte_context(completed["accepted_context"]) == byte_context(self.spec["accepted395"]["context"])
                and completed["accepted_objects"] == 3 and completed["accepted_files"] == 8
                and set(completed["excluded_uncompiled_context_paths"]) ==
                    set(self.spec["accepted395"]["excluded_uncompiled_paths"])
                and completed["cumulative_native_prior_costs"] == self.spec["native_prior_debits"]
                and completed["new_high_ray28_prior_costs"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
                and completed["parent_target_objects_installed_into_high_ray28"] == 0
                and completed["new_mathematical_credit_by_host"] == 0,
                "Completed395 projection, provenance or ancestry/full28 cost separation differs")
        self.completed395_custody = completed
        self.parent_validation_record = new_json(self.out/"receipts/current-full28-parent-validation.json",{
            "schema":"p196-actual196-last1-full28-parent-validation-v1",
            "status":"WHOLE_FULL28_AUTHENTICATED_ACCEPTED395_EIGHT_FILES_PRESERVED",
            "current_execution":{**{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "parent_execution":{key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")},
            "parent_artifact":p["artifact"],"whole_current_carrier_record":self.archive_record,
            "primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":p["runtime_authority_record"],
            "root_host_custody_review_record":self.authority["outer_review"],
            "payload_files":p["payload_files"],"regular_files":p["regular_files"],
            "exact_runtime_zip_record":self.runtime_archive_record,
            "original395_context":self.original395_context_records,
            "accepted395_context":byte_context(self.spec["accepted395"]["context"]),
            "accepted395_adoption_record":self.spec["accepted395"]["adoption_record"],
            "accepted395_stage03_record":self.spec["accepted395"]["stage03_record"],
            "original_full28_source_record":projected(files[producer["source_member"]]),
            "original_full28_result_record":projected(files[producer["result_member"]]),
            "original_full28_validation_record":identity(validation_raw),
            "completed395_custody":completed,
            "current399_context_custody":self.completed399_custody,
            "current399_context_custody_record":self.current399_custody_record,
            "all_current_members_authenticated":True,
            "full28_native_admission_required":False,"full28_target_objects_installed":0,
            "full28_native_costs_included":False,"ancestry_prior_native_costs":self.spec["native_prior_debits"],
            "accepted_dependency_native_runs":0,"historical_archive_extractions":0,
            "historical_archive_endpoint_requests":0,"provider_requests_by_component":0,
            "native_processes_by_reader":0,"native_acceptance_claimed":False},self.out)


    def materialize_runtime(self):
        require(self.current_parent_authenticated and self.runtime_archive_record is not None,
                "Whole current full28 authentication must precede local runtime extraction")
        runtime_path = self.out/self.spec["paths"]["runtime_zip"]
        expected_record(file_record(runtime_path,self.spec["runtime"]["zip_max_bytes"],tick=self.remaining),
                        self.runtime_archive_record,"Whole approved direct runtime ZIP")
        adapter = object.__new__(r95.RuntimeBootstrap)
        adapter.spec = {"runtime":self.spec["runtime"],"limits":self.spec["limits"]}
        adapter.runtime,adapter.scope,adapter.g = self.runtime,self.scope,self.g
        adapter.archive_record,adapter.out = self.runtime_archive_record,self.out
        adapter.counts = {"runtime_archive_endpoint_request_attempts":0}
        adapter.remaining,adapter.event = self.remaining,self.event
        inventory = adapter.extract_runtime(runtime_path)
        self.runtime_materialization_record = adapter.runtime_receipt["record"]
        self.runtime_materialization = {
            "record":native_pin(self.runtime_materialization_record),
            "manifest_sha256":adapter.runtime_receipt["manifest_record"]["sha256"],
            "regular_file_count":inventory["expanded_regular_files"],
            "runtime_root":str(self.runtime)}
        require(self.runtime_materialization["manifest_sha256"] == self.spec["runtime"]["manifest_sha256"]
                and self.runtime_materialization["regular_file_count"] == 4672
                and inventory["host_runtime_provider_request_attempts"] == 0,
                "Exact4672 local runtime validation differs")
        require(not (self.tmp/self.spec["paths"]["child_work_directory"]).exists(),
                "Native work appeared before direct input preparation")


    def prepare_direct_inputs(self):
        require(self.current_parent_authenticated and self.runtime_materialization_record is not None,
                "Whole current full28 and exact R95 must precede accepted395 restoration")
        staging = self.out/self.spec["paths"]["input_staging_directory"]
        self.input_manifest = {}
        for name,expected in self.spec["accepted395"]["context"].items():
            parent_member = self.spec["producer"]["preserved_context_prefix"]+name
            record,raw = file_record(self.out/"parentFull28"/safe_relative(parent_member),
                                     expected["bytes"],True,tick=self.remaining)
            expected_record(record,projected(expected),"Exact accepted395 input "+name)
            relative = "context/"+name
            saved = new_bytes(staging/safe_relative(relative),raw,self.out,readonly=True)
            self.input_manifest[relative] = native_pin(saved)
        authority_paths = {
            "adoption":"authority/root-adoption.original.json",
            "root_prefix":"authority/root-prefix.original.json",
            "peer":"authority/independent-review.original.json",
            "stage03":"authority/stage03.original.json"}
        for role,relative in authority_paths.items():
            raw = self.accepted_originals[role]
            expected_record(identity(raw),self.spec["accepted395"][role+"_record"],"Accepted395 original "+role)
            saved = new_bytes(staging/safe_relative(relative),raw,self.out,readonly=True)
            self.input_manifest[relative] = native_pin(saved)
        validation = {
            "schema":"p196-actual196-last1-accepted395-input-validation-v1",
            "status":"AUTHENTICATED_ACCEPTED395_CONTEXT_3_OBJECTS_8_FILES_FOR_LAST1",
            "current_execution":{**{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "parent_execution":{key:self.spec["parent"][key] for key in
                ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")},
            "accepted395_execution":self.accepted_values["adoption"]["execution"],
            "current_carrier_record":native_pin(self.archive_record),
            "primary_binding_record":native_pin(self.current_primary_binding_record),
            "parent_custody_validation_record":native_pin(self.parent_validation_record),
            "root_parent_admission_record":native_pin(self.spec["accepted395"]["adoption_record"]),
            "root_prefix_review_record":native_pin(self.spec["accepted395"]["root_prefix_record"]),
            "independent_parent_review_record":native_pin(self.spec["accepted395"]["peer_record"]),
            "original_stage03_record":native_pin(self.spec["accepted395"]["stage03_record"]),
            "original_stage03_context":self.accepted_values["stage03"]["context_after"],
            "accepted_context":byte_context(self.spec["accepted395"]["context"]),
            "accepted_context_objects":3,"accepted_context_files":8,
            "excluded_uncompiled_context_paths":self.spec["accepted395"]["excluded_uncompiled_paths"],
            "exact_runtime_zip_record":native_pin(self.runtime_archive_record),
            "runtime_materialization_record":native_pin(self.runtime_materialization_record),
            "runtime_manifest_sha256":self.spec["runtime"]["manifest_sha256"],
            "runtime_regular_file_count":self.spec["runtime"]["regular_file_count"],
            "input_file_count":13,"all_current_carrier_members_authenticated":True,
            "all_accepted_context_members_authenticated":True,"original_stage03_context_preserved":True,
            "failed_wrapper_object_installed":False,"ancestry_prior_native_costs":self.spec["native_prior_debits"],
            "full28_native_costs_included":False,"full28_target_objects_installed":0,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_native_component":0,"native_processes_by_reader":0,"native_acceptance_claimed":False}
        member = "receipts/host-accepted395-input-validation.json"
        self.host_input_validation_record = new_json(self.out/member,validation,self.out)
        actual,raw = file_record(self.out/member,self.spec["host_binding_export"]["per_file_bytes"],True,
                                 tick=self.remaining)
        expected_record(actual,self.host_input_validation_record,"Complete genuine last1 input-validation original")
        relative = "authority/host-accepted395-input-validation.json"
        saved = new_bytes(staging/safe_relative(relative),raw,self.out,readonly=True)
        self.input_manifest[relative] = native_pin(saved)
        seen = {}
        for directory,dirs,names in os.walk(staging,followlinks=False):
            for name in dirs:
                path = Path(directory)/name
                require(path.is_dir() and not path.is_symlink(),"Redirected direct accepted395 input directory")
            for name in names:
                self.remaining()
                path = Path(directory)/name
                relative = path.relative_to(staging).as_posix()
                require(relative in self.input_manifest,"Unexpected last1 direct input")
                record = file_record(path,self.spec["limits"]["nonarchive_bytes"],tick=self.remaining)
                expected_record(record,projected(self.input_manifest[relative]),"Complete direct last1 input "+relative)
                seen[relative] = native_pin(record)
        require(seen == self.input_manifest and len(seen) == self.spec["counts"]["direct_input_files"] == 13
                and not self.inputs.exists() and not self.inputs.is_symlink()
                and staging.stat().st_dev == self.tmp.stat().st_dev,
                "Direct input is accepted8 plus four original authorities and the current validation receipt")
        os.rename(staging,self.inputs)
        self.event("ACCEPTED395_EIGHT_FILES_AND_ORIGINAL_AUTHORITIES_READY_NO_DEPENDENCY_RERUN")


    def prepare_component_binding(self):
        self.prepare_direct_inputs()
        cfg = self.spec["component"]
        inactive,_,record = read_json(self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json",
                                      self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"Exact inactive last1 component binding")
        binding = {
            "schema":cfg["binding_schema"],"state":cfg["active_state"],"supplier_mode":cfg["supplier_mode"],
            "controller_record":native_pin(cfg["controller"]),"scope_record":native_pin(cfg["scope"]),
            "source_commit":self.source["source_commit"],"base_commit":self.source["base_commit"],
            "run_id":self.source["run_id"],"job_id":self.job_id,"attempt":1,
            "workflow_name":self.spec["workflow"]["name"],"job_name":self.spec["workflow"]["job_key"],
            "root_input_review":self.source["root_host_review"],
            "current_host_source_review":self.source["root_host_review"],
            "input_root":str(self.inputs),"runtime_root":str(self.runtime),
            "whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"]),
            "current_carrier_record":native_pin(self.archive_record),
            "host_input_validation_record":native_pin(self.host_input_validation_record),
            "root_parent_admission_record":native_pin(self.spec["accepted395"]["adoption_record"]),
            "independent_parent_review_record":native_pin(self.spec["accepted395"]["peer_record"]),
            "provider_requests_by_component":0,"accepted_dependency_native_runs":0,
            "current_native_prior_attempts":4}
        require(set(binding) == set(inactive) == set(cfg["binding_keys"]),"Inactive/current native binding key sets differ")
        self.component.check_binding(binding,self.scope)
        raw = (json.dumps(binding,indent=2,sort_keys=True)+"\n").encode("utf-8")
        new_bytes(self.out/"receipts/current-component-binding.json",raw,self.out,readonly=True)
        return binding,raw



    def execute_component(self):
        binding,raw = self.prepare_component_binding()
        for relative,expected in self.source["source_records"].items():
            expected_record(file_record(self.workspace/safe_relative(relative),expected["bytes"],tick=self.remaining),
                            expected,"Pre-native source "+relative)
        self.native_phase = True
        gate_class = getattr(self.component,self.spec["component"]["class_name"])
        gate = gate_class(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        # The literal native carrier_path branch separately protects the whole current full28 file.
        # Register the other exact custody inputs without a second whole-archive registration.
        protected = {
            self.out/self.spec["paths"]["runtime_zip"]:self.runtime_archive_record,
            self.out/self.spec["paths"]["current_primary_binding"]:self.current_primary_binding_record,
            self.out/"receipts/current-component-binding.json":identity(raw),
            self.out/"receipts/host-accepted395-input-validation.json":self.host_input_validation_record,
            self.out/"receipts/current-full28-parent-validation.json":self.parent_validation_record,
            self.out/"receipts/accepted399-context-custody.json":self.current399_custody_record}
        protected.update({self.workspace/safe_relative(name):record for name,record in self.source["source_records"].items()})
        protected.update({self.out/"parentFull28"/safe_relative(self.spec["producer"]["preserved_context_prefix"]+name):projected(record)
                          for name,record in self.original395_context_records.items()})
        protected.update({self.out/safe_relative(self.spec["current399_context_custody"]["output_prefix"]+name):projected(record)
                          for name,record in self.current399_context_records.items()})
        for path,expected in protected.items():
            actual = self.g.file_record(path,expected["bytes"])
            expected_record(projected(actual),projected(expected),"Protected current custody "+str(path))
            gate.protected_inputs[str(path)] = actual
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "Native preparation must start with no project objects")
        self.component_started = True
        self.status = "RUNNING_ONLY_REPAIRED_ACTUAL196_FULL5"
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
        require(failure is None,"Last1 native gate failed; all present originals remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        require(expected_raw == set(self.spec["output_raw_contract"]["extra_native_members"]) and len(expected_raw) == 3,
                "Last1 required native extras changed")
        for phase in ("before-native","after-native"):
            name = "compiler-"+phase
            expected_raw.add(name+".json")
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
        for number in range(1,4):
            name = str(number).zfill(2)+"-"+("compile","replay","audit")[(number-1)%3]
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
            expected_raw.update(prefix+"/"+name+".json" for prefix in ("stage-inputs","stage-results"))
        require(len(expected_raw) == 31 and set(gate.raw_exporter.completed) == expected_raw
                and not gate.raw_exporter.missing_members and not gate.export_errors,
                "Complete literal31 native originals were not exported")
        self.status = gate.status
        self.remaining()
        expected_record(file_record(self.out/self.spec["paths"]["archive"],
                                    self.spec["parent"]["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole current full28 after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and sole current full28 primary require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current_full28(path)
        self.materialize_runtime()
        self.execute_component()


    def close(self,failure):
        supplied = self.host_input_validation_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-actual196-last1-after-full28-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_ACTUAL196_LAST1_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current_full28_record":self.archive_record,
            "current_full28_authenticated":self.current_parent_authenticated,
            "current_primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":self.spec["parent"]["runtime_authority_record"],
            "root_parent_custody_review_record":self.authority["outer_review"],
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "parent_validation_record":self.parent_validation_record,
            "host_input_validation_record":self.host_input_validation_record,
            "accepted395_adoption_record":self.spec["accepted395"]["adoption_record"],
            "accepted395_independent_record":self.spec["accepted395"]["peer_record"],
            "original395_context_records":self.original395_context_records,
            "accepted_context_input_records":byte_context(self.spec["accepted395"]["context"]) if supplied else {},
            "accepted_context_objects_supplied":3 if supplied else 0,
            "accepted_context_files_supplied":8 if supplied else 0,
            "direct_input_file_count":13 if supplied else 0,
            "completed395_custody":self.completed395_custody,
            "current399_context_records":self.current399_context_records,
            "current399_context_custody":self.completed399_custody,
            "current399_context_custody_record":self.current399_custody_record,
            "full28_target_objects_installed":0,"full28_native_acceptance_required":False,
            "full28_native_costs_included":False,"charged_prior_native_costs":self.spec["native_prior_debits"],
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_component":0,"native_scope":self.spec["counts"],
            "elapsed_seconds":time.monotonic()-self.started},self.out)


def export_original_component_binding(spec, out):
    """Export only present current binding and input-validation originals, separately from the literal31 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-actual196-last1-host-original-binding-validation-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/host-accepted395-input-validation.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "ACTUAL196_LAST1_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9600000000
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
              "status": "BOTH_CURRENT_BINDING_AND_INPUT_VALIDATION_ORIGINALS_EXPORTED" if len(files) == 2 and not errors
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



def export_admitted399_ray_original(spec, out):
    """One bounded binary delivery from the authenticated separate custody copy; no native or provider action."""
    cfg = spec["ray_binary_export"]
    require(cfg["schema"] == "p196-accepted399-ray-olean-original-export-v1"
            and cfg["prefix"] == "ACCEPTED399_RAY_OLEAN" and cfg["transfer_id"] == 9700000000
            and cfg["member"] == "parent399/context-original/P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.olean"
            and cfg["record"] == {"bytes":602216,"computed_git_blob":"c8b6795efb31e5be4b10d73fafafc27c185ab55f",
                "sha256":"cff119123094709c374f006a5255ea666c1781b357fd114863ea7478d89a8253"}
            and cfg["receipt"] == "receipts/accepted399-ray-olean-export.json"
            and cfg["custody_receipt"] == "receipts/accepted399-context-custody.json"
            and cfg["raw_byte_cap"] == 1048576 and cfg["console_byte_cap"] == 2097152
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["maximum_files"] == 1
            and all(cfg[k] == 0 for k in ("native_raw_members_added","host_binding_members_added",
                "accepted_dependency_native_runs","provider_requests","original_bytes_rewritten","missing_originals_synthesized")),
            "Wrong exact accepted399 ray binary delivery contract")
    root_directory(str(out))
    started = time.monotonic()
    emitted,total,chunks_sent = 0,0,0
    completed,missing,errors = {},[],[]
    custody_record,current_execution = None,None
    source = {"source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
              "attempt":os.environ.get("GITHUB_RUN_ATTEMPT")}
    parent_execution = {**{key:spec["parent"][key] for key in
                         ("source_commit","base_commit","run_id","job_id","attempt")},"terminal_outcome":"SUCCESS"}
    def remaining():
        require(time.monotonic()-started < cfg["wall_seconds"],"Accepted ray binary export time bound exhausted")
    def emit(kind,value):
        nonlocal emitted
        remaining()
        line = cfg["prefix"]+"_"+kind+" "+json.dumps(value,sort_keys=True,separators=(",",":"))
        size = len(line.encode("utf-8"))+1
        require(emitted+size <= cfg["console_byte_cap"],"Accepted ray binary console cap exhausted")
        print(line,flush=True)
        emitted += size
    path,custody_path = out/safe_relative(cfg["member"]),out/safe_relative(cfg["custody_receipt"])
    for member,selected in ((cfg["member"],path),(cfg["custody_receipt"],custody_path)):
        if not selected.exists() and not selected.is_symlink():
            missing.append(member)
    if not missing:
        try:
            remaining()
            custody,_,custody_record = read_json(custody_path,spec["limits"]["small_json_bytes"])
            current_execution = custody["current_execution"]
            require(custody["schema"] == "p196-actual196-last1-accepted399-context-custody-v1"
                    and custody["status"] == "ADMITTED_CURRENT399_EIGHT_FILES_PRESERVED_OUTSIDE_LAST1"
                    and custody["root_adoption_record"] == spec["current399_context_custody"]["root_record"]
                    and custody["independent_review_record"] == spec["current399_context_custody"]["peer_record"]
                    and custody["parent_execution"] == parent_execution
                    and current_execution["source_commit"] == source["source_commit"]
                    and str(current_execution["run_id"]) == source["run_id"]
                    and str(current_execution["attempt"]) == source["attempt"] == "1"
                    and type(current_execution["job_id"]) is int and current_execution["job_id"] > 0
                    and re.fullmatch("[0-9a-f]{40}",current_execution["base_commit"])
                    and custody["all_eight_current_members_authenticated"] is True
                    and custody["complete_original_epoch_preserved"] is True
                    and custody["native_objects_installed_into_last1"] == 0
                    and projected(custody["accepted_context"]["P196/Direct196Nongrowth/GrowingMatchedNineFiniteRay.olean"]) ==
                        cfg["record"],"Ray bytes require genuine completed current399 custody and current execution")
            record,raw = file_record(path,cfg["raw_byte_cap"],keep=True,tick=remaining)
            expected_record(record,cfg["record"],"Already admitted ray binary")
            require(identity(raw) == record,"Complete ray binary differs from the measured original")
            total = len(raw)
            chunks = (total+cfg["chunk_raw_bytes"]-1)//cfg["chunk_raw_bytes"]
            require(total == 602216 and chunks == 50,"Wrong bounded exact ray delivery size")
            header = {"schema":cfg["schema"],**source,"current_execution":current_execution,
                "parent399_execution":parent_execution,"parent399_artifact":spec["parent"]["artifact"],
                "parent399_root_adoption_record":spec["current399_context_custody"]["root_record"],
                "parent399_independent_review_record":spec["current399_context_custody"]["peer_record"],
                "custody_receipt_record":custody_record,"transfer_id":cfg["transfer_id"],
                "member":cfg["member"],"record":record,"chunks":chunks,
                "chunk_raw_bytes":cfg["chunk_raw_bytes"],"native_raw_members_added":0,"new_native_acceptance":False}
            emit("BEGIN",header)
            for number in range(chunks):
                part = raw[number*cfg["chunk_raw_bytes"]:(number+1)*cfg["chunk_raw_bytes"]]
                encoded = base64.b64encode(part).decode("ascii")
                require(len(encoded) <= cfg["chunk_base64_bytes"],"Ray encoded chunk cap exhausted")
                emit("CHUNK",{"transfer_id":cfg["transfer_id"],"member":cfg["member"],
                              "index":number,"count":chunks,"base64":encoded})
                chunks_sent += 1
            emit("COMPLETE",{**header,"status":"COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES"})
            completed[cfg["member"]] = record
        except BaseException as error:
            errors.append({"member":cfg["member"],**failure_record(error)})
    report = {"schema":cfg["schema"],"status":
        "COMPLETE_AUTHENTICATED_ACCEPTED_RAY_OLEAN_BYTES" if len(completed) == 1 and not errors else
        "PRESENT_ACCEPTED_RAY_ORIGINAL_ONLY_NO_COMPLETE_DELIVERY_CLAIM",
        **source,"current_execution":current_execution,"parent399_execution":parent_execution,
        "parent399_artifact":spec["parent"]["artifact"],
        "parent399_root_adoption_record":spec["current399_context_custody"]["root_record"],
        "custody_receipt_record":custody_record,"files":completed,"missing_originals":missing,
        "export_errors":errors,"raw_original_bytes_read":total,"chunks_sent":chunks_sent,
        "raw_frame_console_bytes":emitted,"caps":cfg,"native_raw_members_added":0,"host_binding_members_added":0,
        "accepted_dependency_native_runs":0,"provider_requests":0,"native_processes":0,
        "original_bytes_rewritten":0,"missing_originals_synthesized":0,"new_native_acceptance":False}
    record = new_json(out/cfg["receipt"],report,out)
    emit("EXPORT",{"schema":cfg["schema"],"receipt":cfg["receipt"],"record":record,"report":report})
    return report


def collect(spec):
    """Retain whole current full28, accepted395 inputs and every present last1 original on each outcome."""
    started = time.monotonic()
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp/spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(),"Redirected output root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    require(not (out/spec["paths"]["binding"]).exists()
            and not (out/spec["paths"]["binding"]).is_symlink(),"Collection is single-use")
    files,unverified,errors,counts = {},{},[],None
    relocated,fallback = {"input":False,"child":False},[]
    def remaining():
        require(time.monotonic()-started < spec["limits"]["collection_wall_seconds"],"Collection deadline")
    try:
        events = sorted((out/"receipts").glob("request-event-*.json"))
        require(len(events) <= 64,"Unbounded request event count")
        if events:
            observed,_,_ = read_json(events[-1],256*1024)
            names = ("current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers")
            require(observed["schema"] == "p196-actual196-last1-after-full28-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0,1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong original current request counters")
            counts = {k:observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase":"small-request-counter",**failure_record(error)})
    try:
        exported = export_original_component_binding(spec,out)
        if exported["export_errors"]:
            errors.append({"phase":"current-binding-export","errors":exported["export_errors"]})
    except BaseException as error:
        errors.append({"phase":"current-binding-export",**failure_record(error)})
    try:
        ray_export = export_admitted399_ray_original(spec,out)
        if ray_export["export_errors"]:
            errors.append({"phase":"accepted399-ray-binary-export","errors":ray_export["export_errors"]})
    except BaseException as error:
        errors.append({"phase":"accepted399-ray-binary-export",**failure_record(error)})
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
                elif member == spec["paths"]["runtime_zip"]:
                    maximum = spec["runtime"]["zip_max_bytes"]
                else:
                    maximum = spec["limits"]["nonarchive_bytes"]
                try:
                    record = file_record(path,maximum,tick=remaining)
                    total += record["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"],"Finite custody byte cap exceeded")
                    files[member] = record
                except BaseException as error:
                    unverified[member] = {"classification":"UNVERIFIED_DIAGNOSTIC_BYTES",
                        "observed_bytes":path.lstat().st_size,"retained_in_output":True,"error":failure_record(error)}
    except BaseException as error:
        errors.append({"phase":"whole-output-inventory",**failure_record(error)})
    art = spec["parent"]["artifact"]
    verified = False
    if spec["paths"]["archive"] in files:
        record = files[spec["paths"]["archive"]]
        verified = record["bytes"] == art["bytes"] and record["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase":"whole-current-full28","message":"Wrong complete versus partial original custody"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime == spec["runtime_archive_record"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"exact-runtime-archive","message":"Wrong exact current runtime ZIP"})
    binding_member = spec["paths"]["current_primary_binding"]
    if binding_member in files and files[binding_member] != spec["parent"]["primary_binding_record"]:
        errors.append({"phase":"current-full28-binding-original","message":"Wrong exact original binding bytes"})

    inputs_supplied = False
    validation_member = "receipts/host-accepted395-input-validation.json"
    if validation_member in files:
        try:
            validation,_,record = read_json(out/validation_member,spec["host_binding_export"]["per_file_bytes"])
            require(validation["schema"] == "p196-actual196-last1-accepted395-input-validation-v1"
                    and validation["status"] == "AUTHENTICATED_ACCEPTED395_CONTEXT_3_OBJECTS_8_FILES_FOR_LAST1"
                    and validation["current_execution"]["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(validation["current_execution"]["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and validation["current_execution"]["attempt"] == 1
                    and validation["accepted_context"] == byte_context(spec["accepted395"]["context"])
                    and validation["accepted_context_objects"] == 3 and validation["accepted_context_files"] == 8
                    and validation["input_file_count"] == 13
                    and validation["ancestry_prior_native_costs"] == spec["native_prior_debits"]
                    and validation["full28_native_costs_included"] is False
                    and validation["failed_wrapper_object_installed"] is False
                    and validation["all_current_carrier_members_authenticated"] is True
                    and validation["all_accepted_context_members_authenticated"] is True
                    and validation["original_stage03_context_preserved"] is True
                    and validation["native_acceptance_claimed"] is False
                    and all(validation[k] == 0 for k in ("full28_target_objects_installed",
                        "accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
                        "historical_archive_extractions","historical_archive_endpoint_requests",
                        "provider_requests_by_native_component","native_processes_by_reader")),
                    "Wrong genuine last1 accepted395 input-validation original")
            expected_record(record,files[validation_member],"Collected complete last1 validation original")
            require(verified and runtime_verified,"Whole current full28 and exact R95 must remain complete")
            expected_record(projected(validation["current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Current last1 input binds the physical full28 carrier")
            expected_record(projected(validation["exact_runtime_zip_record"]),runtime,"Current exact runtime")
            for role,key in (("adoption","root_parent_admission_record"),("root_prefix","root_prefix_review_record"),
                             ("peer","independent_parent_review_record"),("stage03","original_stage03_record")):
                expected_record(projected(validation[key]),spec["accepted395"][role+"_record"],
                                "Exact accepted395 custody authority "+role)
            input_prefix = spec["paths"]["input_output_directory"]+"/"
            required = {"context/"+name:native_pin(value) for name,value in spec["accepted395"]["context"].items()}
            for role,relative in (("adoption","authority/root-adoption.original.json"),
                    ("root_prefix","authority/root-prefix.original.json"),
                    ("peer","authority/independent-review.original.json"),
                    ("stage03","authority/stage03.original.json")):
                required[relative] = native_pin(spec["accepted395"][role+"_record"])
            required["authority/host-accepted395-input-validation.json"] = native_pin(record)
            require(len(required) == 13 and
                    {name[len(input_prefix):] for name in files if name.startswith(input_prefix)} == set(required),
                    "Complete thirteen-file input custody is required")
            for relative,expected in required.items():
                expected_record(files[input_prefix+relative],projected(expected),
                                "Preserved last1 direct input "+relative)
            inputs_supplied = True
        except BaseException as error:
            errors.append({"phase":"accepted395-last1-input-custody",**failure_record(error)})
    original_context_prefix = "parentFull28/"+spec["producer"]["preserved_context_prefix"]
    original_context = {name[len(original_context_prefix):]:native_pin(record)
                        for name,record in files.items() if name.startswith(original_context_prefix)}
    completed395 = None
    parent_validation_member = "receipts/current-full28-parent-validation.json"
    if parent_validation_member in files:
        try:
            parent,_,record = read_json(out/parent_validation_member,spec["limits"]["small_json_bytes"])
            require(parent["schema"] == "p196-actual196-last1-full28-parent-validation-v1"
                    and parent["status"] == "WHOLE_FULL28_AUTHENTICATED_ACCEPTED395_EIGHT_FILES_PRESERVED"
                    and parent["original395_context"] == original_context
                    and parent["accepted395_context"] == byte_context(spec["accepted395"]["context"])
                    and parent["all_current_members_authenticated"] is True
                    and parent["full28_native_admission_required"] is False
                    and parent["full28_native_costs_included"] is False
                    and parent["ancestry_prior_native_costs"] == spec["native_prior_debits"]
                    and parent["native_acceptance_claimed"] is False,
                    "Original full28 carrier validation changes accepted395 or mixes task costs")
            expected_record(projected(parent["whole_current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Complete current physical carrier custody")
            completed395 = parent["completed395_custody"]
            for name,expected in spec["accepted395"]["context"].items():
                require(original_context[name] == native_pin(expected),"Accepted395 byte is absent from custody")
            require(len(original_context) == 10 and
                    set(original_context) == set(spec["accepted395"]["context"])|
                        set(spec["accepted395"]["excluded_uncompiled_paths"]),
                    "The full original395 context projection must remain ten files")
        except BaseException as error:
            errors.append({"phase":"accepted395-complete-context-custody",**failure_record(error)})
    current399_cfg = spec["current399_context_custody"]
    current399_prefix = current399_cfg["output_prefix"]
    current399_context = {name[len(current399_prefix):]:native_pin(record)
                          for name,record in files.items() if name.startswith(current399_prefix)}
    current399_custody = None
    current399_custody_member = "receipts/accepted399-context-custody.json"
    if current399_custody_member in files:
        try:
            current399,_,record = read_json(out/current399_custody_member,spec["limits"]["small_json_bytes"])
            require(current399["schema"] == "p196-actual196-last1-accepted399-context-custody-v1"
                    and current399["status"] == "ADMITTED_CURRENT399_EIGHT_FILES_PRESERVED_OUTSIDE_LAST1"
                    and current399["accepted_context"] == current399_context == byte_context(current399_cfg["context"])
                    and current399["accepted_files"] == len(current399_context) == 8
                    and current399["accepted_objects"] == 3
                    and current399["root_adoption_record"] == current399_cfg["root_record"]
                    and current399["independent_review_record"] == current399_cfg["peer_record"]
                    and current399["root_host_review_record"] == current399_cfg["host_boundary_record"]
                    and current399["context_member_prefix"] == current399_prefix
                    and current399["custody_payload_bytes"] == current399_cfg["context_bytes"] == 15231996
                    and current399["complete_original_epoch_preserved"] is True
                    and current399["all_eight_current_members_authenticated"] is True
                    and current399["native_objects_installed_into_last1"] == 0
                    and current399["full28_native_costs_charged_to_ancestry"] is False
                    and current399["new_mathematical_credit_by_host"] == current399["accepted_dependency_native_runs"] == 0,
                    "The admitted high/ray snapshot must remain separate complete custody")
            expected_record(record,files[current399_custody_member],"Current399 separate custody receipt")
            expected_record(projected(current399["current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Current399 custody binds the whole physical parent")
            require(current399["primary_binding_record"] == spec["parent"]["primary_binding_record"],
                    "Current399 custody refers to another original primary inventory")
            stage_member = "parentFull28/"+current399_cfg["final_stage_member"]
            acceptance_member = "parentFull28/"+current399_cfg["acceptance_member"]
            expected_record(files[stage_member],current399_cfg["original_final_stage_record"],
                            "Preserved complete399 final audit original")
            expected_record(files[acceptance_member],current399_cfg["original_acceptance_record"],
                            "Preserved complete399 acceptance original")
            stage,_,_ = read_json(out/stage_member,spec["limits"]["small_json_bytes"])
            acceptance,_,_ = read_json(out/acceptance_member,spec["limits"]["small_json_bytes"])
            require(stage["context_before"] == stage["context_after"] ==
                        acceptance["final_context_records"] == current399["original_final_context_epoch"]
                    and byte_context(stage["context_after"]) == current399_context
                    and stage["status"] == "PASS" and stage["error"] is None
                    and acceptance["status"] == "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED",
                    "The separately carried raw399 epoch differs from its admitted original")
            require(current399["current_execution"]["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(current399["current_execution"]["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and current399["current_execution"]["attempt"] == 1
                    and current399["parent_execution"] == {
                        **{k:spec["parent"][k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                        "terminal_outcome":"SUCCESS"},
                    "Separate399 custody current/parent execution roles differ")
            current399_custody = {key:value for key,value in current399.items()
                                 if key not in ("schema","current_execution","parent_execution",
                                                "current_carrier_record","primary_binding_record")}
        except BaseException as error:
            errors.append({"phase":"accepted399-separate-context-custody",**failure_record(error)})
    if inputs_supplied and current399_custody is None:
        errors.append({"phase":"accepted399-custody-before-last1","message":
                       "Last1 input was prepared without complete separate admitted399 custody"})
    result = {
        "schema":"p196-actual196-last1-after-full28-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "current_full28_parent_artifact":art,"whole_current_full28_verified":verified,
        "whole_current_full28_member":spec["paths"]["archive"] if verified else None,
        "original_full28_binding":files.get(binding_member),
        "runtime_authority_record":spec["parent"]["runtime_authority_record"],
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_current_full28_validation":files.get(parent_validation_member),
        "observed_host_input_validation":files.get(validation_member),
        "observed_current_component_binding":files.get("receipts/current-component-binding.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_last1_acceptance":files.get("child/evidence/"+spec["output_raw_contract"]["acceptance_member"]),
        "accepted_context_objects_supplied":3 if inputs_supplied else 0,
        "accepted_context_files_supplied":8 if inputs_supplied else 0,
        "direct_input_file_count":13 if inputs_supplied else 0,
        "original395_context_records":original_context,
        "accepted395_adoption_record":spec["accepted395"]["adoption_record"],
        "completed395_custody":completed395,
        "current399_context_records":current399_context,
        "current399_context_member_prefix":current399_prefix,
        "current399_root_adoption_record":current399_cfg["root_record"],
        "observed_current399_context_custody":files.get(current399_custody_member),
        "observed_accepted399_ray_binary_export":files.get(spec["ray_binary_export"]["receipt"]),
        "current399_context_custody":current399_custody,
        "current399_target_objects_installed_into_last1":0,
        "full28_target_objects_installed":0,"full28_native_admission_required":False,"full28_native_costs_included":False,
        "charged_prior_native_costs":spec["native_prior_debits"],
        "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
        "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,"provider_requests_by_component":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False,
        "selected_output_byte_bound":spec["limits"]["collection_total_bytes"],
        "original_genuine_parent_archive_bytes":spec["parent"]["artifact"]["bytes"]}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("ACTUAL196_LAST1_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":record,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current_full28_verified":verified,"exact_runtime_archive_verified":runtime_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,
        "accepted395_original_context_files":len(original_context),
        "accepted399_custody_context_files":len(current399_context),"new_native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial last1 custody; all present originals remain uploaded")


def main():
    spec,raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace,tmp,source,component,scope,scope_raw,authority,accepted_values,accepted_originals = source_preflight(spec,raw)
    if args == ["preflight"]:
        print("ACTUAL196_LAST1_SOURCE "+json.dumps({
            "status":source["status"],"source_commit":source["source_commit"],
            "selected_files":len(source["source_records"]),"new_source_compiles":1,
            "same_object_replays":1,"full_audits":1,"full_endpoints":1,"explicit_arguments":5,
            "planned_accepted_context_objects":3,"restored_project_objects":0,
            "full28_target_objects_installed":0,
            "accepted_dependency_native_runs":0,"historical_archive_extractions":0,"provider_requests":0},
            sort_keys=True),flush=True)
        return 0
    host = Actual196LastOneAfterFull28Host(spec,raw,workspace,tmp,source,component,scope,scope_raw,authority,accepted_values,accepted_originals)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("ACTUAL196_LAST1_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Last1 host failed; whole current full28 and present originals are preserved")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
