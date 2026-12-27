#!/usr/bin/env python3
"""One current403 primary; direct Foundation/R95 copy and five177 modules then one relaxed-witness module only."""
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
SPEC_GIT = "9b06559b4d7b416fe9bf0c6257565ff791900e95"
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "foundation177_relaxed_witness_custody_transport")
r95 = verified_module(HERE/"helpers/exact_r95.py", RUNTIME_HELPER, "foundation177_relaxed_witness_exact_runtime")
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

def admitted_epoch(value, expected_files):
    """Decode only authored lossless integer tags; the original epoch is retained separately."""
    require(type(value) is dict and len(value) == expected_files, "Wrong complete admitted epoch count")
    result = {}
    fields = {"bytes","ctime_ns","device","git_blob","inode","links","mode","mtime_ns","sha256","size"}
    for name,row in value.items():
        safe_relative(name)
        require(type(row) is dict and set(row) == fields, "Incomplete admitted original fingerprint")
        restored = dict(row)
        for key in fields-{"git_blob","sha256"}:
            item = row[key]
            if type(item) is dict:
                require(set(item) == {"$p196_json_number","source"}
                        and item["$p196_json_number"] == "unsafe-integer"
                        and type(item["source"]) is str and re.fullmatch("[0-9]{1,32}",item["source"]),
                        "Only exact original integer epoch tags are permitted")
                item = int(item["source"])
            require(type(item) is int and item >= 0, "Original epoch integer differs")
            restored[key] = item
        require(restored["size"] == restored["bytes"] and restored["links"] == 1,
                "Original fingerprint size or link count differs")
        complete_record(projected(restored), "Admitted original epoch "+name)
        result[name] = restored
    return result


def load_spec():
    spec, raw, record = read_json(HERE/"host-spec.json",8*1024*1024)
    require(record["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-foundation177-relaxed-witness-current403-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm",
            "Wrong exact Foundation177 and relaxed-witness host specification")
    require(spec["state"] in ("INACTIVE_SOURCE_ONLY_CURRENT403_AUTHORITY_UNBOUND",
                             "ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"),
            "Unknown source or bound parent state")
    require(spec["counts"] == {
        "new_modules":6,"full_endpoints":12,"explicit_arguments":177,"native_stages":18,
        "compiler_observations":2,"success_native_originals":121,
        "retained_parent_objects":1,"retained_parent_context_files":2,
        "initial_objects":1,"initial_context_files":14,"final_objects":7,"final_context_files":20,
        "direct_input_files":3,"accepted_dependency_native_runs":0,"other_parent_project_objects":0,
        "older_archive_extractions":0,"current_carrier_requests":1,"historical_endpoint_requests":0},
        "Changed frozen six-module scope")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
            and spec["runtime"]["manifest_sha256"] ==
                "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime_archive_record"] == {
                "bytes":563141676,"computed_git_blob":"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68",
                "sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
            "Changed zero-prior native cap or exact R95")
    lim = spec["limits"]
    require(lim["parent_max_archive_bytes"] == lim["parent_expanded_bytes"] == 5368709120
            and lim["parent_regular_files"] == lim["parent_zip_entries"] == 4096
            and lim["selected_parent_snapshot_bytes"] == 134217728
            and lim["runtime_total_file_bytes"] == 8589934592
            and lim["prepare_wall_seconds"] == 1800 and lim["overall_host_wall_seconds"] == 3300
            and lim["download_wall_seconds"] == 600 and lim["collection_wall_seconds"] == 360
            and lim["collection_total_bytes"] == 6442450944
            and lim["collection_file_limit"] == 4096
            and lim["minimum_free_bytes_before_intake"] == 8589934592,
            "Changed finite current403 input, primary or scratch boundary")
    prod = spec["producer"]
    require(prod["host"]["computed_git_blob"] == "4f245468d8a9133b48d14684b5a69be88ba8685f"
            and prod["spec"]["computed_git_blob"] == "96bb08b38b059c9d605946ce5e5dfeffbe0d7645"
            and prod["source_records"][prod["workflow"]["inactive_path"]]["computed_git_blob"] ==
                "a795ae8eb3c1a55176079ef5f4c513bc1a239e10"
            and len(prod["source_records"]) == prod["selected_source_files"] == 36
            and prod["source_snapshot_mode"] == "FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"
            and prod["current_runtime_member"] == "runtime-cache/exact-r95.zip"
            and prod["current_context_prefix"] == "child/context/"
            and prod["native_acceptance_required"] is False and prod["parent_target_objects_installed"] == 0,
            "Wrong literal actual403 producer or direct runtime/context paths")
    require(len(spec["foundation"]["context"]) == 2
            and spec["foundation"]["source_record"]["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and spec["foundation"]["object_record"]["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation"]["authority_record"]["git_blob"] == "13e2d761d4eebec5942198e0fe67983e635ff06e",
            "Changed accepted Foundation source/object authority")
    require(len(spec["source_files"]) == spec["source_file_count"] == 44
            and len({r["path"] for r in spec["source_files"]}) == 44
            and spec["source_preflight_count"] == 47 and spec["source_runtime_file_count"] == 48
            and all(value is None for value in spec["future"].values()),
            "Wrong frozen source closure or future current placeholders")
    compact = spec["reusable_compact"]
    require(compact["max_selected_files"] == 2048 and compact["max_payload_bytes"] == 2113929216
            and compact["max_archive_bytes"] == 2147483648 and compact["wall_seconds"] == 300
            and compact["max_manifest_bytes"] == 16777216 and compact["max_creation_bytes"] == 1048576
            and compact["chunk_bytes"] == 1048576 and compact["minimum_free_bytes"] == 2684354560
            and compact["post_primary"] is True and compact["primary_mutation"] is False
            and compact["partial_prefix_is_new_admission"] is False
            and all(compact[key] == 0 for key in ("whole_parent_members_selected",
                "historical_archive_extractions","provider_requests","native_processes","missing_bytes_synthesized")),
            "Changed separate bounded reusable-carrier contract")
    return spec, raw


def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS"
            and spec["root_authority_source_pending"] is False
            and spec["component_source_files_pending"] is False,
            "Inactive: genuine current403 Root/peer authority and exact component must be bound")
    p,c = spec["parent"],spec["component"]
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and type(art["id"]) is int and art["id"] > 0
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"]),
            "Unbound whole current403 primary identity")
    require(all(type(p[k]) is str and re.fullmatch("[0-9a-f]{40}",p[k]) for k in ("source_commit","base_commit"))
            and all(type(p[k]) is int and p[k] > 0 for k in ("run_id","job_id"))
            and p["attempt"] == 1 and p["terminal_conclusion"] == "success"
            and type(p["artifact_name"]) is str and p["artifact_name"]
            and p["archive_prefix"] == spec["producer"]["archive_prefix"]
            and p["payload_files"] == 581 and p["regular_files"] == 582,
            "Wrong genuine successful403 execution or full inventory count")
    for key in ("primary_binding_record","activation_record","runtime_authority_record",
                "independent_review_record","reusable_context_record"):
        complete_record(p[key],"current403 "+key)
    require(p["archive_body_held"] is False and p["binding_body_held"] is False
            and p["native_acceptance_required"] is False and p["accepted_parent_context_is_custody_only"] is True,
            "Current403 accepted targets remain separate custody, not new native dependencies")
    require(c["class_name"] == "Foundation177AndRelaxedWitness"
            and c["module_file"] == "foundation177_relaxed_witness.py"
            and c["binding_schema"] == "p196-foundation177-relaxed-witness-run-binding-v1"
            and c["active_state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_177_RELAXED_WITNESS"
            and c["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_177_AND_RELAXED_WITNESS"
            and c["source_selection_status"] == "EXACT_FIVE177_PLUS_RELAXED_WITNESS_COMPONENT_SOURCE_BOUND",
            "Wrong literal six-module component")
    for key in ("controller","scope","inactive_binding","api_record"):
        complete_record(c[key],"Foundation177 "+key)
    require(len(c["source_input_map"]) == 12 and len(spec["foundation_copy_contract"]["required_fields"]) == 30,
            "Wrong twelve selected texts or thirty-field current copy")


def validate_runtime_authority(spec, raw, workspace):
    p = spec["parent"]
    a = original_json(raw,"final actual403 Root adoption")
    require(a["schema"] == "p196-root179-actual403-final-scoped-native-admission-v1"
            and a["status"] == "ROOT_AND_INDEPENDENT_ADMISSION_CLOSED_ONE_FULL5_ENDPOINT",
            "Current403 final Root scoped admission is not bound")
    execution = {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
    require(a["execution"] == dict(execution,terminal_outcome="SUCCESS")
            and a["current_output_artifact"] == dict(p["artifact"],name=p["artifact_name"])
            and a["current_complete_binding_record"] == p["primary_binding_record"]
            and a["current_output_archive_requests"] == 0 and a["current_output_archive_body_held"] is False
            and a["independent_review"] == p["independent_review_record"]
            and a["reusable_context_record"] == p["reusable_context_record"],
            "Root403 execution, whole primary or independent authority differs")
    cfg = spec["parent_context_custody"]["accepted403"]
    require(byte_context(a["accepted_context"]) == byte_context(cfg["context"])
            and a["accepted_context_objects"] == 4 and a["accepted_context_files"] == 11
            and a["original_final_stage_record"] == cfg["original_final_stage_record"]
            and a["original_acceptance_record"] == cfg["original_acceptance_record"]
            and byte_context(admitted_epoch(a["complete_original_final_epoch"],11)) == byte_context(cfg["context"])
            and a["native_processes_by_adoption"] == a["proof_reruns"] == 0,
            "Root403 complete admitted context or original epoch differs")
    peer,_,peer_record = read_json(workspace/safe_relative(p["independent_review_file"]),
                                   spec["limits"]["root_authority_bytes"])
    expected_record(peer_record,p["independent_review_record"],"Whole independent actual403 review")
    require(peer["schema"] == "p196-actual403-scoped-independent-acceptance-review-v1"
            and peer["status"] == "INDEPENDENT_ACTUAL403_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED_ROOT_ADOPTION_PENDING"
            and peer["execution"] == a["execution"] and peer["result"]["passed"] is True
            and peer["result"]["full_endpoints_accepted"] == 1
            and peer["result"]["explicit_arguments"] == 5 and peer["result"]["native_originals"] == 31
            and peer["result"]["separate_host_originals"] == 2
            and peer["result"]["accepted_dependencies_rerun"] == 0
            and peer["reusable_context_record"] == p["reusable_context_record"]
            and peer["custody"]["current_output_artifact"] == a["current_output_artifact"]
            and peer["custody"]["current_complete_binding_record"] == p["primary_binding_record"],
            "Independent403 execution, scoped result or custody differs")
    reusable,_,rr = read_json(workspace/safe_relative(p["reusable_context_file"]),
                              spec["limits"]["root_authority_bytes"])
    expected_record(rr,p["reusable_context_record"],"Whole reusable actual403 context authority")
    require(reusable["schema"] == "p196-actual403-independent-reusable-context-v1"
            and reusable["execution"] == a["execution"]
            and reusable["current_artifact_body_held"] is False
            and reusable["current_new_olean_body_held"] is False,
            "Original403 context authority cannot claim unavailable artifact bytes")
    require(set(spec["foundation"]["context"]) <= set(cfg["context"])
            and all(native_pin(cfg["context"][name]) == native_pin(record)
                    for name,record in spec["foundation"]["context"].items())
            and spec["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0},
            "Only the accepted Foundation pair may enter the new zero-prior cohort")
    metadata = {}
    for role,selected in p["original_metadata"].items():
        value,_,record = read_json(workspace/safe_relative(selected["path"]),spec["limits"]["small_json_bytes"])
        expected_record(record,selected["record"],"Exact saved403 "+role+" original")
        metadata[role] = value
    require(set(metadata) == {"terminal-run","terminal-jobs","artifact-metadata","activation"},
            "Four complete original403 control observations are required")
    run,jobs,artifacts,activation = (metadata[key] for key in
        ("terminal-run","terminal-jobs","artifact-metadata","activation"))
    require(run["id"] == p["run_id"] and run["head_sha"] == p["source_commit"]
            and run["status"] == "completed" and run["conclusion"] == "success" and run["run_attempt"] == 1
            and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
            "Wrong saved terminal403 run or job set")
    job = jobs["jobs"][0]
    require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"] and job["head_sha"] == p["source_commit"]
            and job["run_attempt"] == 1 and job["status"] == "completed" and job["conclusion"] == "success"
            and job["workflow_name"] == spec["producer"]["workflow"]["name"]
            and job["name"] == spec["producer"]["workflow"]["job_name"]
            and artifacts["total_count"] == 1 and len(artifacts["artifacts"]) == 1,
            "Wrong genuine successful403 job or sole output metadata")
    artifact = artifacts["artifacts"][0]
    require(artifact["id"] == p["artifact"]["id"] and artifact["name"] == p["artifact_name"]
            and artifact["size_in_bytes"] == p["artifact"]["bytes"]
            and artifact["digest"] == "sha256:"+p["artifact"]["sha256"] and artifact["expired"] is False
            and artifact["workflow_run"]["id"] == p["run_id"]
            and artifact["workflow_run"]["head_sha"] == p["source_commit"]
            and activation["base_commit"] == p["base_commit"]
            and activation["controller_git_blob"] == spec["producer"]["host"]["computed_git_blob"]
            and activation["spec_git_blob"] == spec["producer"]["spec"]["computed_git_blob"]
            and activation["workflow_git_blob"] ==
                spec["producer"]["source_records"][spec["producer"]["workflow"]["inactive_path"]]["computed_git_blob"]
            and activation["parent_artifact_id"] == spec["producer"]["past_parent_artifact"]["id"],
            "Saved403 artifact or activation provenance differs")
    return a


def source_preflight(spec, raw):
    require_parent(spec)
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong exact Foundation177 and relaxed-witness host directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"], "Parent/current source conflation")
    activation,_,activation_record = read_json(workspace/safe_relative(w["activation_path"]),65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-foundation177-relaxed-witness-current403-activation-v1"
            and activation["state"] == "ROOT_BOUND_CURRENT403_FOUNDATION_FOR_177_RELAXED_WITNESS",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound current clean base, review or first-intake clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong exact actual activation")
    own,own_raw = file_record(HERE/"foundation177_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected host")
    ast.parse(own_raw.decode("utf-8"),filename="foundation177_host.py")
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
    for name,record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+name])),
                        record,"clean-base original "+name)
    p = spec["parent"]
    require(all(p[key] in records for key in ("runtime_authority_file","independent_review_file","reusable_context_file")),"Missing exact current403 runtime authority source")
    authority_record,authority_raw = file_record(workspace/safe_relative(p["runtime_authority_file"]),
                                                 spec["limits"]["root_authority_bytes"],True)
    expected_record(authority_record,p["runtime_authority_record"],"Current403 runtime-only authority")
    authority = validate_runtime_authority(spec,authority_raw,workspace)
    producer_raw = file_record(HERE/"producer/current403-spec.original.json",
                                spec["producer"]["spec"]["bytes"],True)[1]
    expected_record(identity(producer_raw),spec["producer"]["spec"],"Literal current403 producer specification")
    producer_spec = original_json(producer_raw,"literal executed current403 producer spec")
    expected_sources = {row["path"]:projected(row) for row in producer_spec["source_files"]}
    expected_sources.update({producer_spec["workflow"]["controller_path"]:spec["producer"]["host"],
                             producer_spec["workflow"]["spec_path"]:spec["producer"]["spec"],
                             producer_spec["workflow"]["inactive_path"]:spec["producer"]["source_records"][producer_spec["workflow"]["inactive_path"]]})
    require(expected_sources == spec["producer"]["source_records"]
            and producer_spec["workflow"] == spec["producer"]["workflow"]
            and producer_spec["paths"]["output_directory"]+"/" == spec["producer"]["archive_prefix"]
            and producer_spec["runtime"] == spec["runtime"]
            and all(native_pin(producer_spec["accepted395"]["context"][name]) == native_pin(record)
                    for name,record in spec["foundation"]["context"].items()),
            "Exact current403 writer source rows, runtime or Foundation differs")
    cfg = spec["component"]
    require(cfg["native_source_review_file"] in records,"Missing exact Foundation177 and relaxed-witness native author source record")
    review,_,review_record = read_json(workspace/safe_relative(cfg["native_source_review_file"]),
                                       spec["limits"]["root_authority_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"Foundation177 and relaxed-witness exact native source review")
    require(review["schema"] == cfg["native_source_review_schema"]
            and review["status"] == cfg["native_source_review_status"]
            and {key:projected(review["selected"][key]) for key in ("controller","scope","inactive")} ==
                {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]},
            "Wrong literal Foundation177 and relaxed-witness native source selection")
    require(cfg["api_file"] in records,"Missing exact Foundation177 and relaxed-witness native API")
    api,_,api_record = read_json(workspace/safe_relative(cfg["api_file"]),2*1024*1024)
    expected_record(api_record,cfg["api_record"],"Exact Foundation177 and relaxed-witness native API")
    require(api["schema"] == "p196-foundation177-relaxed-witness-native-api-contract-v1"
            and api["status"] == "FROZEN_SOURCE_ONLY_NATIVE_UNRUN"
            and api["class_name"] == cfg["class_name"] and api["controller_file"] == cfg["module_file"]
            and api["selected"] == {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]}
            and api["binding"]["keys"] == cfg["binding_keys"]
            and api["counts"] == cfg["native_counts"]
            and api["output"]["success_raw_count"] == 121,
            "Wrong literal Foundation177 and relaxed-witness native API boundary")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                 cfg["controller"],"literal_foundation_foundation177_relaxed_witness")
    scope,scope_raw = component.load_spec()
    expected_record(identity(scope_raw),cfg["scope"],"Exact Foundation177 and relaxed-witness native scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["native_group_caps"] == spec["native_group_caps"]
            and scope["prior_native_costs"] == spec["native_prior_debits"]
            and scope["counts"] == cfg["native_counts"]
            and scope["paths"]["work_directory"] == spec["paths"]["child_work_directory"]
            and scope["foundation_context"] == spec["foundation"]["context"]
            and scope["foundation_authority"]["record"] == spec["foundation"]["authority_record"]
            and native_pin(scope["foundation_authority"]["compact_record"]) ==
                native_pin(spec["foundation"]["historical_compact_record"])
            and native_pin(scope["exact_runtime_zip_record"]) == native_pin(spec["runtime_archive_record"])
            and len(scope["targets"]) == 6 and scope["infrastructure"] == []
            and [[x["explicit_arguments"] for x in row["full_statements"]] for row in scope["targets"]] == [[10,21,12,11,15],[14],[7],[30,31],[26],[0,0]]
            and all(row["imports"] == ["P196.Foundations.LychrelDigitSums"] for row in scope["targets"]),
            "Foundation177 and relaxed-witness Foundation-only context, full callers or budget changed")
    require(scope["foundation_copy_contract"] == {key:spec["foundation_copy_contract"][key]
                for key in ("schema","status","required_fields","qualification")}
            and set(api["direct_input_files"]) ==
                {"foundation-context/"+name for name in spec["foundation"]["context"]}|{"foundation-copy.original.json"},
            "Direct three-file or thirty-field Foundation-copy contract differs")
    selected_texts = {row["source"]["path"]:native_pin(row["source"]) for row in scope["targets"]}
    selected_texts.update({row["audit"]["path"]:native_pin(row["audit"]) for row in scope["targets"]})
    require(selected_texts == {row["component_path"]:native_pin(row["record"]) for row in cfg["source_input_map"]}
            and len(selected_texts) == 12,"Only the twelve new literal source/audit texts are authorized")
    for relative,record in selected_texts.items():
        path = cfg["directory"]+"/"+relative
        require(path in records,"Missing exact Foundation177 and relaxed-witness source or audit")
        expected_record(records[path],projected(record),path)
    for row in scope["helpers"]+scope["authority_files"]:
        path = cfg["directory"]+"/"+row["path"]
        require(path in records,"Missing literal component helper or historical authority")
        expected_record(records[path],projected(row["record"]),path)
    require(scope["output_contract"]["success_raw_members"] == 121
            and len(scope["output_contract"]["native_stage_prefixes"]) == 18,
            "Exact121 native output contract differs")
    observed_free_bytes = shutil.disk_usage(tmp).free
    require(observed_free_bytes >= spec["limits"]["minimum_free_bytes_before_intake"],
            "Insufficient actual free disk for known whole403, direct R95 and bounded staging before intake")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-foundation177-relaxed-witness-current403-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,activation_record=activation_record,
                  provider_requests_before_source_gate=0,planned_accepted_context_objects=1,
                  observed_free_bytes_before_intake=observed_free_bytes,
                  minimum_free_bytes_before_intake=spec["limits"]["minimum_free_bytes_before_intake"],
                  restored_project_objects=0,other_parent_project_objects_installed=0,
                  accepted_dependency_native_runs=0,historical_archive_extractions=0)
    return workspace,tmp,source,component,scope,scope_raw,authority


class Foundation177Current403Host(h.RemainingFourHost):
    """One whole current403 carrier; direct R95 and one accepted Foundation pair."""
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw,authority):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g = component,scope,scope_raw,component.g
        self.authority = authority
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parent403","parent399","metadata","receipts","source","runtime-cache","input-staging"):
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
        self.foundation_context_records = {}
        self.parent_context_custody_records = {}
        self.accepted399_context_records = {}
        self.parent_selected_records = {}
        self.completed_prefix_custody = None
        self.foundation_copy_record = None
        self.parent_validation_record = None
        self.input_manifest = {}
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_FOUNDATION177_RELAXED_WITNESS_ACCEPTANCE"
        _,producer_raw = file_record(HERE/"producer/current403-spec.original.json",
                                      spec["producer"]["spec"]["bytes"],True)
        expected_record(identity(producer_raw),spec["producer"]["spec"],"Literal parent writer")
        self.producer_spec = original_json(producer_raw,"literal parent writer")
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,expected in source["source_records"].items():
            actual,body = file_record(workspace/safe_relative(relative),expected["bytes"],True)
            expected_record(actual,expected,relative)
            new_bytes(self.out/"source"/relative.replace("/","__"),body,self.out,readonly=True)
        self.event("EXACT_SOURCE_AND_RUNTIME_CUSTODY_AUTHORITY_BOUND_BEFORE_ANY_REQUEST")

    def remaining(self):
        elapsed = time.monotonic()-self.started
        left = self.spec["limits"]["overall_host_wall_seconds"]-elapsed
        if not self.native_phase:
            left = min(left,self.spec["limits"]["prepare_wall_seconds"]-elapsed)
        require(left > 0,"Foundation177 and relaxed-witness host finite wall budget exhausted")
        return left

    def event(self,state,**extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-foundation177-relaxed-witness-current403-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
             "accepted_dependency_native_runs":0,**extra},self.out)

    def read_parent_original(self,member,files):
        record,raw = file_record(self.out/"parent403"/safe_relative(member),
                                 self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
        expected_record(record,projected(files[member]),"Preserved current403 original "+member)
        return original_json(raw,member),raw


    def authenticate_current403(self,path):
        p,prod = self.spec["parent"],self.spec["producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                       self.spec["limits"]["parent_expanded_bytes"])
            require(all(info.filename.startswith(prefix) or
                        (info.is_dir() and info.filename.rstrip("/") == prefix[:-1])
                        for info in archive.infolist()),
                    "Every original403 ZIP entry must be under its one exact writer root")
            require(len(members) == p["regular_files"] and prefix+"artifact-bindings.json" in members,
                    "Wrong complete current403 inventory count")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],p["primary_binding_record"])
            b = original_json(raw,"genuine complete current403 binding")
            require(b["schema"] == prod["collector_schema"] and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"] and str(b["run_id"]) == str(p["run_id"])
                    and str(b["attempt"]) == "1" and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Current403 complete original custody controls differ")
            require(b["current_full28_parent_artifact"] == prod["past_parent_artifact"]
                    and b["whole_current_full28_verified"] is True
                    and b["whole_current_full28_member"] == prod["historical_whole_parent_member"]
                    and b["original_full28_binding"] == prod["past_parent_binding_record"]
                    and b["runtime_authority_record"] == prod["past_root_adoption_record"]
                    and b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == prod["current_runtime_member"]
                    and projected(b["runtime_archive_record"]) == self.spec["runtime_archive_record"]
                    and b["accepted_context_objects_supplied"] == 3 and b["accepted_context_files_supplied"] == 8
                    and b["direct_input_file_count"] == 13 and b["relocated_once"] == {"input":True,"child":True}
                    and b["selected_scope"] == prod["selected_scope"]
                    and b["current399_context_member_prefix"] == "parent399/context-original/"
                    and b["full28_native_admission_required"] is False and b["full28_native_costs_included"] is False
                    and b["charged_prior_native_costs"] == self.producer_spec["native_prior_debits"]
                    and all(b[key] == 0 for key in ("current399_target_objects_installed_into_last1",
                        "full28_target_objects_installed","accepted_dependency_compiles",
                        "accepted_dependency_replays","accepted_dependency_audits",
                        "historical_archive_extractions","historical_archive_endpoint_requests",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Current403 literal whole399/runtime/native context roles differ")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["payload_files"]
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "All581 payloads plus binding must match the complete current403 ZIP")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current403 payload "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Wrong current403 payload length or self-binding")
            require(sum(row["bytes"] for row in files.values()) <= prod["payload_byte_cap"]
                    and sum(row["bytes"] for row in files.values())+len(raw) <=
                        self.spec["limits"]["parent_expanded_bytes"],
                    "Complete current403 inventory exceeds its finite source envelope")
            source_names = {"source/"+relative.replace("/","__") for relative in prod["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 36, "Current403 exact source snapshots differ")
            for relative,record in prod["source_records"].items():
                expected_record(projected(files["source/"+relative.replace("/","__")]),record,
                                "Whole current403 selected source "+relative)
            contexts = {}
            for role,cfg in self.spec["parent_context_custody"].items():
                if role == "new_mathematical_credit":
                    continue
                observed = {name[len(cfg["source_prefix"]):]:projected(record)
                            for name,record in files.items() if name.startswith(cfg["source_prefix"])}
                require(byte_context(observed) == byte_context(cfg["context"])
                        and len(observed) == cfg["files"]
                        and sum(name.endswith(".olean") for name in observed) == cfg["objects"],
                        "Exact separate admitted context differs: "+role)
                for name,record in observed.items():
                    contexts[cfg["source_prefix"]+name] = (cfg["output_prefix"]+name,role,name,record)
            require(len(contexts) == 19
                    and byte_context(b["current399_context_records"]) ==
                        byte_context(self.spec["parent_context_custody"]["accepted399"]["context"]),
                    "Accepted403 and399 context custody must remain complete and separate")
            runtime_member = prod["current_runtime_member"]
            expected_record(projected(files[runtime_member]),self.spec["runtime_archive_record"],
                            "Direct current403 exact R95 ZIP")
            old_whole = files[prod["historical_whole_parent_member"]]
            require(old_whole["bytes"] == prod["past_parent_artifact"]["bytes"]
                    and old_whole["sha256"] == prod["past_parent_artifact"]["sha256"],
                    "Retained whole399 provenance inside403 differs")
            observed = {
                "observed_runtime_materialization":"receipts/runtime-materialization.json",
                "observed_current_full28_validation":"receipts/current-full28-parent-validation.json",
                "observed_host_input_validation":prod["input_validation_member"],
                "observed_current_component_binding":"receipts/current-component-binding.json",
                "observed_original_component_binding_export":"receipts/component-binding-export.json",
                "observed_attempt":"child/evidence/attempt-result.json",
                "observed_last1_acceptance":"child/evidence/actual196-last1-acceptance.json",
                "observed_current399_context_custody":"receipts/accepted399-context-custody.json",
                "observed_accepted399_ray_binary_export":"receipts/accepted399-ray-olean-export.json"}
            required = set(observed.values()) | {prod["source_member"],prod["result_member"],
                "receipts/current-job-binding.json","metadata/current-jobs.original.json"}
            require(required <= set(files), "Current403 original host/native/custody records are incomplete")
            for key,member in observed.items():
                expected_record(projected(b[key]),projected(files[member]),"Current403 observed original "+key)
            require(len(prod["original_native_records"]) == 31 and len(prod["original_binding_records"]) == 2,
                    "Exact Root-observed31+2 original record tables differ")
            for relative,record in prod["original_native_records"].items():
                member = prod["current_native_prefix"]+relative
                expected_record(projected(files[member]),projected(record),"Genuine403 native original "+relative)
            for member,record in prod["original_binding_records"].items():
                expected_record(projected(files[member]),projected(record),"Genuine403 separate original "+member)
            custody399 = self.spec["parent_context_custody"]["accepted399"]
            for key in ("original_final_stage","original_acceptance"):
                member = custody399[key+"_member"]
                expected_record(projected(files[member]),custody399[key+"_record"],"Carried original399 "+key)
                required.add(member)
            selected = {name for name in files if name.startswith(
                ("source/","receipts/","metadata/","child/evidence/",
                 "parentFull28/source/","parentFull28/receipts/","parentFull28/metadata/","parentFull28/child/evidence/"))}
            require(required <= selected and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <=
                        self.spec["limits"]["selected_parent_snapshot_bytes"],
                    "Selected complete parent provenance exceeds its finite nonarchive bound")
            self.parent_selected_records = {}
            for name,record in sorted(files.items()):
                self.remaining()
                destination = None
                relative_out = None
                if name == runtime_member:
                    relative_out = self.spec["paths"]["runtime_zip"]
                elif name in contexts:
                    relative_out = contexts[name][0]
                elif name in selected:
                    relative_out = "parent403/"+name
                if relative_out is not None:
                    destination = self.out/safe_relative(relative_out)
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if relative_out is not None:
                    self.parent_selected_records[relative_out] = actual
                if name == runtime_member:
                    self.runtime_archive_record = actual
                if name in contexts:
                    _,role,relative,_ = contexts[name]
                    if role == "accepted403":
                        self.parent_context_custody_records[relative] = native_pin(actual)
                        if relative in self.spec["foundation"]["context"]:
                            self.foundation_context_records[relative] = native_pin(actual)
                    else:
                        self.accepted399_context_records[relative] = native_pin(actual)
            self.current_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["current_primary_binding"],raw,self.out,readonly=True)
        require(byte_context(self.foundation_context_records) == byte_context(self.spec["foundation"]["context"])
                and self.runtime_archive_record == self.spec["runtime_archive_record"],
                "Direct current403 runtime and exact Foundation pair are required")
        self.validate_preserved_current403(files,b)
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole current403 after complete selection")
        self.current_parent_authenticated = True
        self.event("WHOLE_CURRENT403_ALL582_MEMBERS_AUTHENTICATED_FOUNDATION_PAIR_SELECTED_NO_OLDER_EXTRACTION")


    def validate_preserved_current403(self,files,b):
        p,prod = self.spec["parent"],self.spec["producer"]
        source,_ = self.read_parent_original(prod["source_member"],files)
        require(source["schema"] == prod["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_records"] == prod["source_records"]
                and source["activation_record"] == p["activation_record"]
                and source["provider_requests_before_source_gate"] == 0
                and source["restored_project_objects"] == 0 and source["planned_accepted_context_objects"] == 3
                and source["full28_target_objects_installed"] == 0
                and source["accepted_dependency_native_runs"] == 0 and source["historical_archive_extractions"] == 0,
                "Original403 source gate differs from the frozen writer")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == p[key],"Original403 source execution differs: "+key)
        require(source["workflow_name"] == prod["workflow"]["name"] and source["job_key"] == prod["workflow"]["job_key"]
                and source["job_name"] == prod["workflow"]["job_name"]
                and source["workflow_path"] == prod["workflow"]["active_path"],
                "Original403 workflow identity differs")
        job,_ = self.read_parent_original("receipts/current-job-binding.json",files)
        jobs,_ = self.read_parent_original("metadata/current-jobs.original.json",files)
        require(job["schema"] == self.spec["transport"]["current_job_schema"]
                and job["job_id"] == p["job_id"] and job["source_commit"] == p["source_commit"]
                and job["run_id"] == p["run_id"] and job["attempt"] == 1
                and projected(job["raw_metadata_record"]) == projected(files["metadata/current-jobs.original.json"])
                and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                "Original403 current-job observation differs")
        current = jobs["jobs"][0]
        require(current["id"] == p["job_id"] and current["run_id"] == p["run_id"]
                and current["head_sha"] == p["source_commit"] and current["status"] == "in_progress"
                and current["workflow_name"] == prod["workflow"]["name"] and current["name"] == prod["workflow"]["job_name"],
                "Parent in-progress metadata must remain its genuine original observation")
        result,_ = self.read_parent_original(prod["result_member"],files)
        require(result["schema"] == prod["result_schema"]
                and result["status"] == "ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED"
                and result["failure"] is None and result["native_failure"] is None
                and result["component_started"] is True and result["component_closed"] is True
                and result["current_full28_authenticated"] is True
                and result["request_counts"] == b["request_counts"]
                and result["current_primary_binding_record"] == prod["past_parent_binding_record"]
                and result["runtime_authority_record"] == prod["past_root_adoption_record"]
                and result["runtime_archive_record"] == self.spec["runtime_archive_record"]
                and result["runtime_materialization_record"] == b["observed_runtime_materialization"]
                and result["parent_validation_record"] == b["observed_current_full28_validation"]
                and result["host_input_validation_record"] == b["observed_host_input_validation"]
                and result["accepted_context_objects_supplied"] == 3 and result["accepted_context_files_supplied"] == 8
                and result["direct_input_file_count"] == 13 and result["native_scope"] == prod["selected_scope"]
                and result["charged_prior_native_costs"] == self.producer_spec["native_prior_debits"]
                and result["full28_native_costs_included"] is False
                and all(result[key] == 0 for key in ("full28_target_objects_installed","accepted_dependency_compiles",
                    "accepted_dependency_replays","accepted_dependency_audits","historical_archive_extractions",
                    "historical_archive_endpoint_requests","provider_requests_by_component")),
                "Original403 host result changes completed last1 or its custody")
        for key in ("source_commit","base_commit","run_id","job_id","attempt"):
            require(result[key] == p[key],"Original403 host execution differs: "+key)
        require(result["whole_current_full28_record"]["bytes"] == prod["past_parent_artifact"]["bytes"]
                and result["whole_current_full28_record"]["sha256"] == prod["past_parent_artifact"]["sha256"],
                "Original403 whole399 custody differs")
        validation,validation_raw = self.read_parent_original(prod["input_validation_member"],files)
        require(validation["schema"] == prod["input_validation_schema"]
                and validation["status"] == prod["input_validation_status"]
                and validation["current_execution"] == {key:p[key] for key in
                    ("source_commit","base_commit","run_id","job_id","attempt")}
                and validation["parent_execution"] == prod["past_parent_execution"]
                and validation["accepted_context"] == byte_context(self.producer_spec["accepted395"]["context"])
                and validation["accepted_context_objects"] == 3 and validation["accepted_context_files"] == 8
                and validation["input_file_count"] == 13
                and validation["ancestry_prior_native_costs"] == self.producer_spec["native_prior_debits"]
                and validation["full28_native_costs_included"] is False
                and validation["all_current_carrier_members_authenticated"] is True
                and validation["all_accepted_context_members_authenticated"] is True
                and validation["original_stage03_context_preserved"] is True
                and validation["native_acceptance_claimed"] is False
                and native_pin(validation["exact_runtime_zip_record"]) == native_pin(self.spec["runtime_archive_record"])
                and all(validation[key] == 0 for key in ("full28_target_objects_installed",
                    "accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
                    "historical_archive_extractions","historical_archive_endpoint_requests",
                    "provider_requests_by_native_component","native_processes_by_reader")),
                "Original403 accepted395 direct-input validation differs")
        for role,key in (("adoption","root_parent_admission_record"),("root_prefix","root_prefix_review_record"),
                         ("peer","independent_parent_review_record"),("stage03","original_stage03_record")):
            require(native_pin(validation[key]) == native_pin(self.producer_spec["accepted395"][role+"_record"]),
                    "Original403 historical395 authority alias differs: "+role)
        materialization,_ = self.read_parent_original("receipts/runtime-materialization.json",files)
        require(materialization["schema"] == "p196-original18-exact-r95-runtime-materialization-v1"
                and materialization["status"] == "COMPLETE_PINNED4672_RUNTIME_MATERIALIZED"
                and native_pin(materialization["archive_record"]) == native_pin(self.spec["runtime_archive_record"])
                and materialization["manifest_record"]["sha256"] == self.spec["runtime"]["manifest_sha256"]
                and materialization["expanded_regular_files"] == 4672
                and materialization["complete_frozen_runtime_validator_executed"] is True
                and materialization["host_runtime_provider_request_attempts"] == 0,
                "Original403 direct R95 materialization differs")
        self.validate_accepted_context_custody(files,b)
        self.parent_validation_record = new_json(self.out/"receipts/current403-runtime-validation.json",{
            "schema":"p196-foundation177-relaxed-witness-current403-runtime-validation-v1",
            "status":"WHOLE_CURRENT403_AUTHENTICATED_FOUNDATION_R95_AND_SEPARATE_ACCEPTED_CONTEXTS",
            "current_execution":{**{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "parent_execution":{key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")},
            "parent_artifact":p["artifact"],"whole_current403_record":self.archive_record,
            "primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":p["runtime_authority_record"],
            "independent_parent_review_record":p["independent_review_record"],
            "payload_files":p["payload_files"],"regular_files":p["regular_files"],
            "exact_runtime_zip_record":self.runtime_archive_record,
            "foundation_context":self.foundation_context_records,
            "foundation_authority":self.spec["foundation"]["authority_record"],
            "parent_context_custody_records":self.parent_context_custody_records,
            "parent_context_custody_member_prefix":"parent403/context-original/",
            "accepted399_context_records":self.accepted399_context_records,
            "accepted399_context_member_prefix":"parent399/context-original/",
            "completed_prefix_custody":self.completed_prefix_custody,
            "original_source_record":files[prod["source_member"]],
            "original_host_result_record":files[prod["result_member"]],
            "original_input_validation_record":identity(validation_raw),
            "parent_native_original_records":prod["original_native_records"],
            "parent_separate_original_records":prod["original_binding_records"],
            "all_current403_members_authenticated":True,"parent_context_custody_is_native_admission":False,
            "parent_target_objects_installed":0,"historical_archive_extractions":0,
            "historical_archive_endpoint_requests":0,"accepted_dependency_native_runs":0,
            "provider_requests_by_component":0,"native_processes_by_reader":0,
            "native_acceptance_claimed":False},self.out)


    def validate_accepted_context_custody(self,files,b):
        cfg = self.spec["parent_context_custody"]["accepted403"]
        stage,stage_raw = self.read_parent_original(cfg["original_final_stage_member"],files)
        acceptance,acceptance_raw = self.read_parent_original(cfg["original_acceptance_member"],files)
        expected_record(identity(stage_raw),cfg["original_final_stage_record"],"Exact complete403 final audit")
        expected_record(identity(acceptance_raw),cfg["original_acceptance_record"],"Exact complete403 acceptance")
        epoch = admitted_epoch(self.authority["complete_original_final_epoch"],11)
        require(stage["schema"] == "p196-original18-native-stage-v1"
                and stage["status"] == "PASS" and stage["kind"] == "audit" and stage["error"] is None
                and stage["context_before"] == stage["context_after"] == epoch
                and acceptance["schema"] == "p196-actual196-last1-scoped-acceptance-v1"
                and acceptance["status"] == "ACTUAL196_LAST1_ONE_COMPLETE_FULL5_ENDPOINT_ACCEPTED"
                and acceptance["final_context_records"] == epoch
                and acceptance["final_context_objects"] == 4 and acceptance["final_context_files"] == 11
                and byte_context(epoch) == byte_context(self.parent_context_custody_records),
                "Copied403 context differs from its genuine complete admitted epoch")
        for key in ("source_commit","base_commit","run_id","job_id","attempt"):
            require(acceptance[key] == self.spec["parent"][key],"Original403 acceptance execution differs: "+key)
        c399 = self.spec["parent_context_custody"]["accepted399"]
        old,old_raw = self.read_parent_original(c399["source_custody_receipt"],files)
        old_stage,old_stage_raw = self.read_parent_original(c399["original_final_stage_member"],files)
        old_acceptance,old_acceptance_raw = self.read_parent_original(c399["original_acceptance_member"],files)
        expected_record(identity(old_stage_raw),c399["original_final_stage_record"],"Complete carried399 final audit")
        expected_record(identity(old_acceptance_raw),c399["original_acceptance_record"],"Complete carried399 acceptance")
        require(old["schema"] == "p196-actual196-last1-accepted399-context-custody-v1"
                and old["status"] == "ADMITTED_CURRENT399_EIGHT_FILES_PRESERVED_OUTSIDE_LAST1"
                and old["accepted_context"] == byte_context(self.accepted399_context_records) == byte_context(c399["context"])
                and old["accepted_files"] == 8 and old["accepted_objects"] == 3
                and old["root_adoption_record"] == c399["root_record"]
                and old["independent_review_record"] == c399["peer_record"]
                and old["context_member_prefix"] == "parent399/context-original/"
                and old["complete_original_epoch_preserved"] is True
                and old["all_eight_current_members_authenticated"] is True
                and old["native_objects_installed_into_last1"] == 0
                and old["full28_native_costs_charged_to_ancestry"] is False
                and old["new_mathematical_credit_by_host"] == old["accepted_dependency_native_runs"] == 0,
                "Separate carried399 admitted context or authority differs")
        require(old_stage["status"] == "PASS" and old_stage["error"] is None
                and old_stage["context_before"] == old_stage["context_after"] ==
                    old_acceptance["final_context_records"] == old["original_final_context_epoch"]
                and byte_context(old_stage["context_after"]) == byte_context(c399["context"])
                and old_acceptance["status"] == "HIGH_RAY28_TWO_MODULES_TWO_FULL14_ENDPOINTS_ACCEPTED",
                "Carried399 original epoch and exact8-byte projection differ")
        self.completed_prefix_custody = {
            "status":"ADMITTED403_AND399_CONTEXTS_PRESERVED_OUTSIDE_FOUNDATION177",
            "accepted403":{"root_record":cfg["root_record"],"peer_record":cfg["peer_record"],
                "context":byte_context(self.parent_context_custody_records),"objects":4,"files":11,
                "original_final_stage_record":cfg["original_final_stage_record"],
                "original_acceptance_record":cfg["original_acceptance_record"],
                "original_epoch_preserved":True,"output_prefix":cfg["output_prefix"]},
            "accepted399":{"root_record":c399["root_record"],"peer_record":c399["peer_record"],
                "context":byte_context(self.accepted399_context_records),"objects":3,"files":8,
                "original_final_stage_record":c399["original_final_stage_record"],
                "original_acceptance_record":c399["original_acceptance_record"],
                "original_epoch_preserved":True,"output_prefix":c399["output_prefix"]},
            "new_native_prior_costs":self.spec["native_prior_debits"],
            "parent_target_objects_installed":0,"accepted_dependency_native_runs":0,
            "new_mathematical_credit_by_host":0}


    def materialize_runtime(self):
        require(self.current_parent_authenticated and self.runtime_archive_record is not None,
                "Whole current403 authentication must precede local runtime extraction")
        runtime_path = self.out/self.spec["paths"]["runtime_zip"]
        expected_record(file_record(runtime_path,self.spec["runtime"]["zip_max_bytes"],tick=self.remaining),
                        self.runtime_archive_record,"Whole approved direct runtime ZIP")
        with zipfile.ZipFile(runtime_path,"r") as runtime_zip:
            entries = runtime_zip.infolist()
            matches = [x for x in entries if x.filename == self.spec["runtime"]["manifest_member"]]
            require(1 <= len(entries) <= self.spec["limits"]["runtime_zip_members"] and len(matches) == 1
                    and not matches[0].is_dir() and matches[0].file_size <= self.spec["limits"]["runtime_manifest_bytes"],
                    "Missing or oversized exact runtime manifest")
            manifest_raw = runtime_zip.read(matches[0])
            manifest_record = identity(manifest_raw)
            require(manifest_record["sha256"] == self.spec["runtime"]["manifest_sha256"],
                    "Direct runtime manifest differs before space planning")
            manifest = original_json(manifest_raw,"original complete R95 manifest")
            regular = [x for x in manifest["files"] if x["type"] == "file"]
            require(len(regular) == 4672 and all(type(x["bytes"]) is int and x["bytes"] >= 0 for x in regular),
                    "Exact runtime byte inventory is incomplete")
            expanded_bytes = sum(x["bytes"] for x in regular)
            tar_entries = [x for x in entries if x.filename == self.spec["runtime"]["tar_member"]]
            require(len(tar_entries) == 1 and tar_entries[0].file_size <= self.spec["runtime"]["zip_max_bytes"]
                    and expanded_bytes <= self.spec["limits"]["runtime_total_file_bytes"],
                    "Exact runtime manifest or tar exceeds the finite source ceiling")
            tar_bytes = tar_entries[0].file_size
        current_payload_bytes = sum(path.lstat().st_size for path in self.out.rglob("*")
                                    if path.is_file() and not path.is_symlink())
        required_free = (expanded_bytes+tar_bytes+self.spec["limits"]["collection_total_bytes"]
                         -current_payload_bytes+1073741824)
        observed_free = shutil.disk_usage(self.tmp).free
        require(required_free > 0 and observed_free >= required_free,
                "Insufficient actual free disk for the exact R95 inventory and remaining primary reserve")
        new_json(self.out/"receipts/runtime-space-plan.json",{
            "schema":"p196-foundation177-current403-observed-runtime-space-plan-v1",
            "manifest_record":manifest_record,"regular_files":4672,
            "exact_expanded_file_bytes":expanded_bytes,"exact_tar_member_bytes":tar_bytes,
            "current_primary_payload_bytes":current_payload_bytes,
            "primary_payload_cap":self.spec["limits"]["collection_total_bytes"],
            "safety_reserve_bytes":1073741824,"required_free_before_extraction":required_free,
            "observed_free_before_extraction":observed_free,
            "retirement_before_primary_upload":True,"primary_zip_created_by_host":False,
            "current_output_bytes_predicted":False,"provider_requests":0,"native_processes":0},self.out)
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
                "Whole current403 and R95 must be authenticated before the direct Foundation copy")
        staging = self.out/self.spec["paths"]["input_staging_directory"]
        self.input_manifest = {}
        for name,expected in self.spec["foundation"]["context"].items():
            record,raw = file_record(self.out/"parent403"/"context-original"/safe_relative(name),
                                     expected["bytes"],True,tick=self.remaining)
            expected_record(record,projected(expected),"Exact current Foundation input "+name)
            relative = "foundation-context/"+name
            saved = new_bytes(staging/safe_relative(relative),raw,self.out,readonly=True)
            self.input_manifest[relative] = native_pin(saved)
        copy = {
            "schema":self.spec["foundation_copy_contract"]["schema"],
            "status":self.spec["foundation_copy_contract"]["status"],
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,
            "root_input_review":self.source["root_host_review"],
            "current_host_source_review":self.source["root_host_review"],
            "current_carrier_record":native_pin(self.archive_record),
            "historical_compact_record":native_pin(self.spec["foundation"]["historical_compact_record"]),
            "foundation_authority":self.spec["foundation"]["authority_record"],
            "copied_files":self.spec["foundation"]["context"],
            "current_runtime_archive_record":native_pin(self.runtime_archive_record),
            "runtime_manifest_sha256":self.spec["runtime"]["manifest_sha256"],
            "runtime_regular_file_count":self.spec["runtime"]["regular_file_count"],
            "current_carrier_fully_authenticated":True,"current_context_fully_authenticated":True,
            "current_runtime_fully_authenticated":True,
            "project_objects_installed":1,"project_files_installed":2,"other_parent_project_objects_installed":0,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "native_processes_by_reader":0,"historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
            "current_native_prior_attempts":0,"native_acceptance_claimed":False}
        require(set(copy) == set(self.scope["foundation_copy_contract"]["required_fields"])
                and len(copy) == 30,"Exact thirty-field current Foundation copy differs")
        member = self.spec["foundation_copy_contract"]["export_member"]
        self.foundation_copy_record = new_json(self.out/safe_relative(member),copy,self.out)
        actual,raw = file_record(self.out/safe_relative(member),
                                 self.spec["host_binding_export"]["per_file_bytes"],True,tick=self.remaining)
        expected_record(actual,self.foundation_copy_record,"Complete current Foundation-copy original")
        input_member = self.spec["foundation_copy_contract"]["input_member"]
        saved = new_bytes(staging/safe_relative(input_member),raw,self.out,readonly=True)
        self.input_manifest[input_member] = native_pin(saved)
        seen = {}
        for directory,dirs,names in os.walk(staging,followlinks=False):
            for name in dirs:
                path = Path(directory)/name
                require(path.is_dir() and not path.is_symlink(),"Redirected direct input directory")
            for name in names:
                self.remaining()
                path = Path(directory)/name
                relative = path.relative_to(staging).as_posix()
                require(relative in self.input_manifest,"Unexpected direct Foundation input")
                record = file_record(path,self.spec["limits"]["nonarchive_bytes"],tick=self.remaining)
                expected_record(record,projected(self.input_manifest[relative]),"Complete direct input "+relative)
                seen[relative] = native_pin(record)
        require(seen == self.input_manifest and len(seen) == 3
                and not self.inputs.exists() and not self.inputs.is_symlink()
                and staging.stat().st_dev == self.tmp.stat().st_dev,
                "Direct input must be exactly two Foundation files and one genuine copy receipt")
        os.rename(staging,self.inputs)
        self.event("EXACT_DIRECT403_FOUNDATION_INPUTS3_READY_NO_ACCEPTED_NATIVE_RERUN")

    def prepare_component_binding(self):
        self.prepare_direct_inputs()
        cfg = self.spec["component"]
        inactive,_,record = read_json(self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json",
                                      self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"Exact inactive Foundation177 and relaxed-witness component binding")
        binding = {
            "schema":cfg["binding_schema"],"state":cfg["active_state"],"supplier_mode":cfg["supplier_mode"],
            "controller_record":native_pin(cfg["controller"]),"scope_record":native_pin(cfg["scope"]),
            "foundation_authority":self.scope["foundation_authority"]["record"],
            "source_commit":self.source["source_commit"],"base_commit":self.source["base_commit"],
            "run_id":self.source["run_id"],"job_id":self.job_id,"attempt":1,
            "workflow_name":self.spec["workflow"]["name"],"job_name":self.spec["workflow"]["job_key"],
            "root_input_review":self.source["root_host_review"],
            "current_host_source_review":self.source["root_host_review"],
            "input_root":str(self.inputs),"runtime_root":str(self.runtime),
            "whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"]),
            "current_carrier_record":native_pin(self.archive_record),
            "foundation_copy_receipt_record":native_pin(self.foundation_copy_record),
            "provider_requests_by_component":0,"accepted_dependency_native_runs":0,"current_native_prior_attempts":0}
        require(set(binding) == set(inactive) == set(cfg["binding_keys"]),
                "Inactive/current native binding key sets differ")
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
        gate = self.component.Foundation177AndRelaxedWitness(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        # The literal native carrier_path branch separately protects the whole current403 file.
        # Register the other exact custody inputs without a second whole-archive registration.
        protected = {
            self.out/self.spec["paths"]["runtime_zip"]:self.runtime_archive_record,
            self.out/self.spec["paths"]["current_primary_binding"]:self.current_primary_binding_record,
            self.out/"receipts/current-component-binding.json":identity(raw),
            self.out/self.spec["foundation_copy_contract"]["export_member"]:self.foundation_copy_record,
            self.out/"receipts/current403-runtime-validation.json":self.parent_validation_record}
        protected.update({self.workspace/safe_relative(name):record for name,record in self.source["source_records"].items()})
        protected.update({self.out/safe_relative(name):projected(record)
                          for name,record in self.parent_selected_records.items()})
        for path,expected in protected.items():
            actual = self.g.file_record(path,expected["bytes"])
            expected_record(projected(actual),projected(expected),"Protected current custody "+str(path))
            gate.protected_inputs[str(path)] = actual
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "Native preparation must start with no project objects")
        self.component_started = True
        self.status = "RUNNING_ONLY_FIVE177_THEN_RELAXED_WITNESS"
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
        require(failure is None,"Foundation177 and relaxed-witness native gate failed; all present originals remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        require(expected_raw == {"foundation177-relaxed-foundation-validation.json",
                "foundation177-relaxed-acceptance.json","attempt-result.json"},
                "Foundation177 and relaxed-witness required native extras changed")
        for phase in ("before-native","after-native"):
            name = "compiler-"+phase
            expected_raw.add(name+".json")
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
        for number in range(1,19):
            name = str(number).zfill(2)+"-"+("compile","replay","audit")[(number-1)%3]
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
            expected_raw.update(prefix+"/"+name+".json" for prefix in ("stage-inputs","stage-results"))
        require(len(expected_raw) == 121 and set(gate.raw_exporter.completed) == expected_raw
                and not gate.raw_exporter.missing_members and not gate.export_errors,
                "Complete literal121 native originals were not exported")
        self.status = gate.status
        self.remaining()
        expected_record(file_record(self.out/self.spec["paths"]["archive"],
                                    self.spec["parent"]["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole current403 after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and sole current403 primary require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current403(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self,failure):
        supplied = self.foundation_copy_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-foundation177-relaxed-witness-current403-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_177_RELAXED_WITNESS_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current403_record":self.archive_record,
            "current403_authenticated":self.current_parent_authenticated,
            "current_primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":self.spec["parent"]["runtime_authority_record"],
            "root_parent_custody_review_record":self.authority["outer_review"],
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "parent_validation_record":self.parent_validation_record,
            "foundation_copy_record":self.foundation_copy_record,
            "foundation_context_input_records":self.foundation_context_records,
            "foundation_input_objects_supplied":1 if supplied else 0,
            "foundation_input_files_supplied":2 if supplied else 0,
            "direct_input_file_count":3 if supplied else 0,
            "parent_context_custody_records":self.parent_context_custody_records,
            "parent_context_custody_member_prefix":"parent403/context-original/",
            "accepted399_context_records":self.accepted399_context_records,
            "accepted399_context_member_prefix":"parent399/context-original/",
            "parent_context_custody_is_native_admission":False,
            "completed_prefix_custody":self.completed_prefix_custody,
            "other_parent_project_objects_installed":0,"parent_native_acceptance_required":False,
            "charged_prior_native_costs":self.spec["native_prior_debits"],
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_component":0,"native_scope":self.spec["counts"],
            "elapsed_seconds":time.monotonic()-self.started},self.out)


def export_original_component_binding(spec, out):
    """Export only present current binding and Foundation-copy originals, separately from the literal121 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-foundation177-relaxed-witness-host-original-binding-copy-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "FOUNDATION177_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9800000000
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


def retire_verified_runtime_scratch(spec,out,remaining):
    """Release only reproducible R95 expansion after native close, before either upload."""
    cfg = spec["runtime_retirement"]
    runtime = root_directory(os.environ["RUNNER_TEMP"])/safe_relative(spec["paths"]["runtime_directory"])
    source = {"source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
              "attempt":os.environ.get("GITHUB_RUN_ATTEMPT")}
    base = {"schema":cfg["schema"],**source,"schedule":cfg["schedule"],
            "retained_runtime_zip":spec["paths"]["runtime_zip"],"whole_current403_removed":False,
            "native_outputs_removed":False,"original_evidence_removed":False,
            "provider_requests":0,"native_processes":0}
    if not runtime.exists() and not runtime.is_symlink():
        return new_json(out/cfg["receipt"],{**base,"status":"NO_EXPANDED_RUNTIME_PRESENT",
            "logical_verified_bytes_removed":0,"retired":False},out)
    root_directory(str(runtime))
    result_path = out/"receipts/host-result.json"
    if not result_path.exists():
        return new_json(out/cfg["receipt"],{**base,"status":"SCRATCH_RETAINED_NO_NATIVE_CLOSE_RECEIPT",
            "logical_verified_bytes_removed":0,"retired":False},out)
    host,_,host_record = read_json(result_path,spec["limits"]["small_json_bytes"])
    if host.get("component_closed") is not True:
        return new_json(out/cfg["receipt"],{**base,"status":"SCRATCH_RETAINED_NATIVE_NOT_CLOSED",
            "host_result_record":host_record,"logical_verified_bytes_removed":0,"retired":False},out)
    require(host["schema"] == "p196-foundation177-relaxed-witness-current403-host-result-v1"
            and host["source_commit"] == source["source_commit"]
            and str(host["run_id"]) == source["run_id"] and host["attempt"] == 1
            and host["component_started"] is True,
            "Runtime retirement requires the genuine current closed native attempt")
    zip_record = file_record(out/spec["paths"]["runtime_zip"],spec["runtime"]["zip_max_bytes"],tick=remaining)
    expected_record(zip_record,spec["runtime_archive_record"],"Retained exact R95 before scratch retirement")
    materialization,_,materialization_record = read_json(out/"receipts/runtime-materialization.json",
                                                         spec["limits"]["small_json_bytes"])
    require(materialization["schema"] == "p196-original18-exact-r95-runtime-materialization-v1"
            and materialization["status"] == "COMPLETE_PINNED4672_RUNTIME_MATERIALIZED"
            and materialization["runtime_root"] == str(runtime)
            and materialization["expanded_regular_files"] == 4672
            and materialization["complete_frozen_runtime_validator_executed"] is True
            and materialization["host_runtime_provider_request_attempts"] == 0,
            "Only the exact completed runtime expansion may be retired")
    expected_record(projected(materialization["archive_record"]),zip_record,"Original runtime materialization ZIP")
    manifest,manifest_raw,manifest_record = read_json(out/"receipts/runtime-manifest.original.json",
                                                      spec["limits"]["runtime_manifest_bytes"])
    expected_record(manifest_record,projected(materialization["manifest_record"]),"Retained complete runtime manifest")
    require(manifest_record["sha256"] == spec["runtime"]["manifest_sha256"],"Wrong exact retained manifest")
    mirror = file_record(runtime/spec["runtime"]["manifest_relative_path"],
                         spec["limits"]["runtime_manifest_bytes"],tick=remaining)
    expected_record(mirror,manifest_record,"Expanded runtime manifest before retirement")
    tar_record = file_record(runtime/"runtime.tar.gz",spec["runtime"]["zip_max_bytes"],tick=remaining)
    expected_record(tar_record,projected(materialization["tar_record"]),"Redundant exact tar before retirement")
    expected = {}
    expected_dirs = set()
    total = 0
    for row in manifest["files"]:
        remaining()
        name = row["path"]
        relative = safe_relative(name)
        require(name not in expected and relative.parts[0] == "runtime"
                and row["type"] in ("file","directory","symlink"),"Malformed pinned runtime retirement inventory")
        expected[name] = row
        expected_dirs.update(parent.as_posix() for parent in relative.parents if str(parent) != ".")
        if row["type"] == "directory":
            expected_dirs.add(name)
        elif row["type"] == "file":
            actual = file_record(runtime/relative,row["bytes"],tick=remaining)
            require(actual["bytes"] == row["bytes"] and actual["sha256"] == row["sha256"],
                    "Immutable runtime leaf changed before retirement: "+name)
            total += actual["bytes"]
        else:
            path = runtime/relative
            require(path.is_symlink() and os.readlink(path) == row["target"]
                    and path.resolve(strict=False).is_relative_to(runtime),
                    "Pinned runtime link changed before retirement")
    leaves = {name for name,row in expected.items() if row["type"] != "directory"}
    observed = set()
    for directory,dirs,names in os.walk(runtime,followlinks=False):
        remaining()
        for name in list(dirs):
            path = Path(directory)/name
            rel = path.relative_to(runtime).as_posix()
            if path.is_symlink():
                require(rel in leaves and expected[rel]["type"] == "symlink",
                        "Unexpected runtime directory symlink")
                observed.add(rel)
                dirs.remove(name)
            else:
                require(rel in expected_dirs and path.is_dir(),"Unexpected runtime retirement directory")
        for name in names:
            relative = (Path(directory)/name).relative_to(runtime).as_posix()
            observed.add(relative)
    extra = {spec["runtime"]["manifest_relative_path"],"runtime.tar.gz"}
    require(observed == leaves|extra and sum(row["type"] == "file" for row in expected.values()) == 4672
            and total == materialization["expanded_regular_bytes"] <= spec["limits"]["runtime_total_file_bytes"],
            "Whole runtime expansion differs before bounded retirement")
    free_before = shutil.disk_usage(runtime.parent).free
    logical = total+manifest_record["bytes"]+tar_record["bytes"]
    remaining()
    shutil.rmtree(runtime)
    remaining()
    require(not runtime.exists() and not runtime.is_symlink(),"Expanded runtime was not completely retired")
    expected_record(file_record(out/spec["paths"]["runtime_zip"],spec["runtime"]["zip_max_bytes"],tick=remaining),
                    zip_record,"Retained original R95 after scratch retirement")
    return new_json(out/cfg["receipt"],{**base,"status":"VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED",
        "retired":True,"host_result_record":host_record,"materialization_record":materialization_record,
        "manifest_record":manifest_record,"runtime_zip_record":zip_record,"tar_record":tar_record,
        "expanded_regular_files":4672,"expanded_regular_bytes":total,
        "logical_verified_bytes_removed":logical,"observed_free_bytes_before":free_before,
        "observed_free_bytes_after":shutil.disk_usage(runtime.parent).free,
        "free_space_delta_is_not_logical_byte_count":True},out)


def collect(spec):
    """Retain whole current403, direct runtime and all present original current evidence on every outcome."""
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
            require(observed["schema"] == "p196-foundation177-relaxed-witness-current403-request-event-v1"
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
    try:
        retire_verified_runtime_scratch(spec,out,remaining)
    except BaseException as error:
        errors.append({"phase":"verified-runtime-retirement",**failure_record(error)})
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
            errors.append({"phase":"whole-current403","message":"Wrong complete versus partial original custody"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime == spec["runtime_archive_record"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"exact-runtime-archive","message":"Wrong exact current runtime ZIP"})
    binding_member = spec["paths"]["current_primary_binding"]
    if binding_member in files and files[binding_member] != spec["parent"]["primary_binding_record"]:
        errors.append({"phase":"current403-binding-original","message":"Wrong exact original binding bytes"})

    inputs_supplied = False
    copy_member = spec["foundation_copy_contract"]["export_member"]
    if copy_member in files:
        try:
            copy,_,record = read_json(out/copy_member,spec["host_binding_export"]["per_file_bytes"])
            require(set(copy) == set(spec["foundation_copy_contract"]["required_fields"])
                    and copy["schema"] == spec["foundation_copy_contract"]["schema"]
                    and copy["status"] == spec["foundation_copy_contract"]["status"]
                    and copy["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(copy["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and copy["attempt"] == 1
                    and copy["copied_files"] == spec["foundation"]["context"]
                    and copy["foundation_authority"] == spec["foundation"]["authority_record"]
                    and native_pin(copy["historical_compact_record"]) == native_pin(spec["foundation"]["historical_compact_record"])
                    and copy["runtime_manifest_sha256"] == spec["runtime"]["manifest_sha256"]
                    and copy["runtime_regular_file_count"] == 4672
                    and copy["current_carrier_fully_authenticated"] is True
                    and copy["current_context_fully_authenticated"] is True
                    and copy["current_runtime_fully_authenticated"] is True
                    and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                    and copy["native_acceptance_claimed"] is False
                    and all(copy[k] == 0 for k in ("other_parent_project_objects_installed",
                        "accepted_dependency_compiles","accepted_dependency_replays","accepted_dependency_audits",
                        "historical_archive_extractions","historical_archive_endpoint_requests",
                        "current_native_prior_attempts","native_processes_by_reader")),
                    "Wrong genuine direct403 Foundation-copy original")
            expected_record(record,files[copy_member],"Collected current Foundation-copy original")
            require(verified and runtime_verified,"Current403 whole archive and runtime must remain complete")
            expected_record(projected(copy["current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Current copy binds physical395")
            expected_record(projected(copy["current_runtime_archive_record"]),runtime,"Current copy exact runtime")
            input_prefix = spec["paths"]["input_output_directory"]+"/"
            required = {"foundation-context/"+name:native_pin(value) for name,value in spec["foundation"]["context"].items()}
            required[spec["foundation_copy_contract"]["input_member"]] = native_pin(record)
            require(len(required) == 3
                    and {name[len(input_prefix):] for name in files if name.startswith(input_prefix)} == set(required),
                    "Complete three-file native input custody is required")
            for relative,expected in required.items():
                expected_record(files[input_prefix+relative],projected(expected),"Preserved current direct input "+relative)
            inputs_supplied = True
        except BaseException as error:
            errors.append({"phase":"direct403-foundation-copy-custody",**failure_record(error)})
    completed_prefix = None
    parent_context = {name[len("parent403/context-original/"):]:native_pin(record)
                      for name,record in files.items() if name.startswith("parent403/context-original/")}
    accepted399_context = {name[len("parent399/context-original/"):]:native_pin(record)
                           for name,record in files.items() if name.startswith("parent399/context-original/")}
    if "receipts/current403-runtime-validation.json" in files:
        try:
            validation,_,record = read_json(out/"receipts/current403-runtime-validation.json",
                                             spec["limits"]["small_json_bytes"])
            require(validation["schema"] == "p196-foundation177-relaxed-witness-current403-runtime-validation-v1"
                    and validation["status"] ==
                        "WHOLE_CURRENT403_AUTHENTICATED_FOUNDATION_R95_AND_SEPARATE_ACCEPTED_CONTEXTS"
                    and validation["parent_context_custody_records"] == parent_context ==
                        byte_context(spec["parent_context_custody"]["accepted403"]["context"])
                    and validation["accepted399_context_records"] == accepted399_context ==
                        byte_context(spec["parent_context_custody"]["accepted399"]["context"])
                    and len(parent_context) == 11 and len(accepted399_context) == 8
                    and validation["parent_context_custody_is_native_admission"] is False
                    and validation["parent_target_objects_installed"] == 0
                    and validation["all_current403_members_authenticated"] is True
                    and validation["native_acceptance_claimed"] is False,
                    "Exact admitted403 and399 contexts must remain separate custody")
            expected_record(projected(validation["whole_current403_record"]),files[spec["paths"]["archive"]],
                            "Preserved whole403 custody receipt")
            expected_record(projected(validation["primary_binding_record"]),
                            spec["parent"]["primary_binding_record"],"Original403 binding custody")
            completed_prefix = validation["completed_prefix_custody"]
            require(completed_prefix["status"] == "ADMITTED403_AND399_CONTEXTS_PRESERVED_OUTSIDE_FOUNDATION177"
                    and completed_prefix["accepted403"]["context"] == parent_context
                    and completed_prefix["accepted399"]["context"] == accepted399_context
                    and completed_prefix["new_native_prior_costs"] == spec["native_prior_debits"]
                    and completed_prefix["parent_target_objects_installed"] == 0
                    and completed_prefix["accepted_dependency_native_runs"] == 0
                    and completed_prefix["new_mathematical_credit_by_host"] == 0,
                    "Preserved completed contexts cannot change the new six-module native cohort")
        except BaseException as error:
            errors.append({"phase":"parent-context-custody","error":failure_record(error)})
    result = {
        "schema":"p196-foundation177-relaxed-witness-current403-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "current403_parent_artifact":art,"whole_current403_verified":verified,
        "whole_current403_member":spec["paths"]["archive"] if verified else None,
        "original_current403_binding":files.get(binding_member),
        "runtime_authority_record":spec["parent"]["runtime_authority_record"],
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_runtime_space_plan":files.get("receipts/runtime-space-plan.json"),
        "observed_runtime_retirement":files.get(spec["runtime_retirement"]["receipt"]),
        "observed_current403_validation":files.get("receipts/current403-runtime-validation.json"),
        "observed_foundation_copy_original":files.get(copy_member),
        "observed_current_component_binding":files.get("receipts/current-component-binding.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_foundation177_acceptance":files.get("child/evidence/foundation177-relaxed-acceptance.json"),
        "foundation_input_objects_supplied":1 if inputs_supplied else 0,
        "foundation_input_files_supplied":2 if inputs_supplied else 0,
        "direct_input_file_count":3 if inputs_supplied else 0,
        "parent_context_custody_records":parent_context,
        "parent_context_custody_member_prefix":"parent403/context-original/",
        "accepted399_context_records":accepted399_context,
        "accepted399_context_member_prefix":"parent399/context-original/",
        "parent_context_custody_is_native_admission":False,
        "completed_prefix_custody":completed_prefix,
        "other_parent_project_objects_installed":0,"parent_native_acceptance_required":False,
        "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
        "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
        "provider_requests_by_component":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,
        "native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False,
        "reusable_compact_phase":"SEPARATE_POST_PRIMARY_CREATION_WITH_EXACT_OBSERVATIONS",
        "reusable_compact_created_by_collector":False,
        "reusable_compact_policy":spec["reusable_compact"],
        "current_primary_zip_created_by_host":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("FOUNDATION177_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":record,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current403_verified":verified,"exact_runtime_archive_verified":runtime_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,
        "parent_context_custody_files":len(parent_context),
        "accepted399_context_custody_files":len(accepted399_context),
        "observed_runtime_retirement":files.get(spec["runtime_retirement"]["receipt"]),
        "parent_target_native_admission":False,
        "native_acceptance":False},sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial direct custody; all available originals remain uploaded")



def compact_json(path, files, member, maximum, tick):
    require(member in files,"Missing compact provenance original: "+member)
    record,raw = file_record(path/safe_relative(member),maximum,True,tick=tick)
    expected_record(record,projected(files[member]),"Compact original "+member)
    return original_json(raw,member),raw,record


def compact_worker_prefix(spec, out, files, scope, tick):
    """Select only complete worker-reported triples; separate admission remains mandatory."""
    attempt,_,attempt_record = compact_json(out,files,"child/evidence/attempt-result.json",
                                            spec["limits"]["small_json_bytes"],tick)
    require(attempt["schema"] == "p196-foundation177-relaxed-witness-attempt-v1"
            and attempt["partial_object_presence_is_not_acceptance"] is True
            and attempt["prior_native_costs"] == spec["native_prior_debits"]
            and attempt["native_group_caps"] == spec["native_group_caps"]
            and attempt["retained_prefix_native_runs"] == 0
            and attempt["provider_requests_by_component"] == 0
            and attempt["canonical_ledger_written"] is False,
            "Compact cannot broaden the literal native attempt")
    targets = scope["targets"]
    accepted = attempt["accepted_fresh_modules"]
    require(type(accepted) is dict and set(accepted) <= {r["module"] for r in targets},
            "Unexpected worker-accepted module")
    require(set(accepted) == {r["module"] for r in targets[:len(accepted)]},
            "Only the contiguous completed prefix may enter the compact")
    objects,triples = {},{}
    for index,row in enumerate(targets[:len(accepted)]):
        value = accepted[row["module"]]
        require(value["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
                and value["endpoints"] == row["endpoints"]
                and value["full_statements"] == row["full_statements"]
                and value["supplemental_statements"] == row["supplemental_statements"]
                and value["full_audit_example_count"] == row["audit_examples"]
                and value["primary_explicit_arguments"] == row["primary_explicit_arguments"]
                and value["supplemental_explicit_arguments"] == 0
                and value["ledger_written"] is False and value["canonical_replay_key"] is None
                and value["trace"] is None,"Changed worker prefix interface")
        expected_record(projected(value["source"]),projected(row["source"]),"Worker prefix source")
        object_member = "child/context/"+row["context_object"]
        require(object_member in files,"Missing completed-prefix object")
        expected_record(projected(files[object_member]),projected(value["object"]),"Prefix object")
        stages,previous_after = [],None
        for offset,kind in enumerate(("compile","replay","audit"),1):
            name = str(index*3+offset).zfill(2)+"-"+kind
            member = "child/evidence/stage-results/"+name+".json"
            stage,_,record = compact_json(out,files,member,spec["limits"]["small_json_bytes"],tick)
            process,_,process_record = compact_json(out,files,
                "child/evidence/stages/"+name+"/process-result.json",spec["limits"]["small_json_bytes"],tick)
            require(stage["schema"] == "p196-original18-native-stage-v1"
                    and stage["status"] == "PASS" and stage["module"] == row["module"]
                    and stage["classification"] == "NEW_SOURCE" and stage["kind"] == kind
                    and stage["error"] is None and stage["process"] == process
                    and process["status"] == "PASS" and process["returncode"] == 0
                    and process["timed_out"] is False and process["raw_streams_complete"] is True
                    and process["failure"] is None and process["cleanup_error"] is None
                    and process["warning_seen"] is False and process["stream_limit_exceeded"] is False
                    and process["interrupted_signal"] is None
                    and process["residual_group_after_leader_exit"] is False,
                    "Incomplete original triple cannot support compact prefix selection")
            after = stage["context_after"]
            require(type(after) is dict and row["context_object"] in after,"Missing prefix object epoch")
            expected_record(projected(after[row["context_object"]]),projected(value["object"]),
                            "Original stage object bytes")
            if previous_after is not None:
                require(stage["context_before"] == previous_after and after == previous_after,
                        "Replay/audit must retain the compiled epoch")
            previous_after = after
            stages.append({"name":name,"stage_record":record,"process_record":process_record})
        objects[object_member] = projected(value["object"])
        triples[row["module"]] = stages
    excluded = {"child/context/"+r["context_object"]:projected(files["child/context/"+r["context_object"]])
                for r in targets if "child/context/"+r["context_object"] in files
                and "child/context/"+r["context_object"] not in objects}
    return {"attempt_record":attempt_record,"attempt":attempt,"accepted_modules":accepted,
            "accepted_object_members":objects,"complete_triple_records":triples,
            "failed_or_unaccepted_object_members_excluded":excluded,
            "completed_prefix_requires_separate_root_and_peer_admission":True,
            "new_mathematical_credit_by_compactor":0}


def compact_selection(spec, out, binding, binding_record, tick):
    p = spec["reusable_compact"]
    files = binding["files"]
    require(type(files) is dict and binding["schema"] ==
            "p196-foundation177-relaxed-witness-current403-complete-custody-v1"
            and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
            and not binding["custody_errors"] and not binding["unverified_diagnostic_files"]
            and not binding["fallback_upload_paths"] and binding["whole_current403_verified"] is True
            and binding["exact_runtime_archive_verified"] is True
            and binding["whole_current403_member"] == spec["paths"]["archive"]
            and binding["current403_parent_artifact"] == spec["parent"]["artifact"]
            and binding["foundation_input_objects_supplied"] == 1
            and binding["foundation_input_files_supplied"] == 2
            and binding["direct_input_file_count"] == 3
            and binding["other_parent_project_objects_installed"] == 0,
            "Compact requires complete primary custody and exact Foundation-only installation")
    require(binding["source_commit"] == os.environ["GITHUB_SHA"]
            and binding["run_id"] == os.environ["GITHUB_RUN_ID"]
            and binding["attempt"] == os.environ["GITHUB_RUN_ATTEMPT"],
            "Compact/current primary execution mismatch")
    source,_,source_record = compact_json(out,files,"receipts/source-preflight.json",
                                        spec["limits"]["small_json_bytes"],tick)
    require(source["status"] == "EXACT_SOURCE_GATE_PASSED"
            and len(source["source_records"]) == spec["source_preflight_count"]
            and source["source_commit"] == binding["source_commit"],
            "Compact source provenance is incomplete")
    scope_path = "source/"+(spec["component"]["directory"]+"/scope.json").replace("/","__")
    scope,_,scope_record = compact_json(out,files,scope_path,spec["limits"]["small_json_bytes"],tick)
    expected_record(scope_record,spec["component"]["scope"],"Frozen native compact scope")
    prefix = compact_worker_prefix(spec,out,files,scope,tick)
    for key in ("source_commit","run_id","attempt"):
        require(str(prefix["attempt"][key]) == str(binding[key]),"Compact attempt/current binding mismatch")
    retirement,_,retirement_record = compact_json(out,files,spec["runtime_retirement"]["receipt"],
                                                 spec["limits"]["small_json_bytes"],tick)
    require(retirement["status"] == "VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED"
            and retirement["retired"] is True
            and not (out.parent/spec["paths"]["runtime_directory"]).exists(),
            "Expanded runtime must be verified and retired before compact creation")
    selected = {}
    def include(member, record=None):
        safe_relative(member)
        require(member in files and member not in selected,"Missing or duplicate compact member")
        require(len(member.encode("utf-8")) <= 1024,"Compact member name bound")
        if record is not None:
            expected_record(projected(files[member]),projected(record),"Compact selected "+member)
        selected[member] = projected(files[member])
    include(spec["paths"]["runtime_zip"],spec["runtime_archive_record"])
    for relative,record in spec["foundation"]["context"].items():
        include("child/context/"+relative,record)
    for row in scope["targets"]:
        include("child/context/"+row["context_source"],row["source"])
        include("child/context/"+row["context_audit"],row["audit"])
    for member,record in prefix["accepted_object_members"].items():
        include(member,record)
    roots = ("source/","metadata/","receipts/","child/evidence/","parent403/","parent399/")
    for member in sorted(files):
        if member in selected:
            continue
        if member.startswith(roots):
            require(not member.endswith((".zip",".tar",".tar.gz")),"Historical archives are excluded from compact")
            include(member)
    for path,record in source["source_records"].items():
        member = "source/"+path.replace("/","__")
        require(member in selected,"Missing complete current source in compact")
        expected_record(selected[member],projected(record),"Compact source closure")
    for member in prefix["failed_or_unaccepted_object_members_excluded"]:
        require(member not in selected,"Unaccepted candidate object entered compact")
    require(spec["paths"]["archive"] not in selected
            and all(not m.startswith("original/") for m in selected),
            "Whole current/historical archive cannot enter reusable compact")
    for directory,context in (("parent403/context-original/",spec["parent_context_custody"]["accepted403"]["context"]),
                              ("parent399/context-original/",spec["parent_context_custody"]["accepted399"]["context"])):
        for relative,record in context.items():
            expected_record(selected[directory+relative],projected(record),"Separate admitted context custody")
    require(p["primary_binding_member"] not in selected,"Compact provenance binding path collision")
    selected[p["primary_binding_member"]] = binding_record
    require(len(selected) <= p["max_selected_files"]
            and sum(r["bytes"] for r in selected.values()) <= p["max_payload_bytes"],
            "Selected compact exceeds finite count or payload cap")
    return selected,prefix,source,source_record,retirement_record


def compact_zip_member(archive, name, path, expected, maximum, tick):
    import hashlib
    root_directory(str(path.parent))
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and before.st_size == expected["bytes"],"Unsafe compact source")
    info = zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0))
    info.create_system,info.external_attr,info.compress_type = 3,(stat.S_IFREG|0o444)<<16,zipfile.ZIP_STORED
    info.file_size = expected["bytes"]
    sha = hashlib.sha256()
    git_hash = hashlib.sha1(("blob "+str(before.st_size)+"\0").encode("ascii"))
    total = 0
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as source:
        require(h.fingerprint(os.fstat(source.fileno())) == h.fingerprint(before),"Compact open changed")
        with archive.open(info,"w",force_zip64=True) as target:
            while True:
                tick()
                chunk = source.read(1048576)
                if not chunk:
                    break
                total += len(chunk)
                require(total <= expected["bytes"],"Compact source grew")
                sha.update(chunk)
                git_hash.update(chunk)
                target.write(chunk)
                require(archive.fp.tell() <= maximum,"Compact ZIP bound exceeded")
        after_fd = os.fstat(source.fileno())
    after = path.lstat()
    require(h.fingerprint(before) == h.fingerprint(after_fd) == h.fingerprint(after),
            "Compact source epoch changed")
    record = {"bytes":total,"sha256":sha.hexdigest(),"computed_git_blob":git_hash.hexdigest()}
    expected_record(record,expected,"Compact streamed member "+name)
    return record


def verify_compact_zip(path, expected_files, maximum, tick):
    import hashlib
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink()
            and 0 < before.st_size <= maximum,"Wrong compact archive")
    with zipfile.ZipFile(path,"r") as archive:
        entries = archive.infolist()
        require(len(entries) == len(expected_files) and len({x.filename for x in entries}) == len(entries)
                and {x.filename for x in entries} == set(expected_files),
                "Compact ZIP exact member set mismatch")
        for item in entries:
            tick()
            safe_relative(item.filename)
            expected = expected_files[item.filename]
            require(not item.is_dir() and item.compress_type == zipfile.ZIP_STORED
                    and not item.flag_bits&1 and item.file_size == expected["bytes"]
                    and stat.S_ISREG(item.external_attr>>16),"Unsafe compact ZIP member")
            sha = hashlib.sha256()
            git_hash = hashlib.sha1(("blob "+str(item.file_size)+"\0").encode("ascii"))
            total = 0
            with archive.open(item,"r") as stream:
                while True:
                    tick()
                    chunk = stream.read(1048576)
                    if not chunk:
                        break
                    total += len(chunk)
                    require(total <= item.file_size,"Compact member expanded beyond declaration")
                    sha.update(chunk)
                    git_hash.update(chunk)
            expected_record({"bytes":total,"sha256":sha.hexdigest(),
                             "computed_git_blob":git_hash.hexdigest()},expected,"Compact ZIP member bytes")
    require(h.fingerprint(before) == h.fingerprint(path.lstat()),"Compact ZIP changed during readback")
    return file_record(path,maximum,tick=tick)



def compact(spec):
    """Post-primary derivative only; creation-only reports never imply a reusable ZIP."""
    started = time.monotonic()
    cfg = spec["reusable_compact"]
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    out = tmp/spec["paths"]["output_directory"]
    destination = tmp/cfg["output_directory"]
    require(destination != out and not destination.exists() and not destination.is_symlink(),
            "Compact output must be a fresh separate owned directory")
    destination.mkdir(mode=0o700)
    partial = destination/(cfg["archive_file"]+".partial")
    final = destination/cfg["archive_file"]
    creation = destination/cfg["creation_file"]
    report = {
        "schema":cfg["creation_schema"],"status":"OMITTED_NO_REUSABLE_COMPACT",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "primary_upload_outcome":os.environ.get("FOUNDATION177_PRIMARY_UPLOAD_OUTCOME"),
        "primary_binding_record":None,"archive_record":None,"compact_binding_record":None,
        "archive_file":cfg["archive_file"],"archive_prefix":cfg["archive_prefix"],
        "usable_compact":False,"created":False,"selected_files":0,"selected_payload_bytes":0,
        "selected_completed_prefix_modules":[],"excluded_unaccepted_object_records":{},
        "observed_free_bytes_before":None,"observed_free_bytes_after":None,
        "required_free_bytes":None,"projected_zip_envelope_bytes":None,
        "zip_roundtrip_all_member_bytes_verified":False,"primary_mutated":False,
        "whole_parent_preserved_in_primary":False,"whole_parent_members_selected":0,
        "runtime_retirement_record":None,"current_primary_artifact":None,"compact_artifact":None,
        "current_artifact_metadata_binding_pending":True,"creation_only_upload_allowed":True,
        "native_verdict_changed":False,"new_mathematical_credit":0,
        "completed_prefix_requires_separate_root_and_peer_admission":True,
        "provider_requests":0,"native_processes":0,"historical_archive_extractions":0,
        "missing_bytes_synthesized":0,"failure":None,"partial_derivative_removed":False}
    writing_started = False
    def tick():
        require(time.monotonic()-started < cfg["wall_seconds"],"Compact creation finite wall budget")
    try:
        require(report["primary_upload_outcome"] == "success",
                "Complete primary upload must precede compact creation")
        root_directory(str(out))
        binding,binding_raw,binding_record = read_json(out/spec["paths"]["binding"],
                                                      spec["limits"]["primary_binding_bytes"])
        report["primary_binding_record"] = binding_record
        selected,prefix,source,source_record,retirement_record = compact_selection(
            spec,out,binding,binding_record,tick)
        report["runtime_retirement_record"] = retirement_record
        selected_bytes = sum(row["bytes"] for row in selected.values())
        compact_binding = {
            "schema":cfg["binding_schema"],"status":"EXACT_SELECTED_REUSABLE_CUSTODY_NOT_NEW_ADMISSION",
            "source_commit":binding["source_commit"],"base_commit":source["base_commit"],
            "run_id":binding["run_id"],"attempt":binding["attempt"],
            "source_preflight_record":source_record,"primary_binding_record":binding_record,
            "primary_binding_member":cfg["primary_binding_member"],
            "current_parent_artifact":spec["parent"]["artifact"],
            "current_parent_root_adoption_record":spec["parent"]["runtime_authority_record"],
            "current_parent_independent_review_record":spec["parent"]["independent_review_record"],
            "native_controller_record":spec["component"]["controller"],
            "native_scope_record":spec["component"]["scope"],"native_counts":spec["counts"],
            "runtime_archive_member":spec["paths"]["runtime_zip"],
            "runtime_archive_record":spec["runtime_archive_record"],
            "runtime_manifest_sha256":spec["runtime"]["manifest_sha256"],
            "runtime_regular_file_count":4672,"runtime_retirement_record":retirement_record,
            "files":selected,"selected_files":len(selected),"selected_payload_bytes":selected_bytes,
            "worker_attempt_record":prefix["attempt_record"],
            "worker_completed_prefix_modules":list(prefix["accepted_modules"]),
            "worker_completed_prefix_triples":prefix["complete_triple_records"],
            "accepted_object_members":prefix["accepted_object_members"],
            "excluded_unaccepted_object_records":prefix["failed_or_unaccepted_object_members_excluded"],
            "accepted403_context":spec["parent_context_custody"]["accepted403"],
            "accepted399_context":spec["parent_context_custody"]["accepted399"],
            "historical_contexts_are_separate_custody_only":True,
            "whole_parent_preserved_in_primary":True,"whole_parent_members_selected":0,
            "primary_upload_step_success_observed":True,"current_primary_artifact":None,
            "compact_artifact":None,"current_artifact_metadata_binding_pending":True,
            "primary_mutated":False,"provider_requests":0,"native_processes":0,
            "historical_archive_extractions":0,"missing_bytes_synthesized":0,
            "new_mathematical_credit":0,"partial_prefix_is_batch_success":False,
            "completed_prefix_requires_separate_root_and_peer_admission":True}
        compact_raw = h.json_bytes(compact_binding)
        compact_record = identity(compact_raw)
        require(len(compact_raw) <= cfg["max_manifest_bytes"],"Compact binding exceeds its cap")
        envelope = selected_bytes+len(compact_raw)+(len(selected)+1)*2304+65536
        require(envelope <= cfg["max_archive_bytes"],"Finite ZIP envelope exceeds compact cap")
        free = shutil.disk_usage(tmp).free
        required_free = max(cfg["minimum_free_bytes"],envelope+1073741824)
        report.update(observed_free_bytes_before=free,required_free_bytes=required_free,
                      projected_zip_envelope_bytes=envelope,selected_files=len(selected),
                      selected_payload_bytes=selected_bytes,
                      selected_completed_prefix_modules=list(prefix["accepted_modules"]),
                      excluded_unaccepted_object_records=prefix["failed_or_unaccepted_object_members_excluded"])
        require(free >= required_free,"Insufficient observed free space for the bounded compact")
        expected_members = {cfg["archive_prefix"]+name:record for name,record in selected.items()}
        expected_members[cfg["archive_prefix"]+cfg["binding_member"]] = compact_record
        writing_started = True
        fd = os.open(partial,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
        with os.fdopen(fd,"wb") as target:
            with zipfile.ZipFile(target,"w",compression=zipfile.ZIP_STORED,allowZip64=True) as archive:
                for name,expected in sorted(selected.items()):
                    tick()
                    source_path = out/spec["paths"]["binding"] if name == cfg["primary_binding_member"] else out/safe_relative(name)
                    compact_zip_member(archive,cfg["archive_prefix"]+name,source_path,expected,
                                       cfg["max_archive_bytes"],tick)
                info = zipfile.ZipInfo(cfg["archive_prefix"]+cfg["binding_member"],date_time=(1980,1,1,0,0,0))
                info.create_system,info.external_attr,info.compress_type = 3,(stat.S_IFREG|0o444)<<16,zipfile.ZIP_STORED
                archive.writestr(info,compact_raw)
            target.flush()
            os.fsync(target.fileno())
        archive_record = verify_compact_zip(partial,expected_members,cfg["max_archive_bytes"],tick)
        expected_record(file_record(out/spec["paths"]["binding"],spec["limits"]["primary_binding_bytes"],tick=tick),
                        binding_record,"Unmodified original primary binding")
        require(not final.exists() and not final.is_symlink(),"Existing compact is forbidden")
        partial.rename(final)
        final.chmod(0o444)
        report.update(status="CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA",
                      created=True,usable_compact=True,archive_record=archive_record,
                      compact_binding_record=compact_record,whole_parent_preserved_in_primary=True,
                      zip_roundtrip_all_member_bytes_verified=True,
                      observed_free_bytes_after=shutil.disk_usage(tmp).free)
    except BaseException as error:
        report["status"] = "FAILED_REUSABLE_COMPACT_CREATION" if writing_started else "OMITTED_NO_REUSABLE_COMPACT"
        report["failure"] = failure_record(error)
        if partial.exists() and not partial.is_symlink() and partial.is_file():
            partial.unlink()
            report["partial_derivative_removed"] = True
        report["observed_free_bytes_after"] = shutil.disk_usage(tmp).free
    report["elapsed_seconds"] = time.monotonic()-started
    raw = h.json_bytes(report)
    require(len(raw) <= cfg["max_creation_bytes"],"Bounded compact creation report overflow")
    creation_record = new_bytes(creation,raw,destination)
    print(cfg["marker"]+" "+json.dumps({
        "schema":cfg["creation_schema"],"status":report["status"],"source_commit":report["source_commit"],
        "run_id":report["run_id"],"attempt":report["attempt"],
        "creation_record":creation_record,"archive_record":report["archive_record"],
        "compact_binding_record":report["compact_binding_record"],
        "primary_binding_record":report["primary_binding_record"],
        "created":report["created"],"usable_compact":report["usable_compact"],
        "selected_files":report["selected_files"],"selected_payload_bytes":report["selected_payload_bytes"],
        "selected_completed_prefix_modules":report["selected_completed_prefix_modules"],
        "runtime_retirement_record":report["runtime_retirement_record"],
        "creation_only_upload_allowed":True,"current_artifact_metadata_binding_pending":True,
        "whole_parent_members_selected":0,"native_verdict_changed":False,"new_mathematical_credit":0,
        "failure":report["failure"]},sort_keys=True,separators=(",",":")),flush=True)
    require(report["usable_compact"],"No reusable compact ZIP; creation-only report preserves the exact outcome")


def main():
    spec,raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"],["compact"]),"Use preflight, run, collect, or compact")
    if args == ["collect"]:
        collect(spec)
        return 0
    if args == ["compact"]:
        compact(spec)
        return 0
    workspace,tmp,source,component,scope,scope_raw,authority = source_preflight(spec,raw)
    if args == ["preflight"]:
        print("FOUNDATION177_SOURCE "+json.dumps({
            "status":source["status"],"source_commit":source["source_commit"],
            "selected_files":len(source["source_records"]),"new_source_compiles":6,
            "same_object_replays":6,"full_audits":6,"full_endpoints":12,"explicit_arguments":177,
            "planned_accepted_context_objects":1,"restored_project_objects":0,
            "other_parent_project_objects_installed":0,
            "accepted_dependency_native_runs":0,"historical_archive_extractions":0,"provider_requests":0,
            "observed_free_bytes_before_intake":source["observed_free_bytes_before_intake"],
            "minimum_free_bytes_before_intake":source["minimum_free_bytes_before_intake"]},
            sort_keys=True),flush=True)
        return 0
    host = Foundation177Current403Host(spec,raw,workspace,tmp,source,component,scope,scope_raw,authority)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("FOUNDATION177_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Foundation177 and relaxed-witness host failed; whole current403 and present originals are preserved")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
