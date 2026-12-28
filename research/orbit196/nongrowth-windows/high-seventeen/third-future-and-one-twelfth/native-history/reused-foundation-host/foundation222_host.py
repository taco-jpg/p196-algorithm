#!/usr/bin/env python3
"""One reusable177 compact artifact; exact Foundation/R95 and two Foundation222 modules only."""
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
SPEC_GIT = "2733d40e46ee17dc91978b5387a24b4ba37a463d"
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "foundation222_reusable177_custody_transport")
r95 = verified_module(HERE/"helpers/exact_r95.py", RUNTIME_HELPER, "foundation222_reusable177_exact_runtime")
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
            and spec["schema"] == "p196-foundation222-reusable177-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm",
            "Wrong exact Foundation222 host specification")
    require(spec["state"] in ("INACTIVE_SOURCE_ONLY_REUSABLE177_AUTHORITY_UNBOUND",
                             "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"),
            "Unknown inactive or bound compact parent state")
    require(spec["counts"] == {
        "new_modules":2,"full_endpoints":9,"explicit_arguments":222,"native_stages":6,
        "compiler_observations":2,"success_native_originals":49,
        "retained_parent_objects":1,"retained_parent_context_files":2,
        "initial_objects":1,"initial_context_files":6,"final_objects":3,"final_context_files":8,
        "direct_input_files":3,"accepted_dependency_native_runs":0,"other_parent_project_objects":0,
        "older_archive_extractions":0,"current_carrier_requests":1,"historical_endpoint_requests":0},
        "Changed frozen two-module scope")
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
    require(lim["parent_max_archive_bytes"] == 2149580800
            and lim["parent_expanded_bytes"] == lim["parent_uncompressed_bytes"] == 2148532224
            and lim["parent_regular_files"] == 2 and lim["parent_zip_entries"] == 8
            and lim["selected_parent_snapshot_bytes"] == 67108864
            and lim["runtime_total_file_bytes"] == 8589934592
            and lim["prepare_wall_seconds"] == 1800 and lim["overall_host_wall_seconds"] == 3300
            and lim["download_wall_seconds"] == 600 and lim["collection_wall_seconds"] == 360
            and lim["collection_total_bytes"] == 6442450944
            and lim["collection_file_limit"] == 4096
            and lim["minimum_free_bytes_before_intake"] == 8589934592,
            "Changed finite compact wrapper, primary or scratch boundary")
    require(spec["transport"]["path"] == spec["workflow"]["packet_directory"]+"/helpers/custody_transport.py"
            and spec["runtime_helper"]["path"] == spec["workflow"]["packet_directory"]+"/helpers/exact_r95.py"
            and spec["transport"]["record"] == TRANSPORT and spec["runtime_helper"]["record"] == RUNTIME_HELPER,
            "Exact helper paths and records must match the selected source closure")
    prod = spec["producer"]
    require(prod["host"]["computed_git_blob"] == "2b01ae2396676ca6f81cbc0a60082faaf27a068f"
            and prod["spec"]["computed_git_blob"] == "9b06559b4d7b416fe9bf0c6257565ff791900e95"
            and prod["workflow_record"]["computed_git_blob"] ==
                "d26d948daee24c76a4a08a4bddae6e0b7080c257"
            and prod["source_records"][prod["workflow"]["inactive_path"]] == prod["workflow_record"]
            and len(prod["source_records"]) == prod["selected_source_files"] == 47
            and prod["source_snapshot_mode"] == "FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"
            and prod["current_runtime_member"] == "runtime-cache/exact-r95.zip"
            and prod["current_context_prefix"] == "child/context/"
            and prod["native_acceptance_required"] is False and prod["parent_target_objects_installed"] == 0,
            "Wrong literal reusable177 producer or direct runtime/Foundation paths")
    require(spec["compact_intake"] == {
        "allowed_upload_roots":["","p196-foundation177-relaxed-witness-reusable-output/"],
        "wrapper_regular_members":["foundation177-reusable.zip","compact-creation.json"],
        "wrapper_regular_files":2,"inner_archive_virtual":True,"whole_wrapper_copies":1,
        "physical_inner_archive_copies":0,"inner_entries":4096,"inner_selected_file_cap":2048,
        "inner_payload_cap":2113929216,"inner_archive_cap":2147483648,"creation_cap":1048576,
        "inner_binding_cap":16777216,"full_inner_inventory_required":True,"unlisted_member_allowed":False,
        "creation_only_allowed_for_intake":False,"failed_or_omitted_creation_allowed_for_intake":False,
        "historical_archive_extractions":0},
        "Changed exact virtual compact inventory contract")
    require(len(spec["foundation"]["context"]) == 2
            and spec["foundation"]["source_record"]["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and spec["foundation"]["object_record"]["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation"]["authority_record"]["git_blob"] == "13e2d761d4eebec5942198e0fe67983e635ff06e",
            "Changed accepted Foundation source/object authority")
    require(len(spec["source_files"]) == spec["source_file_count"] == 30
            and len({r["path"] for r in spec["source_files"]}) == 30
            and spec["source_preflight_count"] == 33 and spec["source_runtime_file_count"] == 34
            and all(value is None for value in spec["future"].values()),
            "Wrong exact source closure or future current placeholders")
    budget = spec["output_budget"]
    require(budget["predicted_upper_bound"] == 5665512492
            and sum(budget[k] for k in ("parent_wrapper_cap","direct_runtime_bytes",
                "target_object_and_ilean_ceiling","current_native_stream_ceiling",
                "other_source_context_receipt_reserve")) == budget["predicted_upper_bound"]
            and budget["predicted_upper_bound"] < budget["collection_payload_cap"] ==
                lim["collection_total_bytes"],
            "Finite primary planning reserve no longer closes")
    return spec, raw


def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222"
            and spec["root_authority_source_pending"] is False
            and spec["component_source_files_pending"] is False,
            "Inactive: genuine reusable177 compact runtime custody must be bound")
    p,c = spec["parent"],spec["component"]
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and type(art["id"]) is int and art["id"] > 0
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"]),
            "Unbound uploaded compact wrapper identity")
    require(all(type(p[k]) is str and re.fullmatch("[0-9a-f]{40}",p[k]) for k in ("source_commit","base_commit"))
            and all(type(p[k]) is int and p[k] > 0 for k in ("run_id","job_id"))
            and p["attempt"] == 1 and p["terminal_conclusion"] in ("success","failure")
            and p["artifact_name"] == "foundation177-relaxed-witness-reusable-"+str(p["run_id"])+"-1",
            "Wrong parent execution or exact reusable-artifact name")
    for key in ("creation_record","inner_archive_record","compact_binding_record","primary_binding_record",
                "runtime_retirement_record","runtime_authority_record","root_custody_review_record"):
        complete_record(p[key],"reusable177 "+key)
    require(p["inner_archive_record"]["bytes"] <= spec["compact_intake"]["inner_archive_cap"]
            and p["creation_record"]["bytes"] <= spec["compact_intake"]["creation_cap"]
            and p["compact_binding_record"]["bytes"] <= spec["compact_intake"]["inner_binding_cap"]
            and p["primary_binding_record"]["bytes"] <= spec["limits"]["primary_binding_bytes"]
            and type(p["primary_artifact"]) is dict
            and set(p["primary_artifact"]) == {"id","name","bytes","sha256"}
            and type(p["primary_artifact"]["id"]) is int and p["primary_artifact"]["id"] > 0
            and type(p["primary_artifact"]["bytes"]) is int and p["primary_artifact"]["bytes"] > 0
            and type(p["primary_artifact"]["name"]) is str
            and type(p["primary_artifact"]["sha256"]) is str
            and re.fullmatch("[0-9a-f]{64}",p["primary_artifact"]["sha256"])
            and p["archive_body_held"] is p["compact_binding_body_held"] is p["creation_body_held"] is False
            and p["native_acceptance_required"] is False,
            "Missing bounded complete compact identities or custody qualification")
    require(c["class_name"] == "Foundation222" and c["module_file"] == "foundation222.py"
            and c["binding_schema"] == "p196-foundation222-run-binding-v1"
            and c["active_state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_222"
            and c["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_222"
            and c["source_selection_status"] == "EXACT_TWO_FOUNDATION222_MODULES_SOURCE_BOUND",
            "Wrong literal two-module component")
    for key in ("controller","scope","inactive_binding","api_record"):
        complete_record(c[key],"Foundation222 "+key)
    require(len(c["source_input_map"]) == 4 and len(spec["foundation_copy_contract"]["required_fields"]) == 30,
            "Wrong four selected texts or thirty-field current copy")


def validate_runtime_authority(spec, raw, workspace):
    value = original_json(raw,"Root reusable177 runtime custody authority")
    p = spec["parent"]
    require(value["schema"] == "p196-root179-foundation177-reusable-compact-runtime-authority-v1"
            and value["status"] == "ROOT_OBSERVED_USABLE_FOUNDATION177_COMPACT_RUNTIME_ONLY",
            "Unbound Root reusable compact authority")
    require(value["execution"] == {k:p[k] for k in
                ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")}
            and value["compact_artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and value["primary_artifact"] == p["primary_artifact"],
            "Root compact artifact or parent execution differs")
    for key in ("creation_record","inner_archive_record","compact_binding_record",
                "primary_binding_record","runtime_retirement_record","root_custody_review_record"):
        require(value[key] == p[key],"Root compact custody identity differs: "+key)
        complete_record(value[key],"Root compact "+key)
    for key in ("original_job_log_record","terminal_jobs_record","artifact_metadata_record"):
        complete_record(value[key],"Root observation "+key)
    require(value["parent_native_adoption_record"] == p["parent_native_adoption_record"],
            "Optional parent admission cannot be silently substituted")
    if value["parent_native_adoption_record"] is not None:
        complete_record(value["parent_native_adoption_record"],"Optional parent admission")
    marker = value["compact_marker_observation"]
    require(type(marker) is dict and set(marker) == {
        "schema","status","source_commit","run_id","attempt","creation_record","archive_record",
        "compact_binding_record","primary_binding_record","created","usable_compact","selected_files",
        "selected_payload_bytes","selected_completed_prefix_modules","runtime_retirement_record",
        "creation_only_upload_allowed","current_artifact_metadata_binding_pending","whole_parent_members_selected",
        "native_verdict_changed","new_mathematical_credit","failure"},
        "Incomplete original compact marker observation")
    require(marker["schema"] == spec["producer"]["compact"]["creation_schema"]
            and marker["status"] == "CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"
            and marker["source_commit"] == p["source_commit"]
            and marker["run_id"] == str(p["run_id"]) and marker["attempt"] == str(p["attempt"])
            and marker["created"] is True and marker["usable_compact"] is True
            and marker["creation_record"] == p["creation_record"]
            and marker["archive_record"] == p["inner_archive_record"]
            and marker["compact_binding_record"] == p["compact_binding_record"]
            and marker["primary_binding_record"] == p["primary_binding_record"]
            and marker["runtime_retirement_record"] == p["runtime_retirement_record"]
            and type(marker["selected_files"]) is int and 0 < marker["selected_files"] <= 2048
            and type(marker["selected_payload_bytes"]) is int and 0 < marker["selected_payload_bytes"] <= 2113929216
            and type(marker["selected_completed_prefix_modules"]) is list
            and marker["creation_only_upload_allowed"] is True
            and marker["current_artifact_metadata_binding_pending"] is True
            and marker["whole_parent_members_selected"] == marker["new_mathematical_credit"] == 0
            and marker["native_verdict_changed"] is False and marker["failure"] is None,
            "Creation-only, omitted, failed or mismatched compact cannot authorize intake")
    require(value["qualification"] == {
        "only_runtime_and_existing_foundation_authorized":True,"parent_native_admission_required":False,
        "compact_completed_prefix_is_new_admission":False,"archive_body_held":False,
        "compact_binding_body_held":False,"creation_body_held":False,
        "current_intake_requests":0,"current_native_calls":0},
        "Runtime custody cannot confer parent target proof credit")
    return value


def source_preflight(spec, raw):
    require_parent(spec)
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong exact Foundation222 host directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"], "Parent/current source conflation")
    activation,_,activation_record = read_json(workspace/safe_relative(w["activation_path"]),65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-foundation222-reusable177-activation-v1"
            and activation["state"] == "ROOT_BOUND_REUSABLE177_FOUNDATION_FOR_222",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound current clean base, review or first-intake clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong exact actual activation")
    own,own_raw = file_record(HERE/"foundation222_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected host")
    ast.parse(own_raw.decode("utf-8"),filename="foundation222_host.py")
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
    require(p["runtime_authority_file"] in records,"Missing exact reusable177 runtime custody authority")
    authority_record,authority_raw = file_record(workspace/safe_relative(p["runtime_authority_file"]),
                                                 spec["limits"]["root_authority_bytes"],True)
    expected_record(authority_record,p["runtime_authority_record"],"Reusable177 runtime-only authority")
    authority = validate_runtime_authority(spec,authority_raw,workspace)
    producer_raw = file_record(HERE/"producer/foundation177-spec.original.json",
                                spec["producer"]["spec"]["bytes"],True)[1]
    expected_record(identity(producer_raw),spec["producer"]["spec"],"Literal reusable177 producer specification")
    producer_spec = original_json(producer_raw,"literal reusable177 producer spec")
    expected_sources = {row["path"]:projected(row) for row in producer_spec["source_files"]}
    expected_sources.update({producer_spec["workflow"]["controller_path"]:spec["producer"]["host"],
                             producer_spec["workflow"]["spec_path"]:spec["producer"]["spec"],
                             producer_spec["workflow"]["inactive_path"]:spec["producer"]["workflow_record"]})
    require(expected_sources == spec["producer"]["source_records"]
            and producer_spec["workflow"] == spec["producer"]["workflow"]
            and producer_spec["reusable_compact"] == spec["producer"]["compact"]
            and producer_spec["runtime"] == spec["runtime"]
            and producer_spec["runtime_archive_record"] == spec["runtime_archive_record"]
            and producer_spec["foundation"]["context"] == spec["foundation"]["context"]
            and producer_spec["component"]["controller"] == spec["producer"]["native_controller"]
            and producer_spec["component"]["scope"] == spec["producer"]["native_scope"]
            and producer_spec["counts"] == spec["producer"]["native_counts"],
            "Exact reusable177 source rows, compact writer, runtime or Foundation differs")
    cfg = spec["component"]
    require(cfg["native_source_review_file"] in records,"Missing exact Foundation222 native author source record")
    review,_,review_record = read_json(workspace/safe_relative(cfg["native_source_review_file"]),
                                       spec["limits"]["root_authority_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"Foundation222 exact native source review")
    require(review["schema"] == cfg["native_source_review_schema"]
            and review["status"] == cfg["native_source_review_status"]
            and {key:projected(review["selected"][key]) for key in ("controller","scope","inactive")} ==
                {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]},
            "Wrong literal Foundation222 native source selection")
    require(cfg["api_file"] in records,"Missing exact Foundation222 native API")
    api,_,api_record = read_json(workspace/safe_relative(cfg["api_file"]),2*1024*1024)
    expected_record(api_record,cfg["api_record"],"Exact Foundation222 native API")
    require(api["schema"] == "p196-foundation222-native-api-contract-v1"
            and api["status"] == "FROZEN_SOURCE_ONLY_NATIVE_UNRUN"
            and api["class_name"] == cfg["class_name"] and api["controller_file"] == cfg["module_file"]
            and api["selected"] == {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]}
            and api["binding"]["keys"] == cfg["binding_keys"]
            and api["counts"] == cfg["native_counts"]
            and api["output"]["success_raw_count"] == 49,
            "Wrong literal Foundation222 native API boundary")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                 cfg["controller"],"literal_foundation222")
    scope,scope_raw = component.load_spec()
    expected_record(identity(scope_raw),cfg["scope"],"Exact Foundation222 native scope")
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
            and len(scope["targets"]) == 2 and scope["infrastructure"] == []
            and [[x["explicit_arguments"] for x in row["full_statements"]] for row in scope["targets"]] == [[32,15,19,29,30,20,20],[29,28]]
            and all(row["imports"] == ["P196.Foundations.LychrelDigitSums"] for row in scope["targets"]),
            "Foundation222 Foundation-only context, full callers or budget changed")
    require(scope["foundation_copy_contract"] == {key:spec["foundation_copy_contract"][key]
                for key in ("schema","status","required_fields","qualification")}
            and set(api["direct_input_files"]) ==
                {"foundation-context/"+name for name in spec["foundation"]["context"]}|{"foundation-copy.original.json"},
            "Direct three-file or thirty-field Foundation-copy contract differs")
    selected_texts = {row["source"]["path"]:native_pin(row["source"]) for row in scope["targets"]}
    selected_texts.update({row["audit"]["path"]:native_pin(row["audit"]) for row in scope["targets"]})
    require(selected_texts == {row["component_path"]:native_pin(row["record"]) for row in cfg["source_input_map"]}
            and len(selected_texts) == 4,"Only the four new literal source/audit texts are authorized")
    for relative,record in selected_texts.items():
        path = cfg["directory"]+"/"+relative
        require(path in records,"Missing exact Foundation222 source or audit")
        expected_record(records[path],projected(record),path)
    for row in scope["helpers"]+scope["authority_files"]:
        path = cfg["directory"]+"/"+row["path"]
        require(path in records,"Missing literal component helper or historical authority")
        expected_record(records[path],projected(row["record"]),path)
    require(scope["output_contract"]["success_raw_members"] == 49
            and len(scope["output_contract"]["native_stage_prefixes"]) == 6,
            "Exact49 native output contract differs")
    observed_free_bytes = shutil.disk_usage(tmp).free
    require(observed_free_bytes >= spec["limits"]["minimum_free_bytes_before_intake"],
            "Insufficient actual free disk for bounded compact wrapper, direct R95 and bounded staging before intake")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-foundation222-reusable177-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,activation_record=activation_record,
                  provider_requests_before_source_gate=0,planned_accepted_context_objects=1,
                  observed_free_bytes_before_intake=observed_free_bytes,
                  minimum_free_bytes_before_intake=spec["limits"]["minimum_free_bytes_before_intake"],
                  restored_project_objects=0,other_parent_project_objects_installed=0,
                  accepted_dependency_native_runs=0,historical_archive_extractions=0)
    return workspace,tmp,source,component,scope,scope_raw,authority


class Foundation222Reusable177Host(h.RemainingFourHost):
    """One physical compact artifact; a virtual inner ZIP and a Foundation-only native input."""
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw,authority):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g = component,scope,scope_raw,component.g
        self.authority = authority
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parent177","metadata","receipts","source","runtime-cache","input-staging"):
            (self.out/name).mkdir(mode=0o700)
        self.inputs = tmp/spec["paths"]["inputs_directory"]
        self.runtime = tmp/spec["paths"]["runtime_directory"]
        require(not self.inputs.exists() and not self.inputs.is_symlink()
                and not self.runtime.exists() and not self.runtime.is_symlink(),"Owned input or runtime already exists")
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.current_primary_binding_record = None
        self.compact_binding_record = None
        self.creation_record = None
        self.inner_archive_record = None
        self.current_parent_authenticated = False
        self.runtime_archive_record = None
        self.runtime_materialization_record = None
        self.foundation_context_records = {}
        self.parent_selected_records = {}
        self.foundation_copy_record = None
        self.parent_validation_record = None
        self.input_manifest = {}
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_FOUNDATION222_ACCEPTANCE"
        _,producer_raw = file_record(HERE/"producer/foundation177-spec.original.json",
                                      spec["producer"]["spec"]["bytes"],True)
        expected_record(identity(producer_raw),spec["producer"]["spec"],"Literal compact writer")
        self.producer_spec = original_json(producer_raw,"literal compact writer")
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,expected in source["source_records"].items():
            actual,body = file_record(workspace/safe_relative(relative),expected["bytes"],True)
            expected_record(actual,expected,relative)
            new_bytes(self.out/"source"/relative.replace("/","__"),body,self.out,readonly=True)
        self.event("EXACT_SOURCE_AND_COMPACT_RUNTIME_AUTHORITY_BOUND_BEFORE_ANY_REQUEST")

    def remaining(self):
        elapsed = time.monotonic()-self.started
        left = self.spec["limits"]["overall_host_wall_seconds"]-elapsed
        if not self.native_phase:
            left = min(left,self.spec["limits"]["prepare_wall_seconds"]-elapsed)
        require(left > 0,"Foundation222 host finite wall budget exhausted")
        return left

    def event(self,state,**extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-foundation222-reusable177-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
             "accepted_dependency_native_runs":0,**extra},self.out)

    def bounded_json(self,archive,info,expected,maximum,label):
        complete_record(projected(expected),label)
        require(info.file_size == expected["bytes"] <= maximum,"Bounded original JSON size differs: "+label)
        blocks,total = [],0
        with archive.open(info,"r") as source:
            while True:
                self.remaining()
                block = source.read(min(self.spec["limits"]["chunk_bytes"],maximum+1-total))
                if not block:
                    break
                total += len(block)
                require(total <= expected["bytes"],"Original JSON exceeds pinned bytes")
                blocks.append(block)
        raw = b"".join(blocks)
        expected_record(identity(raw),projected(expected),label)
        return original_json(raw,label),raw

    def wrapper_members(self,archive):
        policy = self.spec["compact_intake"]
        physical = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                     self.spec["limits"]["parent_expanded_bytes"])
        candidates = []
        for prefix in policy["allowed_upload_roots"]:
            names = {prefix+name for name in policy["wrapper_regular_members"]}
            if set(physical) != names:
                continue
            directories = set()
            for name in names:
                directories.update(p.as_posix() for p in safe_relative(name).parents if str(p) != ".")
            if any(info.is_dir() and info.filename.rstrip("/") not in directories for info in archive.infolist()):
                continue
            candidates.append((prefix,{name:physical[prefix+name] for name in policy["wrapper_regular_members"]}))
        require(len(candidates) == 1,"Uploaded compact requires one exact two-file root mapping")
        prefix,members = candidates[0]
        new_json(self.out/"receipts/compact-wrapper-root.json",{
            "schema":"p196-foundation222-exact-compact-upload-root-v1",
            "selected_prefix":prefix,"allowed_prefixes":policy["allowed_upload_roots"],
            "logical_to_physical":{name:info.filename for name,info in members.items()},
            "regular_files":2,"unlisted_members_allowed":False,"native_acceptance":False},self.out)
        return members

    def authenticate_reusable177(self,path):
        p,prod = self.spec["parent"],self.spec["producer"]
        cfg = prod["compact"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as outer:
            members = self.wrapper_members(outer)
            creation,creation_raw = self.bounded_json(outer,members[cfg["creation_file"]],
                p["creation_record"],cfg["max_creation_bytes"],"Original compact creation")
            self.creation_record = new_bytes(self.out/self.spec["paths"]["current_creation"],
                                               creation_raw,self.out,readonly=True)
            require(creation["schema"] == cfg["creation_schema"]
                    and creation["status"] == "CREATED_EXACT_REUSABLE_COMPACT_PENDING_ARTIFACT_METADATA"
                    and creation["primary_upload_outcome"] == "success"
                    and creation["source_commit"] == p["source_commit"]
                    and creation["run_id"] == str(p["run_id"]) and creation["attempt"] == str(p["attempt"])
                    and creation["created"] is creation["usable_compact"] is True
                    and creation["archive_file"] == cfg["archive_file"]
                    and creation["archive_prefix"] == cfg["archive_prefix"]
                    and creation["archive_record"] == p["inner_archive_record"]
                    and creation["compact_binding_record"] == p["compact_binding_record"]
                    and creation["primary_binding_record"] == p["primary_binding_record"]
                    and creation["runtime_retirement_record"] == p["runtime_retirement_record"]
                    and creation["zip_roundtrip_all_member_bytes_verified"] is True
                    and creation["whole_parent_preserved_in_primary"] is True
                    and creation["primary_mutated"] is creation["native_verdict_changed"] is False
                    and creation["current_primary_artifact"] is creation["compact_artifact"] is None
                    and creation["current_artifact_metadata_binding_pending"] is True
                    and creation["creation_only_upload_allowed"] is True
                    and creation["completed_prefix_requires_separate_root_and_peer_admission"] is True
                    and creation["failure"] is None
                    and all(creation[k] == 0 for k in ("whole_parent_members_selected","new_mathematical_credit",
                        "provider_requests","native_processes","historical_archive_extractions","missing_bytes_synthesized")),
                    "Original creation does not authorize a usable exact compact")
            marker = self.authority["compact_marker_observation"]
            for key in ("schema","status","source_commit","run_id","attempt","archive_record",
                        "compact_binding_record","primary_binding_record","created","usable_compact","selected_files",
                        "selected_payload_bytes","selected_completed_prefix_modules","runtime_retirement_record",
                        "creation_only_upload_allowed","current_artifact_metadata_binding_pending",
                        "whole_parent_members_selected","native_verdict_changed","new_mathematical_credit","failure"):
                require(creation[key] == marker[key],"Creation/Root original marker mismatch: "+key)
            self.inner_archive_record = self.stream_member(outer,members[cfg["archive_file"]],
                                                           p["inner_archive_record"])
            require(members[cfg["archive_file"]].compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
                    "Unsupported uploaded wrapper compression")
            with outer.open(members[cfg["archive_file"]],"r") as inner_stream:
                view = h.TimedSeekReader(inner_stream,p["inner_archive_record"]["bytes"],self.remaining)
                with zipfile.ZipFile(view,"r") as inner:
                    physical = self.zip_members(inner,self.spec["compact_intake"]["inner_entries"],
                        cfg["max_payload_bytes"]+cfg["max_manifest_bytes"])
                    require(all(info.compress_type == zipfile.ZIP_STORED for info in physical.values()),
                            "The exact compact writer uses stored inner leaves")
                    binding_name = cfg["archive_prefix"]+cfg["binding_member"]
                    require(binding_name in physical,"Missing exact compact binding member")
                    binding,binding_raw = self.bounded_json(inner,physical[binding_name],
                        p["compact_binding_record"],cfg["max_manifest_bytes"],"Original compact binding")
                    self.compact_binding_record = new_bytes(self.out/self.spec["paths"]["current_compact_binding"],
                                                             binding_raw,self.out,readonly=True)
                    files = binding["files"]
                    require(type(files) is dict and 0 < len(files) <= cfg["max_selected_files"]
                            and binding["selected_files"] == len(files)
                            and set(physical) == {cfg["archive_prefix"]+name for name in files}|{binding_name},
                            "Complete compact inventory must be bijective with every regular ZIP member")
                    for name,record in files.items():
                        safe_relative(name)
                        require(len(name.encode("utf-8")) <= 1024,"Compact logical member name exceeds bound")
                        complete_record(record,"Compact member "+name)
                    for info in inner.infolist():
                        require(info.filename.startswith(cfg["archive_prefix"])
                                or info.is_dir() and info.filename.rstrip("/") == cfg["archive_prefix"].rstrip("/"),
                                "Inner ZIP member escaped exact compact root")
                    payload = sum(row["bytes"] for row in files.values())
                    require(payload == binding["selected_payload_bytes"] == creation["selected_payload_bytes"]
                            and len(files) == creation["selected_files"] and payload <= cfg["max_payload_bytes"],
                            "Complete compact payload count or size differs")
                    selected = {prod["current_runtime_member"]:self.spec["paths"]["runtime_zip"],
                        cfg["primary_binding_member"]:self.spec["paths"]["current_primary_binding"],
                        "receipts/source-preflight.json":"parent177/source-preflight.original.json",
                        self.producer_spec["runtime_retirement"]["receipt"]:"parent177/runtime-retirement.original.json",
                        "metadata/current-jobs.original.json":"parent177/current-jobs.original.json"}
                    for relative,record in self.spec["foundation"]["context"].items():
                        member = prod["current_context_prefix"]+relative
                        selected[member] = "parent177/context-original/"+relative
                        require(member in files,"Missing exact existing Foundation member")
                        expected_record(files[member],projected(record),"Exact Foundation compact member")
                    require(set(selected) <= set(files),"Compact lacks mandatory exact provenance originals")
                    expected_record(files[prod["current_runtime_member"]],self.spec["runtime_archive_record"],
                                    "Exact compact R95 ZIP")
                    expected_record(files[cfg["primary_binding_member"]],p["primary_binding_record"],
                                    "Original primary binding in compact")
                    expected_record(files[self.producer_spec["runtime_retirement"]["receipt"]],
                                    p["runtime_retirement_record"],"Original parent runtime retirement")
                    # Hash every selected and unselected leaf before native preparation.
                    for name,record in sorted(files.items()):
                        destination = self.out/safe_relative(selected[name]) if name in selected else None
                        actual = self.stream_member(inner,physical[cfg["archive_prefix"]+name],record,destination)
                        if destination is not None:
                            self.parent_selected_records[selected[name]] = actual
                    self.validate_compact_originals(binding,creation,files)
        self.runtime_archive_record = self.parent_selected_records[self.spec["paths"]["runtime_zip"]]
        self.current_primary_binding_record = self.parent_selected_records[self.spec["paths"]["current_primary_binding"]]
        self.foundation_context_records = {name:native_pin(self.parent_selected_records["parent177/context-original/"+name])
                                           for name in self.spec["foundation"]["context"]}
        require(self.foundation_context_records == self.spec["foundation"]["context"],
                "Only the exact two Foundation input bytes are selected")
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole compact wrapper after complete inner authentication")
        self.current_parent_authenticated = True
        self.parent_validation_record = new_json(self.out/self.spec["paths"]["parent_validation"],{
            "schema":"p196-foundation222-reusable177-runtime-validation-v1",
            "status":"WHOLE_COMPACT_WRAPPER_AND_ALL_INNER_MEMBERS_AUTHENTICATED_FOUNDATION_R95_ONLY",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,
            "parent_execution":{key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")},
            "parent_compact_artifact":p["artifact"],"parent_primary_artifact_observation":p["primary_artifact"],
            "whole_current_carrier_record":self.archive_record,"inner_archive_record":self.inner_archive_record,
            "creation_record":self.creation_record,"compact_binding_record":self.compact_binding_record,
            "primary_binding_record":self.current_primary_binding_record,
            "root_runtime_authority_record":p["runtime_authority_record"],
            "root_custody_review_record":p["root_custody_review_record"],
            "runtime_archive_record":self.runtime_archive_record,
            "foundation_context_records":self.foundation_context_records,
            "parent_selected_record_map":self.parent_selected_records,
            "all_wrapper_members_authenticated":True,"all_inner_members_authenticated":True,
            "inner_archive_virtual":True,"physical_inner_archive_copies":0,"whole_wrapper_copies":1,
            "historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
            "historical_full_archive_bodies_reauthenticated":False,
            "parent_target_objects_installed":0,"parent_native_acceptance_required":False,
            "compact_worker_prefix_is_new_admission":False,"accepted_dependency_native_runs":0,
            "new_mathematical_credit_by_host":0,"native_acceptance_claimed":False},self.out)
        self.event("COMPLETE_VIRTUAL_COMPACT_AUTHENTICATED_FOUNDATION_R95_SELECTED",
                   parent_validation_record=self.parent_validation_record)

    def validate_compact_originals(self,binding,creation,files):
        p,prod = self.spec["parent"],self.spec["producer"]
        cfg = prod["compact"]
        require(binding["schema"] == cfg["binding_schema"]
                and binding["status"] == "EXACT_SELECTED_REUSABLE_CUSTODY_NOT_NEW_ADMISSION"
                and binding["source_commit"] == p["source_commit"] and binding["base_commit"] == p["base_commit"]
                and binding["run_id"] == str(p["run_id"]) and binding["attempt"] == str(p["attempt"])
                and binding["primary_binding_record"] == p["primary_binding_record"]
                and binding["primary_binding_member"] == cfg["primary_binding_member"]
                and binding["runtime_archive_member"] == prod["current_runtime_member"]
                and binding["runtime_archive_record"] == self.spec["runtime_archive_record"]
                and binding["runtime_manifest_sha256"] == self.spec["runtime"]["manifest_sha256"]
                and binding["runtime_regular_file_count"] == 4672
                and binding["runtime_retirement_record"] == p["runtime_retirement_record"]
                and binding["native_controller_record"] == prod["native_controller"]
                and binding["native_scope_record"] == prod["native_scope"]
                and binding["native_counts"] == prod["native_counts"]
                and binding["current_parent_artifact"] == self.producer_spec["parent"]["artifact"]
                and binding["current_parent_root_adoption_record"] == self.producer_spec["parent"]["runtime_authority_record"]
                and binding["current_parent_independent_review_record"] == self.producer_spec["parent"]["independent_review_record"],
                "Compact binding differs from the exact executed producer")
        require(binding["historical_contexts_are_separate_custody_only"] is True
                and binding["whole_parent_preserved_in_primary"] is True
                and binding["primary_upload_step_success_observed"] is True
                and binding["current_primary_artifact"] is binding["compact_artifact"] is None
                and binding["current_artifact_metadata_binding_pending"] is True
                and binding["primary_mutated"] is binding["partial_prefix_is_batch_success"] is False
                and binding["completed_prefix_requires_separate_root_and_peer_admission"] is True
                and all(binding[k] == 0 for k in ("whole_parent_members_selected","provider_requests",
                    "native_processes","historical_archive_extractions","missing_bytes_synthesized","new_mathematical_credit")),
                "Compact custody cannot imply new mathematical or historical-archive authentication")
        require(binding["worker_completed_prefix_modules"] == creation["selected_completed_prefix_modules"]
                and binding["excluded_unaccepted_object_records"] == creation["excluded_unaccepted_object_records"]
                and binding["accepted403_context"] == self.producer_spec["parent_context_custody"]["accepted403"]
                and binding["accepted399_context"] == self.producer_spec["parent_context_custody"]["accepted399"],
                "Compact retained worker or historical custody observation changed")
        for name,record in binding["accepted_object_members"].items():
            require(name in files,"Worker object not present in compact")
            expected_record(files[name],record,"Worker object custody only")
        require(not set(binding["excluded_unaccepted_object_records"]) & set(files),
                "Unaccepted object was not excluded from compact")
        def saved(member,expected):
            actual,raw = file_record(self.out/safe_relative(member),expected["bytes"],True,tick=self.remaining)
            expected_record(actual,expected,"Original parent "+member)
            return original_json(raw,member)
        primary = saved(self.spec["paths"]["current_primary_binding"],p["primary_binding_record"])
        require(primary["schema"] == prod["primary_schema"] and primary["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and primary["source_commit"] == p["source_commit"]
                and primary["run_id"] == str(p["run_id"]) and primary["attempt"] == str(p["attempt"])
                and not primary["custody_errors"] and not primary["unverified_diagnostic_files"]
                and not primary["fallback_upload_paths"]
                and primary["whole_current403_verified"] is True
                and primary["exact_runtime_archive_verified"] is True
                and primary["whole_current403_member"] == self.producer_spec["paths"]["archive"]
                and primary["current403_parent_artifact"] == self.producer_spec["parent"]["artifact"]
                and primary["request_counts"] == {"current_job_metadata_requests":1,
                    "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                and primary["request_counts_known"] is True
                and primary["foundation_input_objects_supplied"] == 1
                and primary["foundation_input_files_supplied"] == 2
                and primary["direct_input_file_count"] == 3
                and primary["other_parent_project_objects_installed"] == 0,
                "Original primary custody does not match the compact producer")
        primary_files = primary["files"]
        require(type(primary_files) is dict,"Missing original primary inventory")
        for name,record in files.items():
            if name == cfg["primary_binding_member"]:
                continue
            require(name in primary_files,"Compact selected a leaf absent from the original primary inventory")
            expected_record(record,projected(primary_files[name]),"Compact/primary byte join "+name)
        source_member = "receipts/source-preflight.json"
        source = saved("parent177/source-preflight.original.json",files[source_member])
        expected_record(files[source_member],binding["source_preflight_record"],"Original parent source receipt")
        require(source["schema"] == "p196-foundation177-relaxed-witness-current403-source-gate-v1"
                and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_commit"] == p["source_commit"] and source["base_commit"] == p["base_commit"]
                and source["run_id"] == p["run_id"] and source["attempt"] == p["attempt"]
                and source["source_records"] == prod["source_records"],
                "Complete exact47 parent source closure differs")
        for relative,record in prod["source_records"].items():
            member = "source/"+relative.replace("/","__")
            require(member in files,"Missing exact executed parent source byte")
            expected_record(files[member],record,"Original parent source "+relative)
        jobs = saved("parent177/current-jobs.original.json",files["metadata/current-jobs.original.json"])
        require(jobs["total_count"] == 1 and type(jobs["jobs"]) is list and len(jobs["jobs"]) == 1,
                "Original parent job metadata is incomplete")
        job = jobs["jobs"][0]
        require(job["id"] == p["job_id"] and job["run_id"] == p["run_id"]
                and job["head_sha"] == p["source_commit"] and job["status"] == "in_progress"
                and job["name"] == prod["workflow"]["job_name"]
                and job["workflow_name"] == prod["workflow"]["name"],
                "Original parent job does not match Root terminal identity")
        retired = saved("parent177/runtime-retirement.original.json",p["runtime_retirement_record"])
        require(retired["schema"] == self.producer_spec["runtime_retirement"]["schema"]
                and retired["status"] == "VERIFIED_RUNTIME_EXPANSION_RETIRED_ORIGINAL_ZIP_PRESERVED"
                and retired["source_commit"] == p["source_commit"]
                and retired["run_id"] == str(p["run_id"]) and retired["attempt"] == str(p["attempt"])
                and retired["retired"] is True and retired["expanded_regular_files"] == 4672
                and retired["runtime_zip_record"] == self.spec["runtime_archive_record"]
                and retired["whole_current403_removed"] is False
                and retired["native_outputs_removed"] is retired["original_evidence_removed"] is False,
                "Original verified runtime retirement differs")
        envelope = binding["selected_payload_bytes"]+p["compact_binding_record"]["bytes"]+(len(files)+1)*2304+65536
        require(creation["projected_zip_envelope_bytes"] == envelope <= cfg["max_archive_bytes"]
                and type(creation["observed_free_bytes_before"]) is int
                and type(creation["required_free_bytes"]) is int
                and creation["required_free_bytes"] == max(cfg["minimum_free_bytes"],envelope+1073741824)
                and creation["observed_free_bytes_before"] >= creation["required_free_bytes"],
                "Original compact creation size or free-space observation differs")

    def materialize_runtime(self):
        require(self.current_parent_authenticated and self.runtime_archive_record is not None,
                "Whole reusable177 authentication must precede local runtime extraction")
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
            "schema":"p196-foundation222-reusable177-observed-runtime-space-plan-v1",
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
                "Whole reusable177 and R95 must be authenticated before the direct Foundation copy")
        staging = self.out/self.spec["paths"]["input_staging_directory"]
        self.input_manifest = {}
        for name,expected in self.spec["foundation"]["context"].items():
            record,raw = file_record(self.out/"parent177"/"context-original"/safe_relative(name),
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
        self.event("EXACT_REUSABLE177_FOUNDATION_INPUTS3_READY_NO_ACCEPTED_NATIVE_RERUN")

    def prepare_component_binding(self):
        self.prepare_direct_inputs()
        cfg = self.spec["component"]
        inactive,_,record = read_json(self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json",
                                      self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"Exact inactive Foundation222 component binding")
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
        gate = self.component.Foundation222(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        # The literal native carrier_path branch separately protects the whole reusable177 file.
        # Register the other exact custody inputs without a second whole-archive registration.
        protected = {
            self.out/self.spec["paths"]["runtime_zip"]:self.runtime_archive_record,
            self.out/self.spec["paths"]["current_primary_binding"]:self.current_primary_binding_record,
            self.out/self.spec["paths"]["current_compact_binding"]:self.compact_binding_record,
            self.out/self.spec["paths"]["current_creation"]:self.creation_record,
            self.out/"receipts/current-component-binding.json":identity(raw),
            self.out/self.spec["foundation_copy_contract"]["export_member"]:self.foundation_copy_record,
            self.out/self.spec["paths"]["parent_validation"]:self.parent_validation_record}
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
        self.status = "RUNNING_ONLY_TWO_FOUNDATION222_MODULES"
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
        require(failure is None,"Foundation222 native gate failed; all present originals remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        require(expected_raw == {"foundation222-foundation-validation.json",
                "foundation222-acceptance.json","attempt-result.json"},
                "Foundation222 required native extras changed")
        for phase in ("before-native","after-native"):
            name = "compiler-"+phase
            expected_raw.add(name+".json")
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
        for number in range(1,7):
            name = str(number).zfill(2)+"-"+("compile","replay","audit")[(number-1)%3]
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
            expected_raw.update(prefix+"/"+name+".json" for prefix in ("stage-inputs","stage-results"))
        require(len(expected_raw) == 49 and set(gate.raw_exporter.completed) == expected_raw
                and not gate.raw_exporter.missing_members and not gate.export_errors,
                "Complete literal49 native originals were not exported")
        self.status = gate.status
        self.remaining()
        expected_record(file_record(self.out/self.spec["paths"]["archive"],
                                    self.spec["parent"]["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole reusable177 after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and sole compact artifact require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_reusable177(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self,failure):
        supplied = self.foundation_copy_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-foundation222-reusable177-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_FOUNDATION222_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current_compact_record":self.archive_record,
            "reusable177_authenticated":self.current_parent_authenticated,
            "inner_archive_record":self.inner_archive_record,
            "compact_binding_record":self.compact_binding_record,"creation_record":self.creation_record,
            "current_primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":self.spec["parent"]["runtime_authority_record"],
            "root_parent_custody_review_record":self.authority["root_custody_review_record"],
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "parent_validation_record":self.parent_validation_record,
            "foundation_copy_record":self.foundation_copy_record,
            "foundation_context_input_records":self.foundation_context_records,
            "foundation_input_objects_supplied":1 if supplied else 0,
            "foundation_input_files_supplied":2 if supplied else 0,
            "direct_input_file_count":3 if supplied else 0,
            "physical_inner_archive_copies":0,"inner_archive_virtual":True,
            "other_parent_project_objects_installed":0,"parent_native_acceptance_required":False,
            "charged_prior_native_costs":self.spec["native_prior_debits"],
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_component":0,"native_scope":self.spec["counts"],
            "elapsed_seconds":time.monotonic()-self.started},self.out)


def export_original_component_binding(spec, out):
    """Export only present current binding and Foundation-copy originals, separately from the literal49 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-foundation222-host-original-binding-copy-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "FOUNDATION222_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9900000000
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
            "retained_runtime_zip":spec["paths"]["runtime_zip"],"whole_current_compact_removed":False,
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
    require(host["schema"] == "p196-foundation222-reusable177-host-result-v1"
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
    """Retain the one whole compact wrapper, direct runtime and every present current original."""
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
            require(observed["schema"] == "p196-foundation222-reusable177-request-event-v1"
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
            errors.append({"phase":"whole-reusable177","message":"Wrong complete versus partial original custody"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime == spec["runtime_archive_record"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"exact-runtime-archive","message":"Wrong exact current runtime ZIP"})
    binding_member = spec["paths"]["current_primary_binding"]
    if binding_member in files and files[binding_member] != spec["parent"]["primary_binding_record"]:
        errors.append({"phase":"reusable177-binding-original","message":"Wrong exact original binding bytes"})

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
                    "Wrong genuine compact-foundation Foundation-copy original")
            expected_record(record,files[copy_member],"Collected current Foundation-copy original")
            require(verified and runtime_verified,"Reusable177 whole archive and runtime must remain complete")
            expected_record(projected(copy["current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Current copy binds physical current compact wrapper")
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
            errors.append({"phase":"compact-foundation-foundation-copy-custody",**failure_record(error)})
    parent_authenticated = False
    validation_record = files.get(spec["paths"]["parent_validation"])
    if validation_record is not None:
        try:
            validation,_,record = read_json(out/spec["paths"]["parent_validation"],
                                             spec["limits"]["small_json_bytes"])
            require(validation["schema"] == "p196-foundation222-reusable177-runtime-validation-v1"
                    and validation["status"] ==
                        "WHOLE_COMPACT_WRAPPER_AND_ALL_INNER_MEMBERS_AUTHENTICATED_FOUNDATION_R95_ONLY"
                    and validation["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(validation["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and validation["attempt"] == 1 and validation["parent_compact_artifact"] == art
                    and validation["all_wrapper_members_authenticated"] is True
                    and validation["all_inner_members_authenticated"] is True
                    and validation["foundation_context_records"] == spec["foundation"]["context"]
                    and validation["inner_archive_virtual"] is True
                    and validation["physical_inner_archive_copies"] == 0
                    and validation["whole_wrapper_copies"] == 1
                    and validation["historical_full_archive_bodies_reauthenticated"] is False
                    and validation["parent_target_objects_installed"] == 0
                    and validation["native_acceptance_claimed"] is False,
                    "Wrong complete virtual compact runtime validation")
            expected_record(record,validation_record,"Collected compact validation")
            expected_record(projected(validation["whole_current_carrier_record"]),
                            files[spec["paths"]["archive"]],"Whole current wrapper custody")
            for field,path,expected in (
                ("creation_record",spec["paths"]["current_creation"],spec["parent"]["creation_record"]),
                ("compact_binding_record",spec["paths"]["current_compact_binding"],spec["parent"]["compact_binding_record"]),
                ("primary_binding_record",spec["paths"]["current_primary_binding"],spec["parent"]["primary_binding_record"])):
                expected_record(files[path],expected,"Retained exact compact original "+field)
                expected_record(projected(validation[field]),expected,"Validation compact original "+field)
            expected_record(projected(validation["inner_archive_record"]),
                            spec["parent"]["inner_archive_record"],"Authenticated virtual inner archive")
            expected_record(projected(validation["runtime_archive_record"]),runtime,"Exact extracted runtime")
            for member,expected in validation["parent_selected_record_map"].items():
                require(member in files,"Missing retained selected compact leaf")
                expected_record(files[member],projected(expected),"Selected compact custody "+member)
            require(verified and runtime_verified,"Whole wrapper and direct runtime must remain present")
            parent_authenticated = True
        except BaseException as error:
            errors.append({"phase":"compact-parent-custody","error":failure_record(error)})
    result = {
        "schema":"p196-foundation222-reusable177-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "reusable177_parent_artifact":art,"whole_current_compact_verified":verified,
        "whole_current_compact_member":spec["paths"]["archive"] if verified else None,
        "reusable177_parent_authenticated":parent_authenticated,
        "original_parent_primary_binding":files.get(binding_member),
        "original_parent_compact_binding":files.get(spec["paths"]["current_compact_binding"]),
        "original_parent_creation":files.get(spec["paths"]["current_creation"]),
        "inner_archive_record":spec["parent"]["inner_archive_record"] if parent_authenticated else None,
        "runtime_authority_record":spec["parent"]["runtime_authority_record"],
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_runtime_space_plan":files.get("receipts/runtime-space-plan.json"),
        "observed_runtime_retirement":files.get(spec["runtime_retirement"]["receipt"]),
        "observed_parent_validation":validation_record,
        "observed_foundation_copy_original":files.get(copy_member),
        "observed_current_component_binding":files.get("receipts/current-component-binding.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_foundation222_acceptance":files.get("child/evidence/foundation222-acceptance.json"),
        "foundation_input_objects_supplied":1 if inputs_supplied else 0,
        "foundation_input_files_supplied":2 if inputs_supplied else 0,
        "direct_input_file_count":3 if inputs_supplied else 0,
        "physical_inner_archive_copies":0,"inner_archive_virtual":True,
        "other_parent_project_objects_installed":0,"parent_native_acceptance_required":False,
        "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
        "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
        "provider_requests_by_component":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,
        "native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False,
        "current_primary_zip_created_by_host":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("FOUNDATION222_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":record,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current_compact_verified":verified,"reusable177_parent_authenticated":parent_authenticated,
        "exact_runtime_archive_verified":runtime_verified,"request_counts":counts,
        "fallback_upload_paths":fallback,
        "observed_runtime_retirement":files.get(spec["runtime_retirement"]["receipt"]),
        "inner_archive_virtual":True,"physical_inner_archive_copies":0,
        "parent_target_native_admission":False,"native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial compact custody; all available originals remain uploaded")


def main():
    spec,raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace,tmp,source,component,scope,scope_raw,authority = source_preflight(spec,raw)
    if args == ["preflight"]:
        print("FOUNDATION222_SOURCE "+json.dumps({
            "status":source["status"],"source_commit":source["source_commit"],
            "selected_files":len(source["source_records"]),"new_source_compiles":2,
            "same_object_replays":2,"full_audits":2,"full_endpoints":9,"explicit_arguments":222,
            "planned_accepted_context_objects":1,"restored_project_objects":0,
            "other_parent_project_objects_installed":0,
            "accepted_dependency_native_runs":0,"historical_archive_extractions":0,"provider_requests":0,
            "observed_free_bytes_before_intake":source["observed_free_bytes_before_intake"],
            "minimum_free_bytes_before_intake":source["minimum_free_bytes_before_intake"]},
            sort_keys=True),flush=True)
        return 0
    host = Foundation222Reusable177Host(spec,raw,workspace,tmp,source,component,scope,scope_raw,authority)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("FOUNDATION222_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Foundation222 host failed; whole compact and present originals remain preserved")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
