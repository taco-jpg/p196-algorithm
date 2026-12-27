#!/usr/bin/env python3
"""One authenticated current391 primary; direct accepted-prefix and R95 restoration; two fresh modules only."""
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
SPEC_GIT = "81b9841ad3bbdad34deeb84aaac4e78c28e1ff78"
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


def byte_context(value):
    require(type(value) is dict, "Context map must be an object")
    return {name:native_pin(row) for name,row in value.items()}

def expected_parent_native_members():
    names = {"attempt-result.json","compiler-before-native.json",
             "critical-ancestry3-foundation-validation.json"}
    for name in ("01-compile","02-replay","03-audit","04-compile"):
        names.update("stages/"+name+"/"+tail for tail in
                     ("started.json","process-result.json","stdout.bin","stderr.bin"))
        names.update(prefix+"/"+name+".json" for prefix in ("stage-inputs","stage-results"))
    names.update("stages/compiler-before-native/"+tail for tail in
                 ("started.json","process-result.json","stdout.bin","stderr.bin"))
    require(len(names) == 31, "Wrong literal current391 original set")
    return names

def load_spec():
    spec,raw,record = read_json(HERE/"host-spec.json",8*1024*1024)
    require(record["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-critical-ancestry-remaining2-current391-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm","Wrong exact direct391 spec")
    c = spec["counts"]
    require({k:c[k] for k in ("new_modules","full_endpoints","explicit_arguments","native_stages",
                "compiler_observations","retained_parent_objects","retained_parent_context_files",
                "initial_objects","initial_context_files","final_objects","final_context_files",
                "direct_input_files","accepted_dependency_native_runs","older_archive_extractions",
                "current_carrier_requests","historical_endpoint_requests")} ==
            {"new_modules":2,"full_endpoints":4,"explicit_arguments":15,"native_stages":6,
             "compiler_observations":2,"retained_parent_objects":2,"retained_parent_context_files":5,
             "initial_objects":2,"initial_context_files":9,"final_objects":4,"final_context_files":11,
             "direct_input_files":41,"accepted_dependency_native_runs":0,"older_archive_extractions":0,
             "current_carrier_requests":1,"historical_endpoint_requests":0},
            "Changed remaining-two scope or direct accepted-prefix context")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["runtime"]["manifest_sha256"] ==
                "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime_archive_record"] ==
                {"bytes":563141676,"computed_git_blob":"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68",
                 "sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
            "Exact local R95 or shared native cap changed")
    limits = spec["limits"]
    require(limits["parent_max_archive_bytes"] == limits["parent_expanded_bytes"] == 4294967296
            and limits["parent_regular_files"] == 418 and limits["parent_zip_entries"] == 4096
            and limits["selected_parent_snapshot_bytes"] == 67108864
            and limits["runtime_total_file_bytes"] == 8589934592
            and limits["prepare_wall_seconds"] == 1800 and limits["overall_host_wall_seconds"] == 3300
            and limits["download_wall_seconds"] == 600 and limits["collection_wall_seconds"] == 300
            and limits["collection_total_bytes"] == 4294967296
            and limits["collection_file_limit"] == 4096
            and limits["minimum_free_bytes_before_intake"] == 12884901888,
            "Changed finite direct391 custody boundary")
    producer = spec["producer"]
    require(producer["host"]["computed_git_blob"] == "53e42c027008371ea6428dce71867be309f89df0"
            and producer["spec"]["computed_git_blob"] == "8d547cee32be8085cacaac0bd487c0607027f446"
            and producer["workflow"]["computed_git_blob"] == "69007cc67d820603818f9594b749bb5922843d19"
            and len(producer["source_records"]) == producer["selected_source_files"] == 32
            and producer["source_snapshot_mode"] == "FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"
            and set(producer["original_native_members"]) == expected_parent_native_members()
            and producer["current_runtime_member"] == "runtime-cache/exact-r95.zip"
            and producer["current_context_prefix"] == "child/context/"
            and producer["current_native_prefix"] == "child/evidence/"
            and producer["native_prior_costs"] == {"attempts":2,"wall_seconds":171,"cpu_seconds":144},
            "Wrong executed current391 producer or exact original layout")
    require(len(spec["source_files"]) == spec["source_file_count"] <= 128
            and len({r["path"] for r in spec["source_files"]}) == spec["source_file_count"]
            and spec["source_preflight_count"] == spec["source_file_count"]+3
            and all(value is None for value in spec["future"].values()),
            "Wrong exact source closure or future execution placeholders")
    return spec,raw

def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_CURRENT391_FIRST_PREFIX_FOR_REMAINING_TWO"
            and spec["root_authority_source_pending"] is False
            and spec["component_source_files_pending"] is False,
            "Inactive: final scoped current391 authority and remaining-two source are required")
    p,c = spec["parent"],spec["component"]
    require(p["artifact"] == {"id":17990323326,"bytes":2446947588,
                "sha256":"61b2081ddda15417fa3a8576edb115a7701a6bbd7d070c6cd2969362d6d705e5"}
            and p["payload_files"] == 417 and p["regular_files"] == 418
            and p["archive_prefix"] == "p196-critical-ancestry3-recovery385-evidence/"
            and p["run_id"] == 52146486255 and p["job_id"] == 161247227159
            and p["attempt"] == 1 and p["terminal_conclusion"] == "failure",
            "Only the new complete current391 primary may be requested")
    require(all(type(p[k]) is str and re.fullmatch("[0-9a-f]{40}",p[k])
                for k in ("source_commit","base_commit"))
            and type(p["artifact_name"]) is str and p["artifact_name"],
            "Current391 complete execution/artifact name is unbound")
    for key in ("primary_binding_record","activation_record","root_admission_record",
                "independent_review_record","original_stage03_record"):
        complete_record(p[key],"current391 "+key)
    require(p["primary_binding_record"] ==
                {"bytes":121067,"computed_git_blob":"8cfb6e7133ae23a5e3722c9400a690991cef171d",
                 "sha256":"3568d14f08bc2048853c0cee1ab28ce2ca9f9dcfdb670cc604efba4a077e45f7"}
            and p["original_stage03_record"]["computed_git_blob"] ==
                "4e6cacebbe2d3d0414479212f8202717d4eafcc7"
            and set(p["native_original_records"]) == expected_parent_native_members()
            and set(p["separate_original_records"]) ==
                {"receipts/current-component-binding.json","receipts/foundation-copy.original.json"},
            "All genuine current391 original identities must be bound")
    for name,row in list(p["native_original_records"].items())+list(p["separate_original_records"].items()):
        safe_relative(name)
        complete_record(row,"current391 original "+name)
    expected_record(p["native_original_records"]["stage-results/03-audit.json"],
                    p["original_stage03_record"],"Exact completed first audit original")
    require(spec["accepted_context"] is not None
            and byte_context(spec["accepted_context"]) == byte_context(spec["accepted_context_candidate"])
            and len(spec["accepted_context"]) == 5
            and sum(name.endswith(".olean") for name in spec["accepted_context"]) == 2
            and len(spec["excluded_uncompiled_context_paths"]) == 4
            and not set(spec["accepted_context"]) & set(spec["excluded_uncompiled_context_paths"]),
            "Only the five separately admitted Foundation/first-module files may be restored")
    require(spec["native_prior_debits"] == {"attempts":3,"wall_seconds":201,"cpu_seconds":152}
            and p["archive_body_held"] is False and p["binding_body_held"] is False,
            "Final conservative prior or unheld current archive qualification differs")
    require(c["class_name"] == "Actual196AncestryRemainingTwo"
            and c["module_file"] == "critical_ancestry3_remaining2.py"
            and c["binding_schema"] == "p196-critical-ancestry3-remaining2-after391-run-binding-v1"
            and c["active_state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT391_ACCEPTED_PREFIX_FOR_REMAINING_TWO"
            and c["supplier_mode"] == "RESTORE_TWO_CURRENT391_OBJECTS_BUILD_TWO_NEW"
            and c["source_selection_status"] == "EXACT_REMAINING2_COMPONENT_SOURCE_BOUND",
            "The component must restore the completed prefix and run only the remaining two triples")
    for key in ("controller","scope","inactive_binding","native_source_review_record"):
        complete_record(c[key],"remaining-two "+key)
    require(len(c["source_input_map"]) == 4 and spec["counts"]["success_native_originals"] ==
            spec["output_raw_contract"]["native_members"],"Remaining-two exact output source is unbound")


def validate_current391_authority(spec, raw, peer_raw):
    p = spec["parent"]
    a = original_json(raw,"final current391 scoped authority")
    require(a["schema"] == "p196-critical-ancestry-remaining2-current391-root-authority-v1"
            and a["state"] == "ROOT_AND_PEER_REVIEWED_CURRENT391_FIRST_TRIPLE_ONLY",
            "The source placeholder is not final scoped current391 authority")
    execution = {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
    execution["terminal_conclusion"] = "failure"
    require(a["execution"] == execution
            and a["artifact"] == {**p["artifact"],"name":p["artifact_name"]}
            and projected(a["primary_binding_record"]) == p["primary_binding_record"]
            and a["archive_prefix"] == p["archive_prefix"]
            and a["payload_files"] == 417 and a["regular_files"] == 418
            and a["native_original_records"] == p["native_original_records"]
            and a["separate_original_records"] == p["separate_original_records"],
            "Final current391 execution, complete archive or original identities differ")
    require({k:projected(v) for k,v in a["producer"].items()} ==
                {**{k:spec["producer"][k] for k in ("host","spec","workflow")},
                 "activation":p["activation_record"]},
            "Current391 executed source and activation differ")
    expected_record(identity(raw),p["root_admission_record"],"Final Root scoped current391 authority")
    expected_record(identity(peer_raw),p["independent_review_record"],"Independent scoped current391 review")
    require(projected(a["root_admission_record"])["computed_git_blob"] == "2736dd6038fefafaae814ae3b6b3135e5886979c"
            and projected(a["independent_review_record"]) == p["independent_review_record"]
            and byte_context(a["accepted_context"]) == byte_context(spec["accepted_context"])
            and a["excluded_uncompiled_context_paths"] == spec["excluded_uncompiled_context_paths"]
            and a["accepted_prefix"] == {
                "module":"P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor",
                "full_endpoints":2,"arguments":12,
                "completed_stages":["01-compile","02-replay","03-audit"]}
            and a["failed_stage"] == "04-compile"
            and projected(a["failed_source_record"])["computed_git_blob"] ==
                "9cee5f34b621bf38ed279e395b10b9eaa441e5e6",
            "Scoped authority cannot admit or install the failed second module")
    original = a["original_stage03_original"]
    require(type(original) is dict and type(original["body"]) is str,
            "Complete original stage03 body is required")
    stage_raw = original["body"].encode("utf-8",errors="strict")
    expected_record(identity(stage_raw),p["original_stage03_record"],"Whole original stage03 UTF-8 bytes")
    expected_record(projected(original["record"]),p["original_stage03_record"],"Original stage03 wrapper")
    expected_record(projected(a["original_stage03_record"]),p["original_stage03_record"],"Stage03 authority pin")
    stage = original_json(stage_raw,"original stage03 audit")
    require(stage["status"] == "PASS" and stage["kind"] == "audit"
            and stage["module"] == a["accepted_prefix"]["module"]
            and stage["context_after"] == stage["context_before"]
            and len(stage["context_after"]) == 9
            and sum(name.endswith(".olean") for name in stage["context_after"]) == 2
            and byte_context(stage["context_after"]) == byte_context(spec["original_stage03_byte_projection"])
            and byte_context({name:stage["context_after"][name] for name in spec["accepted_context"]}) ==
                byte_context(spec["accepted_context"])
            and set(stage["context_after"])-set(spec["accepted_context"]) ==
                set(spec["excluded_uncompiled_context_paths"]),
            "Nine-file original epoch and five-file byte projection differ")
    require(a["previous_charged_native_costs"] == {"attempts":2,"wall_seconds":171,"cpu_seconds":144}
            and a["measured_current_cost_lexemes"] == {
                "wall_seconds":"29.500465899999995","measured_child_cpu_seconds":"7.043462"}
            and a["current_conservative_charge"] == {"attempts":1,"wall_seconds":30,"cpu_seconds":8}
            and a["charged_prior_native_costs"] == spec["native_prior_debits"] ==
                {"attempts":3,"wall_seconds":201,"cpu_seconds":152}
            and a["positive_ceiling_intervals"] == {
                "wall":["29","29.500465899999995","30"],"cpu":["7","7.043462","8"]}
            and a["charged_integers_are_measurements"] is False
            and a["native_group_caps"] == spec["native_group_caps"]
            and a["remaining_native_budget"] == {"wall_seconds":999,"cpu_seconds":1048},
            "Genuine prior history, exact decimal measures or conservative charges changed")
    require(projected(a["runtime_zip_record"]) == spec["runtime_archive_record"]
            and a["runtime_member"] == spec["producer"]["current_runtime_member"]
            and a["context_prefix"] == spec["producer"]["current_context_prefix"]
            and a["current_primary_requests"] == 0 and a["archive_body_held"] is False
            and a["binding_body_held"] is False and a["full_batch_admission"] is False,
            "Direct runtime/custody authority or qualification changed")
    return a


def source_preflight(spec, raw):
    require_parent(spec)
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong exact remaining-two host directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"], "Parent/current source conflation")
    activation,_,activation_record = read_json(workspace/safe_relative(w["activation_path"]),65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-critical-ancestry-remaining2-current391-activation-v1"
            and activation["state"] == "ROOT_BOUND_CURRENT391_FIRST_PREFIX_FOR_REMAINING_TWO",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound current clean base, review or first-intake clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong exact actual activation")
    own,own_raw = file_record(HERE/"remaining2_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected host")
    ast.parse(own_raw.decode("utf-8"),filename="remaining2_host.py")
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
    originals = {}
    for file_key,record_key in (
            ("root_admission_file","root_admission_record"),
            ("independent_review_file","independent_review_record")):
        relative = p[file_key]
        require(relative in records,"Missing exact scoped current391 authority source")
        record,body = file_record(workspace/safe_relative(relative),
                                  spec["limits"]["root_authority_bytes"],True)
        expected_record(record,p[record_key],relative)
        originals[record_key] = body
    authority = validate_current391_authority(spec,originals["root_admission_record"],
                   originals["independent_review_record"])
    cfg = spec["component"]
    require(cfg["native_source_review_file"] in records,
            "Remaining-two source review must be an exact supplied file")
    review,_,review_record = read_json(workspace/safe_relative(cfg["native_source_review_file"]),
                                       spec["limits"]["root_authority_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"Remaining-two source authority")
    require(review["schema"] == cfg["native_source_review_schema"]
            and review["status"] == cfg["native_source_review_status"]
            and {key:projected(review["selected"][key]) for key in ("controller","scope","inactive")} ==
                {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]},
            "Wrong exact remaining-two source selection")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                 cfg["controller"],"literal_ancestry_remaining_two")
    scope,scope_raw = component.load_spec()
    expected_record(identity(scope_raw),cfg["scope"],"Exact remaining-two native scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["native_group_caps"] == spec["native_group_caps"]
            and scope["prior_native_costs"] == spec["native_prior_debits"]
            and scope["counts"] == cfg["native_counts"]
            and scope["paths"]["work_directory"] == spec["paths"]["child_work_directory"]
            and len(scope["targets"]) == 2 and scope["infrastructure"] == [],
            "Remaining-two exact context or native budget changed")
    require(native_pin(scope["parent391"]["root_admission_record"]) == native_pin(p["root_admission_record"])
            and native_pin(scope["parent391"]["independent_review_record"]) == native_pin(p["independent_review_record"])
            and byte_context(scope["parent391"]["accepted_context"]) == byte_context(spec["accepted_context"])
            and scope["parent391"]["execution"] == authority["execution"]
            and set(scope["direct_input_paths"]) == {
                *("context/"+name for name in spec["accepted_context"]),
                *("originals/native/"+name for name in p["native_original_records"]),
                *("originals/host/"+name for name in p["separate_original_records"]),
                "authority/root-admission.json","authority/independent-review.json",
                "authority/host-current391-input-validation.json"},
            "Native direct41 contract or final Root/peer parent authority differs")
    selected_texts = {row["source"]["path"]:native_pin(row["source"]) for row in scope["targets"]}
    selected_texts.update({row["audit"]["path"]:native_pin(row["audit"]) for row in scope["targets"]})
    require(selected_texts == {row["component_path"]:native_pin(row["record"])
                               for row in cfg["source_input_map"]} and len(selected_texts) == 4,
            "Only the four remaining source/audit repository texts are authorized")
    for relative,record in selected_texts.items():
        path = cfg["directory"]+"/"+relative
        require(path in records,"Missing exact remaining source/audit")
        expected_record(records[path],projected(record),path)
    for row in scope["helpers"]+scope["authority_files"]:
        path = cfg["directory"]+"/"+row["path"]
        require(path in records,"Missing exact component helper or authority")
        expected_record(records[path],projected(row["record"]),path)
    require(scope["output_contract"]["success_raw_members"] == spec["counts"]["success_native_originals"]
            and len(scope["output_contract"]["native_stage_prefixes"]) == 6,
            "Exact remaining-two raw output contract is unbound")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-critical-ancestry-remaining2-current391-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,
                  activation_record=activation_record,provider_requests_before_source_gate=0,
                  planned_accepted_context_objects=2,restored_project_objects=0,
                  accepted_first_module_native_runs=0,older_archive_extractions=0)
    return workspace,tmp,source,component,scope,scope_raw,authority


class RemainingTwoCurrent391Host(h.RemainingFourHost):
    """Reuse literal bounded current-job/download/ZIP methods with no historical extraction."""
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw,authority):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g = component,scope,scope_raw,component.g
        self.authority = authority
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parent391","metadata","receipts","source","runtime-cache","input-staging"):
            (self.out/name).mkdir(mode=0o700)
        self.inputs = tmp/spec["paths"]["inputs_directory"]
        self.runtime = tmp/spec["paths"]["runtime_directory"]
        require(not self.inputs.exists() and not self.inputs.is_symlink()
                and not self.runtime.exists() and not self.runtime.is_symlink(),
                "Owned direct input or runtime already exists")
        self.counts = {"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,
                       "parent_storage_transfers":0}
        self.event_number = 0
        self.job_id = None
        self.archive_record = None
        self.current_primary_binding_record = None
        self.current_parent_authenticated = False
        self.runtime_archive_record = None
        self.runtime_materialization_record = None
        self.accepted_context_records = {}
        self.original_stage03_context = None
        self.host_input_validation_record = None
        self.input_manifest = {}
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_REMAINING_TWO_ACCEPTANCE"
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,expected in source["source_records"].items():
            actual,body = file_record(workspace/safe_relative(relative),expected["bytes"],True)
            expected_record(actual,expected,relative)
            new_bytes(self.out/"source"/relative.replace("/","__"),body,self.out,readonly=True)
        self.event("EXACT_SOURCE_AND_SCOPED_AUTHORITY_BOUND_BEFORE_ANY_REQUEST")

    def remaining(self):
        elapsed = time.monotonic()-self.started
        left = self.spec["limits"]["overall_host_wall_seconds"]-elapsed
        if not self.native_phase:
            left = min(left,self.spec["limits"]["prepare_wall_seconds"]-elapsed)
        require(left > 0,"Remaining-two host finite wall budget exhausted")
        return left

    def event(self,state,**extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-critical-ancestry-remaining2-current391-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"older_archive_extractions":0,
             "accepted_dependency_native_runs":0,**extra},self.out)

    def read_parent_original(self,member,files):
        record,raw = file_record(self.out/"parent391"/safe_relative(member),
                                 self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
        expected_record(record,files[member],"Preserved whole current391 original "+member)
        return original_json(raw,member),raw

    def authenticate_current391(self,path):
        p,producer = self.spec["parent"],self.spec["producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                       self.spec["limits"]["parent_expanded_bytes"])
            require(len(members) == p["regular_files"] == 418
                    and prefix+"artifact-bindings.json" in members,
                    "Current391 primary must contain exactly417 payloads and its binding")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],
                                     p["primary_binding_record"])
            b = original_json(raw,"genuine current391 complete binding")
            require(b["schema"] == producer["collector_schema"]
                    and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"]
                    and str(b["run_id"]) == str(p["run_id"]) and str(b["attempt"]) == "1"
                    and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == []
                    and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Current391 reported inventory is partial or grants native credit")
            require(all(b[key] == value for key,value in producer["custody_role_fields"].items()),
                    "Current391 physical/current versus historical custody roles differ")
            require(b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == producer["current_runtime_member"]
                    and projected(b["runtime_archive_record"]) == self.spec["runtime_archive_record"]
                    and b["foundation_input_objects_supplied"] == 1
                    and b["foundation_input_files_supplied"] == 2
                    and b["relocated_once"] == {"input":True,"child":True}
                    and all(b[key] == 0 for key in ("other_parent_project_objects_supplied",
                        "old25_restoration","old31_restoration","accepted_dependency_native_runs",
                        "historical_archive_endpoint_requests","compact_disk_copies",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Current391 exact runtime or literal producer boundary differs")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == 417
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "Complete current391 payload and ZIP must be an exact bijection")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current391 payload "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Current391 payload length or self-binding differs")
            require(sum(row["bytes"] for row in files.values()) <= producer["payload_byte_cap"]
                    and sum(row["bytes"] for row in files.values())+len(raw) <=
                        self.spec["limits"]["parent_expanded_bytes"],
                    "Current391 complete inventory exceeds its exact finite bound")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 32,"Current39132 source snapshots differ")
            for relative,record in producer["source_records"].items():
                expected_record(files["source/"+relative.replace("/","__")],record,
                                "Current391 exact source "+relative)
            for member,record in p["native_original_records"].items():
                expected_record(files[producer["current_native_prefix"]+member],record,
                                "Current391 native original "+member)
            for member,record in p["separate_original_records"].items():
                expected_record(files[member],record,"Current391 separate original "+member)
            accepted_members = {producer["current_context_prefix"]+name:name
                                for name in self.spec["accepted_context"]}
            for member,name in accepted_members.items():
                expected_record(files[member],projected(self.spec["accepted_context"][name]),
                                "Separately admitted current391 context "+name)
            runtime_member = producer["current_runtime_member"]
            expected_record(files[runtime_member],self.spec["runtime_archive_record"],
                            "Current391 direct runtime archive")
            observed = {
                "observed_current385_validation":"receipts/current385-parent-validation.json",
                "observed_retained382_validation":"receipts/current382-parent-validation.json",
                "observed_current378_validation":"receipts/current378-parent-validation.json",
                "observed_parent_validation":"receipts/runtime-companion-validation.json",
                "observed_compact_runtime_selection":"receipts/compact320-foundation-runtime-view.json",
                "observed_runtime_materialization":"receipts/runtime-materialization.json",
                "observed_foundation_copy_original":"receipts/foundation-copy.original.json",
                "observed_attempt":"child/evidence/attempt-result.json",
                "observed_original_component_binding_export":"receipts/component-binding-export.json"}
            require(b["observed_ancestry3_acceptance"] is None
                    and "child/evidence/critical-ancestry3-acceptance.json" not in files,
                    "Failed current391 batch cannot expose a full three-module acceptance")
            required = set(observed.values())|{"receipts/source-preflight.json",
                "receipts/current-job-binding.json","receipts/host-result.json",
                "metadata/current-jobs.original.json"}|set(p["separate_original_records"])
            require(required <= set(files),"Complete current391 original receipts are required")
            for key,member in observed.items():
                expected_record(b[key],files[member],"Current391 observed original "+key)
            selected = {name for name in files
                        if name.startswith(("source/","receipts/","metadata/","child/evidence/"))}
            require(required <= selected and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <=
                        self.spec["limits"]["selected_parent_snapshot_bytes"],
                    "Bounded evidence selection cannot copy another whole archive")
            for name,record in sorted(files.items()):
                self.remaining()
                destination = None
                if name == runtime_member:
                    destination = self.out/self.spec["paths"]["runtime_zip"]
                elif name in accepted_members:
                    destination = self.out/self.spec["paths"]["input_staging_directory"]/"context"/accepted_members[name]
                elif name in selected:
                    destination = self.out/"parent391"/safe_relative(name)
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if name == runtime_member:
                    self.runtime_archive_record = actual
                if name in accepted_members:
                    self.accepted_context_records[accepted_members[name]] = native_pin(actual)
            self.current_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["current_primary_binding"],raw,self.out,readonly=True)
        require(byte_context(self.accepted_context_records) == byte_context(self.spec["accepted_context"])
                and self.runtime_archive_record == self.spec["runtime_archive_record"],
                "All five accepted context files and exact runtime must be fully streamed")
        self.validate_preserved_current391(files,b)
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole current391 after direct selection")
        self.current_parent_authenticated = True
        self.event("WHOLE_CURRENT391_ALL418_MEMBERS_AUTHENTICATED_DIRECT_ACCEPTED_PREFIX_SELECTED")


    def validate_preserved_current391(self,files,b):
        p,producer = self.spec["parent"],self.spec["producer"]
        source,_ = self.read_parent_original("receipts/source-preflight.json",files)
        require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_commit"] == p["source_commit"] and source["base_commit"] == p["base_commit"]
                and source["run_id"] == p["run_id"] and source["attempt"] == 1
                and source["source_records"] == producer["source_records"]
                and source["activation_record"] == p["activation_record"],
                "Current391 original source, activation or full source map differs")
        job,_ = self.read_parent_original("receipts/current-job-binding.json",files)
        require(job["schema"] == "p196-original18-retained314-remaining4-current-job-binding-v1"
                and all(job[key] == p[key] for key in ("source_commit","run_id","job_id","attempt")),
                "Current391 original job/source binding differs")
        expected_record(projected(job["raw_metadata_record"]),files["metadata/current-jobs.original.json"],
                        "Current391 original current-job metadata")
        result,_ = self.read_parent_original("receipts/host-result.json",files)
        require(result["schema"] == producer["result_schema"]
                and result["status"] == "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE"
                and all(result[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                and result["failure"] == {"type":"RuntimeError",
                    "message":"Ancestry3 native gate failed; present original stages remain retained"}
                and result["native_failure"] is not None
                and result["component_started"] is True and result["component_closed"] is True
                and result["request_counts"] == b["request_counts"]
                and result["current385_authenticated"] is True
                and result["retained382_authenticated"] is True
                and result["retained378_authenticated"] is True
                and result["retained_companion_authenticated"] is True
                and result["compact_authenticated"] is True
                and result["charged_prior_native_costs"] == producer["native_prior_costs"],
                "Current391 must preserve the actual completed-prefix/second-compile failure")
        old_whole = producer["custody_role_fields"]["whole_current385_member"]
        expected_record(projected(result["whole_current385_record"]),files[old_whole],
                        "Current391 reported physical385 is retained without extraction")
        expected_record(projected(result["current_primary_binding_record"]),
                        producer["custody_role_fields"]["original_current385_binding"],
                        "Current391 old385 primary binding")
        expected_record(projected(result["runtime_archive_record"]),self.runtime_archive_record,
                        "Current391 reported exact R95 matches newly selected direct ZIP")
        binding,_ = self.read_parent_original("receipts/current-component-binding.json",files)
        copy,_ = self.read_parent_original("receipts/foundation-copy.original.json",files)
        for value in (binding,copy):
            require(all(value[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and value["root_input_review"] == value["current_host_source_review"] == source["root_host_review"]
                    and value["current_native_prior_attempts"] == 2,
                    "Current391 original component/copy execution or historical prior differs")
            expected_record(projected(value["current_carrier_record"]),files[old_whole],
                            "Current391 original native carrier is physical385")
        require(binding["schema"] == "p196-critical-ancestry3-run-binding-v1"
                and binding["state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_ANCESTRY3"
                and copy["schema"] == "p196-critical-ancestry3-foundation-copy-v1"
                and copy["copied_files"] == self.spec["foundation"]["context"]
                and copy["current_carrier_fully_authenticated"] is True
                and copy["compact_fully_authenticated"] is True
                and copy["project_objects_installed"] == 1 and copy["project_files_installed"] == 2
                and copy["other_parent_project_objects_installed"] == 0
                and copy["native_acceptance_claimed"] is False,
                "Current391 original Foundation copy differs")
        expected_record(projected(binding["foundation_copy_receipt_record"]),
                        p["separate_original_records"]["receipts/foundation-copy.original.json"],
                        "Current391 original component binds exact Foundation-copy bytes")
        expected_record(projected(result["foundation_copy_receipt_record"]),
                        p["separate_original_records"]["receipts/foundation-copy.original.json"],
                        "Current391 host result binds exact Foundation-copy bytes")
        attempt,_ = self.read_parent_original("child/evidence/attempt-result.json",files)
        require(attempt["schema"] == producer["native_attempt_schema"]
                and attempt["status"] == result["status"] and attempt["failure"] == result["native_failure"]
                and all(attempt[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and attempt["last_started_stage"] == "04-compile"
                and len(attempt["completed_stage_records"]) == 4
                and [row["status"] for row in attempt["completed_stage_records"]] == ["PASS","PASS","PASS","FAILED"]
                and set(attempt["accepted_fresh_modules"]) ==
                    {"P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"}
                and attempt["partial_object_presence_is_not_acceptance"] is True
                and attempt["completed_prefix_requires_separate_root_and_peer_admission"] is True
                and attempt["prior_native_costs"] == producer["native_prior_costs"]
                and attempt["native_group_caps"] == self.spec["native_group_caps"]
                and attempt["raw_export_errors"] == [],
                "Current391 original partial batch cannot be promoted to full acceptance")
        require("child/evidence/compiler-after-native.json" not in files,
                "No after-native compiler observation was produced by failed current391")
        stage,stage_raw = self.read_parent_original("child/evidence/stage-results/03-audit.json",files)
        expected_record(identity(stage_raw),p["original_stage03_record"],"Exact original completed audit epoch")
        require(stage_raw == self.authority["original_stage03_original"]["body"].encode("utf-8")
                and stage["status"] == "PASS" and stage["kind"] == "audit"
                and stage["context_before"] == stage["context_after"]
                and len(stage["context_after"]) == 9
                and byte_context(stage["context_after"]) == byte_context(self.spec["original_stage03_byte_projection"])
                and byte_context({name:stage["context_after"][name] for name in self.spec["accepted_context"]}) ==
                    byte_context(self.spec["accepted_context"]),
                "The original nine-file stage03 epoch and five-file projection must be preserved exactly")
        self.original_stage03_context = stage["context_after"]
        first = attempt["accepted_fresh_modules"]["P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"]
        expected_record(projected(first["source"]),
                        projected(self.spec["accepted_context"]["P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.lean"]),
                        "Current391 completed first source")
        expected_record(projected(first["object"]),
                        projected(self.spec["accepted_context"]["P196/Direct196Nongrowth/GroupThreeXPrefixPredecessor.olean"]),
                        "Current391 completed first object")
        require(first["status"] == "STANDALONE_EXACT_SOURCE_SAME_OBJECT_FULL_INTERFACE_ACCEPTED"
                and first["full_audit_example_count"] == 2
                and first["primary_explicit_arguments"] == 12
                and first["supplemental_explicit_arguments"] == 0,
                "Current391 first-prefix full-interface shape differs")
        failed,_ = self.read_parent_original("child/evidence/stage-results/04-compile.json",files)
        process,_ = self.read_parent_original("child/evidence/stages/04-compile/process-result.json",files)
        require(failed["status"] == "FAILED" and failed["process"] is None and failed["context_after"] is None
                and process["returncode"] == 1 and process["timed_out"] is False,
                "Current391 failed04 diagnostic and unknown post-stage epoch must remain exact")
        export,_ = self.read_parent_original("receipts/component-binding-export.json",files)
        require(export["schema"] == producer["host_binding_export"]["schema"]
                and export["status"] == "BOTH_CURRENT_BINDING_AND_FOUNDATION_COPY_ORIGINALS_EXPORTED"
                and export["source_commit"] == p["source_commit"] and str(export["run_id"]) == str(p["run_id"])
                and str(export["attempt"]) == "1" and export["files"] == p["separate_original_records"]
                and export["missing_originals"] == export["export_errors"] == []
                and all(export[k] == 0 for k in ("native_raw_members_added","original_bytes_rewritten",
                    "missing_originals_synthesized","provider_requests","native_processes")),
                "Current391 original separate-binding export differs")
        self.parent_inventory_records = {name:projected(record) for name,record in files.items()}


    def materialize_runtime(self):
        require(self.current_parent_authenticated and self.runtime_archive_record is not None,
                "Whole current391 authentication must precede local runtime extraction")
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
                "Whole current391 and R95 must be authenticated before direct inputs")
        p = self.spec["parent"]
        staging = self.out/self.spec["paths"]["input_staging_directory"]
        self.input_manifest = {}
        for name,record in self.spec["accepted_context"].items():
            path = staging/"context"/safe_relative(name)
            actual = file_record(path,record["bytes"],tick=self.remaining)
            expected_record(actual,projected(record),"Direct accepted context "+name)
            self.input_manifest["context/"+name] = native_pin(actual)
        for group,records in (("native",p["native_original_records"]),("host",p["separate_original_records"])):
            for name,record in records.items():
                member = self.spec["producer"]["current_native_prefix"]+name if group == "native" else name
                actual,raw = file_record(self.out/"parent391"/safe_relative(member),
                                         record["bytes"],True,tick=self.remaining)
                expected_record(actual,record,"Whole current391 original input "+name)
                relative = "originals/"+group+"/"+name
                saved = new_bytes(staging/safe_relative(relative),raw,self.out,readonly=True)
                self.input_manifest[relative] = native_pin(saved)
        for name,path_key,record_key in (
                ("authority/root-admission.json","root_admission_file","root_admission_record"),
                ("authority/independent-review.json","independent_review_file","independent_review_record")):
            actual,raw = file_record(self.workspace/safe_relative(p[path_key]),
                                     self.spec["limits"]["root_authority_bytes"],True,tick=self.remaining)
            expected_record(actual,p[record_key],"Exact direct scoped authority "+name)
            self.input_manifest[name] = native_pin(new_bytes(staging/safe_relative(name),raw,self.out,readonly=True))
        require(len(self.input_manifest) == 40,"Five accepted files,31+2 originals and two authorities are required")
        require(self.original_stage03_context is not None and len(self.original_stage03_context) == 9,
                "Complete original stage03 epoch is unavailable")
        current_execution = {**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                             "job_id":self.job_id}
        parent_execution = {k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
        parent_execution["terminal_conclusion"] = "failure"

        receipt = {
            "schema":self.spec["input_validation"]["schema"],
            "status":self.spec["input_validation"]["status"],
            "current_execution":current_execution,"parent_execution":parent_execution,
            "root_input_review":self.source["root_host_review"],
            "current_host_source_review":self.source["root_host_review"],
            "current_carrier_record":native_pin(self.archive_record),
            "whole_current_carrier_custody":str(self.out/self.spec["paths"]["archive"]),
            "primary_binding_record":native_pin(self.current_primary_binding_record),
            "parent_artifact":p["artifact"],"payload_files":417,"regular_files":418,
            "all_original_members_authenticated":True,
            "root_admission_record":native_pin(p["root_admission_record"]),
            "independent_review_record":native_pin(p["independent_review_record"]),
            "current391_authority_record":native_pin(p["root_admission_record"]),
            "original_stage03_record":native_pin(p["original_stage03_record"]),
            "original_stage03_context":self.original_stage03_context,
            "accepted_context":byte_context(self.spec["accepted_context"]),
            "accepted_context_objects":2,"accepted_context_files":5,
            "excluded_uncompiled_context_paths":self.spec["excluded_uncompiled_context_paths"],
            "native_original_records":{k:native_pin(v) for k,v in p["native_original_records"].items()},
            "separate_original_records":{k:native_pin(v) for k,v in p["separate_original_records"].items()},
            "exact_runtime_zip_record":native_pin(self.runtime_archive_record),
            "runtime_materialization":self.runtime_materialization,
            "input_records_excluding_this_receipt":self.input_manifest,
            "input_file_count":41,
            "failed_stage04_process_is_null":True,"failed_stage04_context_after_is_null":True,
            "failed_second_object_installed":False,
            "prior_native_costs":self.spec["native_prior_debits"],
            "native_group_caps":self.spec["native_group_caps"],
            "measured_current391_cost_lexemes":self.authority["measured_current_cost_lexemes"],
            "charged_integers_are_measurements":False,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_native_component":0,"native_processes_by_reader":0,
            "native_acceptance_claimed":False}
        member = self.spec["input_validation"]["export_member"]
        self.host_input_validation_record = new_json(self.out/safe_relative(member),receipt,self.out)
        actual,raw = file_record(self.out/safe_relative(member),
                                 self.spec["host_binding_export"]["per_file_bytes"],True,tick=self.remaining)
        expected_record(actual,self.host_input_validation_record,"Exact current input-validation original")
        input_member = self.spec["input_validation"]["input_member"]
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
                require(relative in self.input_manifest,"Unexpected direct input file")
                record = file_record(path,self.spec["limits"]["nonarchive_bytes"],tick=self.remaining)
                expected_record(record,projected(self.input_manifest[relative]),"Complete direct input "+relative)
                seen[relative] = native_pin(record)
        require(seen == self.input_manifest and len(seen) == 41
                and not self.inputs.exists() and not self.inputs.is_symlink()
                and staging.stat().st_dev == self.tmp.stat().st_dev,
                "Direct input must be exactly41 authenticated files")
        os.rename(staging,self.inputs)
        self.event("EXACT_DIRECT391_INPUTS41_READY_NO_ACCEPTED_NATIVE_RERUN")

    def prepare_component_binding(self):
        self.prepare_direct_inputs()
        cfg = self.spec["component"]
        inactive,_,record = read_json(self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json",
                                      self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"Exact inactive remaining-two component binding")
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
            "root_parent_admission_record":native_pin(self.spec["parent"]["root_admission_record"]),
            "independent_parent_review_record":native_pin(self.spec["parent"]["independent_review_record"]),
            "provider_requests_by_component":0,"accepted_dependency_native_runs":0,
            "current_native_prior_attempts":3}
        require(set(binding) == set(inactive),"Inactive/current native binding key sets differ")
        raw = (json.dumps(binding,indent=2,sort_keys=True)+"\n").encode("utf-8")
        new_bytes(self.out/"receipts/current-component-binding.json",raw,self.out,readonly=True)
        return binding,raw


    def execute_component(self):
        binding,raw = self.prepare_component_binding()
        for relative,expected in self.source["source_records"].items():
            expected_record(file_record(self.workspace/safe_relative(relative),expected["bytes"],tick=self.remaining),
                            expected,"Pre-native source "+relative)
        self.native_phase = True
        gate = self.component.Actual196AncestryRemainingTwo(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        protected = [self.out/self.spec["paths"]["archive"],self.out/self.spec["paths"]["runtime_zip"],
                     self.out/self.spec["paths"]["current_primary_binding"],
                     self.out/"receipts/current-component-binding.json",
                     self.out/self.spec["input_validation"]["export_member"]]
        protected += [self.workspace/safe_relative(name) for name in self.source["source_records"]]
        for path in protected:
            limit = max(self.spec["limits"]["parent_max_archive_bytes"],path.lstat().st_size)
            gate.protected_inputs[str(path)] = self.g.file_record(path,limit)
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "The native gate must restore only the separately admitted two-object prefix")
        self.component_started = True
        self.status = "RUNNING_ONLY_TWO_REMAINING_ANCESTRY_MODULES"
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
        require(failure is None,"Remaining-two native gate failed; all present originals remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        require(expected_raw == {"accepted391-parent-validation.json",
                "critical-ancestry3-remaining2-acceptance.json","attempt-result.json"},
                "Remaining-two required native extras changed")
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
                "Complete literal49 new native originals were not exported")
        self.status = gate.status
        self.remaining()
        expected_record(file_record(self.out/self.spec["paths"]["archive"],
                                    self.spec["parent"]["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole original current391 after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and sole new current391 primary require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current391(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self,failure):
        supplied = self.host_input_validation_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-critical-ancestry-remaining2-current391-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_REMAINING_TWO_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current391_record":self.archive_record,
            "current391_authenticated":self.current_parent_authenticated,
            "current_primary_binding_record":self.current_primary_binding_record,
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "host_input_validation_record":self.host_input_validation_record,
            "accepted_context_input_records":self.accepted_context_records,
            "accepted_input_objects_supplied":2 if supplied else 0,
            "accepted_input_files_supplied":5 if supplied else 0,
            "direct_input_file_count":41 if supplied else 0,
            "root_parent_admission_record":self.spec["parent"]["root_admission_record"],
            "independent_parent_review_record":self.spec["parent"]["independent_review_record"],
            "charged_prior_native_costs":self.spec["native_prior_debits"],
            "measured_current391_cost_lexemes":self.authority["measured_current_cost_lexemes"],
            "charged_integers_are_measurements":False,
            "original_stage03_context_preserved":self.original_stage03_context is not None,
            "failed_second_object_installed":False,
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_component":0,"native_scope":self.spec["counts"],
            "elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_binding(spec, out):
    """Export only present current binding and input-validation originals, separately from the literal49 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-critical-ancestry-remaining2-host-original-binding-input-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/host-current391-input-validation.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "ANCESTRY_REMAINING2_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9400000000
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

def collect(spec):
    """Retain whole current391, direct runtime and all present original current evidence on every outcome."""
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
            require(observed["schema"] == "p196-critical-ancestry-remaining2-current391-request-event-v1"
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
            errors.append({"phase":"whole-current391","message":"Wrong complete versus partial original custody"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime == spec["runtime_archive_record"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"exact-runtime-archive","message":"Wrong exact current runtime ZIP"})
    binding_member = spec["paths"]["current_primary_binding"]
    if binding_member in files and files[binding_member] != spec["parent"]["primary_binding_record"]:
        errors.append({"phase":"current391-binding-original","message":"Wrong exact original binding bytes"})

    inputs_supplied = False
    receipt_member = spec["input_validation"]["export_member"]
    if receipt_member in files:
        try:
            receipt,_,record = read_json(out/receipt_member,spec["host_binding_export"]["per_file_bytes"])
            require(receipt["schema"] == spec["input_validation"]["schema"]
                    and receipt["status"] == spec["input_validation"]["status"]
                    and receipt["current_execution"]["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(receipt["current_execution"]["run_id"]) == os.environ.get("GITHUB_RUN_ID")
                    and receipt["current_execution"]["attempt"] == 1
                    and receipt["accepted_context"] == byte_context(spec["accepted_context"])
                    and receipt["accepted_context_objects"] == 2 and receipt["accepted_context_files"] == 5
                    and receipt["all_original_members_authenticated"] is True
                    and receipt["original_stage03_record"] == native_pin(spec["parent"]["original_stage03_record"])
                    and receipt["root_admission_record"] == native_pin(spec["parent"]["root_admission_record"])
                    and receipt["independent_review_record"] == native_pin(spec["parent"]["independent_review_record"])
                    and receipt["prior_native_costs"] == spec["native_prior_debits"]
                    and receipt["native_group_caps"] == spec["native_group_caps"]
                    and receipt["failed_second_object_installed"] is False
                    and receipt["native_acceptance_claimed"] is False
                    and all(receipt[k] == 0 for k in ("accepted_dependency_compiles",
                        "accepted_dependency_replays","accepted_dependency_audits",
                        "historical_archive_extractions","historical_archive_endpoint_requests",
                        "provider_requests_by_native_component","native_processes_by_reader")),
                    "Wrong genuine direct391 input-validation original")
            expected_record(record,files[receipt_member],"Collected current validation original")
            require(verified and runtime_verified,"Current391 whole archive and runtime must remain complete")
            expected_record(projected(receipt["current_carrier_record"]),files[spec["paths"]["archive"]],
                            "Current input binds physical391")
            expected_record(projected(receipt["exact_runtime_zip_record"]),runtime,"Current input exact runtime")
            input_prefix = spec["paths"]["input_output_directory"]+"/"
            required = dict(receipt["input_records_excluding_this_receipt"])
            required[spec["input_validation"]["input_member"]] = native_pin(record)
            require(len(required) == receipt["input_file_count"] == 41
                    and {name[len(input_prefix):] for name in files if name.startswith(input_prefix)} == set(required),
                    "Complete direct41 input custody is required")
            for relative,expected in required.items():
                expected_record(files[input_prefix+relative],projected(expected),"Preserved current direct input "+relative)
            inputs_supplied = True
        except BaseException as error:
            errors.append({"phase":"direct391-input-custody",**failure_record(error)})
    result = {
        "schema":"p196-critical-ancestry-remaining2-current391-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "current391_parent_artifact":art,"whole_current391_verified":verified,
        "whole_current391_member":spec["paths"]["archive"] if verified else None,
        "original_current391_binding":files.get(binding_member),
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_current391_input_validation":files.get(receipt_member),
        "observed_current_component_binding":files.get("receipts/current-component-binding.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_remaining2_acceptance":files.get("child/evidence/critical-ancestry3-remaining2-acceptance.json"),
        "accepted_input_objects_supplied":2 if inputs_supplied else 0,
        "accepted_input_files_supplied":5 if inputs_supplied else 0,
        "direct_input_file_count":41 if inputs_supplied else 0,
        "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
        "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
        "provider_requests_by_component":0,"failed_second_object_installed":False,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,
        "native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("ANCESTRY_REMAINING2_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":record,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current391_verified":verified,"exact_runtime_archive_verified":runtime_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,"native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial direct custody; all available originals remain uploaded")

def main():
    spec,raw = load_spec()
    args = sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec)
        return 0
    workspace,tmp,source,component,scope,scope_raw,authority = source_preflight(spec,raw)
    if args == ["preflight"]:
        print("ANCESTRY_REMAINING2_SOURCE "+json.dumps({
            "status":source["status"],"source_commit":source["source_commit"],
            "selected_files":len(source["source_records"]),"new_source_compiles":2,
            "same_object_replays":2,"full_audits":2,"full_endpoints":4,"explicit_arguments":15,
            "planned_accepted_context_objects":2,"restored_project_objects":0,
            "accepted_first_module_native_runs":0,"older_archive_extractions":0,"provider_requests":0},
            sort_keys=True),flush=True)
        return 0
    host = RemainingTwoCurrent391Host(spec,raw,workspace,tmp,source,component,scope,scope_raw,authority)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("ANCESTRY_REMAINING2_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Remaining-two host failed; whole current391 and present originals are preserved")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
