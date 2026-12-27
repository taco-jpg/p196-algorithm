#!/usr/bin/env python3
"""One current395 primary; direct Foundation/R95 copy and two new full14 modules only."""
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
SPEC_GIT = "8c8e9c1559b234d56fe4bebdcef3ac72221f2968"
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "high_ray28_custody_transport")
r95 = verified_module(HERE/"helpers/exact_r95.py", RUNTIME_HELPER, "high_ray28_exact_runtime")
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
            and spec["schema"] == "p196-foundation-high-ray28-current395-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm",
            "Wrong exact direct395 Foundation high/ray spec")
    require(spec["state"] in ("INACTIVE_SOURCE_ONLY_CURRENT395_RUNTIME_CUSTODY_UNBOUND",
                             "ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"),
            "Unknown source or bound parent state")
    c = spec["counts"]
    require(c == {"new_modules":2,"full_endpoints":2,"explicit_arguments":28,"native_stages":6,
             "compiler_observations":2,"success_native_originals":49,
             "retained_parent_objects":1,"retained_parent_context_files":2,
             "initial_objects":1,"initial_context_files":6,"final_objects":3,"final_context_files":8,
             "direct_input_files":3,"accepted_dependency_native_runs":0,"other_parent_project_objects":0,
             "older_archive_extractions":0,"current_carrier_requests":1,"historical_endpoint_requests":0},
            "Changed Foundation-only two full14 scope")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
            and spec["runtime"]["manifest_sha256"] ==
                "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime_archive_record"] == {
                "bytes":563141676,"computed_git_blob":"8fb315b1cac29dbaaf32e98bbeeb8ae56bed5e68",
                "sha256":"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"},
            "Exact R95 or new-cohort zero-prior cap differs")
    limits = spec["limits"]
    require(limits["parent_max_archive_bytes"] == limits["parent_expanded_bytes"] == 4294967296
            and limits["parent_regular_files"] == limits["parent_zip_entries"] == 4096
            and limits["selected_parent_snapshot_bytes"] == 67108864
            and limits["runtime_total_file_bytes"] == 8589934592
            and limits["prepare_wall_seconds"] == 1800 and limits["overall_host_wall_seconds"] == 3300
            and limits["download_wall_seconds"] == 600 and limits["collection_wall_seconds"] == 300
            and limits["collection_total_bytes"] == 4294967296
            and limits["collection_file_limit"] == 4096
            and limits["minimum_free_bytes_before_intake"] == 12884901888,
            "Changed finite direct395 custody boundary")
    producer = spec["producer"]
    require(producer["host"]["computed_git_blob"] == "177f731551fdc9edd2ac233021e584b53b22292b"
            and producer["spec"]["computed_git_blob"] == "81b9841ad3bbdad34deeb84aaac4e78c28e1ff78"
            and producer["source_records"][producer["workflow"]["inactive_path"]]["computed_git_blob"] == "597eb1ee3ef6c2f24a57fad2b57a96a64bbd84ab"
            and len(producer["source_records"]) == producer["selected_source_files"] == 18
            and producer["source_snapshot_mode"] == "FLATTENED_REPOSITORY_PATHS_UNDER_SOURCE"
            and producer["current_runtime_member"] == "runtime-cache/exact-r95.zip"
            and producer["current_context_prefix"] == "child/context/"
            and producer["native_acceptance_required"] is False
            and producer["parent_target_objects_installed"] == 0,
            "Wrong executed current395 producer or direct runtime/Foundation layout")
    require(len(spec["foundation"]["context"]) == 2
            and spec["foundation"]["source_record"]["git_blob"] == "8a865176625283648a8a20dd2411ed77670eb0a2"
            and spec["foundation"]["object_record"]["git_blob"] == "63f80c5d3211e3835241337b7622593246519fb3"
            and spec["foundation"]["authority_record"]["git_blob"] == "13e2d761d4eebec5942198e0fe67983e635ff06e",
            "Changed accepted Foundation source/object authority")
    require(len(spec["source_files"]) == spec["source_file_count"] <= 128
            and len({r["path"] for r in spec["source_files"]}) == spec["source_file_count"]
            and spec["source_preflight_count"] == spec["source_file_count"]+3
            and all(value is None for value in spec["future"].values()),
            "Wrong exact source closure or future current placeholders")
    return spec, raw


def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28"
            and spec["root_authority_source_pending"] is False
            and spec["component_source_files_pending"] is False,
            "Inactive: genuine current395 runtime custody and source selection must be bound")
    p, c = spec["parent"], spec["component"]
    art = p["artifact"]
    require(type(art) is dict and set(art) == {"id","bytes","sha256"}
            and type(art["id"]) is int and art["id"] > 0
            and type(art["bytes"]) is int and 0 < art["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(art["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",art["sha256"]),
            "Unbound genuine current395 primary identity")
    require(all(type(p[k]) is str and re.fullmatch("[0-9a-f]{40}",p[k])
                for k in ("source_commit","base_commit"))
            and all(type(p[k]) is int and p[k] > 0 for k in ("run_id","job_id"))
            and p["attempt"] == 1 and p["terminal_conclusion"] in ("success","failure")
            and type(p["artifact_name"]) is str and p["artifact_name"]
            and p["archive_prefix"] == spec["producer"]["archive_prefix"]
            and type(p["payload_files"]) is int and p["payload_files"] > 0
            and type(p["regular_files"]) is int and p["regular_files"] == p["payload_files"]+1
            and p["regular_files"] <= spec["limits"]["parent_regular_files"],
            "Current395 complete original execution or inventory is unbound")
    for key in ("primary_binding_record","activation_record","runtime_authority_record"):
        complete_record(p[key],"current395 "+key)
    require(p["archive_body_held"] is False and p["binding_body_held"] is False
            and p["native_acceptance_required"] is False,
            "Current authority is metadata-only custody, with no target-native admission requirement")
    require(c["class_name"] == "FoundationHighRay28"
            and c["module_file"] == "foundation_high_ray28.py"
            and c["binding_schema"] == "p196-foundation-high-ray28-run-binding-v1"
            and c["active_state"] == "ROOT_BOUND_EXACT_FOUNDATION_COPY_FOR_HIGH_RAY28"
            and c["supplier_mode"] == "COPY_ONE_FOUNDATION_BUILD_HIGH_RAY28"
            and c["source_selection_status"] == "EXACT_HIGH14_RAY14_COMPONENT_SOURCE_BOUND",
            "Only the literal Foundation-only high14/ray14 component is permitted")
    for key in ("controller","scope","inactive_binding","api_record"):
        complete_record(c[key],"high/ray "+key)
    require(len(c["source_input_map"]) == 4
            and len(spec["foundation_copy_contract"]["required_fields"]) == 30,
            "Wrong exact new source/audit or direct-copy interface")


def validate_runtime_authority(spec, raw):
    p, producer = spec["parent"], spec["producer"]
    a = original_json(raw,"genuine current395 runtime-only Root authority")
    require(set(a) == {"schema","state","current_execution","primary_artifact","primary_artifact_name",
            "primary_binding_record","payload_files","regular_files","root_host_custody_review_record",
            "terminal_jobs_record","terminal_run_record","artifact_metadata_record","source_preflight_record",
            "host_result_record","current_input_validation_record","original_parent_activation_record",
            "producer","archive_prefix","exact_runtime_zip_record","foundation_context","foundation_authority",
            "native_acceptance_required","parent_target_objects_authorized","historical_archive_extractions",
            "archive_body_previously_held","primary_binding_body_previously_held","qualification","completed_prefix"}
            and a["schema"] == "p196-foundation-high-ray28-current395-runtime-authority-v1"
            and a["state"] == "ROOT_BOUND_GENUINE_CURRENT395_RUNTIME_CUSTODY",
            "Missing bound exact current395 runtime-only authority")
    execution = {key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")}
    require(a["current_execution"] == execution and a["primary_artifact"] == dict(p["artifact"],name=p["artifact_name"])
            and a["primary_artifact_name"] == p["artifact_name"]
            and a["primary_binding_record"] == p["primary_binding_record"]
            and a["original_parent_activation_record"] == p["activation_record"]
            and a["payload_files"] == p["payload_files"] and a["regular_files"] == p["regular_files"]
            and a["archive_prefix"] == p["archive_prefix"],
            "Root current395 authority and exact selected parent differ")
    require(a["source_preflight_record"] is None and a["host_result_record"] is None,
            "Artifact-only source/result originals are authenticated after intake, never reconstructed")
    for key in ("root_host_custody_review_record","terminal_jobs_record","terminal_run_record",
                "artifact_metadata_record","current_input_validation_record","original_parent_activation_record"):
        complete_record(a[key],"original current395 observation "+key)
    require(a["producer"] == {key:producer[key] for key in ("host","spec","workflow","source_records")}
            and a["exact_runtime_zip_record"] == spec["runtime_archive_record"]
            and byte_context(a["foundation_context"]) == byte_context(spec["foundation"]["context"])
            and a["foundation_authority"] == spec["foundation"]["authority_record"]
            and a["native_acceptance_required"] is False and a["parent_target_objects_authorized"] == 0
            and a["historical_archive_extractions"] == 0
            and a["archive_body_previously_held"] is False
            and a["primary_binding_body_previously_held"] is False,
            "Runtime-only current395 authority widens the accepted Foundation input")
    prefix = a["completed_prefix"]
    if prefix is not None:
        require(type(prefix) is dict and set(prefix) == {
                "status","root_prefix_review_record","independent_review_record","original_stage03_record",
                "original_stage03_body","accepted_context","accepted_objects","accepted_files",
                "excluded_uncompiled_context_paths","cumulative_native_prior_costs"}
                and prefix["status"] == "ROOT_AND_INDEPENDENT_ACCEPTED_CURRENT395_GENERIC_PREFIX_ONLY",
                "Unbound or widened completed395 prefix custody authority")
        pins = {"root_prefix_review_record":"2ba3a2ccce435217f9ee0adb9286c77a28b735ab",
                "independent_review_record":"af23922a20851fa47e3fa306f581cc97a9296c45",
                "original_stage03_record":"12a0f751bd60210c800c74a6bd5bb51a3fc20384"}
        for key,git_blob in pins.items():
            rec = complete_record(projected(prefix[key]),"completed395 "+key)
            require(rec["computed_git_blob"] == git_blob,"Wrong completed395 original authority")
        require(type(prefix["original_stage03_body"]) is str,"Missing whole original395 stage03 text")
        stage_raw = prefix["original_stage03_body"].encode("utf-8",errors="strict")
        require(len(stage_raw) <= spec["limits"]["small_json_bytes"],"Oversized original395 stage03 text")
        expected_record(identity(stage_raw),projected(prefix["original_stage03_record"]),"Whole original395 stage03 bytes")
        require(type(prefix["accepted_context"]) is dict and len(prefix["accepted_context"]) == 8
                and prefix["accepted_objects"] == 3 and prefix["accepted_files"] == 8
                and sum(name.endswith(".olean") for name in prefix["accepted_context"]) == 3
                and set(prefix["excluded_uncompiled_context_paths"]) == {
                    "P196/Direct196Nongrowth/Actual196NineColumnImageExclusion.lean",
                    "ImportedAudits/Ancestry03.lean"}
                and prefix["cumulative_native_prior_costs"] == {"attempts":4,"wall_seconds":231,"cpu_seconds":157},
                "Changed completed395 projection or historical cost qualification")
        for name,record in prefix["accepted_context"].items():
            safe_relative(name)
            complete_record(projected(record),"completed395 accepted byte record "+name)
        require(set(spec["foundation"]["context"]) <= set(prefix["accepted_context"])
                and all(native_pin(prefix["accepted_context"][name]) == native_pin(record)
                        for name,record in spec["foundation"]["context"].items()),
                "Completed395 prefix does not preserve the accepted Foundation pair")
    return a


def source_preflight(spec, raw):
    require_parent(spec)
    workspace = root_directory(os.environ["GITHUB_WORKSPACE"])
    tmp = root_directory(os.environ["RUNNER_TEMP"])
    w = spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]), "Wrong exact high/ray host directory")
    source = h.current_environment(spec)
    require(source["source_commit"] != spec["parent"]["source_commit"], "Parent/current source conflation")
    activation,_,activation_record = read_json(workspace/safe_relative(w["activation_path"]),65536)
    fields = {"schema","state","repository","branch","workflow_name","job_key","job_name",
              "workflow_path","workflow_git_blob","spec_git_blob","controller_git_blob",
              "parent_artifact_id","base_commit","root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-foundation-high-ray28-current395-activation-v1"
            and activation["state"] == "ROOT_BOUND_CURRENT395_RUNTIME_FOR_HIGH_RAY28",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}",activation[key]),
                "Unbound current clean base, review or first-intake clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong exact actual activation")
    own,own_raw = file_record(HERE/"high_ray28_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Changed selected host")
    ast.parse(own_raw.decode("utf-8"),filename="high_ray28_host.py")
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
    require(p["runtime_authority_file"] in records,"Missing exact current395 runtime authority source")
    authority_record,authority_raw = file_record(workspace/safe_relative(p["runtime_authority_file"]),
                                                 spec["limits"]["root_authority_bytes"],True)
    expected_record(authority_record,p["runtime_authority_record"],"Current395 runtime-only authority")
    authority = validate_runtime_authority(spec,authority_raw)
    producer_raw = file_record(HERE/"producer/current395-spec.original.json",
                                spec["producer"]["spec"]["bytes"],True)[1]
    expected_record(identity(producer_raw),spec["producer"]["spec"],"Literal current395 producer specification")
    producer_spec = original_json(producer_raw,"literal executed current395 producer spec")
    expected_sources = {row["path"]:projected(row) for row in producer_spec["source_files"]}
    expected_sources.update({producer_spec["workflow"]["controller_path"]:spec["producer"]["host"],
                             producer_spec["workflow"]["spec_path"]:spec["producer"]["spec"],
                             producer_spec["workflow"]["inactive_path"]:spec["producer"]["source_records"][producer_spec["workflow"]["inactive_path"]]})
    require(expected_sources == spec["producer"]["source_records"]
            and producer_spec["workflow"] == spec["producer"]["workflow"]
            and producer_spec["paths"]["output_directory"]+"/" == spec["producer"]["archive_prefix"]
            and producer_spec["runtime"] == spec["runtime"]
            and byte_context(producer_spec["foundation"]["context"]) == byte_context(spec["foundation"]["context"]),
            "Exact current395 writer source rows, runtime or Foundation differs")
    cfg = spec["component"]
    require(cfg["native_source_review_file"] in records,"Missing exact high/ray native author source record")
    review,_,review_record = read_json(workspace/safe_relative(cfg["native_source_review_file"]),
                                       spec["limits"]["root_authority_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"High/ray exact native source review")
    require(review["schema"] == cfg["native_source_review_schema"]
            and review["status"] == cfg["native_source_review_status"]
            and {key:projected(review["selected"][key]) for key in ("controller","scope","inactive")} ==
                {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]},
            "Wrong literal high/ray native source selection")
    require(cfg["api_file"] in records,"Missing exact high/ray native API")
    api,_,api_record = read_json(workspace/safe_relative(cfg["api_file"]),2*1024*1024)
    expected_record(api_record,cfg["api_record"],"Exact high/ray native API")
    require(api["schema"] == "p196-foundation-high-ray28-native-api-contract-v1"
            and api["status"] == "FROZEN_SOURCE_INTERFACE_NATIVE_UNRUN"
            and api["class_name"] == cfg["class_name"] and api["controller_file"] == cfg["module_file"]
            and api["selected"] == {"controller":cfg["controller"],"scope":cfg["scope"],"inactive":cfg["inactive_binding"]}
            and api["binding"]["keys"] == cfg["binding_keys"]
            and api["counts"] == cfg["native_counts"]
            and api["output"]["success_raw_count"] == 49,
            "Wrong literal high/ray native API boundary")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                 cfg["controller"],"literal_foundation_high_ray28")
    scope,scope_raw = component.load_spec()
    expected_record(identity(scope_raw),cfg["scope"],"Exact high/ray native scope")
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
            and [[x["explicit_arguments"] for x in row["full_statements"]] for row in scope["targets"]] == [[14],[14]]
            and all(row["imports"] == ["P196.Foundations.LychrelDigitSums"] for row in scope["targets"]),
            "High/ray Foundation-only context, full callers or budget changed")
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
        require(path in records,"Missing exact high/ray source or audit")
        expected_record(records[path],projected(record),path)
    for row in scope["helpers"]+scope["authority_files"]:
        path = cfg["directory"]+"/"+row["path"]
        require(path in records,"Missing literal component helper or historical authority")
        expected_record(records[path],projected(row["record"]),path)
    require(scope["output_contract"]["success_raw_members"] == 49
            and len(scope["output_contract"]["native_stage_prefixes"]) == 6,
            "Exact49 native output contract differs")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-foundation-high-ray28-current395-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,activation_record=activation_record,
                  provider_requests_before_source_gate=0,planned_accepted_context_objects=1,
                  restored_project_objects=0,other_parent_project_objects_installed=0,
                  accepted_dependency_native_runs=0,historical_archive_extractions=0)
    return workspace,tmp,source,component,scope,scope_raw,authority

class FoundationHighRayCurrent395Host(h.RemainingFourHost):
    """One whole current395 carrier; direct R95 and one accepted Foundation pair."""
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw,authority):
        self.spec,self.raw,self.workspace,self.tmp,self.source = spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g = component,scope,scope_raw,component.g
        self.authority = authority
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parent395","metadata","receipts","source","runtime-cache","input-staging"):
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
        self.completed_prefix_custody = None
        self.foundation_copy_record = None
        self.parent_validation_record = None
        self.input_manifest = {}
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_HIGH_RAY28_ACCEPTANCE"
        _,producer_raw = file_record(HERE/"producer/current395-spec.original.json",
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
        require(left > 0,"High/ray host finite wall budget exhausted")
        return left

    def event(self,state,**extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-foundation-high-ray28-current395-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"historical_archive_extractions":0,
             "accepted_dependency_native_runs":0,**extra},self.out)

    def read_parent_original(self,member,files):
        record,raw = file_record(self.out/"parent395"/safe_relative(member),
                                 self.spec["limits"]["small_json_bytes"],True,tick=self.remaining)
        expected_record(record,projected(files[member]),"Preserved current395 original "+member)
        return original_json(raw,member),raw

    def authenticate_current395(self,path):
        p,producer = self.spec["parent"],self.spec["producer"]
        prefix = p["archive_prefix"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                       self.spec["limits"]["parent_expanded_bytes"])
            require(len(members) == p["regular_files"]
                    and prefix+"artifact-bindings.json" in members,
                    "Current395 original inventory count or binding member differs")
            _,raw = self.read_member(archive,members[prefix+"artifact-bindings.json"],p["primary_binding_record"])
            b = original_json(raw,"genuine current395 complete binding")
            require(b["schema"] == producer["collector_schema"]
                    and b["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and b["source_commit"] == p["source_commit"]
                    and str(b["run_id"]) == str(p["run_id"]) and str(b["attempt"]) == "1"
                    and b["request_counts_known"] is True
                    and b["request_counts"] == {"current_job_metadata_requests":1,
                        "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
                    and b["custody_errors"] == [] and b["unverified_diagnostic_files"] == {}
                    and b["fallback_upload_paths"] == [] and b["optional_companion_selected"] is False
                    and b["native_acceptance_claimed_by_collector"] is False,
                    "Current395 reported inventory is incomplete or grants native credit")
            require(b["current391_parent_artifact"] == producer["past_parent_artifact"]
                    and b["whole_current391_verified"] is True
                    and b["whole_current391_member"] == producer["historical_whole_parent_member"]
                    and b["original_current391_binding"] == producer["past_parent_binding_record"]
                    and b["exact_runtime_archive_verified"] is True
                    and b["runtime_archive_member"] == producer["current_runtime_member"]
                    and projected(b["runtime_archive_record"]) == self.spec["runtime_archive_record"]
                    and b["accepted_input_objects_supplied"] == 2
                    and b["accepted_input_files_supplied"] == 5 and b["direct_input_file_count"] == 41
                    and b["relocated_once"] == {"input":True,"child":True}
                    and b["selected_scope"] == producer["selected_scope"]
                    and b["failed_second_object_installed"] is False
                    and all(b[key] == 0 for key in ("accepted_dependency_compiles",
                        "accepted_dependency_replays","accepted_dependency_audits",
                        "historical_archive_extractions","historical_archive_endpoint_requests",
                        "provider_requests_by_component","collector_provider_requests","collector_native_processes")),
                    "Current395 direct writer custody/runtime roles differ")
            files = b["files"]
            require(type(files) is dict and len(files) == b["copied_files"] == p["payload_files"]
                    and set(members) == {prefix+name for name in files}|{prefix+"artifact-bindings.json"},
                    "Complete current395 payload and ZIP must be an exact bijection")
            for name,record in files.items():
                safe_relative(name)
                complete_record(projected(record),"current395 payload "+name)
                require(name != "artifact-bindings.json" and members[prefix+name].file_size == record["bytes"],
                        "Current395 payload length or self-binding differs")
            require(sum(row["bytes"] for row in files.values()) <= producer["payload_byte_cap"]
                    and sum(row["bytes"] for row in files.values())+len(raw) <= self.spec["limits"]["parent_expanded_bytes"],
                    "Current395 complete inventory exceeds the explicit finite bound")
            source_names = {"source/"+relative.replace("/","__") for relative in producer["source_records"]}
            require({name for name in files if name.startswith("source/")} == source_names
                    and len(source_names) == 18,"Current395 eighteen exact source snapshots differ")
            for relative,record in producer["source_records"].items():
                expected_record(projected(files["source/"+relative.replace("/","__")]),record,
                                "Current395 exact source "+relative)
            foundation_members = {producer["current_context_prefix"]+name:name
                                  for name in self.spec["foundation"]["context"]}
            for member,name in foundation_members.items():
                expected_record(projected(files[member]),projected(self.spec["foundation"]["context"][name]),
                                "Direct accepted Foundation file "+name)
            context_members = {name:name[len(producer["current_context_prefix"]):] for name in files
                               if name.startswith(producer["current_context_prefix"])}
            require(set(foundation_members) <= set(context_members)
                    and len(context_members) <= producer["selected_scope"]["final_context_files"]
                    and sum(files[name]["bytes"] for name in context_members) <= self.spec["limits"]["nonarchive_bytes"],
                    "Parent context custody exceeds the literal producer context bound")
            runtime_member = producer["current_runtime_member"]
            expected_record(projected(files[runtime_member]),self.spec["runtime_archive_record"],
                            "Current395 direct exact runtime ZIP")
            old_whole = files[producer["historical_whole_parent_member"]]
            require(old_whole["bytes"] == producer["past_parent_artifact"]["bytes"]
                    and old_whole["sha256"] == producer["past_parent_artifact"]["sha256"],
                    "The whole preserved391 original inside395 differs")
            observed = {"observed_runtime_materialization":"receipts/runtime-materialization.json",
                "observed_current391_input_validation":producer["input_validation_member"],
                "observed_current_component_binding":"receipts/current-component-binding.json",
                "observed_original_component_binding_export":"receipts/component-binding-export.json"}
            required = set(observed.values())|{producer["source_member"],producer["result_member"],
                "receipts/current-job-binding.json","metadata/current-jobs.original.json"}
            require(required <= set(files),"Complete direct395 runtime/custody originals are required")
            for key,member in observed.items():
                expected_record(projected(b[key]),projected(files[member]),"Current395 observed original "+key)
            for key,member in (("observed_attempt","child/evidence/attempt-result.json"),
                    ("observed_remaining2_acceptance","child/evidence/critical-ancestry3-remaining2-acceptance.json")):
                require((b[key] is None) == (member not in files),"Optional parent native original presence differs")
                if b[key] is not None:
                    expected_record(projected(b[key]),projected(files[member]),"Preserved optional original "+key)
            for authority_key,member in (("current_input_validation_record",producer["input_validation_member"]),):
                expected_record(projected(files[member]),self.authority[authority_key],
                                "Root-observed current395 original "+member)
            selected = {name for name in files
                        if name.startswith(("source/","receipts/","metadata/","child/evidence/"))}
            require(required <= selected and not any(name.endswith(".zip") for name in selected)
                    and sum(files[name]["bytes"] for name in selected) <= self.spec["limits"]["selected_parent_snapshot_bytes"],
                    "Bounded evidence snapshot cannot replicate a historical archive")
            for name,record in sorted(files.items()):
                self.remaining()
                destination = None
                if name == runtime_member:
                    destination = self.out/self.spec["paths"]["runtime_zip"]
                elif name in context_members:
                    destination = self.out/"parent395"/"context-original"/safe_relative(context_members[name])
                elif name in selected:
                    destination = self.out/"parent395"/safe_relative(name)
                actual = self.stream_member(archive,members[prefix+name],projected(record),destination)
                if name == runtime_member:
                    self.runtime_archive_record = actual
                if name in context_members:
                    self.parent_context_custody_records[context_members[name]] = native_pin(actual)
                if name in foundation_members:
                    self.foundation_context_records[foundation_members[name]] = native_pin(actual)
            self.current_primary_binding_record = identity(raw)
            new_bytes(self.out/self.spec["paths"]["current_primary_binding"],raw,self.out,readonly=True)
        require(byte_context(self.foundation_context_records) == byte_context(self.spec["foundation"]["context"])
                and self.runtime_archive_record == self.spec["runtime_archive_record"],
                "Both accepted Foundation files and direct runtime must be fully streamed")
        self.validate_preserved_current395(files,b)
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"Whole current395 after direct selection")
        self.current_parent_authenticated = True
        self.event("WHOLE_CURRENT395_ALL_MEMBERS_AUTHENTICATED_DIRECT_FOUNDATION_PAIR_SELECTED")

    def validate_preserved_current395(self,files,b):
        p,producer = self.spec["parent"],self.spec["producer"]
        source,_ = self.read_parent_original(producer["source_member"],files)
        require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["source_records"] == producer["source_records"]
                and source["activation_record"] == p["activation_record"]
                and source["provider_requests_before_source_gate"] == 0
                and source["restored_project_objects"] == 0
                and source["planned_accepted_context_objects"] == 2
                and source["accepted_first_module_native_runs"] == 0 and source["older_archive_extractions"] == 0,
                "Current395 original source gate differs")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == p[key],"Current395 original source tuple differs: "+key)
        require(source["workflow_name"] == producer["workflow"]["name"]
                and source["job_key"] == producer["workflow"]["job_key"]
                and source["job_name"] == producer["workflow"]["job_name"]
                and source["workflow_path"] == producer["workflow"]["active_path"],
                "Current395 literal workflow identity differs")
        job,_ = self.read_parent_original("receipts/current-job-binding.json",files)
        jobs,_ = self.read_parent_original("metadata/current-jobs.original.json",files)
        require(job["schema"] == self.spec["transport"]["current_job_schema"]
                and job["job_id"] == p["job_id"] and job["source_commit"] == p["source_commit"]
                and job["run_id"] == p["run_id"] and job["attempt"] == 1
                and projected(job["raw_metadata_record"]) == projected(files["metadata/current-jobs.original.json"])
                and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                "Current395 original current-job source is incomplete")
        observed = jobs["jobs"][0]
        require(observed["id"] == p["job_id"] and observed["run_id"] == p["run_id"]
                and observed["head_sha"] == p["source_commit"]
                and observed["name"] == producer["workflow"]["job_name"]
                and observed["workflow_name"] == producer["workflow"]["name"]
                and observed["status"] == "in_progress",
                "Original in-progress observation is not the selected395 job")
        result,_ = self.read_parent_original(producer["result_member"],files)
        require(result["schema"] == producer["result_schema"]
                and result["job_id"] == p["job_id"]
                and result["current391_authenticated"] is True
                and result["request_counts"] == b["request_counts"]
                and result["current_primary_binding_record"] == producer["past_parent_binding_record"]
                and result["runtime_archive_record"] == self.spec["runtime_archive_record"]
                and result["runtime_materialization_record"] == b["observed_runtime_materialization"]
                and result["host_input_validation_record"] == b["observed_current391_input_validation"]
                and result["root_parent_admission_record"] == producer["past_root_admission_record"]
                and result["independent_parent_review_record"] == producer["past_independent_review_record"]
                and result["accepted_input_objects_supplied"] == 2
                and result["accepted_input_files_supplied"] == 5 and result["direct_input_file_count"] == 41
                and result["original_stage03_context_preserved"] is True
                and result["failed_second_object_installed"] is False
                and result["native_scope"] == producer["selected_scope"]
                and all(result[key] == 0 for key in ("accepted_dependency_compiles","accepted_dependency_replays",
                    "accepted_dependency_audits","historical_archive_extractions",
                    "historical_archive_endpoint_requests","provider_requests_by_component")),
                "Current395 original direct custody result differs")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(result[key] == p[key],"Current395 host result tuple differs: "+key)
        require(result["whole_current391_record"]["bytes"] == producer["past_parent_artifact"]["bytes"]
                and result["whole_current391_record"]["sha256"] == producer["past_parent_artifact"]["sha256"],
                "Current395 retained whole391 identity differs")
        validation,validation_raw = self.read_parent_original(producer["input_validation_member"],files)
        require(validation["schema"] == producer["input_validation_schema"]
                and validation["status"] == producer["input_validation_status"]
                and validation["parent_execution"] == producer["past_parent_execution"]
                and validation["accepted_context"] == byte_context(self.producer_spec["accepted_context"])
                and validation["accepted_context_objects"] == 2 and validation["accepted_context_files"] == 5
                and validation["input_file_count"] == 41 and validation["all_original_members_authenticated"] is True
                and native_pin(validation["root_admission_record"]) == native_pin(producer["past_root_admission_record"])
                and native_pin(validation["independent_review_record"]) == native_pin(producer["past_independent_review_record"])
                and native_pin(validation["exact_runtime_zip_record"]) == native_pin(self.spec["runtime_archive_record"])
                and validation["failed_second_object_installed"] is False
                and validation["native_acceptance_claimed"] is False
                and all(validation[key] == 0 for key in ("accepted_dependency_compiles","accepted_dependency_replays",
                    "accepted_dependency_audits","historical_archive_extractions","historical_archive_endpoint_requests",
                    "provider_requests_by_native_component","native_processes_by_reader")),
                "Current395 original direct-input validation differs")
        for key in ("source_commit","base_commit","run_id","job_id","attempt"):
            require(validation["current_execution"][key] == p[key],"Original395 input execution differs: "+key)
        for relative,expected in self.spec["foundation"]["context"].items():
            require(native_pin(validation["accepted_context"][relative]) == native_pin(expected)
                    and native_pin(result["accepted_context_input_records"][relative]) == native_pin(expected),
                    "Foundation source/object differs from original direct-input receipts")
        materialization,_ = self.read_parent_original("receipts/runtime-materialization.json",files)
        require(materialization["schema"] == "p196-original18-exact-r95-runtime-materialization-v1"
                and materialization["status"] == "COMPLETE_PINNED4672_RUNTIME_MATERIALIZED"
                and native_pin(materialization["archive_record"]) == native_pin(self.spec["runtime_archive_record"])
                and materialization["manifest_record"]["sha256"] == self.spec["runtime"]["manifest_sha256"]
                and materialization["expanded_regular_files"] == 4672
                and materialization["complete_frozen_runtime_validator_executed"] is True
                and materialization["host_runtime_provider_request_attempts"] == 0,
                "Current395 exact direct runtime materialization differs")
        self.validate_completed_prefix(files)
        self.parent_validation_record = new_json(self.out/"receipts/current395-runtime-validation.json",{
            "schema":"p196-foundation-high-ray28-current395-runtime-validation-v1",
            "status":"WHOLE_CURRENT395_AUTHENTICATED_DIRECT_FOUNDATION_AND_R95_SELECTED",
            "current_execution":{**{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "parent_execution":{key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt","terminal_conclusion")},
            "parent_artifact":p["artifact"],"whole_current395_record":self.archive_record,
            "primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":p["runtime_authority_record"],
            "root_host_custody_review_record":self.authority["root_host_custody_review_record"],
            "payload_files":p["payload_files"],"regular_files":p["regular_files"],
            "exact_runtime_zip_record":self.runtime_archive_record,
            "foundation_context":self.foundation_context_records,
            "foundation_authority":self.spec["foundation"]["authority_record"],
            "parent_context_custody_records":self.parent_context_custody_records,
            "parent_context_custody_member_prefix":"parent395/context-original/",
            "parent_context_custody_is_native_admission":False,
            "completed_prefix_custody":self.completed_prefix_custody,
            "original_source_record":files[producer["source_member"]],
            "original_host_result_record":files[producer["result_member"]],
            "original_input_validation_record":identity(validation_raw),
            "all_current395_members_authenticated":True,"parent_native_acceptance_required":False,
            "parent_target_objects_installed":0,"historical_archive_extractions":0,
            "historical_archive_endpoint_requests":0,"accepted_dependency_native_runs":0,
            "provider_requests_by_component":0,"native_processes_by_reader":0,
            "native_acceptance_claimed":False},self.out)

    def validate_completed_prefix(self,files):
        prefix = self.authority["completed_prefix"]
        if prefix is None:
            return
        stage_member = self.spec["producer"]["current_native_prefix"]+"stage-results/03-audit.json"
        stage,stage_raw = self.read_parent_original(stage_member,files)
        require(stage_raw == prefix["original_stage03_body"].encode("utf-8",errors="strict"),
                "Preserved current395 stage03 differs from its original authority body")
        expected_record(identity(stage_raw),projected(prefix["original_stage03_record"]),
                        "Completed395 exact stage03 original")
        relative = self.producer_spec["component"]["directory"]+"/scope.json"
        scope_member = "source/"+relative.replace("/","__")
        prior_scope,scope_raw = self.read_parent_original(scope_member,files)
        expected_record(identity(scope_raw),self.producer_spec["component"]["scope"],
                        "Literal current395 native source scope")
        first,failed = prior_scope["targets"]
        require(first["module"] == "P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction"
                and failed["module"] == "P196.Direct196Nongrowth.Actual196NineColumnImageExclusion"
                and stage["schema"] == "p196-original18-native-stage-v1"
                and stage["status"] == "PASS" and stage["kind"] == "audit"
                and stage["module"] == first["module"] and stage["error"] is None
                and stage["context_before"] == stage["context_after"],
                "Completed395 authority does not identify the unchanged first audit epoch")
        context = byte_context(stage["context_after"])
        accepted = byte_context(prefix["accepted_context"])
        excluded = {failed["context_source"],failed["context_audit"]}
        wanted = set(prior_scope["parent391"]["accepted_context"]) | {
            first["context_source"],first["context_audit"],first["context_object"]}
        require(set(accepted) == wanted and len(wanted) == 8
                and set(prefix["excluded_uncompiled_context_paths"]) == excluded
                and len(context) == 10 and set(context) == wanted|excluded
                and failed["context_object"] not in context
                and byte_context(self.parent_context_custody_records) == context,
                "Preserved current395 context must be the exact original ten files with no failed wrapper object")
        for name,record in accepted.items():
            require(record == context[name],"Accepted395 byte projection differs from original stage03")
        for name,record in prior_scope["parent391"]["accepted_context"].items():
            require(native_pin(record) == accepted[name],"Previously accepted391 input changed")
        require(accepted[first["context_source"]] == native_pin(first["source"])
                and accepted[first["context_audit"]] == native_pin(first["audit"]),
                "Completed395 first generic source or full imported audit differs")
        self.completed_prefix_custody = {
            "status":"GENUINE_ROOT_AND_PEER_ACCEPTED395_PROJECTION_PRESERVED_OUTSIDE_HIGH_RAY28",
            "runtime_authority_record":self.spec["parent"]["runtime_authority_record"],
            "root_prefix_review_record":projected(prefix["root_prefix_review_record"]),
            "independent_review_record":projected(prefix["independent_review_record"]),
            "original_stage03_record":projected(prefix["original_stage03_record"]),
            "original_stage03_member":"parent395/"+stage_member,
            "accepted_context":accepted,"accepted_objects":3,"accepted_files":8,
            "excluded_uncompiled_context_paths":sorted(excluded),
            "cumulative_native_prior_costs":prefix["cumulative_native_prior_costs"],
            "new_high_ray28_prior_costs":self.spec["native_prior_debits"],
            "parent_target_objects_installed_into_high_ray28":0,
            "new_mathematical_credit_by_host":0}

    def materialize_runtime(self):
        require(self.current_parent_authenticated and self.runtime_archive_record is not None,
                "Whole current395 authentication must precede local runtime extraction")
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
                "Whole current395 and R95 must be authenticated before the direct Foundation copy")
        staging = self.out/self.spec["paths"]["input_staging_directory"]
        self.input_manifest = {}
        for name,expected in self.spec["foundation"]["context"].items():
            record,raw = file_record(self.out/"parent395"/"context-original"/safe_relative(name),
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
        self.event("EXACT_DIRECT395_FOUNDATION_INPUTS3_READY_NO_ACCEPTED_NATIVE_RERUN")

    def prepare_component_binding(self):
        self.prepare_direct_inputs()
        cfg = self.spec["component"]
        inactive,_,record = read_json(self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json",
                                      self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"Exact inactive high/ray component binding")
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
        gate = self.component.FoundationHighRay28(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        # The literal native carrier_path branch separately protects the whole current395 file.
        # Register the other exact custody inputs without a second whole-archive registration.
        protected = {
            self.out/self.spec["paths"]["runtime_zip"]:self.runtime_archive_record,
            self.out/self.spec["paths"]["current_primary_binding"]:self.current_primary_binding_record,
            self.out/"receipts/current-component-binding.json":identity(raw),
            self.out/self.spec["foundation_copy_contract"]["export_member"]:self.foundation_copy_record,
            self.out/"receipts/current395-runtime-validation.json":self.parent_validation_record}
        protected.update({self.workspace/safe_relative(name):record for name,record in self.source["source_records"].items()})
        protected.update({self.out/"parent395"/"context-original"/safe_relative(name):projected(record)
                          for name,record in self.parent_context_custody_records.items()})
        for path,expected in protected.items():
            actual = self.g.file_record(path,expected["bytes"])
            expected_record(projected(actual),projected(expected),"Protected current custody "+str(path))
            gate.protected_inputs[str(path)] = actual
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "Native preparation must start with no project objects")
        self.component_started = True
        self.status = "RUNNING_ONLY_HIGH14_AND_RAY14"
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
        require(failure is None,"High/ray native gate failed; all present originals remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        require(expected_raw == {"foundation-high-ray28-foundation-validation.json",
                "foundation-high-ray28-acceptance.json","attempt-result.json"},
                "High/ray required native extras changed")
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
                        self.archive_record,"Whole current395 after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and sole current395 primary require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_current395(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self,failure):
        supplied = self.foundation_copy_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-foundation-high-ray28-current395-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_HIGH_RAY28_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current395_record":self.archive_record,
            "current395_authenticated":self.current_parent_authenticated,
            "current_primary_binding_record":self.current_primary_binding_record,
            "runtime_authority_record":self.spec["parent"]["runtime_authority_record"],
            "root_parent_custody_review_record":self.authority["root_host_custody_review_record"],
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "parent_validation_record":self.parent_validation_record,
            "foundation_copy_record":self.foundation_copy_record,
            "foundation_context_input_records":self.foundation_context_records,
            "foundation_input_objects_supplied":1 if supplied else 0,
            "foundation_input_files_supplied":2 if supplied else 0,
            "direct_input_file_count":3 if supplied else 0,
            "parent_context_custody_records":self.parent_context_custody_records,
            "parent_context_custody_member_prefix":"parent395/context-original/",
            "parent_context_custody_is_native_admission":False,
            "completed_prefix_custody":self.completed_prefix_custody,
            "other_parent_project_objects_installed":0,"parent_native_acceptance_required":False,
            "charged_prior_native_costs":self.spec["native_prior_debits"],
            "accepted_dependency_compiles":0,"accepted_dependency_replays":0,"accepted_dependency_audits":0,
            "historical_archive_extractions":0,"historical_archive_endpoint_requests":0,
            "provider_requests_by_component":0,"native_scope":self.spec["counts"],
            "elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_binding(spec, out):
    """Export only present current binding and Foundation-copy originals, separately from the literal49 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-foundation-high-ray28-host-original-binding-copy-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "HIGH_RAY28_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9500000000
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
    """Retain whole current395, direct runtime and all present original current evidence on every outcome."""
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
            require(observed["schema"] == "p196-foundation-high-ray28-current395-request-event-v1"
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
            errors.append({"phase":"whole-current395","message":"Wrong complete versus partial original custody"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime == spec["runtime_archive_record"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"exact-runtime-archive","message":"Wrong exact current runtime ZIP"})
    binding_member = spec["paths"]["current_primary_binding"]
    if binding_member in files and files[binding_member] != spec["parent"]["primary_binding_record"]:
        errors.append({"phase":"current395-binding-original","message":"Wrong exact original binding bytes"})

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
                    "Wrong genuine direct395 Foundation-copy original")
            expected_record(record,files[copy_member],"Collected current Foundation-copy original")
            require(verified and runtime_verified,"Current395 whole archive and runtime must remain complete")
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
            errors.append({"phase":"direct395-foundation-copy-custody",**failure_record(error)})
    completed_prefix = None
    parent_context = {name[len("parent395/context-original/"):]:native_pin(record)
                      for name,record in files.items() if name.startswith("parent395/context-original/")}
    if "receipts/current395-runtime-validation.json" in files:
        try:
            validation,_,record = read_json(out/"receipts/current395-runtime-validation.json",
                                             spec["limits"]["small_json_bytes"])
            require(validation["schema"] == "p196-foundation-high-ray28-current395-runtime-validation-v1"
                    and validation["status"] == "WHOLE_CURRENT395_AUTHENTICATED_DIRECT_FOUNDATION_AND_R95_SELECTED"
                    and validation["parent_context_custody_records"] == parent_context
                    and validation["parent_context_custody_is_native_admission"] is False
                    and validation["parent_native_acceptance_required"] is False
                    and validation["parent_target_objects_installed"] == 0
                    and validation["native_acceptance_claimed"] is False,
                    "Preserved parent context is custody only and must retain its exact original bytes")
            expected_record(projected(validation["whole_current395_record"]),files[spec["paths"]["archive"]],
                            "Preserved whole395 custody receipt")
            completed_prefix = validation["completed_prefix_custody"]
            if completed_prefix is not None:
                require(completed_prefix["status"] ==
                        "GENUINE_ROOT_AND_PEER_ACCEPTED395_PROJECTION_PRESERVED_OUTSIDE_HIGH_RAY28"
                        and completed_prefix["accepted_objects"] == 3 and completed_prefix["accepted_files"] == 8
                        and completed_prefix["parent_target_objects_installed_into_high_ray28"] == 0
                        and completed_prefix["new_mathematical_credit_by_host"] == 0
                        and completed_prefix["new_high_ray28_prior_costs"] == spec["native_prior_debits"]
                        and completed_prefix["cumulative_native_prior_costs"] ==
                            {"attempts":4,"wall_seconds":231,"cpu_seconds":157},
                        "Preserved completed395 custody cannot change the new native cohort")
                for name,expected in completed_prefix["accepted_context"].items():
                    require(parent_context[name] == native_pin(expected),
                            "Exact admitted395 projection is absent from current custody")
        except BaseException as error:
            errors.append({"phase":"parent-context-custody","error":failure_record(error)})
    result = {
        "schema":"p196-foundation-high-ray28-current395-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),
        "request_counts":counts,"request_counts_known":counts is not None,
        "current395_parent_artifact":art,"whole_current395_verified":verified,
        "whole_current395_member":spec["paths"]["archive"] if verified else None,
        "original_current395_binding":files.get(binding_member),
        "runtime_authority_record":spec["parent"]["runtime_authority_record"],
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_current395_validation":files.get("receipts/current395-runtime-validation.json"),
        "observed_foundation_copy_original":files.get(copy_member),
        "observed_current_component_binding":files.get("receipts/current-component-binding.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_high_ray28_acceptance":files.get("child/evidence/foundation-high-ray28-acceptance.json"),
        "foundation_input_objects_supplied":1 if inputs_supplied else 0,
        "foundation_input_files_supplied":2 if inputs_supplied else 0,
        "direct_input_file_count":3 if inputs_supplied else 0,
        "parent_context_custody_records":parent_context,
        "parent_context_custody_member_prefix":"parent395/context-original/",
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
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("HIGH_RAY28_CUSTODY "+json.dumps({
        "status":result["status"],"binding_record":record,"files":len(files),
        "unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current395_verified":verified,"exact_runtime_archive_verified":runtime_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,
        "parent_context_custody_files":len(parent_context),"parent_target_native_admission":False,
        "native_acceptance":False},sort_keys=True,separators=(",",":")),flush=True)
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
        print("HIGH_RAY28_SOURCE "+json.dumps({
            "status":source["status"],"source_commit":source["source_commit"],
            "selected_files":len(source["source_records"]),"new_source_compiles":2,
            "same_object_replays":2,"full_audits":2,"full_endpoints":2,"explicit_arguments":28,
            "planned_accepted_context_objects":1,"restored_project_objects":0,
            "other_parent_project_objects_installed":0,
            "accepted_dependency_native_runs":0,"historical_archive_extractions":0,"provider_requests":0},
            sort_keys=True),flush=True)
        return 0
    host = FoundationHighRayCurrent395Host(spec,raw,workspace,tmp,source,component,scope,scope_raw,authority)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("HIGH_RAY28_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"High/ray host failed; whole current395 and present originals are preserved")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
