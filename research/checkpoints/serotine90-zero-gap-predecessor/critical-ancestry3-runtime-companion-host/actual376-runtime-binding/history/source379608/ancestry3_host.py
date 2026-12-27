#!/usr/bin/env python3
"""One future exact recovery372 runtime companion; one copied Foundation pair and three ancestry triples."""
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
SPEC_GIT = "5b8826bf0e73eb23177db0ad2d0125c624c9f23f"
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
            and spec["schema"] == "p196-critical-ancestry3-runtime-companion-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact ancestry3 host spec")
    c = spec["component"]
    require(c["controller"]["computed_git_blob"] == "b9b2bc84d84000076dd5ae0182e6e7ce0e767464"
            and c["scope"]["computed_git_blob"] == "e0a1225ace0de40d1951a16058f9a1fc9fba61eb"
            and c["inactive_binding"]["computed_git_blob"] == "d21657b1df0faacb9db44839eab82a5d9d1cbaa3"
            and c["class_name"] == "Actual196Ancestry3", "Literal reviewed ancestry3 component differs")
    require(spec["counts"] == {"new_modules":3,"full_endpoints":6,"explicit_arguments":27,"native_stages":9,"compiler_observations":2,"success_native_originals":67,"retained_parent_objects":1,"retained_parent_context_files":2,"initial_objects":1,"initial_context_files":8,"final_objects":4,"final_context_files":11,"restored_project_objects":1,"Foundation_restoration":1,"other_parent_project_objects":0,"old25_restoration":0,"old31_restoration":0,"accepted_dependency_native_runs":0,"current_carrier_requests":1,"historical_endpoint_requests":0,"compact_disk_copies":0}, "Changed strict ancestry3 scope")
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
    require(limits["parent_max_archive_bytes"] == limits["parent_expanded_bytes"] == 1073741824
            and limits["parent_regular_files"] == 3 and limits["parent_zip_entries"] == 16
            and limits["compact_regular_files"] == 212 and limits["compact_expanded_bytes"] == 1610612736
            and limits["runtime_total_file_bytes"] == 8589934592
            and limits["prepare_wall_seconds"] == 1800 and limits["overall_host_wall_seconds"] == 3300
            and limits["download_wall_seconds"] == 600 and limits["collection_wall_seconds"] == 300
            and limits["collection_total_bytes"] == 4294967296
            and limits["minimum_free_bytes_before_intake"] == 12884901888,
            "Changed finite host or disk boundaries")
    require(len(spec["source_files"]) == 18
            and len({row["path"] for row in spec["source_files"]}) == 18
            and len(c["source_input_map"]) == 6
            and spec["output_raw_contract"]["native_members"] == 67
            and spec["output_raw_contract"]["separate_host_binding_members"] == 2
            and all(value is None for value in spec["future"].values()),
            "Source closure or current execution placeholders differ")
    return spec, raw

def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3",
            "Inactive: a genuinely selected future runtime companion is required")
    p = spec["parent"]
    for key in ("source_commit", "base_commit"):
        require(type(p[key]) is str and re.fullmatch("[0-9a-f]{40}", p[key]),
                "Unbound producer " + key)
    require(type(p["run_id"]) is int and p["run_id"] > 0
            and type(p["job_id"]) is int and p["job_id"] > 0 and p["attempt"] == 1
            and p["terminal_conclusion"] in ("success", "failure"), "Unbound producer execution")
    require(p["selection_required"] is True and p["observed_selection"] is True
            and p["regular_files"] == 3 and p["archive_prefix"] == ""
            and p["native_admission_required"] is False and p["project_objects_to_install"] == 1,
            "Missing companion is not a runtime input")
    for key in ("artifact", "primary_artifact"):
        a = p[key]
        require(type(a["id"]) is int and a["id"] > 0 and type(a["bytes"]) is int and a["bytes"] > 0
                and type(a["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", a["sha256"]),
                "Unbound actual artifact: " + key)
    require(p["artifact"]["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and p["artifact"]["id"] != p["primary_artifact"]["id"]
            and p["artifact"]["id"] not in (17786433755,17951617177,17951910982,17949691791,
                                           17969286790,17971991313,17972463584,17975892589,17977269883),
            "Historical or primary endpoint cannot replace the new companion")
    require(p["artifact_name"] == spec["producer"]["companion_artifact_name_prefix"] +
            str(p["run_id"]) + "-1", "Wrong exact companion artifact name")
    for key in ("manifest_record", "primary_binding_record", "root_runtime_authority_record"):
        complete_record(p[key], key)
    require(0 < p["manifest_record"]["bytes"] <= spec["limits"]["manifest_bytes"]
            and 0 < p["primary_binding_record"]["bytes"] <= spec["limits"]["primary_binding_bytes"]
            and 0 < p["root_runtime_authority_record"]["bytes"] <= spec["limits"]["root_authority_bytes"]
            and type(p["primary_payload_files"]) is int and 0 < p["primary_payload_files"] <= 8192,
            "Unbound complete original records")
    safe_relative(p["root_runtime_authority_file"])

def validate_root_authority(spec, raw):
    p, producer = spec["parent"], spec["producer"]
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
    require(set(activation) == fields and activation["schema"] == "p196-critical-ancestry3-runtime-companion-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_ANCESTRY3",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}", activation[key]),
                "Unbound current clean base/review/clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong actual activation")
    own, own_raw = file_record(HERE/"ancestry3_host.py", 256*1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Changed selected host")
    ast.parse(own_raw.decode("utf-8"), filename="ancestry3_host.py")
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
    parent = spec["parent"]
    authority_path = parent["root_runtime_authority_file"]
    require(authority_path not in records, "Authority aliases a runtime source")
    record, authority_raw = file_record(workspace/safe_relative(authority_path),
                                         spec["limits"]["root_authority_bytes"], True)
    expected_record(record, parent["root_runtime_authority_record"], "Root runtime authority")
    validate_root_authority(spec, authority_raw)
    records[authority_path] = record
    require(len(records) == 22, "Exact18 supplied sources plus host/spec/workflow/authority required")
    for path, record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+path])),
                        record, "clean-base original "+path)
    cfg = spec["component"]
    review_path = workspace/safe_relative(cfg["native_source_review_file"])
    review, _, review_record = read_json(review_path, spec["limits"]["small_json_bytes"])
    expected_record(review_record,cfg["native_source_review_record"],"existing Root199 source review")
    require(review["schema"] == "p196-critical-ancestry3-root-source-review-v1"
            and review["status"] == "PASS_FOCUSED_SOURCE_CONTRACT_REVIEW_NATIVE_UNRUN"
            and review["failures"] == 0 and review["check_count"] == 199
            and review["selected"] == {name:native_pin(cfg[key]) for name,key in
                (("controller","controller"),("scope","scope"),("inactive","inactive_binding"))},
            "Wrong existing native source review; no old source gate is rerun")
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                cfg["controller"], "literal_critical_ancestry3")
    scope, scope_raw = component.load_spec()
    expected_record(identity(scope_raw), cfg["scope"], "literal ancestry3 scope")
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
            "Six literal new source/audit inputs differ")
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
                  schema="p196-critical-ancestry3-runtime-companion-source-gate-v1",status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records,activation_record=activation_record,provider_requests_before_source_gate=0,
                  planned_foundation_objects=1,restored_project_objects=0,Foundation_restoration=0,
                  old25_restoration=0,old31_restoration=0)
    return workspace,tmp,source,component,scope,scope_raw


class AncestryRuntimeHost(h.RemainingFourHost):
    """Reuse only literal bounded metadata/download/ZIP methods, not historical initialization."""
    def __init__(self, spec, raw, workspace, tmp, source, component, scope, scope_raw):
        self.spec, self.raw, self.workspace, self.tmp, self.source = spec, raw, workspace, tmp, source
        self.component, self.scope, self.scope_raw, self.g = component, scope, scope_raw, component.g
        self.started = time.monotonic()
        self.native_phase = False
        self.out = tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(), "Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","parent","metadata","receipts","source","runtime-cache"):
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
        self.status = "STARTED_NO_ANCESTRY3_ACCEPTANCE"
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
            {**self.source,"schema":"p196-critical-ancestry3-runtime-companion-request-event-v1",
             "event":self.event_number,"state":state,**self.counts,
             "historical_archive_endpoint_requests":0,"accepted_dependency_native_runs":0,**extra},self.out)

    def small_unpinned_member(self, archive, info, maximum, label):
        require(0 <= info.file_size <= maximum, "Bounded original member too large")
        self.remaining()
        raw = archive.read(info)
        self.remaining()
        require(len(raw) == info.file_size, "Incomplete original member")
        return original_json(raw,label),raw,identity(raw)

    def authenticate_companion(self, path):
        p, producer = self.spec["parent"],self.spec["producer"]
        self.remaining()
        with zipfile.ZipFile(path,"r") as archive:
            members = self.zip_members(archive,self.spec["limits"]["parent_zip_entries"],
                                       self.spec["limits"]["parent_expanded_bytes"])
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
                    and m["payload_bytes"]+len(manifest_raw) <= self.spec["limits"]["parent_expanded_bytes"]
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
            self.compact_record = self.stream_member(archive,compact_info,producer["compact_record"])
            with archive.open(compact_info,"r") as compact_stream:
                view = h.TimedSeekReader(compact_stream,producer["compact_record"]["bytes"],self.remaining)
                with zipfile.ZipFile(view,"r") as compact_archive:
                    self.extract_runtime_and_foundation_only(compact_archive)
        self.remaining()
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"whole companion after virtual runtime selection")
        self.parent_authenticated = True
        new_json(self.out/"receipts/runtime-companion-validation.json",{
            "schema":"p196-critical-ancestry3-runtime-companion-validation-v1",
            "status":"WHOLE_THREE_FILE_COMPANION_AND_EXACT212_COMPACT_AUTHENTICATED_FOUNDATION_PAIR_ONLY",
            "current_execution":{**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                                 "job_id":self.job_id},
            "producer_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "producer_terminal_conclusion":p["terminal_conclusion"],
            "parent_artifact":p["artifact"],"whole_parent_record":self.archive_record,
            "manifest_record":self.manifest_record,"primary_artifact":p["primary_artifact"],
            "primary_binding_record":self.primary_binding_record,
            "root_runtime_authority_record":p["root_runtime_authority_record"],
            "compact_record":self.compact_record,"compact_member":producer["compact_member"],
            "compact_file_count":212,"compact_payloads_authenticated":211,
            "runtime_archive_record":self.runtime_archive_record,
            "project_objects_installed":0,"Foundation_restoration":0,"old31_restoration":0,
            "compact_disk_copies":0,"historical_archive_endpoint_requests":0,
            "accepted_dependency_native_runs":0,"native_acceptance_claimed":False},self.out)
        self.event("WHOLE_CURRENT_COMPANION_FOUNDATION_RUNTIME_SELECTION_AUTHENTICATED")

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
            "old25_restoration":0,"old31_restoration":0,"compact_disk_copies":0,
            "provider_requests":0,"native_processes":0,"native_acceptance_claimed":False},self.out)

    def materialize_runtime(self):
        require(self.parent_authenticated and self.runtime_archive_record is not None,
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
        require(self.parent_authenticated and self.compact_authenticated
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
                "runtime_companion_authority_record":self.spec["parent"]["root_runtime_authority_record"],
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
                       foundation_copy_receipt_record=native_pin(self.foundation_copy_record))
        require(binding["foundation_authority"] == self.scope["foundation_authority"]["record"]
                and binding["provider_requests_by_component"] == binding["accepted_dependency_native_runs"]
                == binding["current_native_prior_attempts"] == 0,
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
        gate = self.component.Actual196Ancestry3(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        protected = [self.out/self.spec["paths"]["archive"],self.out/self.spec["paths"]["runtime_zip"],
                     self.out/self.spec["paths"]["manifest"],self.out/self.spec["paths"]["primary_binding"],
                     self.out/"receipts/current-component-binding.json",
                     self.out/"receipts/foundation-copy.original.json"]
        protected += [self.workspace/safe_relative(name) for name in self.source["source_records"]]
        for path in protected:
            limit = max(self.spec["limits"]["parent_max_archive_bytes"],path.lstat().st_size)
            gate.protected_inputs[str(path)] = self.g.file_record(path,limit)
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "The native gate must install its one Foundation pair through the original checked prepare")
        self.component_started = True
        self.status = "RUNNING_ONLY_THREE_NEW_ANCESTRY_MODULES"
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
        require(failure is None,"Ancestry3 native gate failed; present original stages remain retained")
        expected_raw = set(self.scope["output_contract"]["extra_native_members"])
        for phase in ("before-native","after-native"):
            name = "compiler-"+phase
            expected_raw.add(name+".json")
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
        for number in range(1,10):
            name = str(number).zfill(2)+"-"+("compile","replay","audit")[(number-1)%3]
            expected_raw.update("stages/"+name+"/"+tail for tail in
                                ("started.json","process-result.json","stdout.bin","stderr.bin"))
            expected_raw.update(prefix+"/"+name+".json" for prefix in ("stage-inputs","stage-results"))
        require(len(expected_raw) == 67 and set(gate.raw_exporter.completed) == expected_raw
                and not gate.raw_exporter.missing_members and not gate.export_errors,
                "Complete literal67 native originals were not exported")
        self.status = gate.status
        self.remaining()
        expected_record(file_record(self.out/self.spec["paths"]["archive"],
                                    self.spec["parent"]["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"whole original companion after native close")

    def run(self):
        require_parent(self.spec)
        require(shutil.disk_usage(self.tmp).free >= self.spec["limits"]["minimum_free_bytes_before_intake"],
                "Insufficient bounded local capacity before any request")
        token = os.environ.get("GH_TOKEN","")
        require(token,"Current metadata and the sole new companion require the authorized read token")
        self.current_job(token)
        path = self.acquire(token)
        self.authenticate_companion(path)
        self.materialize_runtime()
        self.execute_component()

    def close(self, failure):
        supplied = self.foundation_copy_record is not None
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-critical-ancestry3-runtime-companion-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_ANCESTRY3_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_companion_record":self.archive_record,
            "companion_authenticated":self.parent_authenticated,"manifest_record":self.manifest_record,
            "primary_binding_record":self.primary_binding_record,"compact_record":self.compact_record,
            "compact_authenticated":self.compact_authenticated,
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "foundation_copy_receipt_record":self.foundation_copy_record,
            "foundation_stage_records":self.foundation_stage_records,
            "foundation_input_objects_supplied":1 if supplied else 0,
            "foundation_input_files_supplied":2 if supplied else 0,
            "other_parent_project_objects_supplied":0,"old25_restoration":0,"old31_restoration":0,
            "compact_disk_copies":0,"accepted_dependency_native_runs":0,
            "historical_archive_endpoint_requests":0,"provider_requests_by_component":0,
            "native_scope":self.spec["counts"],"elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_binding(spec, out):
    """Export only present current binding and copy originals, separately from the literal67 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-critical-ancestry3-host-original-binding-copy-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json","receipts/foundation-copy.original.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "ANCESTRY3_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9100000000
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
    """Keep the whole new companion, exact runtime ZIP and complete or partial current originals."""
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
            require(observed["schema"] == "p196-critical-ancestry3-runtime-companion-request-event-v1"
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
            errors.append({"phase":"whole-current-companion","message":"Wrong complete versus partial original custody"})
    runtime = files.get(spec["paths"]["runtime_zip"])
    runtime_verified = runtime is not None and runtime["sha256"] == spec["runtime"]["zip_sha256"] \
                       and 0 < runtime["bytes"] <= spec["runtime"]["zip_max_bytes"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"retained-runtime-archive","message":"Wrong exact approved local runtime ZIP"})
    for member,key in ((spec["paths"]["manifest"],"manifest_record"),
                       (spec["paths"]["primary_binding"],"primary_binding_record")):
        if member in files and files[member] != spec["parent"][key]:
            errors.append({"phase":"parent-original","member":member,"message":"Wrong exact original member"})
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
                    and copy["compact_fully_authenticated"] is True,
                    "Wrong genuine current Foundation copy original")
            expected_record(files[copy_member],copy_record,"collected Foundation copy receipt")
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
    result = {"schema":"p196-critical-ancestry3-runtime-companion-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"request_counts":counts,"request_counts_known":counts is not None,
        "current_companion_artifact":art,"whole_current_companion_verified":verified,
        "whole_current_companion_member":spec["paths"]["archive"] if verified else None,
        "original_companion_manifest":files.get(spec["paths"]["manifest"]),
        "original_producer_primary_binding":files.get(spec["paths"]["primary_binding"]),
        "producer_primary_artifact":spec["parent"]["primary_artifact"],
        "exact_runtime_archive_verified":runtime_verified,
        "runtime_archive_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "runtime_archive_record":runtime,
        "observed_parent_validation":files.get("receipts/runtime-companion-validation.json"),
        "observed_compact_runtime_selection":files.get("receipts/compact320-foundation-runtime-view.json"),
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_foundation_copy_original":files.get("receipts/foundation-copy.original.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_ancestry3_acceptance":files.get("child/evidence/critical-ancestry3-acceptance.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "foundation_input_objects_supplied":1 if foundation_supplied else 0,
        "foundation_input_files_supplied":2 if foundation_supplied else 0,
        "other_parent_project_objects_supplied":0,"old25_restoration":0,"old31_restoration":0,
        "accepted_dependency_native_runs":0,"historical_archive_endpoint_requests":0,
        "compact_disk_copies":0,"provider_requests_by_component":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("ANCESTRY3_RUNTIME_COMPANION_CUSTODY "+json.dumps({"status":result["status"],"binding_record":record,
        "files":len(files),"unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current_companion_verified":verified,"exact_runtime_archive_verified":runtime_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,"native_acceptance":False},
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
        print("ANCESTRY3_RUNTIME_COMPANION_SOURCE "+json.dumps({"status":source["status"],
            "source_commit":source["source_commit"],"selected_files":len(source["source_records"]),
            "new_source_compiles":3,"same_object_replays":3,"full_audits":3,"full_endpoints":6,
            "explicit_arguments":27,"planned_foundation_objects":1,"restored_project_objects":0,"Foundation_restoration":0,
            "old31_restoration":0,"provider_requests":0},sort_keys=True),flush=True)
        return 0
    host = AncestryRuntimeHost(spec,raw,workspace,tmp,source,component,scope,scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("ANCESTRY3_RUNTIME_COMPANION_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Ancestry3 host failed; whole companion and present original streams are preserved")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
