#!/usr/bin/env python3
"""One future exact runtime companion; two new Std-only modules; no project restoration."""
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
SPEC_GIT = "ad2c06ac5774efd093ea97d10d880d29141566b2"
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


h = verified_module(HERE/"helpers/custody_transport.py", TRANSPORT, "std9_custody_transport")
r95 = verified_module(HERE/"helpers/exact_r95.py", RUNTIME_HELPER, "std9_exact_runtime")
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
            and spec["schema"] == "p196-std-only-local13-runtime-companion-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm", "Wrong exact Std-only host spec")
    c = spec["component"]
    require(c["controller"]["computed_git_blob"] == "4fcc9a5c62f093f18576470d8976c6d3e1d5690f"
            and c["scope"]["computed_git_blob"] == "3c6049d2ba22d772a3fc49fd86c7fff87ce538bf"
            and c["inactive_binding"]["computed_git_blob"] == "654ab56f841c248bcbadb6b305f66c3466e625e4"
            and c["class_name"] == "StdOnlyLocalThirteen", "Literal Std-only component differs")
    require(spec["counts"] == {"new_modules":2,"full_endpoints":9,"explicit_arguments":6,
            "native_stages":6,"compiler_observations":2,"success_native_originals":50,
            "initial_objects":0,"initial_context_files":4,"final_objects":2,"final_context_files":6,
            "restored_project_objects":0,"Foundation_restoration":0,"old31_restoration":0,
            "accepted_dependency_native_runs":0,"current_carrier_requests":1,
            "historical_endpoint_requests":0,"project_context_restoration":0,"compact_disk_copies":0},
            "Changed exact Std-only scope")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"]["wall_seconds"] == spec["native_prior_debits"]["cpu_seconds"] == 0
            and spec["native_limits"]["virtual_memory_bytes"] == 8589934592
            and spec["native_limits"]["per_audit_wall_seconds"] == 60
            and spec["native_limits"]["threads"] == 1, "Changed finite native controls")
    require(spec["runtime"]["manifest_sha256"] ==
            "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime"]["zip_sha256"] ==
            "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8",
            "Another runtime is not authorized")
    p = spec["producer"]
    require(p["host"]["computed_git_blob"] == "a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b"
            and p["spec"]["computed_git_blob"] == "8e25d5a4f9c4ef74991996335810eb7d13d9ac1e"
            and p["workflow"]["computed_git_blob"] == "0dc33a47d25198c36f0c14f1c2f7afcf935e3d8b"
            and p["selector"]["computed_git_blob"] == "4a9d240993ef0f8cf74e3f0fd02e961a1784b509"
            and len(p["source_records"]) == p["selected_source_files"] == 17,
            "Only the reviewed full93 runtime companion producer is selected")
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
    require(len(spec["source_files"]) == 11
            and len({row["path"] for row in spec["source_files"]}) == 11
            and len(c["source_input_map"]) == 4
            and all(value is None for value in spec["future"].values()),
            "Source closure or current execution placeholders differ")
    return spec, raw

def require_parent(spec):
    require(spec["state"] == "ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_STD9",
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
            and p["native_admission_required"] is False and p["project_objects_to_install"] == 0,
            "Missing companion is not a runtime input")
    for key in ("artifact", "primary_artifact"):
        a = p[key]
        require(type(a["id"]) is int and a["id"] > 0 and type(a["bytes"]) is int and a["bytes"] > 0
                and type(a["sha256"]) is str and re.fullmatch("[0-9a-f]{64}", a["sha256"]),
                "Unbound actual artifact: " + key)
    require(p["artifact"]["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and p["artifact"]["id"] != p["primary_artifact"]["id"]
            and p["artifact"]["id"] not in (17786433755,17951617177,17951910982,17949691791,
                                           17969286790,17971991313,17972463584,17975892589),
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
    require(value["schema"] == "p196-std-only-runtime-companion-root-authority-v1"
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
            and value["project_objects_to_install"] == 0 and value["native_admission_claimed"] is False,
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
            and custody["whole_current_full34_verified"] is True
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
    require(set(activation) == fields and activation["schema"] == "p196-std-only-runtime-companion-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_SELECTED_RUNTIME_COMPANION_FOR_STD9",
            "Inactive current activation")
    for key in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[key]) is str and re.fullmatch("[0-9a-f]{40}", activation[key]),
                "Unbound current clean base/review/clearance")
    values = {"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[key] == value for key,value in values.items()), "Wrong actual activation")
    own, own_raw = file_record(HERE/"std_only_host.py", 256*1024, True)
    require(own["computed_git_blob"] == activation["controller_git_blob"], "Changed selected host")
    ast.parse(own_raw.decode("utf-8"), filename="std_only_host.py")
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
    require(len(records) == 15, "Exact11 supplied sources plus host/spec/workflow/authority required")
    for path, record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+path])),
                        record, "clean-base original "+path)
    cfg = spec["component"]
    component = verified_module(workspace/safe_relative(cfg["directory"])/cfg["module_file"],
                                cfg["controller"], "literal_std_only_local13")
    scope, scope_raw = component.load_scope()
    expected_record(identity(scope_raw), cfg["scope"], "literal Std-only scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["native_group_caps"] == spec["native_group_caps"]
            and scope["native_prior_debits"] == spec["native_prior_debits"]
            and scope["counts"] == cfg["native_counts"]
            and scope["infrastructure"] == scope["accepted_dependencies"] == scope["parent_context"] == []
            and component.g.WORK_NAME == spec["paths"]["child_work_directory"],
            "Empty project context or native controls changed")
    require({row["path"]:native_pin(row) for row in scope["fixed_input_files"]} ==
            {row["input_path"]:native_pin(row["record"]) for row in cfg["source_input_map"]},
            "Four literal source/audit inputs differ")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-std-only-runtime-companion-source-gate-v1",status="EXACT_SOURCE_GATE_PASSED",
                  source_records=records,activation_record=activation_record,provider_requests_before_source_gate=0,
                  restored_project_objects=0,Foundation_restoration=0,old31_restoration=0)
    return workspace,tmp,source,component,scope,scope_raw


class StdRuntimeHost(h.RemainingFourHost):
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
        self.runtime_authority_record = None
        self.parent_authenticated = False
        self.component_started = False
        self.component_closed = False
        self.gate = None
        self.native_failure = None
        self.status = "STARTED_NO_STD9_ACCEPTANCE"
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
        require(left > 0, "Std-only host finite wall budget exhausted")
        return left

    def event(self, state, **extra):
        self.event_number += 1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),
            {**self.source,"schema":"p196-std-only-runtime-companion-request-event-v1",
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
                    and b["fallback_upload_paths"] == [] and b["whole_current_full34_verified"] is True
                    and b["current_full34_parent_artifact"] == producer["current_parent_descriptor"]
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
            require(sum(record["bytes"] for record in files.values()) <= 23622320128,
                    "Original primary inventory exceeds producer bound")
            require(files[producer["compact_member"]] == producer["compact_record"],
                    "Primary/companion compact identity differs")
            for relative, expected in producer["source_records"].items():
                member = "source/"+relative.replace("/","__")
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
                    self.extract_runtime_archive_only(compact_archive)
        self.remaining()
        expected_record(file_record(path,p["artifact"]["bytes"],tick=self.remaining),
                        self.archive_record,"whole companion after virtual runtime selection")
        self.parent_authenticated = True
        new_json(self.out/"receipts/runtime-companion-validation.json",{
            "schema":"p196-std-only-runtime-companion-validation-v1",
            "status":"WHOLE_THREE_FILE_COMPANION_AND_EXACT212_COMPACT_AUTHENTICATED_RUNTIME_ONLY",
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
        self.event("WHOLE_CURRENT_COMPANION_RUNTIME_ONLY_SELECTION_AUTHENTICATED")

    def extract_runtime_archive_only(self, archive):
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
        for relative, expected in sorted(relative_rows.items()):
            self.remaining()
            if relative != p["primary_binding_member"]:
                expected_record(projected(binding["files"][relative]),projected(expected),
                                "old primary/selected compact "+relative)
            destination = self.out/self.spec["paths"]["runtime_zip"] if relative == p["runtime_member"] else None
            observed = self.stream_member(archive,members[prefix+relative],projected(expected),destination)
            if destination is not None:
                self.runtime_archive_record = observed
        require(self.runtime_archive_record == runtime_expected, "Runtime original was not materialized exactly")
        new_bytes(self.out/"parent/compact320-selection.original.json",raw,self.out,readonly=True)
        new_bytes(self.out/"parent/compact320-primary-binding.original.json",binding_raw,self.out,readonly=True)
        new_json(self.out/"receipts/compact320-runtime-only-view.json",{
            "schema":"p196-compact320-runtime-only-view-v1",
            "status":"ALL212_MEMBERS_AUTHENTICATED_ONLY_RUNTIME_ARCHIVE_MATERIALIZED",
            "whole_compact_record":p["whole_record"],"selection_record":selection_record,
            "original_primary_binding_record":identity(binding_raw),
            "runtime_member":p["runtime_member"],"runtime_archive_record":self.runtime_archive_record,
            "complete_regular_files":212,"payload_files":211,"project_objects_installed":0,
            "Foundation_restoration":0,"old31_restoration":0,"compact_disk_copies":0,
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
        require(self.parent_authenticated and self.runtime_materialization_record is not None,
                "Exact runtime authority must precede component binding")
        require(not self.inputs.exists() and not self.inputs.is_symlink(),"Owned input directory reused")
        self.inputs.mkdir(mode=0o700)
        for row in self.spec["component"]["source_input_map"]:
            observed, raw = file_record(self.workspace/safe_relative(row["repository_path"]),
                                         row["record"]["bytes"],True,tick=self.remaining)
            expected_record(observed,row["record"],"literal source input "+row["input_path"])
            new_bytes(self.inputs/safe_relative(row["input_path"]),raw,self.inputs,readonly=True)
        runtime_records, manifest_raw, manifest_record = self.g.runtime_inventory(self.scope,self.runtime,True)
        execution = {**{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                     "job_id":self.job_id}
        parent = self.spec["parent"]
        origin = {"kind":"ROOT_AUTHENTICATED_CURRENT_CARRIER",
                  "root_custody_review":parent["root_runtime_authority_record"]["computed_git_blob"],
                  "producer_execution":{k:parent[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                  "current_companion":parent["artifact"],"whole_companion_record":self.archive_record,
                  "companion_manifest_record":self.manifest_record,
                  "original_primary_artifact":parent["primary_artifact"],
                  "original_primary_binding_record":self.primary_binding_record,
                  "compact_record":self.compact_record,"runtime_archive_record":self.runtime_archive_record,
                  "historical_archive_endpoint_requests":0,"project_objects_installed":0}
        authority = {"schema":"p196-std-only-local13-root-runtime-validation-v1",
                     "state":"ROOT_AUTHENTICATED_EXACT_R95_RUNTIME","current_execution":execution,
                     "root_input_review":self.source["root_host_review"],"runtime_root":str(self.runtime),
                     "runtime_origin":origin,"project_objects_supplied":0,"provider_requests_by_component":0,
                     "runtime_inventory_regular_files":4672,
                     "runtime_source_descriptor_git":self.scope["runtime"]["source_descriptor_git"],
                     "runtime_manifest_record":manifest_record,
                     "lean_record":runtime_records[self.scope["runtime"]["lean_relative_path"]],
                     "checker_record":runtime_records[self.scope["runtime"]["checker_relative_path"]],
                     "outer_request_counts":dict(self.counts),"runtime_materialization_record":self.runtime_materialization_record,
                     "new_mathematical_credit":0}
        raw = h.json_bytes(authority)
        authority_path = self.inputs/safe_relative(self.spec["paths"]["runtime_authority_input"])
        new_bytes(authority_path,raw,self.inputs,readonly=True)
        self.runtime_authority_record = identity(raw)
        new_bytes(self.out/"receipts/runtime-input-authority.original.json",raw,self.out,readonly=True)
        cfg = self.spec["component"]
        template_path = self.workspace/safe_relative(cfg["directory"])/"run-binding.inactive.json"
        template, _, template_record = read_json(template_path,65536)
        expected_record(template_record,cfg["inactive_binding"],"literal inactive component binding")
        binding = dict(template)
        binding.update(schema=cfg["binding_schema"],state=cfg["active_state"],supplier_mode=cfg["supplier_mode"],
                       **execution,workflow_name=self.spec["workflow"]["name"],
                       job_name=self.spec["workflow"]["job_key"],root_input_review=self.source["root_host_review"],
                       input_root=str(self.inputs),runtime_root=str(self.runtime),
                       runtime_input_authority={"state":"ROOT_AUTHENTICATED_EXACT_R95_RUNTIME_INPUT",
                           "input_path":self.spec["paths"]["runtime_authority_input"],
                           "record":native_pin(self.runtime_authority_record),"origin":origin})
        require(binding["restored_project_objects"] == binding["provider_requests_by_component"] == 0,
                "Std-only binding cannot restore accepted project data")
        self.component.check_binding(self.scope,binding)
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
        gate = self.component.StdOnlyLocalThirteen(self.scope,self.scope_raw,binding,raw)
        self.gate = gate
        protected = [self.out/self.spec["paths"]["archive"],self.out/self.spec["paths"]["runtime_zip"],
                     self.out/self.spec["paths"]["manifest"],self.out/self.spec["paths"]["primary_binding"],
                     self.out/"receipts/current-component-binding.json"]
        protected += [self.workspace/safe_relative(name) for name in self.source["source_records"]]
        for path in protected:
            limit = max(self.spec["limits"]["parent_max_archive_bytes"],path.lstat().st_size)
            gate.protected_inputs[str(path)] = self.g.file_record(path,limit)
        require(gate.objects == {} and gate.context_fixed == {} and gate.accepted == {} and gate.infra_ready == {},
                "Native context must begin without project objects")
        self.component_started = True
        self.status = "RUNNING_ONLY_STD_LOCAL13_TWO_NEW_MODULES"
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
        require(failure is None,"Std-only native gate failed; present original stages remain retained")
        expected_raw = {"runtime-input-authority.original.json", self.scope["paths"]["preparation_receipt"],
                        self.scope["paths"]["acceptance_receipt"], self.scope["paths"]["attempt_receipt"]}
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
        require(len(expected_raw) == 50 and set(gate.exporter.completed) == expected_raw
                and not gate.exporter.missing_members, "Complete literal50 native originals were not exported")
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
        new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-std-only-runtime-companion-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_STD9_ACCEPTANCE",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_companion_record":self.archive_record,
            "companion_authenticated":self.parent_authenticated,"manifest_record":self.manifest_record,
            "primary_binding_record":self.primary_binding_record,"compact_record":self.compact_record,
            "runtime_archive_record":self.runtime_archive_record,
            "runtime_materialization_record":self.runtime_materialization_record,
            "runtime_input_authority_record":self.runtime_authority_record,
            "project_objects_installed":0,"Foundation_restoration":0,"old31_restoration":0,
            "compact_disk_copies":0,"accepted_dependency_native_runs":0,
            "historical_archive_endpoint_requests":0,"provider_requests_by_component":0,
            "native_scope":self.spec["counts"],"elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_binding(spec, out):
    """Export the one present current binding, separately from the literal50 native originals."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-std-only-local13-host-original-binding-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json"]
            and cfg["receipt"] == "receipts/component-binding-export.json"
            and cfg["prefix"] == "STD9_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 1048576
            and cfg["console_bytes"] == 2097152
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 9000000000
            and cfg["maximum_files"] == 1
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
              "status": "ONE_CURRENT_ORIGINAL_BINDING_EXPORTED" if len(files) == 1 and not errors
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
            require(observed["schema"] == "p196-std-only-runtime-companion-request-event-v1"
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
    result = {"schema":"p196-std-only-local13-runtime-companion-complete-custody-v1",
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
        "observed_compact_runtime_selection":files.get("receipts/compact320-runtime-only-view.json"),
        "observed_runtime_materialization":files.get("receipts/runtime-materialization.json"),
        "observed_runtime_input_authority":files.get("receipts/runtime-input-authority.original.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_std9_acceptance":files.get("child/evidence/std-only-local13-acceptance.json"),
        "observed_original_component_binding_export":files.get(spec["host_binding_export"]["receipt"]),
        "restored_project_objects":0,"Foundation_restoration":0,"old31_restoration":0,
        "accepted_dependency_native_runs":0,"historical_archive_endpoint_requests":0,
        "compact_disk_copies":0,"provider_requests_by_component":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record = new_json(out/spec["paths"]["binding"],result,out)
    print("STD9_RUNTIME_COMPANION_CUSTODY "+json.dumps({"status":result["status"],"binding_record":record,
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
        print("STD9_RUNTIME_COMPANION_SOURCE "+json.dumps({"status":source["status"],
            "source_commit":source["source_commit"],"selected_files":len(source["source_records"]),
            "new_source_compiles":2,"same_object_replays":2,"full_audits":2,"full_endpoints":9,
            "explicit_arguments":6,"restored_project_objects":0,"Foundation_restoration":0,
            "old31_restoration":0,"provider_requests":0},sort_keys=True),flush=True)
        return 0
    host = StdRuntimeHost(spec,raw,workspace,tmp,source,component,scope,scope_raw)
    failure = None
    try:
        host.run()
    except BaseException as error:
        failure = failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("STD9_RUNTIME_COMPANION_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Std-only host failed; whole companion and present original streams are preserved")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
