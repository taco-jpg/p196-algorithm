#!/usr/bin/env python3
"""One new pre-native372 failure primary; virtual369/366/362/356; literal full93."""
from pathlib import Path
import ast
import base64
import importlib.util
import json
import os
import re
import stat
import sys
import time
import zipfile
sys.dont_write_bytecode = True
HERE = Path(__file__).resolve(strict=True).parent
SPEC_GIT = "ad52037fe8cae108ffd4395490389c2e02068603"
TRANSPORT = {"bytes":80530,"computed_git_blob":"cfacdfe98ddd58095f33d78d23ab0fdf83ac8ed5","sha256":"1d0908a8bb77914fab811c0dc7954345f9b13844c4b0d734df4f7c4896b2f12f"}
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


h = verified_module(HERE/"helpers/custody_transport.py",TRANSPORT,"oldest_audit356_transport")
require, identity, projected = h.require, h.identity, h.projected
safe_relative, root_directory = h.safe_relative, h.root_directory
file_record, new_bytes, new_json, read_json = h.file_record, h.new_bytes, h.new_json, h.read_json
expected_record, failure_record = h.expected_record, h.failure_record

h = verified_module(HERE/"helpers/custody_transport.py",TRANSPORT,"foundation93_custody_transport")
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


def byte_record(value,label):
    require(type(value) is dict,"Wrong fingerprint "+label)
    sizes=[value[k] for k in ("bytes","size") if k in value]
    hashes=[value[k] for k in ("computed_git_blob","git_blob") if k in value]
    require(sizes and all(type(x) is int and x >= 0 and x == sizes[0] for x in sizes)
            and hashes and all(x == hashes[0] for x in hashes),"Conflicting fingerprint "+label)
    return complete_record({"bytes":sizes[0],"computed_git_blob":hashes[0],"sha256":value.get("sha256")},label)

def native_record(value):
    record=byte_record(value,"native projection")
    return {"bytes":record["bytes"],"sha256":record["sha256"],"git_blob":record["computed_git_blob"]}


def load_spec():
    spec,raw,record=read_json(HERE/"host-spec.json",8*1024*1024)
    require(record["computed_git_blob"] == SPEC_GIT
            and spec["schema"] == "p196-foundation-full93-recovery372-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm","Wrong full93 host source spec")
    require(spec["component"]["controller"]["computed_git_blob"] == "a02502cb75274abeedab9f8bde82592fed8675a0"
            and spec["component"]["scope"]["computed_git_blob"] == "7e1852c933a6c9db6e76d712cbcadd9e88443432"
            and spec["component"]["inactive_binding"]["computed_git_blob"] == "b7835502248a22725001c504a094659da27df04d",
            "Literal reviewed full93 component changed")
    require(spec["counts"] == {"fresh_modules":2,"full_endpoints":3,"explicit_arguments":93,
            "native_stages":6,"retained_parent_objects":25,"retained_parent_context_files":60,
            "initial_context_files":64,"final_context_objects":27,"final_context_files":66,
            "accepted_native_reruns":0,"new_parent_objects_installed":0,"whole_current_archives_retained":1,
            "whole356_archive_copies":0,"older352_349_extractions":0,"whole_audit_archive_copies":0,
            "historical_archive_endpoint_requests":0,"local_compact_zip_extractions":1,"whole366_archive_copies":0,"whole369_archive_copies":0,"old_full93_native_stages":0},
            "Changed exact full24 then full69 scope")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"] == {"attempts":0,"wall_seconds":0,"cpu_seconds":0}
            and spec["native_limits"]["overall_wall_seconds"] == 1800
            and spec["native_limits"]["overall_cpu_seconds"] == 1800
            and spec["native_limits"]["virtual_memory_bytes"] == 8589934592
            and spec["native_limits"]["per_audit_wall_seconds"] == 60
            and spec["native_limits"]["threads"] == 1,"Changed native resource controls")
    require(spec["producer"]["host"]["computed_git_blob"] == "0df9eed1c7f2bbc55cb9832428393ec73e3f04b5"
            and spec["producer"]["spec"]["computed_git_blob"] == "d14f6b9ce07ea7ba746e2f19c42df4a81faea2a9"
            and spec["producer"]["workflow"]["computed_git_blob"] == "c81ac8ca066b4b1da45c2f3b5ac6b88802bf1675"
            and spec["producer"]["selector"]["computed_git_blob"] == "9e9fad5d16550a8e980ab5395d53efceacc72656"
            and len(spec["producer"]["source_records"]) == 28
            and spec["parent"]["output_prefix"] == "p196-a0-full34-recovery366-evidence/"
            and spec["producer"]["whole_current366_member"] == "original/current366-primary.zip"
            and spec["producer"]["retained_audit_member_in_current366"] == "original/current-audit-primary.zip",
            "Only the final full34 recovery producer and fixed virtual failed366 route are selected")
    failed=spec["failed366"]
    require(failed["artifact"] == {"id":17972463584,"bytes":7259174803,
            "sha256":"2b5d3627f46e00ea2fde12d23f0e6026379c47013fecefb399ccee87bf3da4f9"}
            and failed["regular_files"] == 1872 and failed["primary_payload_files"] == 1871
            and failed["primary_binding_record"] == {"bytes":745791,
            "computed_git_blob":"5a480c9bbf5cb46e0a8eb85bc11ec7c8a6a20ada",
            "sha256":"c31e87a03f642f81419ac9a643e62e7bba1e19b3e491310cdbfc79e6f60be915"}
            and failed["source_commit"] == "704aed58f7515882ed5e4aaf40f57780d2729947"
            and failed["run_id"] == 52101848951 and failed["job_id"] == 161104443219 and failed["attempt"] == 1
            and failed["observed_component_started"] is False and failed["observed_component_closed"] is False
            and failed["native_wall_debit"] == failed["native_cpu_debit"] == 0
            and failed["output_prefix"] == "p196-a0-full34-post-audit-evidence/"
            and failed["nested_audit_member"] == "original/current-audit-primary.zip"
            and len(spec["failed366_producer"]["source_records"]) == 26,
            "Exact historical failed366 identities or zero native debit changed")
    for alias in spec["producer"]["accepted349_authority_aliases"]:
        require(alias["path"] in spec["producer"]["source_records"],
                "Recovery authority alias is absent from exact source28")
        expected_record(spec["producer"]["source_records"][alias["path"]],alias["record"],
                        "literal recovery authority alias "+alias["field"])
    audit=spec["retained_audit"]
    require(audit["artifact"] == {"id":17971991313,"bytes":6125726744,
            "sha256":"1869f872aa8d415f77778a978007b48d21681c679eb10db2a64eab18864df1d2"}
            and audit["regular_files"] == 413 and audit["payload_files"] == 412
            and audit["binding_record"] == {"bytes":109516,
            "computed_git_blob":"f4ef777858bb982a2f50d2ae79b96e92311de8b1",
            "sha256":"70f758a383cedd5c7ddadda5cd6f198dfc96dd3206333e414a8ed8f26d50abc2"}
            and audit["output_prefix"] == "p196-original18-oldest-audit-retained356-evidence/"
            and spec["audit_producer"]["host"]["computed_git_blob"] == "0308853b93a74551021aabdc33bf173dd85cb0d0"
            and spec["audit_producer"]["spec"]["computed_git_blob"] == "a9e8247264858468b771513e954f2660f15f9950"
            and len(spec["audit_producer"]["source_records"]) == 14,
            "Exact retained audit362 identities or literal producer changed")
    nested=spec["nested356"]
    require(nested["artifact"] == {"id":17969286790,"bytes":5356322182,
            "sha256":"d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce"}
            and nested["binding_record"] == {"bytes":608115,
            "computed_git_blob":"62c0a08065e348f6f08c83a80b6031b38cd1e036",
            "sha256":"cd2c740e55caa14d69900a32fa60851ab718a44360307b3103c3ad98c47bed20"}
            and nested["regular_files"] == 1756 and nested["payload_files"] == 1755
            and nested["output_prefix"] == "p196-original18-remaining3-retained352-evidence/"
            and nested["compact_member"] == "retained/compact320.zip"
            and nested["validation_member"] == "child/evidence/compact25-validation.json"
            and nested["compact_record"]["bytes"] == 622486777
            and nested["compact_record"]["sha256"] == "5f130206584b02d846e1f8cba1adbcba82095bae6e1a15538a3f13d7b3d599a3",
            "Wrong exact local356-to-compact route")
    require(spec["paths"]["archive"] == "original/current372-primary.zip"
            and spec["paths"]["compact_zip"] == "retained/compact320.zip"
            and spec["paths"]["child_work_directory"] == "p196-original18-standalone"
            and spec["limits"]["parent_max_archive_bytes"] == 18253611008
            and spec["limits"]["parent_expanded_bytes"] == 18253611008
            and spec["limits"]["audit_expanded_bytes"] == 12884901888
            and spec["limits"]["failed366_expanded_bytes"] == 12884901888
            and spec["limits"]["failed366_zip_entries"] == 8192
            and spec["limits"]["collection_total_bytes"] == 23622320128
            and spec["limits"]["compact_zip_bytes"] == 1610612736,
            "Wrong finite custody bounds or owned paths")
    require(all(value is None for value in spec["future"].values()),
            "Runtime current identities belong to observed activation, never source placeholders")
    require(spec["current372"]["artifact"] == {"id":17977269883,"bytes":9081714150,
            "sha256":"db7fbb27d30a713b98962b36ed841d8a77a8f6d08f57462d01fcbd45b8ed7012"}
            and spec["current372"]["binding_record"] == {"bytes":23199,
                "computed_git_blob":"c1d31b976c025c551f11863f88207c134dcd5c08",
                "sha256":"1926e25aae1731bf3f4466cccef9544c551635d178445aa56d9c9e4bf47f9f8a"}
            and spec["current372"]["payload_files"] == 68 and spec["current372"]["regular_files"] == 69
            and spec["current372_producer"]["host"]["computed_git_blob"] ==
                "a56c7be2cb6f6f200f6a31e99390e99ca9fa3c0b"
            and spec["current372_producer"]["spec"]["computed_git_blob"] ==
                "8e25d5a4f9c4ef74991996335810eb7d13d9ac1e"
            and len(spec["current372_producer"]["source_records"]) == 17,
            "Wrong sole new372 failure carrier or exact old producer")
    require(spec["current372"]["outcome"] == {"terminal_conclusion":"failure",
            "host_status":"FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE",
            "failure":{"type":"KeyError","message":"'current_primary_artifact'"},
            "component_started":False,"component_closed":False,"native_failure":None,
            "native_attempt_present":False,"native_acceptance_present":False,
            "current_component_binding_present":False,"materialized_component_binding_present":False,
            "native_wall_debit":0,"native_cpu_debit":0},
            "The past pre-native failure must not create any mathematical debit or acceptance")
    return spec,raw

def require_bound(spec):
    require(spec["state"] == "ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93",
            "Inactive: exact failed372 recovery authority is not bound")
    p=spec["parent"]
    for key in ("source_commit","base_commit"):
        require(type(p[key]) is str and re.fullmatch("[0-9a-f]{40}",p[key]),
                "Unbound parent "+key)
    for key in ("run_id","job_id"):
        require(type(p[key]) is int and p[key] > 0,"Unbound parent "+key)
    require(p["attempt"] == 1 and type(p["artifact"]["id"]) is int and p["artifact"]["id"] > 0
            and type(p["artifact"]["bytes"]) is int and 0 < p["artifact"]["bytes"] <= spec["limits"]["parent_max_archive_bytes"]
            and type(p["artifact"]["sha256"]) is str and re.fullmatch("[0-9a-f]{64}",p["artifact"]["sha256"]),
            "Unbound sole current artifact")
    require(type(p["artifact_name"]) is str and p["artifact_name"] ==
            "a0-full34-recovery366-"+str(p["run_id"])+"-1",
            "Wrong exact producer artifact name")
    for key in ("binding_record","root_custody_review_record","independent_custody_review_record"):
        complete_record(p[key],key)
    require(type(p["regular_files"]) is int and type(p["payload_files"]) is int
            and 0 < p["payload_files"] < spec["limits"]["parent_zip_entries"]
            and p["regular_files"] == p["payload_files"]+1,
            "Unbound complete current member set")
    outcome=p["outcome"]
    require(type(outcome) is dict and outcome == {"terminal_conclusion":"success",
            "host_status":spec["producer"]["success_status"],
            "native_attempt_status":spec["producer"]["success_status"],
            "component_started":True,"component_closed":True},
            "Only a genuinely observed successful full34 recovery may bind this future route")
    complete_record(p["native_attempt_record"],"parent native attempt")
    complete_record(p["native_acceptance_record"],"parent native acceptance")
    require(p["native_admission_record"] is None,
            "Current full34 proof admission is outside compact25 restoration")
    old_ids={spec["failed366"]["artifact"]["id"],spec["retained_audit"]["artifact"]["id"],spec["nested356"]["artifact"]["id"],spec["nested356"]["compact_descriptor"]["artifact_id"],
             spec["nested356"]["compact_descriptor"]["primary_artifact_id"]}
    require(p["artifact"]["id"] not in old_ids,"An older archive endpoint cannot become current custody")
    require(len(spec["source_files"]) == 12 and len({x["path"] for x in spec["source_files"]}) == 12,
            "Wrong full93/helper source closure")
    for row in spec["source_files"]:
        safe_relative(row["path"]);complete_record(projected(row),row["path"])
    current=spec["current372"]
    require(current["source_commit"] == "b35862168665d7e9561091675b697b2263745e48"
            and current["base_commit"] == "100387d18bb58e44e54b564c4143c8ecc6b0960a"
            and current["run_id"] == 52114242993 and current["job_id"] == 161144045714
            and current["attempt"] == 1
            and current["artifact_name"] == "foundation-full93-post-full34-recovery-52114242993-1"
            and current["output_prefix"] == "p196-foundation-full93-post-full34-recovery-evidence/"
            and current["whole_full34_member"] == "original/current-full34-recovery-primary.zip",
            "Current372 provenance is separate from retained369")
    for key in ("root_custody_review_record","independent_custody_review_record","log_record","closure_record"):
        complete_record(current[key],"current372 "+key)
    require(current["artifact"]["id"] not in old_ids | {p["artifact"]["id"]},
            "A consumed historical endpoint cannot be requested again")


def source_preflight(spec,raw):
    require_bound(spec)
    workspace,tmp=root_directory(os.environ["GITHUB_WORKSPACE"]),root_directory(os.environ["RUNNER_TEMP"])
    w=spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]),"Wrong exact full93 host directory")
    source=h.current_environment(spec)
    require(source["source_commit"] not in (spec["parent"]["source_commit"],spec["current372"]["source_commit"]),
            "Historical369, failed372 and new current execution must remain distinct")
    activation,_,arec=read_json(workspace/w["activation_path"],65536)
    fields={"schema","state","repository","branch","workflow_name","job_key","job_name","workflow_path",
            "workflow_git_blob","spec_git_blob","controller_git_blob","parent_artifact_id","base_commit",
            "root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-foundation-full93-recovery372-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_FAILED372_PRIMARY_FOR_FOUNDATION_FULL93",
            "Inactive current activation")
    for field in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}",activation[field]),
                "Current clean base/review/sole intake clearance unbound")
    expected={"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["current372"]["artifact"]["id"]}
    require(all(activation[k] == v for k,v in expected.items()),"Wrong selected current activation")
    own,own_raw=file_record(HERE/"foundation_full93_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Wrong current host controller")
    ast.parse(own_raw.decode("utf-8"),filename="foundation_full93_host.py")
    irec,inactive=file_record(workspace/w["inactive_path"],256*1024,True)
    wrec,active=file_record(workspace/w["active_path"],256*1024,True)
    require(active == inactive and wrec == irec and irec["computed_git_blob"] == activation["workflow_git_blob"],
            "Changed active workflow body")
    require(h.git(workspace,["rev-list","--parents","-n","1","HEAD"]).decode().strip().split()
            == [source["source_commit"],activation["base_commit"]],"Wrong sole clean base")
    delta=h.git(workspace,["diff","--name-status","-z",activation["base_commit"],source["source_commit"]]).decode("utf-8").split("\0")
    require(delta[-1] == "" and len(delta) == 5,"Activation must change exactly two paths")
    changed={delta[j+1]:delta[j] for j in (0,2)}
    require(changed == {w["active_path"]:"A",w["activation_path"]:"M"},"Unexpected activation path")
    require(h.git(workspace,["status","--porcelain=v1","--untracked-files=all"]) == b"","Dirty checkout")
    template=dict(activation)
    template.update(state="INACTIVE_SOURCE_ONLY",base_commit=None,root_host_review=None,fresh_carrier_clearance=None)
    require(json.loads(h.git(workspace,["show",activation["base_commit"]+":"+w["activation_path"]])) == template,
            "Clean base lacks exact inactive activation")
    records={w["controller_path"]:own,w["spec_path"]:identity(raw),w["inactive_path"]:irec}
    for row in spec["source_files"]:
        path=workspace/safe_relative(row["path"])
        record,body=file_record(path,16*1024*1024,True)
        expected_record(record,projected(row),row["path"])
        if path.suffix == ".py":
            ast.parse(body.decode("utf-8"),filename=str(path))
        records[row["path"]]=record
    for which in ("root_custody_review","independent_custody_review"):
        path=spec["parent"][which+"_file"];safe_relative(path)
        record,body=file_record(workspace/path,spec["limits"]["small_json_bytes"],True)
        expected_record(record,spec["parent"][which+"_record"],"future actual "+which)
        require(type(json.loads(body.decode("utf-8",errors="strict"))) is dict,
                "Pinned actual custody review must retain its complete authored object")
        require(path not in records,"Authority/source roles overlap")
        records[path]=record
    current_authority={}
    for which in ("root_custody_review","independent_custody_review","log","closure"):
        path=spec["current372"][which+"_file"];safe_relative(path)
        record,body=file_record(workspace/path,spec["limits"]["small_json_bytes"],True)
        expected_record(record,spec["current372"][which+"_record"],"exact failed372 "+which)
        require(path not in records,"Failed372 authority/source role overlaps")
        records[path]=record
        current_authority[which]=body
    reviewed=json.loads(current_authority["root_custody_review"].decode("utf-8"))
    require(reviewed["schema"] == "p196-full93-prenative-failure-root-review-v1"
            and reviewed["status"] == "VERIFIED_PRE_NATIVE_FAILURE_NO_MATHEMATICAL_ADMISSION"
            and reviewed["execution"] == {key:spec["current372"][key] for key in
                ("source_commit","base_commit","run_id","job_id","attempt")}
            and reviewed["native_processes"] == reviewed["native_wall_debit"] == reviewed["native_cpu_debit"] == 0
            and reviewed["parent369_endpoint_state"] == "CONSUMED_ONCE_CLOSED"
            and reviewed["current_output_archive_requests"] == 0,
            "Exact Root failure authority must precede current metadata and archive intake")
    independent=json.loads(current_authority["independent_custody_review"].decode("utf-8"))
    require(independent["schema"] == "p196-foundation-full93-actual372-independent-diagnostic-review-v1"
            and independent["status"] == "PASS_INDEPENDENT_ACTUAL372_PRE_NATIVE_FAILURE_REPORTED_COMPLETE_CUSTODY_NO_PROOF_CREDIT"
            and independent["execution"] == {**reviewed["execution"],"terminal_outcome":"FAILURE"}
            and independent["conclusion"]["native_started"] is False
            and independent["conclusion"]["native_acceptance"] is False
            and all(independent["conclusion"][key] == 0 for key in
                ("source_compiles","same_object_replays","full_audits","compiler_observations",
                 "new_mathematical_endpoints","added_native_wall_debit","added_native_cpu_debit")),
            "Exact independent pre-native failure authority must precede current metadata and intake")
    log=current_authority["log"].decode("utf-8",errors="strict")
    require("FOUNDATION93_CURRENT_FULL34_RECOVERY_HOST_FAILURE" in log
            and "ORIGINAL18_NATIVE_RAW_BEGIN " not in log and "FOUNDATION93_HOST_BINDING_BEGIN " not in log,
            "Genuine failed372 original has no native or binding-byte frames")
    require(len(records) == 21,"Exact12 runtime + host/spec/workflow + two369 and four372 authority bodies required")
    for path,record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+path])),record,
                        "selected clean-base source "+path)
    cfg=spec["component"];directory=workspace/safe_relative(cfg["directory"])
    component=verified_module(directory/cfg["module_file"],cfg["controller"],"literal_foundation_full93")
    scope,scope_raw=component.load_spec()
    expected_record(identity(scope_raw),cfg["scope"],"unchanged full93 scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["counts"] == cfg["native_counts"]
            and scope["native_group_caps"] == spec["native_group_caps"]
            and scope["prior_native_costs"] == spec["native_prior_debits"]
            and scope["preparation_limits"] == spec["compact_preparation_limits"],
            "Changed native/component/preparation controls")
    require(component.g.WORK_NAME == spec["paths"]["child_work_directory"]
            and scope["paths"]["input_directory"] == spec["paths"]["materialized_input_directory"]
            and scope["paths"]["runtime_directory"] == spec["paths"]["runtime_directory"]
            and cfg["compact_input_class"] == "CompactInput"
            and cfg["constructor_arguments"] == ["scope","scope_raw","binding","binding_raw","prepared"],
            "Literal CompactInput/native constructor or owned roots differ")
    require([r["module"] for r in scope["targets"]] == [
            "P196.Direct196Nongrowth.FourNongrowingThirdSeventhObstruction",
            "P196.Direct196Nongrowth.OlderThirdSecondProfileSeventhExclusion"],
            "Changed full24-before-full69 order")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-foundation-full93-recovery372-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,changed_paths=changed,
                  activation_record=arec,provider_requests_before_source_gate=0)
    return workspace,tmp,source,component,scope,scope_raw

class Foundation93Host(h.RemainingFourHost):
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw):
        self.spec,self.raw,self.workspace,self.tmp,self.source=spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g=component,scope,scope_raw,component.g
        self.started,self.event_number,self.job_id=time.monotonic(),0,None
        self.counts={"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.archive_record,self.parent_binding_record,self.compact_record=None,None,None
        self.parent_authenticated,self.component_started,self.component_closed=False,False,False
        self.prepared,self.gate,self.native_failure=None,None,None
        self.parent_validation_record,self.original_outcome=None,None
        self.audit_record,self.audit_binding_record,self.audit_validation_record=None,None,None
        self.audit_authenticated,self.audit_outcome=False,None
        self.failed366_record,self.failed366_binding_record,self.failed366_validation_record=None,None,None
        self.failed366_authenticated,self.failed366_outcome=False,None
        self.current372_binding_record,self.current372_validation_record=None,None
        self.current372_authenticated,self.current372_outcome=False,None
        self.full34_record=None
        self.status="STARTED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE"
        self.out=tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","retained","metadata","receipts","source","parent372","parent-full34","parent366","parent-audit","parent356"):
            (self.out/name).mkdir(mode=0o700)
        for name in ("materialized_input_directory","runtime_directory","child_work_directory"):
            path=tmp/spec["paths"][name]
            require(not path.exists() and not path.is_symlink(),"Existing owned input/runtime/work")
        new_json(self.out/"receipts/source-preflight.json",source,self.out)
        for relative,expected in source["source_records"].items():
            record,body=file_record(workspace/safe_relative(relative),expected["bytes"],True)
            expected_record(record,expected,"current source "+relative)
            new_bytes(self.out/"source"/safe_relative(relative),body,self.out,readonly=True)

    def event(self,state,**extra):
        self.event_number+=1
        return new_json(self.out/("receipts/request-event-"+str(self.event_number).zfill(3)+".json"),{
            **self.source,"schema":"p196-foundation-full93-recovery372-request-event-v1",
            "event":self.event_number,"state":state,**self.counts,
            "historical_archive_endpoint_requests":0,**extra},self.out)


    def acquire(self, token):
        # Only the new372 endpoint is exposed to the unchanged one-shot transport.
        fixed = self.spec
        self.spec = {**fixed, "parent": fixed["current372"]}
        try:
            return super().acquire(token)
        finally:
            self.spec = fixed

    def authenticate_parent(self, path):
        p, producer, lim = self.spec["current372"], self.spec["current372_producer"], self.spec["limits"]
        expected_counts = {"current_job_metadata_requests":1,
                           "parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
        require(self.counts == expected_counts and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],
                "Whole new372 primary must authenticate before every retained archive view")
        prefix = p["output_prefix"]
        with zipfile.ZipFile(path, "r") as archive:
            members = self.zip_members(archive, lim["parent_zip_entries"], lim["parent_expanded_bytes"])
            bname = prefix + p["binding_member"]
            require(len(members) == p["regular_files"] == 69 and p["payload_files"] == 68
                    and bname in members, "Wrong exact failed372 whole inventory")
            binding, braw = self.read_member(archive, members[bname], p["binding_record"])
            require(binding["schema"] == producer["binding_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["relocated_once"] == {"input":False,"child":False}
                    and binding["selected_scope"] == producer["selected_scope"]
                    and binding["current_full34_parent_artifact"] == self.spec["parent"]["artifact"]
                    and binding["whole_current_full34_verified"] is True
                    and binding["whole_current_full34_member"] == p["whole_full34_member"],
                    "Changed complete failed372 producer custody")
            require(binding["retained_failed366_artifact"] == self.spec["failed366"]["artifact"]
                    and binding["retained_failed366_member_in_full34"] == self.spec["producer"]["whole_current366_member"]
                    and binding["retained_audit_artifact"] == self.spec["retained_audit"]["artifact"]
                    and binding["retained_audit_member_in_failed366"] == self.spec["failed366"]["nested_audit_member"],
                    "Failed372 retained ancestor roles differ")
            require(all(binding[k] == 0 for k in ("accepted_native_reruns","new_parent_objects_installed",
                    "historical_archive_endpoint_requests","whole366_disk_copies","whole_audit_disk_copies",
                    "whole356_disk_copies","older352_349_extractions","collector_provider_requests",
                    "collector_native_processes"))
                    and binding["native_acceptance_claimed_by_collector"] is False
                    and binding["expanded_runtime_upload_required"] is False
                    and binding["optional_companion_selected"] is False,
                    "Failed372 contains a widened native or historical-provider claim")
            for key in ("retained_compact320_member","retained_compact320_record","observed_parent_validation",
                        "observed_attempt","observed_full93_acceptance","observed_retained_failed366_validation",
                        "observed_retained_audit_validation"):
                require(binding[key] is None, "Failed372 must retain actual absence: " + key)
            require(binding["retained_compact320_verified"] is False,
                    "Failed372 did not extract an authenticated compact320")
            files = binding["files"]
            require(type(files) is dict and len(files) == binding["copied_files"] == p["payload_files"],
                    "Wrong failed372 payload set")
            for name, record in files.items():
                safe_relative(name)
                complete_record(record, "failed372 " + name)
            require(set(members) == {prefix + name for name in files} | {bname},
                    "Failed372 whole archive/member-binding bijection differs")
            expanded = len(braw) + sum(r["bytes"] for r in files.values())
            require(expanded == sum(i.file_size for i in members.values())
                    and expanded <= lim["parent_expanded_bytes"], "Failed372 expansion differs")
            whole = p["whole_full34_member"]
            require(whole in files and {k:files[whole][k] for k in ("bytes","sha256")} ==
                    {k:self.spec["parent"]["artifact"][k] for k in ("bytes","sha256")},
                    "New372 does not retain the exact already-consumed369 primary")
            require(not any(name in files for name in producer["absent_members"])
                    and not any(name.startswith(("child/","input/")) for name in files),
                    "Pre-native372 must not fabricate component inputs, current bindings or native originals")
            source_names = {"source/" + k:v for k,v in producer["source_records"].items()}
            require({name for name in files if name.startswith("source/")} == set(source_names)
                    and set(producer["required_metadata"]) <= set(files),
                    "Failed372 exact source17 or required genuine controls differ")
            for name, record in source_names.items():
                expected_record(files[name], record, "literal failed372 source " + name)
            expected_record(files[producer["host_binding_export"]["receipt"]],
                            producer["original_binding_export_record"], "observed empty binding export original")
            expected_record(binding["observed_original_component_bindings_export"],
                            producer["original_binding_export_record"], "failed372 export pointer")
            selected = set(files) - {whole}
            require(len(braw) + sum(files[n]["bytes"] for n in selected) <= lim["selected_metadata_bytes"],
                    "Bounded complete failed372 nonarchive custody exceeds its cap")
            new_bytes(self.out/"parent372/artifact-bindings.original.json",braw,self.out,readonly=True)
            for name in sorted(files, key=lambda n:members[prefix+n].header_offset):
                require(members[prefix+name].file_size == files[name]["bytes"], "Failed372 ZIP member size differs")
                destination = self.out/"parent372"/safe_relative(name) if name in selected else None
                self.stream_member(archive,members[prefix+name],files[name],destination)
            def original(name):
                value, raw, record = read_json(self.out/"parent372"/safe_relative(name),lim["small_json_bytes"])
                expected_record(record,files[name],"whole genuine failed372 " + name)
                return value, raw
            source,_ = original("receipts/source-preflight.json")
            result,_ = original("receipts/host-result.json")
            job,_ = original("receipts/current-job-binding.json")
            jobs,_ = original("metadata/current-jobs.original.json")
            exported,_ = original(producer["host_binding_export"]["receipt"])
            require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and source["provider_requests_before_source_gate"] == 0
                    and source["source_records"] == producer["source_records"]
                    and result["schema"] == producer["result_schema"],
                    "Failed372 original source/result roles differ")
            for key in ("source_commit","base_commit","run_id","attempt"):
                require(source[key] == result[key] == p[key],"Failed372 original execution differs " + key)
            workflow = producer["workflow_identity"]
            require(result["job_id"] == job["job_id"] == p["job_id"]
                    and job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["attempt"] == 1
                    and source["workflow_name"] == workflow["name"]
                    and source["job_key"] == workflow["job_key"] and source["job_name"] == workflow["job_name"]
                    and source["workflow_path"] == workflow["active_path"],
                    "Failed372 exact original job binding differs")
            expected_record(job["raw_metadata_record"],files["metadata/current-jobs.original.json"],
                            "failed372 at-start job observation")
            require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,"Wrong original failed372 job count")
            observed = jobs["jobs"][0]
            require(observed["id"] == p["job_id"] and observed["run_id"] == p["run_id"]
                    and observed["head_sha"] == p["source_commit"] and observed["head_branch"] == self.spec["branch"]
                    and observed["name"] == workflow["job_name"] and observed["workflow_name"] == workflow["name"]
                    and observed["status"] == "in_progress","Failed372 at-start metadata differs")
            outcome = p["outcome"]
            require(result["status"] == outcome["host_status"] and result["failure"] == outcome["failure"]
                    and result["native_failure"] is None
                    and result["component_started"] is False and result["component_closed"] is False
                    and result["request_counts"] == expected_counts
                    and result["parent_complete_byte_authority_validated"] is False
                    and result["native_scope"] == producer["selected_scope"]
                    and result["native_group_caps"] == self.spec["native_group_caps"]
                    and result["native_prior_debits"] == self.spec["native_prior_debits"],
                    "The genuine failed372 host-result must confirm this exact pre-native failure")
            for key in ("original_parent_outcome","retained_compact320_record","current_parent_validation",
                        "retained_failed366_record","retained_failed366_binding_record","retained_failed366_validation",
                        "original_failed366_outcome","retained_audit_record","retained_audit_binding_record",
                        "retained_audit_validation","original_retained_audit_outcome"):
                require(result[key] is None,"Failed372 unexpected completed downstream state " + key)
            require(result["retained_failed366_authenticated"] is False
                    and result["retained_audit_authenticated"] is False
                    and result["canonical_ledger_written"] is False
                    and all(result[k] == 0 for k in ("accepted_native_reruns","new_parent_objects_installed",
                        "historical_archive_endpoint_requests","whole366_disk_copies","whole_audit_disk_copies",
                        "whole356_disk_copies","older352_349_extractions","provider_requests_by_component")),
                    "Failed372 native/ancestry counters differ")
            expected_record(result["whole_current_full34_record"],files[whole],"failed372 retained369 identity")
            expected_record(result["original_parent_binding_record"],self.spec["parent"]["binding_record"],
                            "failed372 already-read369 binding")
            require(exported == producer["original_binding_export_report"]
                    and exported["files"] == {} and exported["export_errors"] == []
                    and exported["raw_original_bytes_read"] == exported["raw_frame_console_bytes"] == 0
                    and exported["missing_originals"] == producer["host_binding_export"]["members"],
                    "Failed372 empty original-binding export must remain genuine and complete")
            self.current372_binding_record = identity(braw)
            self.current372_authenticated = True
            self.full34_record = files[whole]
            self.current372_outcome = {"terminal_conclusion":"failure","host_status":result["status"],
                "failure":result["failure"],"native_failure":None,"component_started":False,"component_closed":False,
                "native_attempt_present":False,"native_acceptance_present":False,
                "component_binding_originals_present":False,"native_wall_debit":0,"native_cpu_debit":0,
                "original_host_result_authenticated":True}
            validation = {"schema":"p196-foundation-full93-current372-primary-authentication-v1",
                "status":"WHOLE_PRE_NATIVE_FAILED372_AND_EXACT_RETAINED369_MEMBER_AUTHENTICATED",
                **{key:p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt")},
                "current372_artifact":p["artifact"],"whole_current372_record":self.archive_record,
                "current372_binding_record":self.current372_binding_record,
                "authenticated_regular_files":len(members),"authenticated_payload_files":len(files),
                "retained_full34_artifact":self.spec["parent"]["artifact"],"retained_full34_record":files[whole],
                "retained_full34_member":whole,"whole369_materializations":0,
                "original_failed372_outcome":self.current372_outcome,
                "root_custody_review_record":p["root_custody_review_record"],
                "independent_custody_review_record":p["independent_custody_review_record"],
                "old369_endpoint_requests":0,"old_full93_native_stages":0,
                "native_wall_debit":0,"native_cpu_debit":0,"native_acceptance_claimed":False}
            self.current372_validation_record = new_json(
                self.out/"receipts/current372-parent-validation.json",validation,self.out)
            with archive.open(members[prefix+whole],"r") as stream:
                reader = h.TimedSeekReader(stream,files[whole]["bytes"],self.remaining)
                self.authenticate_retained_full34(reader)
            require(self.parent_authenticated and self.failed366_authenticated and self.audit_authenticated,
                    "The unchanged retained369/366/362/356 route must finish before the native component")
        return validation

    def authenticate_retained_full34(self,path):
        p,producer,lim=self.spec["parent"],self.spec["producer"],self.spec["limits"]
        failed,audit=self.spec["failed366"],self.spec["retained_audit"]
        counts={"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
        require(self.counts == counts and self.full34_record["bytes"] == p["artifact"]["bytes"]
                and self.full34_record["sha256"] == p["artifact"]["sha256"],
                "Exact retained full34 member must authenticate first")
        prefix=p["output_prefix"]
        with zipfile.ZipFile(path,"r") as archive:
            members=self.zip_members(archive,lim["parent_zip_entries"],lim["parent_expanded_bytes"])
            bname=prefix+p["binding_member"]
            require(len(members) == p["regular_files"] == p["payload_files"]+1 and bname in members,
                    "Wrong complete current full34 ZIP inventory")
            binding,braw=self.read_member(archive,members[bname],p["binding_record"])
            require(binding["schema"] == producer["binding_schema"]
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == []
                    and binding["whole_current366_verified"] is True
                    and binding["whole_current366_member"] == producer["whole_current366_member"]
                    and binding["current366_parent_artifact"] == failed["artifact"]
                    and binding["retained_audit_carrier"] == audit["artifact"]
                    and binding["retained_audit_member_in_current366"] == failed["nested_audit_member"]
                    and binding["whole_audit_materializations"] == 0
                    and binding["retained356_carrier"] == self.spec["nested356"]["artifact"]
                    and binding["selected_scope"] == producer["native_scope"]
                    and binding["expanded_runtime_upload_required"] is False
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                    and binding["native_acceptance_claimed_by_collector"] is False,
                    "Incomplete or changed exact full34 producer custody")
            require(all(binding[key] == 0 for key in ("audit_objects_installed_into_full34",
                    "remaining3_objects_installed_into_full34","accepted_dependency_native_runs",
                    "historical_archive_endpoint_requests","recursive349_extractions",
                    "whole356_materializations","whole352_materializations")),
                    "Changed producer restoration/native/provenance scope")
            files=binding["files"]
            require(type(files) is dict and len(files) == binding["copied_files"] == p["payload_files"],
                    "Wrong complete full34 payload count")
            for name,record in files.items():
                safe_relative(name);complete_record(record,"full34 "+name)
            require(set(members) == {prefix+name for name in files}|{bname},
                    "Whole full34 archive/member-binding bijection differs")
            expanded=len(braw)+sum(record["bytes"] for record in files.values())
            require(expanded == sum(info.file_size for info in members.values())
                    and expanded <= lim["parent_expanded_bytes"],
                    "Whole full34 expansion differs")
            whole,compact=producer["whole_current366_member"],producer["compact_member"]
            require(whole in files and compact in files
                    and {key:files[whole][key] for key in ("bytes","sha256")} ==
                        {key:failed["artifact"][key] for key in ("bytes","sha256")}
                    and binding["retained_compact320_verified"] is True
                    and binding["retained_compact320_member"] == compact
                    and binding["retained_compact320_record"] == files[compact],
                    "Missing exact retained failed366 or compact320")
            expected_record(files[compact],self.spec["nested356"]["compact_record"],
                            "producer compact320 identity")
            metadata=set(producer["required_metadata"])
            require(len(metadata) == len(producer["required_metadata"]) and metadata <= set(files),
                    "Missing complete full34 controls; no absent original is synthesized")
            source_names={"source/"+name:record for name,record in producer["source_records"].items()}
            require({name for name in files if name.startswith("source/")} == set(source_names),
                    "Complete28 literal full34 recovery source snapshots differ")
            for name,record in source_names.items():
                expected_record(files[name],record,"exact full34 source "+name)
            optional=((producer["native_attempt_member"],p["native_attempt_record"],"observed_attempt"),
                      (producer["native_acceptance_member"],p["native_acceptance_record"],"observed_full34_acceptance"))
            for name,record,pointer in optional:
                if record is None:
                    require(name not in files and binding[pointer] is None,
                            "Unobserved full34 native record was invented")
                else:
                    require(name in files,"Bound original full34 native record missing")
                    expected_record(files[name],record,name)
                    expected_record(binding[pointer],record,"full34 original pointer "+name)
                    metadata.add(name)
            require(binding["observed_current366_validation"] ==
                        files["receipts/current366-parent-validation.json"]
                    and binding["observed_audit_validation"] ==
                        files["receipts/post-audit-primary-authentication.json"]
                    and binding["observed_original_component_bindings_export"] ==
                        files["receipts/component-bindings-export.json"],
                    "Full34 original control pointers differ")
            selected=metadata|set(source_names)
            require(whole not in selected and compact not in selected
                    and len(braw)+sum(files[name]["bytes"] for name in selected) <= lim["selected_metadata_bytes"],
                    "Bounded full34 source/control selection exceeds exact roles")
            new_bytes(self.out/"parent-full34/artifact-bindings.original.json",braw,self.out,readonly=True)
            for name in sorted(files,key=lambda x:members[prefix+x].header_offset):
                require(members[prefix+name].file_size == files[name]["bytes"],"Full34 member length differs")
                destination=self.out/"parent-full34"/safe_relative(name) if name in selected else None
                self.stream_member(archive,members[prefix+name],files[name],destination)
            self.parent_binding_record=identity(braw)
            def original(name):
                value,raw,record=read_json(self.out/"parent-full34"/safe_relative(name),lim["small_json_bytes"])
                expected_record(record,files[name],"complete original full34 "+name)
                return value,raw
            source,_=original("receipts/source-preflight.json")
            result,_=original("receipts/host-result.json")
            job,_=original("receipts/current-job-binding.json")
            jobs,_=original("metadata/current-jobs.original.json")
            validation,_=original("receipts/current366-parent-validation.json")
            audit_validation,_=original("receipts/post-audit-primary-authentication.json")
            current_binding,current_raw=original("receipts/current-component-binding.json")
            materialized_binding,materialized_raw=original("receipts/materialized-component-binding.json")
            require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and source["provider_requests_before_source_gate"] == 0
                    and source["source_records"] == producer["source_records"]
                    and result["schema"] == producer["result_schema"],
                    "Full34 source/result schema or exact source map differs")
            for key in ("source_commit","base_commit","run_id","attempt"):
                require(source[key] == result[key] == p[key],"Original full34 execution differs "+key)
            require(result["job_id"] == job["job_id"] == p["job_id"]
                    and job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["attempt"] == 1
                    and source["workflow_name"] == producer["workflow_identity"]["name"]
                    and source["job_key"] == producer["workflow_identity"]["job_key"]
                    and source["job_name"] == producer["workflow_identity"]["job_name"]
                    and source["workflow_path"] == producer["workflow_identity"]["active_path"],
                    "Full34 workflow/current job differs")
            expected_record(job["raw_metadata_record"],files["metadata/current-jobs.original.json"],
                            "full34 raw at-start current-job observation")
            require(type(jobs) is dict and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                    "Wrong original full34 current-job count")
            observed=jobs["jobs"][0]
            require(observed["id"] == p["job_id"] and observed["run_id"] == p["run_id"]
                    and observed["head_sha"] == p["source_commit"]
                    and observed["name"] == producer["workflow_identity"]["job_name"]
                    and observed["workflow_name"] == producer["workflow_identity"]["name"]
                    and observed["head_branch"] == self.spec["branch"] and observed["status"] == "in_progress",
                    "Original at-start full34 job metadata differs")
            outcome=p["outcome"]
            require(result["status"] == outcome["host_status"]
                    and result["component_started"] == outcome["component_started"]
                    and result["component_closed"] == outcome["component_closed"]
                    and result["request_counts"] == counts
                    and result["current366_complete_byte_authority_validated"] is True
                    and result["audit_complete_byte_authority_validated"] is True
                    and result["whole_audit_materializations"] == 0
                    and result["native_scope"] == producer["native_scope"]
                    and result["audit_objects_installed_into_full34"] == 0
                    and result["remaining3_objects_installed_into_full34"] == 0
                    and result["accepted_dependency_native_runs"] == 0
                    and result["whole356_materializations"] == result["whole352_materializations"] == 0
                    and result["provider_requests_by_component"] == result["historical_archive_endpoint_requests"] == 0
                    and result["canonical_ledger_written"] is False,
                    "Genuine full34 outcome/custody qualification differs")
            expected_record(result["whole_current366_record"],files[whole],"full34 recovery retained failed366")
            expected_record(result["retained_compact320_record"],files[compact],"full34 retained compact320")
            if outcome["terminal_conclusion"] == "success":
                require(result["failure"] is None and result["native_failure"] is None
                        and result["compact_input_byte_authority_validated"] is True,
                        "Successful full34 cannot hide host/native failure")
            else:
                require(result["failure"] is not None,"Bound full34 failure lacks genuine error evidence")
            component_dir=producer["component_directory"]
            template,_=original("source/"+component_dir+"/run-binding.inactive.json")
            require(set(template) == set(current_binding) == set(materialized_binding),
                    "Full34 component binding keyset differs")
            dynamic={"state","source_commit","base_commit","run_id","job_id","attempt","workflow_name",
                     "job_name","root_input_review","input_root","runtime_root","whole_current_carrier_custody",
                     "whole_compact_carrier_custody","accepted_next18_root","whole_next18_carrier_custody"}
            require(all(current_binding[key] == value for key,value in template.items() if key not in dynamic)
                    and current_binding["state"] == "ROOT_BOUND_ACCEPTED_NEXT18_PARENT27_FOR_FULL34"
                    and current_binding["supplier_mode"] == "RESTORE_ACCEPTED27_BUILD_FULL34"
                    and current_binding["workflow_name"] == producer["workflow_identity"]["name"]
                    and current_binding["job_name"] == producer["workflow_identity"]["job_key"]
                    and current_binding["root_input_review"] == source["root_host_review"],
                    "Exact original full34 component authority differs")
            for key in ("source_commit","base_commit","run_id","job_id","attempt"):
                require(current_binding[key] == p[key],"Full34 component execution differs "+key)
            require(all(current_binding[key] is None for key in producer["materialized_binding_fields"])
                    and {key:value for key,value in current_binding.items()
                         if key not in producer["materialized_binding_fields"]} ==
                        {key:value for key,value in materialized_binding.items()
                         if key not in producer["materialized_binding_fields"]},
                    "Only three literal materialization fields may change")
            for key in ("whole_compact_carrier_custody","accepted_next18_root","whole_next18_carrier_custody"):
                require(type(current_binding[key]) is str and Path(current_binding[key]).is_absolute(),
                        "Full34 original local custody path absent")
            require(type(materialized_binding["input_root"]) is str
                    and type(materialized_binding["runtime_root"]) is str,
                    "Missing materialized producer input/runtime originals")
            input_root=Path(materialized_binding["input_root"])
            runtime_root=Path(materialized_binding["runtime_root"])
            require(input_root.is_absolute() and runtime_root.is_absolute()
                    and input_root.name == producer["materialized_input_directory"]
                    and runtime_root.name == producer["runtime_directory"] and input_root.parent == runtime_root.parent
                    and materialized_binding["whole_current_carrier_custody"] ==
                        current_binding["whole_compact_carrier_custody"],
                    "Full34 materialized compact/input/runtime binding differs")
            require(validation["schema"] == "p196-full34-current366-primary-authentication-v1"
                    and validation["status"] == "WHOLE_FAILED366_VIRTUAL362_356_352_EXACT_ACCEPTED349_AUTHENTICATED"
                    and all(validation[key] == failed[key] for key in
                        ("source_commit","base_commit","run_id","job_id","attempt"))
                    and validation["current_primary_artifact"] == failed["artifact"]
                    and validation["authenticated_regular_files"] == failed["regular_files"]
                    and validation["authenticated_payload_files"] == failed["primary_payload_files"]
                    and validation["retained_audit_artifact"] == audit["artifact"]
                    and validation["whole_audit_materializations"] == 0
                    and validation["audit_objects_installed"] == validation["remaining3_objects_installed"] == 0
                    and validation["accepted_dependency_native_runs"] == 0
                    and validation["old_audit_endpoint_requests"] == validation["historical_archive_endpoint_requests"] == 0
                    and validation["native_acceptance_claimed"] is False,
                    "Current recovery receipt must identify exact historical failed366 separately")
            expected_record(validation["whole_current_primary_record"],files[whole],"recovery retained366 whole bytes")
            expected_record(validation["primary_binding_record"],failed["primary_binding_record"],"recovery retained366 binding")
            expected_record(validation["virtual_audit_binding_record"],audit["binding_record"],"recovery virtual362 binding")
            require(audit_validation["schema"] == "p196-full34-post-audit-primary-authentication-v1"
                    and audit_validation["status"] == "WHOLE_AUDIT_PRIMARY_VIRTUAL356_AND352_EXACT_ACCEPTED349_AUTHENTICATED"
                    and all(audit_validation[key] == audit[key] for key in
                        ("source_commit","base_commit","run_id","job_id","attempt"))
                    and audit_validation["retained_audit_artifact"] == audit["artifact"]
                    and audit_validation["authenticated_regular_files"] == audit["regular_files"]
                    and audit_validation["authenticated_payload_files"] == audit["payload_files"]
                    and audit_validation["audit_objects_installed"] == audit_validation["remaining3_objects_installed"] == 0
                    and audit_validation["historical_archive_endpoint_requests"] == 0
                    and audit_validation["native_acceptance_claimed"] is False,
                    "Recovery retains the separate historical audit362 validation")
            expected_record(audit_validation["retained_audit_binding_record"],audit["binding_record"],"historical audit362 binding")
            if p["native_attempt_record"] is not None:
                attempt,_=original(producer["native_attempt_member"])
                require(attempt["schema"] == producer["attempt_schema"]
                        and attempt["status"] == outcome["native_attempt_status"]
                        and all(attempt[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                        and attempt["retained_prefix_native_runs"] == attempt["provider_requests_by_component"] == 0
                        and attempt["canonical_ledger_written"] is False
                        and attempt["partial_object_presence_is_not_acceptance"] is True
                        and attempt["native_group_caps"] == producer["native_group_caps"]
                        and attempt["native_prior_debits"] == producer["native_prior_debits"],
                        "Original full34 attempt or historical accounting differs")
                require((attempt["failure"] is None) == (outcome["terminal_conclusion"] == "success"),
                        "Original full34 failure/success contradiction")
            if p["native_acceptance_record"] is not None:
                acceptance,_=original(producer["native_acceptance_member"])
                require(acceptance["schema"] == producer["acceptance_schema"]
                        and acceptance["status"] == producer["success_status"]
                        and all(acceptance[key] == p[key] for key in ("source_commit","base_commit","run_id","job_id","attempt"))
                        and acceptance["fresh_module_count"] == acceptance["fresh_full_endpoint_count"] == 2
                        and acceptance["fresh_explicit_arguments"] == 34
                        and acceptance["retained_parent_objects"] == 27
                        and acceptance["retained_parent_context_files"] == 66
                        and acceptance["final_context_objects"] == 29 and acceptance["final_context_files"] == 72,
                        "Original full34 accepted-record identity/scope differs")
            self.original_outcome={"terminal_conclusion":outcome["terminal_conclusion"],
                "host_status":result["status"],"native_attempt_status":outcome["native_attempt_status"],
                "failure":result["failure"],"native_failure":result["native_failure"],
                "component_started":result["component_started"],"component_closed":result["component_closed"],
                "native_admission_imported":False,"parent_objects_installed":0}
            self.failed366_record=files[whole]
            with archive.open(members[prefix+whole],"r") as stream:
                reader=h.TimedSeekReader(stream,files[whole]["bytes"],self.remaining)
                with zipfile.ZipFile(reader,"r") as retained:
                    self.authenticate_retained_failed366(retained,files[whole])
            require(self.failed366_authenticated and self.audit_authenticated,
                    "The complete virtual failed366 and audit362 route is required")
            expected_record(result["virtual_audit_record"],self.audit_record,"current recovery virtual audit362 bytes")
            expected_record(result["virtual_audit_binding_record"],self.audit_binding_record,"current recovery audit362 binding")
            expected_record(validation["virtual_audit_record"],self.audit_record,"current366 receipt audit362 bytes")
            expected_record(audit_validation["whole_retained_audit_record"],self.audit_record,"retained audit validation bytes")
            require(result["original_failed366_outcome"] == validation["original_failed366_outcome"]
                    and all(result["original_failed366_outcome"][key] == value
                            for key,value in self.failed366_outcome.items()),
                    "Current recovery preserves the genuine failed366 outcome and zero native debit")
            expected_record(self.compact_record,files[compact],"same compact through independent nested route")
        self.parent_authenticated=True
        receipt={"schema":"p196-foundation-full93-post-full34-recovery-compact25-validation-v1",
            "status":"WHOLE_FULL34_RECOVERY_AND_VIRTUAL366_AUDIT356_LOCAL_COMPACT25_BYTES_AUTHENTICATED",
            **{key:self.source[key] for key in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"parent_execution":{key:p[key] for key in
                ("source_commit","base_commit","run_id","job_id","attempt")},
            "parent_artifact":p["artifact"],"whole_current_record":self.full34_record,
            "original_primary_binding_record":self.parent_binding_record,"original_outcome":self.original_outcome,
            "regular_files":p["regular_files"],"payload_files":p["payload_files"],
            "all_outer_payloads_authenticated":True,
            "root_custody_review_record":p["root_custody_review_record"],
            "independent_custody_review_record":p["independent_custody_review_record"],
            "retained_failed366_record":self.failed366_record,"retained_failed366_binding_record":self.failed366_binding_record,
            "retained_failed366_validation":self.failed366_validation_record,"original_failed366_outcome":self.failed366_outcome,
            "whole366_disk_copies":0,
            "retained_audit_record":self.audit_record,"retained_audit_binding_record":self.audit_binding_record,
            "retained_audit_validation":self.audit_validation_record,"original_audit_outcome":self.audit_outcome,
            "nested356_binding_record":self.spec["nested356"]["binding_record"],
            "compact_record":self.compact_record,"compact_descriptor":self.spec["nested356"]["compact_descriptor"],
            "whole_audit_disk_copies":0,"whole356_disk_copies":0,"older352_349_extractions":0,
            "historical_archive_endpoint_requests":0,"new_parent_objects_installed":0,
            "accepted_native_reruns":0,"native_acceptance_claimed":False}
        self.parent_validation_record=new_json(self.out/"receipts/retained-full34-validation.json",receipt,self.out)
        return receipt

    def authenticate_retained_failed366(self, archive, whole_record):
        """Read the fixed failed366 ZIP as a view; no historical archive is written."""
        p, producer, lim = self.spec["failed366"], self.spec["failed366_producer"], self.spec["limits"]
        expected_counts = {"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
        require({k:whole_record[k] for k in ("bytes","sha256")} ==
                {k:p["artifact"][k] for k in ("bytes","sha256")},
                "The retained failed366 view has no exact outer byte authority")
        prefix = p["output_prefix"]
        members = self.zip_members(archive,lim["failed366_zip_entries"],lim["failed366_expanded_bytes"])
        binding_name = prefix+p["primary_binding_member"]
        require(len(members) == p["regular_files"] == p["primary_payload_files"]+1
                and binding_name in members,"Wrong complete retained failed366 member set")
        binding,binding_raw = self.read_member(archive,members[binding_name],p["primary_binding_record"])
        require(binding["schema"] == p["expected_primary_schema"]
                and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == p["source_commit"]
                and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                and binding["fallback_upload_paths"] == []
                and binding["audit_parent_artifact"] == self.spec["retained_audit"]["artifact"]
                and binding["whole_audit_verified"] is True
                and binding["whole_audit_member"] == p["nested_audit_member"]
                and binding["retained356_carrier"] == self.spec["nested356"]["artifact"]
                and binding["selected_scope"] == producer["native_scope"]
                and binding["expanded_runtime_upload_required"] is False
                and binding["native_acceptance_claimed_by_collector"] is False,
                "Retained failed366 custody or source identity differs")
        require(all(binding[k] == 0 for k in ("whole356_materializations","whole352_materializations",
                "audit_objects_installed_into_full34","remaining3_objects_installed_into_full34",
                "accepted_dependency_native_runs","historical_archive_endpoint_requests",
                "recursive349_extractions","collector_provider_requests","collector_native_processes")),
                "Retained failed366 cannot acquire native or historical endpoint credit")
        for key,value in self.spec["failed366_binding_expected"].items():
            require(binding[key] == value,"Retained failed366 lineage differs "+key)
        files = binding["files"]
        require(type(files) is dict and len(files) == binding["copied_files"] == p["primary_payload_files"],
                "Retained failed366 payload count differs")
        for name,record in files.items():
            safe_relative(name);complete_record(record,"failed366 "+name)
        require(set(members) == {prefix+name for name in files}|{binding_name}
                and all(members[prefix+name].file_size == record["bytes"] for name,record in files.items())
                and len(binding_raw)+sum(r["bytes"] for r in files.values()) ==
                    sum(info.file_size for info in members.values()),
                "Retained failed366 full binding/member bijection differs")
        whole,compact = p["nested_audit_member"],p["compact_member"]
        require(whole in files and compact in files
                and {k:files[whole][k] for k in ("bytes","sha256")} ==
                    {k:self.spec["retained_audit"]["artifact"][k] for k in ("bytes","sha256")}
                and binding["retained_compact320_verified"] is True
                and binding["retained_compact320_member"] == compact,
                "Retained failed366 must carry the exact audit362 and compact320")
        expected_record(files[compact],self.spec["nested356"]["compact_record"],"failed366 compact320")
        expected_record(binding["retained_compact320_record"],files[compact],"failed366 compact pointer")
        absent = ("receipts/current-component-binding.json","receipts/materialized-component-binding.json",
                  "receipts/accepted349-input-materialization.json","child/evidence/attempt-result.json",
                  "child/evidence/full34-acceptance.json","child/evidence/full34-parent27-validation.json")
        require(all(name not in files for name in absent)
                and not any(name.startswith(("child/","input/")) for name in files)
                and all(binding[name] is None for name in ("observed_accepted349_input",
                    "observed_parent_validation","observed_full34_acceptance","observed_attempt",
                    "exact_runtime_zip_retained")),
                "Genuine pre-native failure must not gain invented current bindings or native objects")
        metadata = {"receipts/source-preflight.json","receipts/host-result.json",
                    "receipts/current-job-binding.json","metadata/current-jobs.original.json",
                    "receipts/post-audit-primary-authentication.json",p["binding_export_receipt"]}
        source_names = {"source/"+name:record for name,record in producer["source_records"].items()}
        require(metadata <= set(files)
                and {name for name in files if name.startswith("source/")} == set(source_names)
                and len(source_names) == 26,"The fixed failed366 source/control set differs")
        for name,record in source_names.items():
            expected_record(files[name],record,"failed366 literal source "+name)
        selected = metadata|set(source_names)
        require(whole not in selected and compact not in selected
                and len(binding_raw)+sum(files[name]["bytes"] for name in selected) <= lim["selected_metadata_bytes"],
                "Bounded failed366 source/control selection differs")
        snapshot = self.out/"parent366"
        new_bytes(snapshot/"artifact-bindings.original.json",binding_raw,self.out,readonly=True)
        for name in sorted(files,key=lambda n:members[prefix+n].header_offset):
            destination = snapshot/safe_relative(name) if name in selected else None
            self.stream_member(archive,members[prefix+name],files[name],destination)
        def original(name):
            value,raw,record = read_json(snapshot/safe_relative(name),lim["small_json_bytes"])
            expected_record(record,files[name],"complete failed366 original "+name)
            return value
        source = original("receipts/source-preflight.json")
        result = original("receipts/host-result.json")
        job = original("receipts/current-job-binding.json")
        jobs = original("metadata/current-jobs.original.json")
        validation = original("receipts/post-audit-primary-authentication.json")
        exported = original(p["binding_export_receipt"])
        require(source["schema"] == p["expected_source_schema"]
                and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["provider_requests_before_source_gate"] == 0
                and source["source_records"] == producer["source_records"]
                and result["schema"] == p["expected_result_schema"]
                and result["status"] == p["observed_host_status"]
                and result["failure"] == p["observed_failure"] and result["native_failure"] is None
                and result["component_started"] is False and result["component_closed"] is False
                and result["accepted_next18_input_materialization"] is None
                and result["compact_input_byte_authority_validated"] is False,
                "Retained failed366 has its exact pre-native failure only")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == result[key] == p[key],"Failed366 execution differs "+key)
        require(job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                and job["job_id"] == result["job_id"] == p["job_id"] and job["attempt"] == 1
                and result["request_counts"] == expected_counts
                and type(jobs) is dict and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                "Failed366 original current-job observation differs")
        observed = jobs["jobs"][0]
        require(observed["id"] == p["job_id"] and observed["run_id"] == p["run_id"]
                and observed["head_sha"] == p["source_commit"] and observed["name"] == p["job_name"]
                and observed["workflow_name"] == p["workflow_name"]
                and observed["head_branch"] == self.spec["branch"] and observed["status"] == "in_progress",
                "Failed366 at-start job identity differs")
        expected_record(job["raw_metadata_record"],files["metadata/current-jobs.original.json"],
                        "failed366 raw current-job metadata")
        authority=self.spec["failed366_source_authority"]
        require(source["root_host_review"] == authority["root_source_review"]["computed_git_blob"]
                and source["fresh_carrier_clearance"] == authority["clearance"]["computed_git_blob"],
                "Retained failed366 Root source authority differs")
        expected_record(projected(source["activation_record"]),projected(authority["activation"]),
                        "retained failed366 original activation")
        require(result["audit_complete_byte_authority_validated"] is True
                and result["native_scope"] == producer["native_scope"]
                and result["audit_objects_installed_into_full34"] == result["remaining3_objects_installed_into_full34"] == 0
                and result["accepted_dependency_native_runs"] == result["historical_archive_endpoint_requests"] == 0
                and result["provider_requests_by_component"] == 0 and result["canonical_ledger_written"] is False,
                "Retained failed366 remains a custody-only pre-native failure")
        expected_record(files[p["binding_export_receipt"]],p["binding_export_record"],
                        "genuine empty failed366 binding export")
        require(exported == p["binding_export_report"] and exported["files"] == {}
                and exported["raw_original_bytes_read"] == exported["native_raw_members_added"] == 0,
                "Missing failed366 binding originals are preserved as missing")
        audit = self.spec["retained_audit"]
        require(validation["schema"] == "p196-full34-post-audit-primary-authentication-v1"
                and validation["status"] == "WHOLE_AUDIT_PRIMARY_VIRTUAL356_AND352_EXACT_ACCEPTED349_AUTHENTICATED"
                and all(validation[k] == audit[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                and validation["current_primary_artifact"] == audit["artifact"]
                and validation["authenticated_regular_files"] == audit["regular_files"]
                and validation["authenticated_payload_files"] == audit["payload_files"]
                and validation["native_acceptance_claimed"] is False,
                "Failed366 custody identifies the separate historical audit362")
        expected_record(validation["whole_current_primary_record"],files[whole],"failed366 retained audit record")
        expected_record(validation["primary_binding_record"],audit["binding_record"],"failed366 retained audit binding")
        expected_record(result["whole_audit_record"],files[whole],"failed366 result audit record")
        expected_record(result["retained_compact320_record"],files[compact],"failed366 result compact record")
        historical = validation["materialized_original_records"]
        require(type(historical) is dict,"Missing complete failed366 historical snapshot table")
        expected_snapshot = {}
        for name,record in historical.items():
            safe_relative(name);complete_record(record,"failed366 historical snapshot "+name)
            expected_snapshot[p["historical_snapshot_prefix"]+name] = record
        require({name for name in files if name.startswith(p["historical_snapshot_prefix"])} == set(expected_snapshot),
                "The complete retained historical snapshot names differ")
        for name,record in expected_snapshot.items():
            expected_record(files[name],record,"failed366 historical snapshot "+name)
        for field,name in (("observed_audit_validation","receipts/post-audit-primary-authentication.json"),
                           ("observed_original_component_bindings_export",p["binding_export_receipt"])):
            expected_record(binding[field],files[name],"failed366 original pointer "+field)
        self.failed366_record = whole_record
        self.failed366_binding_record = identity(binding_raw)
        self.failed366_outcome = {"status":result["status"],"failure":result["failure"],
            "component_started":False,"component_closed":False,"native_failure":None,
            "native_stages":0,"native_wall_debit":0,"native_cpu_debit":0,"new_mathematical_credit":0}
        self.audit_record = files[whole]
        with archive.open(members[prefix+whole],"r") as stream:
            reader = h.TimedSeekReader(stream,files[whole]["bytes"],self.remaining)
            with zipfile.ZipFile(reader,"r") as retained:
                self.authenticate_retained_audit(retained,files[whole])
        expected_record(self.compact_record,files[compact],"same compact through failed366 and audit362")
        self.failed366_authenticated = True
        receipt = {"schema":"p196-foundation-full93-retained-failed366-validation-v1",
            "status":"EXACT_FAILED366_VIRTUAL_AUDIT362_COMPACT25_CUSTODY_ONLY",
            "execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "artifact":p["artifact"],"whole_record":whole_record,"binding_record":self.failed366_binding_record,
            "regular_files":len(members),"payload_files":len(files),"all_payloads_authenticated":True,
            "original_outcome":self.failed366_outcome,"retained_audit_record":self.audit_record,
            "retained_audit_binding_record":self.audit_binding_record,"compact_record":self.compact_record,
            "whole366_disk_copies":0,"whole_audit_disk_copies":0,"whole356_disk_copies":0,
            "older352_349_extractions":0,"historical_endpoint_requests":0,"native_acceptance_claimed":False}
        self.failed366_validation_record = new_json(self.out/"receipts/retained-failed366-validation.json",receipt,self.out)
        return receipt

    def authenticate_retained_audit(self,archive,audit_record):
        p,producer,lim=self.spec["retained_audit"],self.spec["audit_producer"],self.spec["limits"]
        counts={"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
        require(audit_record["bytes"] == p["artifact"]["bytes"]
                and audit_record["sha256"] == p["artifact"]["sha256"],
                "Retained audit362 has no exact outer byte authority")
        prefix=p["output_prefix"]
        members=self.zip_members(archive,lim["audit_zip_entries"],lim["audit_expanded_bytes"])
        bname=prefix+p["binding_member"]
        require(len(members) == p["regular_files"] == p["payload_files"]+1 and bname in members,
                "Wrong complete current-audit ZIP inventory")
        binding,braw=self.read_member(archive,members[bname],p["binding_record"])
        require(binding["schema"] == producer["binding_schema"]
                and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                and binding["source_commit"] == p["source_commit"]
                and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                and binding["request_counts_known"] is True and binding["request_counts"] == counts
                and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                and binding["fallback_upload_paths"] == [] and binding["whole_current356_verified"] is True
                and binding["whole_current356_member"] == producer["whole356_member"]
                and binding["current356_parent_artifact"] == self.spec["nested356"]["artifact"]
                and binding["selected_scope"] == producer["counts"]
                and binding["optional_companion_selected"] is False
                and binding["expanded_runtime_upload_required"] is False
                and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                and binding["native_acceptance_claimed_by_collector"] is False,
                "Incomplete or changed audit-only producer custody")
        require(all(binding[name] == 0 for name in ("source_compiles","object_replays",
                "historical_archive_endpoint_requests","older_archive_extractions","older_snapshot_copies")),
                "Producer route/native scope changed")
        files=binding["files"]
        require(type(files) is dict and len(files) == binding["copied_files"] == p["payload_files"],
                "Wrong complete current payload count")
        for name,record in files.items():
            safe_relative(name);complete_record(record,"current-audit "+name)
        require(set(members) == {prefix+name for name in files}|{bname},
                "Current archive/member-binding bijection differs")
        expanded=len(braw)+sum(record["bytes"] for record in files.values())
        require(expanded == sum(info.file_size for info in members.values())
                and expanded <= lim["audit_expanded_bytes"],"Current archive expansion differs")
        whole=producer["whole356_member"];runtime=producer["runtime_cache_member"]
        require(whole in files and runtime in files and
                {k:files[whole][k] for k in ("bytes","sha256")} ==
                {k:self.spec["nested356"]["artifact"][k] for k in ("bytes","sha256")},
                "Exact retained whole356 missing or changed")
        require(binding["direct_runtime_cache_verified"] is True
                and binding["direct_runtime_cache_member"] == runtime
                and binding["direct_runtime_cache_record"] == files[runtime]
                and files[runtime]["sha256"] == self.spec["runtime"]["zip_sha256"]
                and 0 < files[runtime]["bytes"] <= self.spec["runtime"]["zip_max_bytes"],
                "Producer direct R95 retention differs")
        metadata=set(producer["required_metadata"])
        require(len(metadata) == len(producer["required_metadata"]) and metadata <= set(files),
                "Missing original current producer controls")
        source_names={"source/"+name:record for name,record in producer["source_records"].items()}
        require({name for name in files if name.startswith("source/")} == set(source_names),
                "Complete literal producer source snapshots differ")
        for name,record in source_names.items():
            expected_record(files[name],record,"original producer source "+name)
        optional=((producer["native_attempt_member"],p["native_attempt_record"],"observed_attempt"),
                  (producer["native_acceptance_member"],p["native_acceptance_record"],"observed_oldest_audit_acceptance"))
        for name,record,pointer in optional:
            if record is None:
                require(name not in files and binding[pointer] is None,
                        "Absent observed parent native record was invented")
            else:
                require(name in files,"Bound observed parent native record missing")
                expected_record(files[name],record,name)
                expected_record(binding[pointer],record,"producer pointer "+name)
                metadata.add(name)
        require(binding["observed_parent_validation"] == files["receipts/current356-parent-validation.json"]
                and binding["observed_original_component_bindings_export"] ==
                    files["receipts/component-bindings-export.json"],
                "Producer original-receipt pointers differ")
        selected=metadata|set(source_names)
        require(whole not in selected and runtime not in selected
                and len(braw)+sum(files[name]["bytes"] for name in selected) <= lim["selected_metadata_bytes"],
                "Bounded producer selection exceeds its exact roles")
        new_bytes(self.out/"parent-audit/artifact-bindings.original.json",braw,self.out,readonly=True)
        for name in sorted(files,key=lambda x:members[prefix+x].header_offset):
            require(members[prefix+name].file_size == files[name]["bytes"],"Current member length differs")
            destination=self.out/"parent-audit"/safe_relative(name) if name in selected else None
            self.stream_member(archive,members[prefix+name],files[name],destination)
        self.audit_binding_record=identity(braw)
        def original(name):
            value,raw,record=read_json(self.out/"parent-audit"/safe_relative(name),lim["small_json_bytes"])
            expected_record(record,files[name],"complete current producer original "+name)
            return value,raw
        source,_=original("receipts/source-preflight.json")
        result,_=original("receipts/host-result.json")
        job,_=original("receipts/current-job-binding.json")
        validation,_=original("receipts/current356-parent-validation.json")
        current_binding,current_raw=original("receipts/current-component-binding.json")
        materialized_binding,materialized_raw=original("receipts/materialized-component-binding.json")
        require(source["schema"] == producer["source_schema"] and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                and source["provider_requests_before_source_gate"] == 0
                and source["source_records"] == producer["source_records"]
                and result["schema"] == producer["result_schema"],
                "Literal producer source/result boundary differs")
        for key in ("source_commit","base_commit","run_id","attempt"):
            require(source[key] == result[key] == p[key],"Original audit execution differs "+key)
        require(result["job_id"] == job["job_id"] == p["job_id"]
                and job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                and job["attempt"] == 1
                and source["workflow_name"] == producer["workflow_identity"]["name"]
                and source["job_key"] == producer["workflow_identity"]["job_key"]
                and source["job_name"] == producer["workflow_identity"]["job_name"]
                and source["workflow_path"] == producer["workflow_identity"]["active_path"],
                "Original audit workflow/job differs")
        jobs,_=original("metadata/current-jobs.original.json")
        expected_record(job["raw_metadata_record"],files["metadata/current-jobs.original.json"],
                        "producer original current-job metadata")
        require(type(jobs) is dict and jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                "Wrong original producer job metadata count")
        observed_job=jobs["jobs"][0]
        require(observed_job["id"] == p["job_id"] and observed_job["run_id"] == p["run_id"]
                and observed_job["head_sha"] == p["source_commit"]
                and observed_job["name"] == producer["workflow_identity"]["job_name"]
                and observed_job["workflow_name"] == producer["workflow_identity"]["name"]
                and observed_job["head_branch"] == self.spec["branch"]
                and observed_job["status"] == "in_progress",
                "Exact at-start producer job observation differs")
        outcome=p["outcome"]
        require(result["status"] == outcome["host_status"]
                and result["component_started"] == outcome["component_started"]
                and result["component_closed"] == outcome["component_closed"]
                and result["request_counts"] == counts
                and result["current356_complete_byte_authority_validated"] is True
                and result["native_scope"] == producer["counts"]
                and result["native_prior_debits"] == producer["native_prior_debits"]
                and result["source_compiles"] == result["object_replays"] == 0
                and result["historical_archive_endpoint_requests"] == result["older_archive_extractions"] == 0
                and result["older_snapshot_copies"] == result["provider_requests_by_component"] == 0
                and result["canonical_ledger_written"] is False,
                "Root-bound genuine original outcome or route differs")
        expected_record(result["whole_current356_record"],files[whole],"producer whole356")
        expected_record(result["original_primary_binding_record"],self.spec["nested356"]["binding_record"],
                        "producer nested356 binding")
        if outcome["terminal_conclusion"] == "success":
            require(result["failure"] is None and result["native_failure"] is None,
                    "Successful parent cannot hide native/host failure")
        else:
            require(result["failure"] is not None,"Root-bound failure lacks original failure evidence")
        require(current_raw == materialized_raw and current_binding == materialized_binding,
                "Literal direct-root producer writes both identical original bindings")
        for key in ("source_commit","base_commit","run_id","job_id","attempt"):
            require(current_binding[key] == p[key] and validation[key] == p[key],
                    "Original component/host binding differs "+key)
        require(current_binding["state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT356_AUDIT_ONLY"
                and current_binding["supplier_mode"] == "RESTORE34_CURRENT356_RUN_ONLY_CORRECTED_FULL18_AUDIT"
                and byte_record(current_binding["controller_record"],"parent controller") ==
                    self.spec["audit_producer_native"]["controller"]
                and byte_record(current_binding["scope_record"],"parent scope") ==
                    self.spec["audit_producer_native"]["scope"],
                "Producer selected native component differs")
        require(validation["schema"] == "p196-original18-oldest-audit-resume-current356-input-validation-v1"
                and validation["status"] == "WHOLE356_AUTHENTICATED_CURRENT34_CONTEXT_SELECTED"
                and validation["parent_artifact_id"] == self.spec["nested356"]["artifact"]["id"]
                and validation["context_objects"] == 34 and validation["context_files"] == 89
                and validation["native_original_files"] == 64
                and validation["all_original_members_authenticated"] is True
                and validation["native_acceptance_claimed"] is False,
                "Parent's original356 restoration provenance differs")
        expected_record(validation["whole_current356_record"],files[whole],"validation whole356 join")
        expected_record(validation["original_primary_binding_record"],self.spec["nested356"]["binding_record"],
                        "validation nested binding join")
        require(validation["parent_execution"] == {k:self.spec["nested356"][k]
                for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                "Validation historical356 execution differs")
        if p["native_attempt_record"] is not None:
            attempt,_=original(producer["native_attempt_member"])
            require(attempt["schema"] == producer["attempt_schema"]
                    and attempt["status"] == outcome["native_attempt_status"]
                    and all(attempt[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt"))
                    and attempt["source_compilations"] == attempt["official_same_object_replays"] == 0
                    and attempt["accepted_native_reruns"] == attempt["provider_requests_by_component"] == 0,
                    "Genuine parent native attempt identity/scope differs")
            require((attempt["failure"] is None) == (outcome["terminal_conclusion"] == "success"),
                    "Parent native failure/success qualification differs")
        if p["native_acceptance_record"] is not None:
            acceptance,_=original(producer["native_acceptance_member"])
            require(acceptance["schema"] == producer["acceptance_schema"]
                    and acceptance["status"] == producer["success_status"]
                    and all(acceptance[k] == p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")),
                    "Original successful parent acceptance identity differs")
        self.audit_outcome={"terminal_conclusion":outcome["terminal_conclusion"],
            "host_status":result["status"],"native_attempt_status":outcome["native_attempt_status"],
            "failure":result["failure"],"native_failure":result["native_failure"],
            "component_started":result["component_started"],"component_closed":result["component_closed"],
            "native_admission_imported":False,"parent_objects_installed":0}
        self.read_nested_compact(archive,members[prefix+whole],files[whole])
        self.audit_authenticated=True
        receipt={"schema":"p196-foundation-full93-retained-audit-compact25-validation-v1",
            "status":"VIRTUAL_AUDIT362_AND_LOCAL_COMPACT25_BYTES_AUTHENTICATED",
            **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"parent_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
            "parent_artifact":p["artifact"],"whole_current_record":audit_record,
            "original_primary_binding_record":self.audit_binding_record,
            "original_outcome":self.audit_outcome,"regular_files":p["regular_files"],
            "payload_files":p["payload_files"],"all_outer_payloads_authenticated":True,
            "root_custody_review_record":p["root_custody_review_record"],
            "independent_custody_review_record":p["independent_custody_review_record"],
            "nested356_archive_record":self.spec["nested356"]["artifact"],
            "nested356_binding_record":self.spec["nested356"]["binding_record"],
            "compact_record":self.compact_record,"compact_descriptor":self.spec["nested356"]["compact_descriptor"],
            "whole_audit_disk_copies":0,"whole356_disk_copies":0,"older352_349_extractions":0,"historical_archive_endpoint_requests":0,
            "new_parent_objects_installed":0,"accepted_native_reruns":0,"native_acceptance_claimed":False}
        self.audit_validation_record=new_json(self.out/"receipts/retained-audit-validation.json",receipt,self.out)
        return receipt


    def read_nested_compact(self,outer,whole_info,whole_record):
        n,lim=self.spec["nested356"],self.spec["limits"]
        require(whole_info.file_size == whole_record["bytes"] == n["artifact"]["bytes"],
                "Wrong authenticated virtual356 length")
        with outer.open(whole_info,"r") as stream:
            reader=h.TimedSeekReader(stream,whole_info.file_size,self.remaining)
            with zipfile.ZipFile(reader,"r") as archive:
                members=self.zip_members(archive,lim["nested_zip_entries"],lim["nested_expanded_bytes"])
                prefix=n["output_prefix"];bname=prefix+n["binding_member"]
                require(len(members) == n["regular_files"] and bname in members,
                        "Wrong complete virtual356 member set")
                binding,braw=self.read_member(archive,members[bname],n["binding_record"])
                files=binding["files"]
                require(binding["schema"] == n["binding_schema"]
                        and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                        and binding["source_commit"] == n["source_commit"]
                        and str(binding["run_id"]) == str(n["run_id"]) and str(binding["attempt"]) == "1"
                        and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                        and binding["fallback_upload_paths"] == [] and binding["retained_compact320_verified"] is True
                        and binding["whole_current352_verified"] is True
                        and binding["optional_companion_selected"] is False
                        and type(files) is dict and len(files) == binding["copied_files"] == n["payload_files"],
                        "Changed exact nested356 custody")
                for name,record in files.items():
                    safe_relative(name);complete_record(record,"nested356 "+name)
                require(set(members) == {prefix+name for name in files}|{bname}
                        and all(members[prefix+name].file_size == record["bytes"] for name,record in files.items())
                        and len(braw)+sum(x["bytes"] for x in files.values()) ==
                            sum(info.file_size for info in members.values()),
                        "Complete nested356 directory/binding join differs")
                compact,validation=n["compact_member"],n["validation_member"]
                require(compact in files and validation in files
                        and binding["retained_compact320_record"] == files[compact],
                        "Direct compact320 retention missing")
                expected_record(files[compact],n["compact_record"],"known whole compact320")
                expected_record(files[validation],n["validation_record"],"known native compact25 validation")
                require(files[compact]["bytes"] <= lim["compact_zip_bytes"],"Compact ZIP exceeds finite bound")
                value,vraw=self.read_member(archive,members[prefix+validation],n["validation_record"])
                require(value["schema"] == "p196-original18-six-base-parent-validation-v1"
                        and value["status"] == "EXACT25_PARENT_OBJECTS_AND_FULL60_CONTEXT_RESTORED"
                        and value["compact_carrier"] == n["compact_descriptor"]
                        and value["native_parent"] == self.scope["admitted_parent"]
                        and value["retained_objects"] == 25 and value["retained_context_files"] == 60,
                        "Actual356 historical compact/native25 provenance differs")
                new_bytes(self.out/"parent356/artifact-bindings.original.json",braw,self.out,readonly=True)
                new_bytes(self.out/"parent356/compact25-validation.original.json",vraw,self.out,readonly=True)
                self.compact_record=self.stream_member(archive,members[prefix+compact],files[compact],
                                                       self.out/self.spec["paths"]["compact_zip"])
        # The complete356 container was authenticated as one outer member.
        # Only its binding and compact/validation leaves are read separately; no old archive is copied.
        self.remaining()

    def component_binding(self):
        cfg=self.spec["component"]
        template,_,record=read_json(self.workspace/safe_relative(cfg["inactive_binding_file"]),
                                    self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"unchanged full93 inactive binding")
        binding=dict(template)
        binding.update(state=cfg["binding_state"],supplier_mode=cfg["supplier_mode"],
            source_commit=self.source["source_commit"],base_commit=self.source["base_commit"],
            run_id=self.source["run_id"],job_id=self.job_id,attempt=1,
            workflow_name=self.spec["workflow"]["name"],job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"],
            compact_parent=self.spec["nested356"]["compact_descriptor"],
            whole_compact_carrier_custody=str(self.out/self.spec["paths"]["compact_zip"]))
        self.component.check_binding(binding,self.scope)
        raw=h.json_bytes(binding)
        path=self.out/"receipts/current-component-binding.json"
        new_bytes(path,raw,self.out,readonly=True)
        return binding,raw,path

    def execute_component(self):
        binding,original_raw,binding_path=self.component_binding()
        for relative,record in self.source["source_records"].items():
            current=file_record(self.workspace/safe_relative(relative),record["bytes"],tick=self.remaining)
            expected_record(current,record,"pre-native source "+relative)
        failure=None
        try:
            prepared=self.component.CompactInput(self.scope,binding)
            self.prepared=prepared
            prepared.authenticate().materialize_runtime()
            active=dict(binding)
            active.update(input_root=str(prepared.root),runtime_root=str(prepared.runtime),
                          whole_current_carrier_custody=str(prepared.archive))
            active_raw=h.json_bytes(active)
            new_bytes(self.out/"receipts/materialized-component-binding.json",active_raw,self.out,readonly=True)
            gate=self.component.FoundationFull93(self.scope,self.scope_raw,active,active_raw,prepared)
            self.gate=gate
            self.g.write_new(gate.evidence/"binding.root.original.json",original_raw,True)
            for relative,record in self.source["source_records"].items():
                path=self.workspace/safe_relative(relative)
                protected=self.g.file_record(path,record["bytes"])
                self.g.require_identity(protected,{"bytes":record["bytes"],"sha256":record["sha256"]},
                                        "protected full93 source "+relative)
                gate.protected_inputs[str(path)]=protected
            gate.protected_inputs[str(binding_path)]=self.g.file_record(binding_path,len(original_raw))
            materialized=self.out/"receipts/materialized-component-binding.json"
            gate.protected_inputs[str(materialized)]=self.g.file_record(materialized,len(active_raw))
            # CompactInput remains the native carrier. Protect the sole current outer separately.
            outer=self.out/self.spec["paths"]["archive"]
            protected=self.g.file_record(outer,self.spec["current372"]["artifact"]["bytes"])
            self.g.require_identity(protected,self.spec["current372"]["artifact"],"protected sole current372 primary")
            gate.protected_inputs[str(outer)]=protected
            self.component_started=True
            self.status="RUNNING_FOUNDATION_FULL24_THEN_FULL69"
            gate.run()
        except BaseException as error:
            failure=failure_record(error)
            if self.gate is None and self.prepared is not None:
                self.g.write_json(self.prepared.root/"component-preparation-failure.json",{
                    "schema":"p196-foundation-full93-local-preparation-failure-v1",
                    "status":"FAILED_BEFORE_NATIVE","failure":failure,
                    "native_processes":0,"provider_requests_by_component":0})
        finally:
            if self.gate is not None:
                try:
                    self.gate.close_receipt(failure)
                    self.component_closed=True
                except BaseException as error:
                    if failure is None:
                        failure=failure_record(error)
        self.native_failure=failure
        require(failure is None and self.gate is not None and not self.gate.export_errors,
                "Full93 native scope incomplete; every present original remains retained")
        self.status=self.gate.status

    def run(self):
        require_bound(self.spec)
        token=os.environ.get("GH_TOKEN","")
        require(token,"Sole new372 primary intake requires authorized read token")
        self.current_job(token)
        path=self.acquire(token)
        self.authenticate_parent(path)
        self.execute_component()

    def close(self,failure):
        return new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-foundation-full93-recovery372-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_FULL_FOUNDATION_FULL93_ACCEPTANCE",
            **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current372_record":self.archive_record,
            "current372_complete_byte_authority_validated":self.current372_authenticated,
            "current372_binding_record":self.current372_binding_record,
            "current372_validation_record":self.current372_validation_record,
            "original_failed372_outcome":self.current372_outcome,
            "retained_full34_record":self.full34_record,"whole369_disk_copies":0,
            "parent_complete_byte_authority_validated":self.parent_authenticated,
            "original_parent_outcome":self.original_outcome,
            "original_parent_binding_record":self.parent_binding_record,
            "retained_compact320_record":self.compact_record,
            "current_parent_validation":self.parent_validation_record,
            "retained_failed366_record":self.failed366_record,"retained_failed366_binding_record":self.failed366_binding_record,
            "retained_failed366_authenticated":self.failed366_authenticated,
            "retained_failed366_validation":self.failed366_validation_record,
            "original_failed366_outcome":self.failed366_outcome,"whole366_disk_copies":0,
            "retained_audit_record":self.audit_record,"retained_audit_binding_record":self.audit_binding_record,
            "retained_audit_authenticated":self.audit_authenticated,"retained_audit_validation":self.audit_validation_record,
            "original_retained_audit_outcome":self.audit_outcome,"whole_audit_disk_copies":0,
            "native_scope":self.spec["counts"],"native_group_caps":self.spec["native_group_caps"],
            "native_prior_debits":self.spec["native_prior_debits"],"accepted_native_reruns":0,
            "new_parent_objects_installed":0,"historical_archive_endpoint_requests":0,
            "whole356_disk_copies":0,"older352_349_extractions":0,
            "provider_requests_by_component":0,"canonical_ledger_written":False,
            "elapsed_seconds":time.monotonic()-self.started},self.out)


def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from all native raw frames."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-foundation-full93-post-full34-recovery-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "FOUNDATION93_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8900000000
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
              "status": "ALL_TWO_ORIGINAL_BINDINGS_EXPORTED" if len(files) == 2 and not errors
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
    """Retain one whole current primary, exact compact320, and all current full93 originals."""
    started=time.monotonic()
    tmp=root_directory(os.environ["RUNNER_TEMP"]);out=tmp/spec["paths"]["output_directory"]
    if not out.exists():
        require(not out.is_symlink(),"Redirected output root")
        out.mkdir(mode=0o700)
    root_directory(str(out))
    require(not (out/spec["paths"]["binding"]).exists() and not (out/spec["paths"]["binding"]).is_symlink(),
            "Collection is single-use")
    files,unverified,errors,counts={},{},[],None
    relocated,fallback={"input":False,"child":False},[]
    def remaining():
        require(time.monotonic()-started < spec["limits"]["collection_wall_seconds"],"Collection deadline")
    try:
        events=sorted((out/"receipts").glob("request-event-*.json"))
        require(len(events) <= 64,"Unbounded request event count")
        if events:
            observed,_,_=read_json(events[-1],256*1024)
            names=("current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers")
            require(observed["schema"] == "p196-foundation-full93-recovery372-request-event-v1"
                    and observed["source_commit"] == os.environ.get("GITHUB_SHA")
                    and str(observed["run_id"]) == os.environ.get("GITHUB_RUN_ID") and observed["attempt"] == 1
                    and all(type(observed[k]) is int and observed[k] in (0,1) for k in names)
                    and observed["parent_storage_transfers"] <= observed["parent_archive_endpoint_requests"],
                    "Wrong measured current request counters")
            counts={k:observed[k] for k in names}
    except BaseException as error:
        errors.append({"phase":"small-request-counter",**failure_record(error)})
    try:
        exported=export_original_component_bindings(spec,out)
        if exported["export_errors"]:
            errors.append({"phase":"original-component-bindings-export","errors":exported["export_errors"]})
    except BaseException as error:
        errors.append({"phase":"original-component-bindings-export",**failure_record(error)})
    for kind,current,selected in (("input","materialized_input_directory","materialized_input_output"),
                                  ("child","child_work_directory","child_directory")):
        path,target=tmp/spec["paths"][current],out/spec["paths"][selected]
        if path.exists() or path.is_symlink():
            try:
                root_directory(str(path))
                require(not target.exists() and not target.is_symlink() and path.stat().st_dev == out.stat().st_dev,
                        "Unsafe custody relocation")
                os.rename(path,target);relocated[kind]=True
            except BaseException as error:
                fallback.append(str(path));errors.append({"phase":kind+"-relocation",**failure_record(error)})
    total=0
    try:
        for directory,dirs,names in os.walk(out,followlinks=False):
            remaining()
            for name in dirs:
                path=Path(directory)/name
                require(path.is_dir() and not path.is_symlink(),"Redirected evidence directory")
            for name in sorted(names):
                remaining()
                path=Path(directory)/name;member=path.relative_to(out).as_posix();safe_relative(member)
                require(member != spec["paths"]["binding"] and len(files)+len(unverified) < spec["limits"]["collection_file_limit"],
                        "Wrong binding presence or bounded file count")
                if member in (spec["paths"]["archive"],spec["paths"]["partial"]):
                    maximum=spec["limits"]["parent_max_archive_bytes"]
                elif member == spec["paths"]["compact_zip"]:
                    maximum=spec["limits"]["compact_zip_bytes"]
                else:
                    maximum=spec["limits"]["nonarchive_bytes"]
                try:
                    record=file_record(path,maximum,tick=remaining);total+=record["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"],"Finite current custody byte cap exceeded")
                    files[member]=record
                except BaseException as error:
                    unverified[member]={"classification":"UNVERIFIED_DIAGNOSTIC_BYTES","observed_bytes":path.lstat().st_size,
                                        "retained_in_output":True,"error":failure_record(error)}
    except BaseException as error:
        errors.append({"phase":"whole-output-inventory",**failure_record(error)})
    art=spec["current372"]["artifact"];verified=False
    if spec["paths"]["archive"] in files:
        record=files[spec["paths"]["archive"]]
        verified=record["bytes"] == art["bytes"] and record["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase":"whole-current-identity","message":"Wrong complete versus partial custody"})
    compact=files.get(spec["paths"]["compact_zip"])
    compact_verified=compact == spec["nested356"]["compact_record"]
    if compact is not None and not compact_verified:
        errors.append({"phase":"retained-compact320","message":"Wrong exact local compact ZIP"})
    result={"schema":"p196-foundation-full93-recovery372-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"request_counts":counts,"request_counts_known":counts is not None,
        "current372_parent_artifact":art,
        "retained_full34_artifact":spec["parent"]["artifact"],
        "retained_full34_member_in_current372":spec["current372"]["whole_full34_member"],
        "whole369_disk_copies":0,"old_full93_native_stages":0,
        "observed_retained_full34_validation":files.get("receipts/retained-full34-validation.json"),
        "retained_failed366_artifact":spec["failed366"]["artifact"],"whole366_disk_copies":0,
        "retained_failed366_member_in_full34":spec["producer"]["whole_current366_member"],
        "observed_retained_failed366_validation":files.get("receipts/retained-failed366-validation.json"),
        "retained_audit_artifact":spec["retained_audit"]["artifact"],"whole_audit_disk_copies":0,
        "retained_audit_member_in_failed366":spec["failed366"]["nested_audit_member"],
        "observed_retained_audit_validation":files.get("receipts/retained-audit-validation.json"),
        "whole_current372_member":spec["paths"]["archive"] if verified else None,
        "whole_current372_verified":verified,
        "retained_compact320_member":spec["paths"]["compact_zip"] if compact_verified else None,
        "retained_compact320_record":compact,"retained_compact320_verified":compact_verified,
        "observed_parent_validation":files.get("receipts/current372-parent-validation.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_full93_acceptance":files.get("child/evidence/"+spec["output_raw_contract"]["acceptance_file"]),
        "observed_original_component_bindings_export":files.get(spec["host_binding_export"]["receipt"]),
        "accepted_native_reruns":0,"new_parent_objects_installed":0,
        "historical_archive_endpoint_requests":0,"whole356_disk_copies":0,"older352_349_extractions":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record=new_json(out/spec["paths"]["binding"],result,out)
    print("FOUNDATION93_RECOVERY372_CUSTODY "+json.dumps({"status":result["status"],"binding_record":record,
        "files":len(files),"unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current372_verified":verified,"retained_compact320_verified":compact_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,"native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial current custody; all available originals remain uploaded")

def main():
    spec,raw=load_spec();args=sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec);return 0
    workspace,tmp,source,component,scope,scope_raw=source_preflight(spec,raw)
    if args == ["preflight"]:
        print("FOUNDATION93_RECOVERY372_SOURCE "+json.dumps({"status":source["status"],
            "source_commit":source["source_commit"],"selected_files":len(source["source_records"]),
            "source_compiles":2,"object_replays":2,"full_audits":2,"explicit_arguments":93,
            "provider_requests":0},sort_keys=True),flush=True)
        return 0
    host=Foundation93Host(spec,raw,workspace,tmp,source,component,scope,scope_raw)
    failure=None
    try:
        host.run()
    except BaseException as error:
        failure=failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("FOUNDATION93_RECOVERY372_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Full93 host failed; whole parent and original streams retained")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
