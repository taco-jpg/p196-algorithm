#!/usr/bin/env python3
"""One genuine356 primary; direct context/R95 restoration and only the corrected full18 audit."""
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
SPEC_GIT = "a9e8247264858468b771513e954f2660f15f9950"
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
            and spec["schema"] == "p196-original18-oldest-audit-retained356-host-spec-v1"
            and spec["repository"] == "taco-jpg/p196-algorithm","Wrong exact audit-only host spec")
    require(spec["counts"] == {"original_context_objects":34,"original_context_files":89,
            "original_native_files":64,"input_authority_files":3,"input_files":156,
            "source_compiles":0,"object_replays":0,"full_audits":1,"full_endpoints":1,
            "explicit_arguments":18,"native_stages":1,"compiler_observations":2,
            "historical_archive_requests":0,"whole_current_archives_retained":1,
            "older_archive_extractions":0,"older_snapshot_copies":0},"Wrong audit-only scope")
    require(spec["parent"]["artifact"] == {"id":17969286790,"bytes":5356322182,
            "sha256":"d704058478c6534de4b121e0158fc533d6218eedd1dffeee92026ed98ccca7ce"}
            and spec["parent"]["binding_record"] == {"bytes":608115,
            "computed_git_blob":"62c0a08065e348f6f08c83a80b6031b38cd1e036",
            "sha256":"cd2c740e55caa14d69900a32fa60851ab718a44360307b3103c3ad98c47bed20"}
            and spec["parent"]["regular_files"] == 1756 and spec["parent"]["payload_files"] == 1755
            and spec["parent"]["output_prefix"] == "p196-original18-remaining3-retained352-evidence/"
            and spec["parent"]["context_prefix"] == "child/context/"
            and spec["parent"]["native_prefix"] == "child/evidence/"
            and spec["parent"]["runtime_zip_member"] == "input/runtime-cache/exact-r95.zip",
            "Wrong sole current356 or exact selected roots")
    require(spec["runtime"]["regular_file_count"] == 4672
            and spec["runtime"]["manifest_sha256"] == "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
            and spec["runtime"]["zip_sha256"] == "5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"
            and spec["runtime"]["current_runtime_provider_requests"] == 0,"Wrong carried R95 context")
    require(spec["native_group_caps"] == {"wall_seconds":1200,"cpu_seconds":1200}
            and spec["native_prior_debits"] == {"wall_seconds":1000,"cpu_seconds":894}
            and spec["native_limits"]["virtual_memory_bytes"] == 8589934592
            and spec["native_limits"]["per_audit_wall_seconds"] == 60
            and spec["native_limits"]["cleanup_wall_seconds"] == 3
            and spec["native_limits"]["threads"] == 1,"No native cap reset/enlargement")
    require(spec["limits"]["parent_max_archive_bytes"] == 10737418240
            and spec["limits"]["parent_expanded_bytes"] == 10737418240
            and spec["limits"]["collection_total_bytes"] == 12884901888,
            "Current5.356GB primary requires explicit finite10/12GiB custody")
    return spec,raw

def require_bound(spec):
    require(spec["state"] == "ROOT_BOUND_COMPLETE_CURRENT356_AUDIT_ONLY_SOURCE"
            and spec["component"]["authority_bound"] is True,"Inactive source; prefix authority unbound")
    p=spec["parent"]
    require(p["source_commit"] == "6e03a9fe4ce0df4ab5305b6d099558fea7a935a1"
            and p["run_id"] == 52091623705 and p["job_id"] == 161071555573 and p["attempt"] == 1
            and type(p["base_commit"]) is str and re.fullmatch("[0-9a-f]{40}",p["base_commit"]),
            "Wrong original356 execution")
    for key in ("root_admission_record","independent_review_record"):
        complete_record(p[key],key)
    require(type(p["context_records"]) is dict and len(p["context_records"]) == 89
            and len([x for x in p["context_records"] if x.endswith(".olean")]) == 34
            and type(p["native_original_records"]) is dict and len(p["native_original_records"]) == 64,
            "Complete genuine89/64 byte sets required")
    for name,record in {**p["context_records"],**p["native_original_records"]}.items():
        safe_relative(name);complete_record(record,name)
    for name in ("controller","scope","inactive_binding"):
        complete_record(spec["component"][name],name)
    require(spec["component"]["module_file"] == "original18_oldest_audit_resume.py"
            and spec["component"]["class"] == "Original18OldestAuditResume"
            and spec["component"]["binding_state"] == "ROOT_BOUND_AUTHENTICATED_CURRENT356_AUDIT_ONLY"
            and spec["component"]["supplier_mode"] == "RESTORE34_CURRENT356_RUN_ONLY_CORRECTED_FULL18_AUDIT",
            "Wrong fixed audit-only native interface")
    require(spec["corrected_audit"] == {"bytes":25247,
            "computed_git_blob":"6ddfbd6fa6c44aaef4e22f26887d9a8a6e1237ea",
            "sha256":"64ef5b7d14c2a88842d87f6343349b35780573712824ddd4d7edde6718fd7625"},
            "Only exact two-namespace audit correction selected")

def source_preflight(spec,raw):
    require_bound(spec)
    workspace,tmp=root_directory(os.environ["GITHUB_WORKSPACE"]),root_directory(os.environ["RUNNER_TEMP"])
    w=spec["workflow"]
    require(HERE == workspace/safe_relative(w["packet_directory"]),"Wrong exact host directory")
    source=h.current_environment(spec)
    activation,_,arec=read_json(workspace/w["activation_path"],65536)
    fields={"schema","state","repository","branch","workflow_name","job_key","job_name","workflow_path",
            "workflow_git_blob","spec_git_blob","controller_git_blob","parent_artifact_id","base_commit",
            "root_host_review","fresh_carrier_clearance"}
    require(set(activation) == fields
            and activation["schema"] == "p196-original18-oldest-audit-retained356-activation-v1"
            and activation["state"] == "ROOT_BOUND_ONE_CURRENT356_FOR_ONLY_OLDEST_AUDIT","Inactive current activation")
    for field in ("base_commit","root_host_review","fresh_carrier_clearance"):
        require(type(activation[field]) is str and re.fullmatch("[0-9a-f]{40}",activation[field]),
                "Current base/review/sole intake clearance unbound")
    expected={"repository":spec["repository"],"branch":spec["branch"],"workflow_name":w["name"],
              "job_key":w["job_key"],"job_name":w["job_name"],"workflow_path":w["active_path"],
              "spec_git_blob":SPEC_GIT,"parent_artifact_id":spec["parent"]["artifact"]["id"]}
    require(all(activation[k] == v for k,v in expected.items()),"Wrong selected current activation")
    own,own_raw=file_record(HERE/"oldest_audit_host.py",256*1024,True)
    require(own["computed_git_blob"] == activation["controller_git_blob"],"Wrong current controller")
    ast.parse(own_raw.decode("utf-8"),filename="oldest_audit_host.py")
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
    for path,record in records.items():
        expected_record(identity(h.git(workspace,["show",activation["base_commit"]+":"+path])),record,
                        "selected clean-base source "+path)
    directory=workspace/safe_relative(spec["component"]["directory"])
    component=verified_module(directory/spec["component"]["module_file"],spec["component"]["controller"],
                              "current356_oldest_audit_component")
    scope,scope_raw=component.load_spec()
    expected_record(identity(scope_raw),spec["component"]["scope"],"unchanged audit-only scope")
    require(scope["runtime"] == spec["runtime"] and scope["limits"] == spec["native_limits"]
            and scope["counts"] == spec["component"]["native_counts"],"Wrong exact native/resource scope")
    require(scope["paths"]["work_directory"] == spec["paths"]["child_work_directory"],"Wrong native work directory")
    require(scope["native_group_caps"] == spec["native_group_caps"]
            and scope["prior_native_costs"] == spec["native_prior_debits"]
            and scope["input_contract"]["total_files"] == 156
            and scope["input_contract"]["runtime_zip_files"] == 0
            and {k:byte_record(v,k) for k,v in scope["original_context_projection"].items()} == spec["parent"]["context_records"]
            and {r["member"]:byte_record(r["record"],r["member"]) for r in scope["original_files"]}
                == spec["parent"]["native_original_records"],"Direct parent byte/input/budget contract differs")
    require(scope["original356"]["execution"] == {k:spec["parent"][k] for k in ("source_commit","base_commit","run_id","job_id","attempt")}
            and scope["original356"]["artifact_id"] == spec["parent"]["artifact"]["id"]
            and scope["original356"]["archive_record"] == {k:spec["parent"]["artifact"][k] for k in ("bytes","sha256")}
            and (scope["original356"]["root_admission_record"] is None or byte_record(scope["original356"]["root_admission_record"],"native Root admission") == spec["parent"]["root_admission_record"])
            and (scope["original356"]["independent_review_record"] is None or byte_record(scope["original356"]["independent_review_record"],"native independent review") == spec["parent"]["independent_review_record"]),
            "Native and host original356 authority differ")
    runtime_helper=verified_module(workspace/safe_relative(spec["runtime_helper"]["path"]),
                                   projected(spec["runtime_helper"]),"unchanged_r95_local_extractor")
    source.update(base_commit=activation["base_commit"],root_host_review=activation["root_host_review"],
                  fresh_carrier_clearance=activation["fresh_carrier_clearance"],
                  schema="p196-original18-oldest-audit-retained356-source-gate-v1",
                  status="EXACT_SOURCE_GATE_PASSED",source_records=records,changed_paths=changed,
                  activation_record=arec,provider_requests_before_source_gate=0)
    return workspace,tmp,source,component,scope,scope_raw,runtime_helper

class OldestAuditHost(h.RemainingFourHost):
    def __init__(self,spec,raw,workspace,tmp,source,component,scope,scope_raw,runtime_helper):
        self.spec,self.raw,self.workspace,self.tmp,self.source=spec,raw,workspace,tmp,source
        self.component,self.scope,self.scope_raw,self.g=component,scope,scope_raw,component.g
        self.runtime_helper=runtime_helper
        self.started,self.event_number,self.job_id=time.monotonic(),0,None
        self.counts={"current_job_metadata_requests":0,"parent_archive_endpoint_requests":0,"parent_storage_transfers":0}
        self.archive_record,self.runtime_record,self.parent_binding_record=None,None,None
        self.parent_authenticated,self.component_started,self.component_closed=False,False,False
        self.gate,self.native_failure,self.runtime_receipt=None,None,None
        self.input_records,self.context_records,self.original_records={},{},{}
        self.parent_validation_record,self.original_outcome=None,None
        self.status="STARTED_NO_OLDEST_AUDIT_ACCEPTANCE"
        self.out=tmp/spec["paths"]["output_directory"]
        require(not self.out.exists() and not self.out.is_symlink(),"Owned output already exists")
        self.out.mkdir(mode=0o700)
        for name in ("original","retained","metadata","receipts","source","selected-input","parent356"):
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
            **self.source,"schema":"p196-original18-oldest-audit-retained356-request-event-v1",
            "event":self.event_number,"state":state,**self.counts,"historical_archive_endpoint_requests":0,**extra},self.out)

    def authenticate_current356(self,path):
        p,lim=self.spec["parent"],self.spec["limits"]
        expected_counts={"current_job_metadata_requests":1,"parent_archive_endpoint_requests":1,"parent_storage_transfers":1}
        require(self.counts == expected_counts and self.archive_record["bytes"] == p["artifact"]["bytes"]
                and self.archive_record["sha256"] == p["artifact"]["sha256"],"Whole current356 must authenticate first")
        prefix=p["output_prefix"];stage_root=self.out/"selected-input"
        with zipfile.ZipFile(path,"r") as archive:
            members=self.zip_members(archive,lim["parent_zip_entries"],lim["parent_expanded_bytes"])
            bname=prefix+"artifact-bindings.json"
            require(len(members) == p["regular_files"] == p["payload_files"]+1 and bname in members,
                    "Wrong exact current356 regular inventory")
            binding,braw=self.read_member(archive,members[bname],p["binding_record"])
            require(binding["schema"] == "p196-original18-remaining3-retained352-complete-custody-v1"
                    and binding["status"] == "COMPLETE_OUTPUT_INVENTORY"
                    and binding["source_commit"] == p["source_commit"]
                    and str(binding["run_id"]) == str(p["run_id"]) and str(binding["attempt"]) == "1"
                    and binding["request_counts_known"] is True and binding["request_counts"] == expected_counts
                    and binding["custody_errors"] == [] and binding["unverified_diagnostic_files"] == {}
                    and binding["fallback_upload_paths"] == [] and binding["whole_current352_verified"] is True
                    and binding["retained_compact320_verified"] is True
                    and binding["selected_scope"] == self.spec["producer"]["native_scope"]
                    and binding["optional_companion_selected"] is False
                    and binding["collector_provider_requests"] == binding["collector_native_processes"] == 0
                    and binding["native_acceptance_claimed_by_collector"] is False,
                    "Incomplete or changed original356 custody")
            files=binding["files"]
            require(type(files) is dict and len(files) == binding["copied_files"] == p["payload_files"],
                    "Wrong original356 payload count")
            for name,record in files.items():
                safe_relative(name);complete_record(record,"original356 "+name)
            require(set(members) == {prefix+name for name in files}|{bname},"Current356 member/binding bijection differs")
            expanded=len(braw)+sum(x["bytes"] for x in files.values())
            require(expanded == sum(x.file_size for x in members.values()) and expanded <= lim["parent_expanded_bytes"],
                    "Current356 expanded bytes exceed finite bound")
            context_names={name[len(p["context_prefix"]):]:record for name,record in files.items()
                           if name.startswith(p["context_prefix"])}
            require(context_names == p["context_records"] and len(context_names) == 89,
                    "Complete genuine34/89 context differs or was truncated")
            selected={}
            for relative,record in p["context_records"].items():
                selected[p["context_prefix"]+relative]=("context/"+relative,record)
            for relative,record in p["native_original_records"].items():
                name=p["native_prefix"]+relative
                require(name in files,"Missing genuine current356 native original")
                expected_record(files[name],record,"original356 native "+relative)
                selected[name]=("originals/"+relative,record)
            require(len(selected) == 153,"Wrong exact89+64 selection")
            runtime_name=p["runtime_zip_member"]
            require(runtime_name in files and binding["exact_runtime_zip_retained"] == files[runtime_name]
                    and files[runtime_name]["sha256"] == self.spec["runtime"]["zip_sha256"]
                    and 0 < files[runtime_name]["bytes"] <= self.spec["runtime"]["zip_max_bytes"],
                    "Wrong directly carried R95 ZIP")
            metadata=self.spec["producer"]["selected_metadata_members"]
            require(len(metadata) == len(set(metadata)) and all(name in files for name in metadata),
                    "Required original356 host controls absent")
            require(not set(metadata)&set(selected) and runtime_name not in selected,"Overlapping selected roles")
            for name,record in self.spec["producer"]["original_component_binding_records"].items():
                require(name in metadata,"Original356 binding must be retained separately")
                expected_record(files[name],record,"genuine original356 host binding "+name)
            total_selected=sum(files[name]["bytes"] for name in selected)+sum(files[name]["bytes"] for name in metadata)+len(braw)
            require(total_selected <= lim["selected_current_bytes"],"Current selection exceeds finite byte bound")
            new_bytes(self.out/"parent356/artifact-bindings.original.json",braw,self.out,readonly=True)
            for name in sorted(files,key=lambda x:members[prefix+x].header_offset):
                require(members[prefix+name].file_size == files[name]["bytes"],"Original356 member length differs")
                destination=None
                if name in selected:
                    destination=stage_root/safe_relative(selected[name][0])
                elif name == runtime_name:
                    destination=self.out/self.spec["paths"]["runtime_zip"]
                elif name in metadata:
                    destination=self.out/"parent356"/safe_relative(name)
                self.stream_member(archive,members[prefix+name],files[name],destination)
            self.runtime_record,self.parent_binding_record=files[runtime_name],identity(braw)
            self.context_records,self.original_records=dict(context_names),dict(p["native_original_records"])
            self.input_records={local:record for local,record in selected.values()}
            def original(relative):
                value,raw,record=read_json(self.out/"parent356"/safe_relative(relative),lim["small_json_bytes"])
                expected_record(record,files[relative],"complete host original "+relative)
                return value
            source=original("receipts/source-preflight.json")
            result=original("receipts/host-result.json")
            job=original("receipts/current-job-binding.json")
            require(source["schema"] == "p196-original18-remaining3-retained352-source-gate-v1"
                    and source["status"] == "EXACT_SOURCE_GATE_PASSED"
                    and result["schema"] == "p196-original18-remaining3-retained352-host-result-v1"
                    and result["status"] == "FAILED_NO_FULL_THREE_MODULE_ACCEPTANCE"
                    and result["failure"] is not None and result["native_failure"] is not None
                    and result["component_started"] is True and result["component_closed"] is True,
                    "Genuine failed current356 outcome differs")
            for key in ("source_commit","base_commit","run_id","attempt"):
                require(source[key] == result[key] == p[key],"Original356 execution differs "+key)
            require(result["job_id"] == job["job_id"] == p["job_id"]
                    and job["source_commit"] == p["source_commit"] and job["run_id"] == p["run_id"]
                    and job["attempt"] == 1 and result["request_counts"] == expected_counts,
                    "Genuine original356 job/request binding differs")
            require(result["current352_complete_byte_authority_validated"] is True
                    and result["whole349_duplicate_extractions"] == result["historical_archive_endpoint_requests"] == 0
                    and result["native_scope"] == self.spec["producer"]["native_scope"]
                    and result["native_prior_debits"] == self.spec["producer"]["native_prior_debits"]
                    and result["canonical_ledger_written"] is False and result["provider_requests_by_component"] == 0,
                    "Original356 producer controls differ")
            require(source["source_records"] == self.spec["producer"]["source_records"],
                    "Original356 complete producer source closure differs")
            for relative,record in self.spec["producer"]["source_records"].items():
                name="source/"+relative
                require(name in files,"Missing original356 source")
                expected_record(files[name],record,"literal original356 source "+relative)
            require(binding["observed_remaining3_acceptance"] is None
                    and "child/evidence/original18-remaining3-acceptance.json" not in files,
                    "Failed batch acquired invented full acceptance")
            expected_record(binding["observed_attempt"],p["native_original_records"]["attempt-result.json"],
                            "genuine current356 attempt pointer")
            expected_record(binding["observed_parent_validation"],
                            p["native_original_records"]["accepted31-prefix352-validation.json"],
                            "genuine parent31 validation pointer")
            failed,failed_raw,failed_record=read_json(stage_root/"originals/stage-results/09-audit.json",
                                                      lim["small_json_bytes"])
            expected_record(failed_record,p["native_original_records"]["stage-results/09-audit.json"],
                            "exact genuine failed stage09")
            require(failed["status"] == "FAILED" and failed["context_after"] is None and failed["process"] is None,
                    "Failed stage09 NULL fields must remain literal")
            self.original_outcome={"status":result["status"],"failure":result["failure"],
                "native_failure":result["native_failure"],"component_started":True,"component_closed":True,
                "oldest_source_compile_and_same_object_replay_preserved":True,
                "oldest_full18_audit_admitted":False,"remaining3_full_batch_admitted":False}
            self.parent_authenticated=True
            receipt={"schema":"p196-original18-oldest-audit-resume-current356-input-validation-v1",
                "status":"WHOLE356_AUTHENTICATED_CURRENT34_CONTEXT_SELECTED",
                **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
                "job_id":self.job_id,
                "parent_execution":{k:p[k] for k in ("source_commit","base_commit","run_id","job_id","attempt")},
                "parent_artifact_id":p["artifact"]["id"],
                "parent_archive_record":{k:p["artifact"][k] for k in ("bytes","sha256")},
                "original_context_projection":{k:native_record(v) for k,v in self.context_records.items()},
                "original_member_records":{k:native_record(v) for k,v in self.original_records.items()},
                "exact_runtime_zip_record":native_record(self.runtime_record),
                "all_original_members_authenticated":True,
                "failed_stage09_context_after_is_null":True,"failed_stage09_process_is_null":True,
                "provider_requests_by_native_component":0,
                "artifact":p["artifact"],"whole_current356_record":self.archive_record,
                "original_primary_binding_record":self.parent_binding_record,
                "regular_files":len(members),"payload_files":len(files),"expanded_bytes":expanded,
                "context_records":self.context_records,"context_files":89,"context_objects":34,
                "native_original_records":self.original_records,"native_original_files":64,
                "runtime_zip_record":self.runtime_record,"runtime_member":runtime_name,
                "root_admission_record":native_record(p["root_admission_record"]),
                "independent_review_record":native_record(p["independent_review_record"]),
                "original_outcome":self.original_outcome,"old_source_compiles":0,"old_object_replays":0,
                "historical_archive_endpoint_requests":0,"older_archive_extractions":0,
                "full_historical_snapshot_copies":0,"native_acceptance_claimed":False}
            self.parent_validation_record=new_json(self.out/"receipts/current356-parent-validation.json",receipt,self.out)
            new_bytes(stage_root/"authority/host-parent-validation.json",h.json_bytes(receipt),self.out,readonly=True)
            self.input_records["authority/host-parent-validation.json"]=self.parent_validation_record
            for role,key,relative in (("root","root_admission_record","authority/root-admission.json"),
                                      ("peer","independent_review_record","authority/independent-review.json")):
                source_path=self.workspace/safe_relative(p[role+"_admission_file"])
                record,body=file_record(source_path,p[key]["bytes"],True,tick=self.remaining)
                expected_record(record,p[key],"genuine original356 "+role+" authority")
                new_bytes(stage_root/safe_relative(relative),body,self.out,readonly=True)
                self.input_records[relative]=record
            actual=set()
            for directory,dirs,names in os.walk(stage_root,followlinks=False):
                for name in [*dirs,*names]:
                    item=Path(directory)/name
                    require(not item.is_symlink() and (item.is_file() or item.is_dir()),"Unsafe selected input")
                    if item.is_file():
                        actual.add(item.relative_to(stage_root).as_posix())
            require(actual == set(self.input_records) and len(actual) == 156,"Incomplete direct89+64+3 input")
            final=self.tmp/self.spec["paths"]["materialized_input_directory"]
            require(not final.exists() and not final.is_symlink() and stage_root.stat().st_dev == final.parent.stat().st_dev,
                    "Unsafe selected-input relocation")
            os.rename(stage_root,final)
            self.input_root=root_directory(str(final))
            return receipt

    def materialize_runtime(self):
        require(self.parent_authenticated and self.runtime_record is not None,"No authenticated current runtime")
        target=self.out/self.spec["paths"]["runtime_zip"]
        record=file_record(target,self.runtime_record["bytes"],tick=self.remaining)
        expected_record(record,self.runtime_record,"direct current356 R95 cache")
        helper=object.__new__(self.runtime_helper.RuntimeBootstrap)
        helper.spec={"runtime":self.spec["runtime"],"limits":self.spec["runtime_preparation_limits"]}
        helper.runtime=self.tmp/self.spec["paths"]["runtime_directory"]
        helper.scope,helper.g=self.scope,self.g
        helper.archive_record=record
        helper.out=self.out/"runtime-preparation"
        require(not helper.out.exists() and not helper.out.is_symlink(),"Existing runtime preparation")
        helper.out.mkdir(mode=0o700)
        helper.counts={"runtime_archive_endpoint_request_attempts":0}
        helper.remaining=self.remaining
        helper.event=lambda state,**fields: None
        helper.extract_runtime(target)
        self.runtime_root,self.runtime_receipt=helper.runtime,helper.runtime_receipt

    def component_binding(self):
        cfg=self.spec["component"]
        template,raw,record=read_json(self.workspace/safe_relative(cfg["inactive_binding_file"]),
                                     self.spec["limits"]["small_json_bytes"])
        expected_record(record,cfg["inactive_binding"],"unchanged audit-only inactive binding")
        binding=dict(template)
        binding.update(state=cfg["binding_state"],supplier_mode=cfg["supplier_mode"],
            source_commit=self.source["source_commit"],base_commit=self.source["base_commit"],
            run_id=self.source["run_id"],job_id=self.job_id,attempt=1,
            workflow_name=self.spec["workflow"]["name"],job_name=self.spec["workflow"]["job_key"],
            root_input_review=self.source["root_host_review"],
            parent_authority_status="ROOT_AND_PEER_VALIDATED_TWO_PREFIX_MODULES_AND_OLDEST_COMPILE_REPLAY_AUDIT_PENDING",
            parent_root_admission_record=native_record(self.spec["parent"]["root_admission_record"]),
            parent_independent_review_record=native_record(self.spec["parent"]["independent_review_record"]),
            host_parent_validation_record=native_record(self.parent_validation_record),
            input_root=str(self.input_root),runtime_root=str(self.runtime_root),
            whole_current_carrier_custody=str(self.out/self.spec["paths"]["archive"]))
        self.component.check_binding(binding,self.scope)
        raw=h.json_bytes(binding)
        root_path=self.out/"receipts/current-component-binding.json"
        new_bytes(root_path,raw,self.out,readonly=True)
        # Direct roots require no post-creation substitution. Preserve both actual complete originals.
        new_bytes(self.out/"receipts/materialized-component-binding.json",raw,self.out,readonly=True)
        return binding,raw,root_path

    def execute_component(self):
        self.materialize_runtime()
        binding,raw,binding_path=self.component_binding()
        for relative,record in self.source["source_records"].items():
            current=file_record(self.workspace/safe_relative(relative),record["bytes"],tick=self.remaining)
            expected_record(current,record,"pre-audit source "+relative)
        gate=self.component.Original18OldestAuditResume(self.scope,self.scope_raw,binding,raw)
        self.gate=gate
        for relative,record in self.source["source_records"].items():
            path=self.workspace/safe_relative(relative)
            protected=self.g.file_record(path,record["bytes"])
            self.g.require_identity(protected,{"bytes":record["bytes"],"sha256":record["sha256"]},
                                    "protected current source "+relative)
            gate.protected_inputs[str(path)]=protected
        gate.protected_inputs[str(binding_path)]=self.g.file_record(binding_path,len(raw))
        self.component_started=True
        self.status="RUNNING_ONLY_CORRECTED_OLDEST_FULL18_AUDIT"
        failure=None
        try:
            gate.run()
        except BaseException as error:
            failure=failure_record(error)
        finally:
            try:
                gate.close_receipt(failure)
                self.component_closed=True
            except BaseException as error:
                if failure is None:
                    failure=failure_record(error)
        self.native_failure=failure
        require(failure is None and not gate.export_errors,"Oldest full18 audit failed; originals retained")
        self.status=gate.status

    def run(self):
        require_bound(self.spec)
        token=os.environ.get("GH_TOKEN","")
        require(token,"Sole current356 intake requires authorized read token")
        self.current_job(token)
        path=self.acquire(token)
        self.authenticate_current356(path)
        self.execute_component()

    def close(self,failure):
        return new_json(self.out/"receipts/host-result.json",{
            "schema":"p196-original18-oldest-audit-retained356-host-result-v1",
            "status":self.status if failure is None else "FAILED_NO_OLDEST_FULL18_AUDIT_ACCEPTANCE",
            **{k:self.source[k] for k in ("source_commit","base_commit","run_id","attempt")},
            "job_id":self.job_id,"failure":failure,"native_failure":self.native_failure,
            "component_started":self.component_started,"component_closed":self.component_closed,
            "request_counts":self.counts,"whole_current356_record":self.archive_record,
            "current356_complete_byte_authority_validated":self.parent_authenticated,
            "original_current356_outcome":self.original_outcome,
            "original_primary_binding_record":self.parent_binding_record,
            "selected_context_files":len(self.context_records),"selected_original_native_files":len(self.original_records),
            "direct_input_records":self.input_records,"current356_parent_validation":self.parent_validation_record,
            "retained_runtime_zip_record":self.runtime_record,"runtime_materialization":self.runtime_receipt,
            "native_scope":self.spec["counts"],"native_prior_debits":self.spec["native_prior_debits"],
            "source_compiles":0,"object_replays":0,"historical_archive_endpoint_requests":0,
            "older_archive_extractions":0,"older_snapshot_copies":0,"provider_requests_by_component":0,
            "canonical_ledger_written":False,"elapsed_seconds":time.monotonic()-self.started},self.out)

def export_original_component_bindings(spec, out):
    """Export only two present original host bindings, separately from all native raw frames."""
    cfg = spec["host_binding_export"]
    require(cfg["schema"] == "p196-oldest-audit-host-original-component-bindings-export-v1"
            and cfg["members"] == ["receipts/current-component-binding.json",
                                   "receipts/materialized-component-binding.json"]
            and cfg["receipt"] == "receipts/component-bindings-export.json"
            and cfg["prefix"] == "OLDEST_AUDIT_HOST_BINDING"
            and cfg["per_file_bytes"] == 1048576 and cfg["total_original_bytes"] == 2097152
            and cfg["console_bytes"] == 4194304
            and cfg["chunk_raw_bytes"] == 12288 and cfg["chunk_base64_bytes"] == 16384
            and cfg["wall_seconds"] == 20 and cfg["first_transfer_id"] == 8800000000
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
    """Retain whole356 once plus direct current inputs and all new one-audit originals."""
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
            observed,_,_=read_json(events[-1],128*1024)
            names=("current_job_metadata_requests","parent_archive_endpoint_requests","parent_storage_transfers")
            require(observed["schema"] == "p196-original18-oldest-audit-retained356-request-event-v1"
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
                maximum=spec["limits"]["parent_max_archive_bytes"] if member in (
                    spec["paths"]["archive"],spec["paths"]["partial"]) else spec["limits"]["nonarchive_bytes"]
                try:
                    record=file_record(path,maximum,tick=remaining);total+=record["bytes"]
                    require(total <= spec["limits"]["collection_total_bytes"],"Finite current custody byte cap exceeded")
                    files[member]=record
                except BaseException as error:
                    unverified[member]={"classification":"UNVERIFIED_DIAGNOSTIC_BYTES","observed_bytes":path.lstat().st_size,
                                        "retained_in_output":True,"error":failure_record(error)}
    except BaseException as error:
        errors.append({"phase":"whole-output-inventory",**failure_record(error)})
    art=spec["parent"]["artifact"];verified=False
    if spec["paths"]["archive"] in files:
        record=files[spec["paths"]["archive"]]
        verified=record["bytes"] == art["bytes"] and record["sha256"] == art["sha256"]
        if not verified or spec["paths"]["partial"] in files:
            errors.append({"phase":"whole356-identity","message":"Wrong complete versus partial custody"})
    runtime=files.get(spec["paths"]["runtime_zip"])
    runtime_verified=runtime is not None and runtime["sha256"] == spec["runtime"]["zip_sha256"] and runtime["bytes"] <= spec["runtime"]["zip_max_bytes"]
    if runtime is not None and not runtime_verified:
        errors.append({"phase":"carried-r95-cache","message":"Wrong retained direct runtime cache"})
    result={"schema":"p196-original18-oldest-audit-retained356-complete-custody-v1",
        "status":"COMPLETE_OUTPUT_INVENTORY" if not errors and not unverified else "PARTIAL_OUTPUT_INVENTORY",
        "source_commit":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
        "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"request_counts":counts,"request_counts_known":counts is not None,
        "current356_parent_artifact":art,"whole_current356_member":spec["paths"]["archive"] if verified else None,
        "whole_current356_verified":verified,"direct_runtime_cache_member":spec["paths"]["runtime_zip"] if runtime_verified else None,
        "direct_runtime_cache_record":runtime,"direct_runtime_cache_verified":runtime_verified,
        "observed_parent_validation":files.get("receipts/current356-parent-validation.json"),
        "observed_attempt":files.get("child/evidence/attempt-result.json"),
        "observed_oldest_audit_acceptance":files.get("child/evidence/"+spec["output_raw_contract"]["acceptance_file"]),
        "observed_original_component_bindings_export":files.get(spec["host_binding_export"]["receipt"]),
        "source_compiles":0,"object_replays":0,"historical_archive_endpoint_requests":0,
        "older_archive_extractions":0,"older_snapshot_copies":0,
        "selected_scope":spec["counts"],"relocated_once":relocated,"fallback_upload_paths":fallback,
        "files":files,"copied_files":len(files),"unverified_diagnostic_files":unverified,"custody_errors":errors,
        "collector_provider_requests":0,"collector_native_processes":0,"native_acceptance_claimed_by_collector":False,
        "optional_companion_selected":False,"expanded_runtime_upload_required":False}
    record=new_json(out/spec["paths"]["binding"],result,out)
    print("OLDEST_AUDIT_CURRENT356_CUSTODY "+json.dumps({"status":result["status"],"binding_record":record,
        "files":len(files),"unverified_files":len(unverified),"custody_errors":len(errors),
        "whole_current356_verified":verified,"direct_runtime_cache_verified":runtime_verified,
        "request_counts":counts,"fallback_upload_paths":fallback,"native_acceptance":False},
        sort_keys=True,separators=(",",":")),flush=True)
    require(not errors and not unverified,"Partial current custody; all available originals remain uploaded")

def main():
    spec,raw=load_spec();args=sys.argv[1:]
    require(args in (["preflight"],["run"],["collect"]),"Use preflight, run, or collect")
    if args == ["collect"]:
        collect(spec);return 0
    workspace,tmp,source,component,scope,scope_raw,runtime_helper=source_preflight(spec,raw)
    if args == ["preflight"]:
        print("OLDEST_AUDIT_CURRENT356_SOURCE "+json.dumps({"status":source["status"],
            "source_commit":source["source_commit"],"selected_files":len(source["source_records"]),
            "source_compiles":0,"object_replays":0,"full_audits":1,"explicit_arguments":18,
            "provider_requests":0},sort_keys=True),flush=True)
        return 0
    host=OldestAuditHost(spec,raw,workspace,tmp,source,component,scope,scope_raw,runtime_helper)
    failure=None
    try:
        host.run()
    except BaseException as error:
        failure=failure_record(error)
    finally:
        host.close(failure)
    if failure is not None:
        print("OLDEST_AUDIT_CURRENT356_HOST_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
    require(failure is None,"Current audit-only host failed; whole parent and original streams retained")
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
