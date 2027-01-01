#!/usr/bin/env python3
"""Acquire only four completed run6 archives and recheck complete original evidence."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil

BOOTSTRAP_PIN={"bytes":3323,"sha256":"45a51e8140160aa37349b138c10e779b67e52c60837c70a6854ca75f9e7d3f43","git_blob":"7f62b786ba5b6785d858884d1c15b1ef4febee42"}
def bootstrap():
    path=Path(__file__).with_name("common05_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact completed-common05 bootstrap")
    spec=importlib.util.spec_from_file_location("completed_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S,R6,X6=B.C,B.P,B.S,B.R6,B.X6
X2=B.X2

import time
import stat
import urllib.request
import zipfile

API=X2.API
CLOSED_ORIGINAL_IDS=(18387478095,18387997439,18389741361,18389851631,18391292406,18391676330,18399436986,18399813691,18399991726,18400060213,18404139861,18404563420,18405468057,18406286056,18410468481,18411855226)
safe_member=X2.safe_member
stream_receipt=X2.stream_receipt

def artifact_metadata(value,want,configuration):
    return X2.artifact_metadata(value,want,configuration)

def run_metadata(value,configuration):
    result=X2.run_metadata(value,configuration)
    C.need(type(value.get("run_number")) is int and value["run_number"]==6,
           "Exact completed failed workflow run6, no whole-run success inference")
    return result

def job_metadata(value,want,configuration):
    if want["name"]=="common05":
        return X2.job_metadata(value,want,configuration)
    C.need(want["name"]=="prefix","Only the two exact successful run6 jobs")
    old=configuration["original"]
    C.need(type(value.get("id")) is int and value["id"]==want["id"]
           and type(value.get("run_id")) is int and value["run_id"]==old["run"]
           and type(value.get("run_attempt")) is int and value["run_attempt"]==old["attempt"]
           and value.get("head_sha")==old["head"] and value.get("name")=="prefix"
           and value.get("status")=="completed" and value.get("conclusion")=="success",
           "Exact successful run6 prefix job inside the failed whole run")
    steps=value.get("steps")
    C.need(isinstance(steps,list) and steps and len(steps)<=64,"Complete bounded successful prefix steps")
    by_name={}
    for step in steps:
        C.need(isinstance(step,dict) and type(step.get("number")) is int
               and isinstance(step.get("name"),str) and step["name"] not in by_name,"Unique native prefix step")
        by_name[step["name"]]=step
    for name in ("Validate the completed run4 compilation-only prefix",
                 "Retain both run4 archive bytes and complete acquisition evidence",
                 "Preserve the separately validated compilation-only bridge",
                 "Preserve complete public diagnostics on every outcome"):
        row=by_name.get(name,{})
        C.need(row.get("status")=="completed" and row.get("conclusion")=="success",
               "Complete original prefix validation, custody and product delivery")
    return value

class Acquisition(X2.Acquisition):
    def __init__(self,root,configuration,grant,token):
        super().__init__(root,configuration,grant,token)
        self.state["schema"]="p196.public-native.completed-run6-acquisition.v1"
        self.state["closed_original_request_counts"]={str(i):0 for i in CLOSED_ORIGINAL_IDS}
        self.journal()

    def metadata(self,path,name):
        cfg=self.configuration
        allowed={"/actions/runs/"+str(cfg["original"]["run"]):"run.json"}
        allowed.update({"/actions/jobs/"+str(x["id"]):x["name"]+".json" for x in cfg["original"]["jobs"]})
        allowed.update({"/actions/artifacts/"+str(x["id"]):str(x["id"])+".json" for x in cfg["original"]["artifacts"]})
        C.need(path in allowed and allowed[path]==name and self.state["metadata_requests"]<7,
               "Only seven exact run6 provider requests")
        return super().metadata(path,name)

    def providers(self):
        cfg=self.configuration
        run=run_metadata(self.metadata("/actions/runs/"+str(cfg["original"]["run"]),"run.json"),cfg)
        jobs={}
        for row in cfg["original"]["jobs"]:
            jobs[row["name"]]=job_metadata(self.metadata("/actions/jobs/"+str(row["id"]),row["name"]+".json"),row,cfg)
        artifacts={}
        for row in cfg["original"]["artifacts"]:
            artifacts[str(row["id"])]=artifact_metadata(self.metadata("/actions/artifacts/"+str(row["id"]),str(row["id"])+".json"),row,cfg)
        C.need(self.state["metadata_requests"]==7,"Complete run, two successful jobs and four selected artifacts")
        return {"run":run,"jobs":jobs,"artifacts":artifacts}

    def archive(self,want):
        C.need(type(want.get("id")) is int and want["id"] not in CLOSED_ORIGINAL_IDS
               and len(self.configuration["original"]["artifacts"])==4,
               "No previously acquired original archive can enter the new scope")
        return super().archive(want)

    def finish(self):
        expected={str(r["id"]) for r in self.configuration["original"]["artifacts"]}
        C.need(len(expected)==4 and set(self.state["archives"])==set(self.state["original_ZIP_requests"])==set(self.state["signed_requests"])==expected
               and all(type(v) is int and v==1 for v in self.state["original_ZIP_requests"].values())
               and all(type(v) is int and v in (0,1) for v in self.state["signed_requests"].values())
               and self.state["metadata_requests"]==7,"All four complete run6 containers retained once")
        S.same(self.state["closed_original_request_counts"],{str(i):0 for i in CLOSED_ORIGINAL_IDS},
               "No closed older endpoint was requested")
        self.state["status"]="COMPLETE_FOUR_RUN6_ARCHIVES_NO_NATIVE_ACCEPTANCE";self.journal()
        return copy.deepcopy(self.state)

def extract_archive(path,destination,kind,targets,caps):
    destination=Path(destination)
    C.need(kind in ("prefix-product","common05-product","diagnostic"),"Only exact completed-run6 archive layouts")
    product=kind!="diagnostic"
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh exact run6 archive extraction")
    destination.mkdir(mode=0o700,parents=True);inventory=[];seen=set();total=0;files=0
    max_files=caps["max_files"]+1 if product else 100002
    max_total=caps["max_total_bytes"]+16777216 if product else 1073741824+16777216+65536
    with zipfile.ZipFile(path) as archive:
        members=archive.infolist()
        C.need(0<len(members)<=max_files*4,"Bounded complete run6 ZIP member table")
        for info in members:
            name=safe_member(info,caps["max_file_bytes"] if product else 1073741824)
            logical=name.rstrip("/")
            C.need(name not in seen and not (logical in seen or logical+"/" in seen),"No duplicate or file/directory colliding ZIP name")
            seen.add(name)
            if kind=="prefix-product":
                C.need(name=="manifest.json" or name.startswith("run4_products/") or name.startswith("proof/"),
                       "Literal completed run6 prefix bridge upload roots")
                if name=="manifest.json":C.need(not info.is_dir() and info.file_size<=16777216,"Whole bounded prefix manifest")
            elif kind=="common05-product":
                if name not in ("manifest.json","current-batch.json"):
                    C.need(name.startswith("payload/"),"Exact completed common05 product layout")
                    if not info.is_dir():P.output_module(name[8:],targets)
                else:C.need(not info.is_dir() and info.file_size<=16777216,"Whole bounded common05 manifest")
            else:
                C.need(name.startswith("p196-public-evidence/") or
                       name in ("p196-public-evidence/","p196-public-runtime/",
                                "p196-public-runtime/diagnostic-census.json","public-resumed-delivery.json"),
                       "Literal run6 diagnostic upload roots")
            total+=info.file_size;C.need(total<=max_total,"Complete expanded archive bound")
            if info.is_dir():
                with archive.open(info) as source:
                    C.need(source.read()==b"","Complete empty directory member and actual CRC read")
                inventory.append({"path":name,"directory":True,"bytes":0,"crc32":info.CRC});continue
            files+=1;C.need(files<=max_files,"Complete expanded file-count bound")
            target=destination/name;target.parent.mkdir(parents=True,exist_ok=True);amount=0
            with archive.open(info) as source,target.open("xb") as out:
                while True:
                    block=source.read(1048576)
                    if not block:break
                    amount+=len(block);C.need(amount<=info.file_size,"Exact expanded member count")
                    out.write(block)
                out.flush();os.fsync(out.fileno())
            C.need(amount==info.file_size,"Complete member body and CRC read");os.chmod(target,0o644)
            inventory.append({"path":name,"directory":False,"identity":C.file_pin(target,caps["max_file_bytes"]),
                              "crc32":info.CRC,"compressed_bytes":info.compress_size})
    if product:
        expected={"manifest.json","run4_products","proof"} if kind=="prefix-product" else {"manifest.json","current-batch.json","payload"}
        C.need(set(p.name for p in destination.iterdir())==expected,"Exact complete extracted run6 product")
    return {"schema":"p196.public-native.complete-original-archive-inventory.v1","members":inventory,
            "expanded_bytes":total,"files":files,"all_member_CRCs_read":True,"raw_archive":C.file_pin(path)}

def verify_diagnostic(root,producer,configuration,held,prior,prefix_manifest,envelope,batch,runtime_key,nested):
    root=Path(root);evidence=root/"p196-public-evidence"
    C.need(producer in ("prefix","common05"),"Only completed prefix and common05 diagnostics")
    prefix_job=producer=="prefix"
    expected_status="PASSED_VALIDATED_COMPLETED_RUN4_PREFIX_ONLY" if prefix_job else "PASSED_PUBLIC_SHARED_BATCH_ONLY"
    raw,census=B.regular_json(root/"p196-public-runtime/diagnostic-census.json")
    C.need(census.get("schema")=="p196.public-full.complete-diagnostics.v1"
           and census.get("native_scope")==expected_status and census.get("Root_acceptance") is None,
           "Original native6 diagnostics retain their exact compilation-only scope")
    actual={}
    for path in sorted(evidence.rglob("*")):
        st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No diagnostic substituted path")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary original diagnostic file")
        name=path.relative_to(evidence).as_posix();actual[name]=C.file_pin(path,1073741824)
    S.same(actual,census["files"],"Every original native6 diagnostic byte, no omission or extra file")
    C.need(type(census["file_count"]) is int and census["file_count"]==len(actual)<=100000
           and type(census["total_bytes"]) is int and census["total_bytes"]==sum(p["bytes"] for p in actual.values())<=1073741824,
           "Unchanged whole diagnostic count and byte limits")
    def read(name):return B.regular_json(evidence/name)[1]
    execution=read("execution.json")
    C.match(evidence/"execution.json",configuration["execution_pins"][producer],16777216)
    provider={**configuration["original"]["provider"],"GITHUB_JOB":producer}
    S.same(execution["provider"],provider,"Whole actual completed native6 provider and job")
    C.need(execution.get("schema")=="p196.public-full.completed-run4-execution.v1"
           and execution.get("status")==expected_status
           and execution.get("mode")==("prefix" if prefix_job else "compile")
           and ((execution.get("partition") is None) if prefix_job else
                (type(execution.get("partition")) is int and execution["partition"]==5))
           and execution.get("kernel_replay_acceptance") is False
           and execution.get("full_native_acceptance") is False and execution.get("Root_acceptance") is None
           and execution.get("final_repository_acceptance") is False
           and execution.get("private_restore") is False and execution.get("protected_cache_selected") is False
           and execution.get("remote_ref_writes") is False and execution.get("Serotine_ownership_granted") is False
           and execution.get("final_cleanup")=={"killed":[],"remaining":{}}
           and type(execution.get("elapsed_seconds")) in (int,float) and 0<=execution["elapsed_seconds"]<=20880,
           "Complete successful run4 partition without broader or current acceptance")
    S.same(execution["snapshot"],held["run6_configuration"]["current"],"Native6 snapshot is never relabeled")
    S.same(execution["Root_input"],B.ROOT_PIN,"Native6 execution keeps its genuine original Root selection")
    S.same(execution["continuation_controls"],B.MANIFEST_PIN,"All completed native6 controls remain literal")
    S.same(execution["run4_scope"],held["run6_configuration"]["original"],"Original two-archive run4 scope remains historical")
    for key,want in (("validated_prior_compilation_prefix_selected",1033),("fresh_compilation_suffix_required",6493),
                     ("required_fresh_same_object_replays",7526),("required_literal_audits",5),
                     ("original_replay_credit",0),("exact_validated_prior_compilation_modules",1033)):
        C.need(type(execution.get(key)) is int and execution[key]==want,"Exact original native6 scope field: "+key)
    C.need(type(execution.get("fresh_compiled_modules")) is int
           and execution["fresh_compiled_modules"]==(0 if prefix_job else 206),
           "Exactly zero or206 completed native6 fresh compilations")
    if prefix_job:
        S.same(execution["current_prefix_certificate"],C.pin(C.encoded(prefix_manifest)),"Original prefix execution and product certificate")
        S.same(execution["run4_custody"],C.pin(C.encoded(nested[0])),"Original prefix execution and original two-request ledger")
    else:
        S.same(execution["public_artifact_manifest"],C.pin(C.encoded(envelope)),"Original execution binds common05 envelope")
        S.same(execution["literal_current_batch"],C.pin(C.encoded(batch)),"Original execution binds literal common05 manifest")
        C.need(type(execution.get("duplicated_current_compilation")) is int and execution["duplicated_current_compilation"]==0
               and type(execution.get("exact_reused_prerequisites")) is int and execution["exact_reused_prerequisites"]==1033,
               "Exact run4 compilation ownership and no duplicated prerequisites")
    before={"source":prior["source_key"],"files":prior["source"]["files"]}
    S.same(read("inputs-before.json"),before,"Complete actual native6 native input inventory")
    S.same(read("inputs-after.json"),{**before,"unchanged":True},"Complete unchanged run4 afterimage")
    S.same(read("compilation-partitions.json"),prior["selection"],"Complete original native6 selected schedule")
    S.same(read("current-automatic-plan-unselected.json"),prior["automatic"],"Unselected weighted alternative is retained as such")
    S.same(read("complete-source-boundary.json"),prior["boundary"],"Exact antecedent source-boundary proof")
    old_manifest=B.N.B.regular_json(B.A.B.OLD/"control_manifest.json")[1]
    S.same(read("controls-before.json"),{"manifest":B.A.B.OLD_PINS["control_manifest.json"],"files":old_manifest["files"]},
           "Whole literal shared compiler/checker/audit controls")
    runtime=read("runtime-preparation.json")
    S.same(runtime["runtime_key"],runtime_key,"Exact original and fresh compiler, Lake and all libraries")
    libraries=read("official-library-inventory.json")
    S.same(C.pin(C.encoded(libraries)),runtime_key["official_libraries"],"Complete original official library inventory")
    S.same(runtime["official_libraries"],runtime_key["official_libraries"],"Original complete library pin")
    context=runtime["context_body"]
    S.same(C.pin(C.encoded(context)),runtime["context"],"Complete immutable original native context")
    S.same(context["native_call_source"],B.A.B.OLD_PINS["public_native_call.py"],"Original literal native wrapper")
    S.same(context["compilation_domain"],S.domain(prior["selection"],36 if prefix_job else 5,prior["source_key"]),
           "Exact original context source and selected compilation domain")
    C.need(context["checker"] is None and runtime["checker_native"] is None
           and runtime["protected_cache"] is False and runtime["native_acceptance"] is False,
           "Original compile-only preparation gives no checker acceptance")
    for name in ("lean","audit"):
        target=context[name]
        S.same(target["native_identity"],runtime_key["compiler_native"],"Same official compiler binary")
        C.need(isinstance(target["native_path"],str) and Path(target["native_path"]).is_absolute()
               and isinstance(target["bounded_path"],str) and Path(target["bounded_path"]).is_absolute(),
               "Complete job-local original executable paths")
        recipe=C.compiler_wrapper_bytes(target["native_path"]) if name=="lean" else C.wrapper_bytes(target["native_path"])
        S.same(target["bounded_identity"],C.pin(recipe),"Exact strict original wrappers and all resource flags")
    S.same(context["audits"],B.N.B.regular_json(B.A.B.OLD/"public_input.json")[1]["audits"],"All five unchanged audit selectors")
    rules=read("source-rules.json")
    C.need(rules["status"]=="passed" and rules["mode"]=="rules-only" and rules["errors"]==[]
           and rules["source_modules_sha256"]==prior["source"]["modules_sha256"]
           and rules["source_tree_sha256"]==prior["source_key"]["source_tree_sha256"]
           and all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),
           "Original rules-only check gives no native or official replay credit")
    S.same(C.file_pin(evidence/"source-rules.json"),execution["source_rules"],"Exact complete rules report")
    for name,expected,schema in (("owned-cases.json",25,"p196.public-full.owned-fixtures.v1"),
            ("shared-owned-cases.json",40,"p196.public-full.shared-owned-fixtures.v1"),
            ("continuation-owned-cases.json",56,"p196.public-native.continuation-cases.v1"),
            ("current-domain-owned-cases.json",17,"p196.public-native.current7526-domain-cases.v1"),
            ("completed-prefix-owned-cases.json",40,"p196.public-native.completed-run2-cases.v1"),
            ("common04-owned-cases.json",40,"p196.public-native.completed-common04-cases.v1"),
            ("nexttrim-owned-cases.json",40,"p196.public-native.nexttrim-continuation-cases.v1")):
        row=read(name)
        C.need(row.get("schema")==schema and row.get("status")=="PASSED"
               and type(row.get("ran")) is int and row["ran"]==row["expected"]==expected
               and row.get("failures")==row.get("errors")==row.get("skipped")==[]
               and len(set(row["methods"]))==len(row["methods"])==expected,"Whole native6 258 owned cases")
        if name in ("common04-owned-cases.json","nexttrim-owned-cases.json"):
            C.need(row["started"]==row["passed"]==row["methods"]
                   and row["expected_failures"]==row["unexpected_successes"]==[]
                   and row["unchanged_inputs"] is True and row["cleanup"]=={"killed":[],"remaining":{}},
                   "Every exact native4/native6 method completed with unchanged inputs and no surviving children")
        if expected==17:
            C.need(row.get("unchanged_inputs") is True and row.get("cleanup")=={"killed":[],"remaining":{}},
                   "Original current-domain test cleanup and whole input guard")
    phases=execution.get("phases")
    C.need(isinstance(phases,list) and phases and len(phases)<=256,"Complete bounded run4 phase lineage")
    seen=set();compile_phase=None
    for phase in phases:
        relative=phase["receipt"]
        C.need(relative not in seen and re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",relative)
               and phase["status"]=="PASSED","Every unique original phase completed")
        seen.add(relative)
        receipt=stream_receipt(evidence,relative,phase["identity"])
        if phase["name"]=="public-shared-compile":
            C.need(compile_phase is None,"One original common05 compilation phase");compile_phase=receipt
    actual_phase={str(p.relative_to(evidence)) for p in (evidence/"phases").glob("*/receipt.json")}
    S.same(sorted(seen),sorted(actual_phase),"Every original phase has both complete streams")
    if prefix_job:C.need(compile_phase is None,"Prefix acquisition performs no current P196 compile")
    else:S.same(compile_phase,batch["compile_command"],"Common05 product and complete compile receipt agree")
    index_body=read("native-call-index.json");calls=[];compiled=[];bytes_total=0;call_rows=[]
    for directory in sorted((evidence/"calls").iterdir()):
        C.need(directory.is_dir() and not directory.is_symlink() and re.fullmatch("call-[0-9]{5}",directory.name)
               and set(p.name for p in directory.iterdir())=={"receipt.json","stdout.log","stderr.log"},
               "Complete original native-call directory")
        relative=directory.relative_to(evidence).as_posix()+"/receipt.json"
        value=stream_receipt(evidence,relative,cap=16777216);m=value["metadata"]
        C.need(m["kind"]=="lean" and m["object_before"] is None and m["object_after"] is None
               and m["literal_source"] is None,"No inherited checker or audit credit")
        S.same(m["native"],runtime_key["compiler_native"],"Every original call uses the same official compiler")
        S.same(m["context"],runtime["context"],"Every original call uses the retained immutable context")
        bytes_total+=sum(v["bytes"] for v in value["streams"].values());calls.append(value)
        call_rows.append({"path":relative,"identity":C.file_pin(directory/"receipt.json",1048576),
                          "kind":m["kind"],"returncode":value["returncode"]})
        if m["compilation_module"] is not None:compiled.append(value)
    S.same(index_body,{"calls":call_rows,"count":len(calls),"stream_bytes":bytes_total},"Every whole original native-call receipt")
    S.same(read("calls.json"),{"count":len(calls),"bytes":bytes_total,"reserved":0},"Original call budget is closed")
    C.need(bytes_total<=1073741824 and len(calls)<=32768,"Unchanged native-call resource caps")
    if prefix_job:C.need(compiled==[],"Zero P196 compilation calls in the old prefix validation job")
    else:
        S.same(context,batch["native_context"],"Common05 original context is the one in its manifest")
        S.same(compiled,batch["compiled_calls"],"Every successful common05 native compilation")
        S.validate_calls(compiled,context,prior["selection"],5,prior["source_key"],runtime_key,S.module_pins(prior["source"]["files"]))
    prefix=read("public-object-prefix.json")
    S.same(prefix["manifests"],prefix_manifest["manifests"],"All1033 original prerequisite manifest identities")
    S.same(prefix["files"],prefix_manifest["files"],"All1033 original prerequisite product bytes")
    S.same(prefix["modules"],prefix_manifest["modules"],"All1033 original module memberships")
    C.need(len(prefix["modules"])==1033 and prefix["kernel_replay_acceptance"] is False
           and prefix["inherited_replay_keys"]==0,"No prefix replay acceptance")
    if prefix_job:
        expected={"jobs":nested[1],"Root_input":B.ROOT_PIN,"validated_prior_compilation_memberships":1033,"inherited_official_replays":0}
        S.same(read("run4-diagnostic-validation.json"),expected,"Exact complete nested two-run4 diagnostic validation")
    else:
        expected={"certificate":C.pin(C.encoded(prefix_manifest)),"diagnostics":nested[1],
                  "prior_manifests":prefix_manifest["manifests"],"current_source":prior["source_key"],
                  "fresh_replay_credit":0,"Root_native_acceptance":None}
        S.same(read("completed-run4-admission.json"),expected,"Common05 revalidated the complete1033 prefix")
        delivered=configuration["run6_common05_delivery"]
        S.same(read("artifact-delivery.json"),delivered,"Exact completed common05 same-run product lineage")
        S.same(B.regular_json(root/"public-resumed-delivery.json")[1],delivered,"Original outer delivery equals native receipt")
    return {"producer":producer,"execution":C.file_pin(evidence/"execution.json"),
            "diagnostic_census":C.pin(raw),"runtime_key":runtime_key,"compiled_modules":len(compiled),
            "call_stream_bytes":bytes_total,"whole_run_status":"FAILED","old_replay_credit":0,
            "current_native_acceptance":False}
