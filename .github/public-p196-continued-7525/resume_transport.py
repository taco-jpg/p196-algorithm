#!/usr/bin/env python3
"""Single selected original acquisition, complete ZIP custody, and diagnostic validation."""
from pathlib import Path
import copy
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat

BOOTSTRAP_PIN={"bytes":3577,"sha256":"9937980462ef5c29c5deb597ad079db54e4872ebc02fe04db6a1ad6e3095007e","git_blob":"d3d469226b8fda4256be75884ec7f40fcb601fef"}
def bootstrap():
    path=Path(__file__).with_name("resume_bootstrap.py");raw=path.read_bytes()
    identity={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
    if identity!=BOOTSTRAP_PIN:raise ValueError("Exact continuation bootstrap")
    spec=importlib.util.spec_from_file_location("resume_bootstrap",path)
    value=importlib.util.module_from_spec(spec);spec.loader.exec_module(value);return value
B=bootstrap();C,P,S=B.C,B.P,B.S

import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile

API="https://api.github.com/repos/taco-jpg/p196-algorithm"

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        return None

def artifact_metadata(value,want,configuration):
    original=configuration["original"];wr=value.get("workflow_run",{})
    C.need(type(value.get("id")) is int and value["id"]==want["id"]
           and value.get("name")==want["name"] and value.get("expired") is False
           and type(value.get("size_in_bytes")) is int and value["size_in_bytes"]==want["bytes"]
           and value.get("digest")=="sha256:"+want["sha256"],"Exact selected original artifact")
    C.need(type(wr.get("id")) is int and wr["id"]==original["run"]
           and wr.get("head_sha")==original["head"]
           and wr.get("head_branch")==configuration["branch"]
           and wr.get("repository_id")==1417407400 and wr.get("head_repository_id")==1417407400,
           "Exact original artifact source repository/run/head")
    return value

def job_metadata(value,want,configuration):
    old=configuration["original"]
    C.need(type(value.get("id")) is int and value["id"]==want["id"]
           and type(value.get("run_id")) is int and value["run_id"]==old["run"]
           and type(value.get("run_attempt")) is int and value["run_attempt"]==old["attempt"]
           and value.get("head_sha")==old["head"] and value.get("name")==want["name"]
           and value.get("status")=="completed" and value.get("conclusion")=="success",
           "Native complete successful original job, not simplified wrapper inference")
    steps=value.get("steps")
    C.need(isinstance(steps,list) and steps and len(steps)<=64,"Complete finite original job steps")
    by_name={}
    for step in steps:
        C.need(isinstance(step,dict) and type(step.get("number")) is int
               and isinstance(step.get("name"),str) and step["name"] not in by_name,"Unique exact native job step")
        by_name[step["name"]]=step
    for name in ("Compile one disjoint current public batch","Preserve complete disjoint current compilation products",
                 "Preserve complete public diagnostics on every outcome"):
        row=by_name.get(name,{})
        C.need(row.get("status")=="completed" and row.get("conclusion")=="success","Complete original native/product/diagnostic step")
    return value

def run_metadata(value,configuration):
    old=configuration["original"]
    C.need(type(value.get("id")) is int and value["id"]==old["run"]
           and type(value.get("run_attempt")) is int and value["run_attempt"]==old["attempt"]
           and value.get("head_sha")==old["head"] and value.get("head_branch")==configuration["branch"]
           and value.get("event")=="push" and value.get("status")=="completed"
           and value.get("conclusion")=="failure" and value.get("name")==old["workflow"]
           and value.get("path")==old["workflow_path"],"Exact terminal failed run; only three successful jobs selected")
    for key in ("repository","head_repository"):
        row=value.get(key,{})
        C.need(row.get("full_name")==configuration["repository"] and row.get("id")==1417407400,
               "Exact non-fork original provider")
    return value

class Acquisition:
    def __init__(self,root,configuration,grant,token):
        self.root=Path(root);self.configuration=configuration;self.grant=grant
        C.need(not self.root.exists() and not self.root.is_symlink(),"Fresh original custody directory")
        self.root.mkdir(mode=0o700);(self.root/"providers").mkdir();(self.root/"archives").mkdir()
        C.need(isinstance(token,str) and token,"Selected repository Actions token")
        self.token=token;self.opener=urllib.request.build_opener(NoRedirect())
        self.deadline=time.monotonic()+1800
        self.state={"schema":"p196.public-native.original-prefix-acquisition.v1",
          "Root_input":grant,"original_LOG_requests":0,"original_ZIP_requests":{},
          "signed_requests":{},"metadata_requests":0,"remote_ref_writes":0,
          "native_acceptance":False,"archives":{},"status":"INCOMPLETE","no_retry":True}
        C.atomic(self.root/"request-journal.json",self.state,initial=True)

    def journal(self):
        C.atomic(self.root/"request-journal.json",self.state)

    def open(self,url,auth,redirect=False):
        parsed=urllib.parse.urlsplit(url)
        C.need(parsed.scheme=="https" and not parsed.username and not parsed.password
               and parsed.port in (None,443),"Exact HTTPS provider")
        if auth:
            C.need(parsed.netloc=="api.github.com" and url.startswith(API+"/"),"Token confined to exact repository API")
        else:
            C.need(isinstance(parsed.hostname,str) and
                 (parsed.hostname.endswith(".blob.core.windows.net")
                  or parsed.hostname.endswith(".actions.githubusercontent.com")
                  or parsed.hostname.endswith(".githubusercontent.com")),"Exact signed artifact host class")
        C.need(time.monotonic()<self.deadline,"Original acquisition total wall bound")
        headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
                 "User-Agent":"p196-original-prefix-continuation"}
        if auth:headers["Authorization"]="Bearer "+self.token
        request=urllib.request.Request(url,headers=headers,method="GET")
        try:return self.opener.open(request,timeout=min(90,self.deadline-time.monotonic())),None
        except urllib.error.HTTPError as error:
            if redirect and error.code in (301,302,303,307,308):
                location=error.headers.get("Location");error.close()
                C.need(isinstance(location,str),"One complete original artifact redirect")
                return None,location
            status=error.code;error.close()
            raise RuntimeError("Original repository request failed with status "+str(status)) from None

    def metadata(self,path,name):
        C.need(self.state["metadata_requests"]<10,"Exactly bounded native provider metadata")
        self.state["metadata_requests"]+=1;self.journal()
        response,location=self.open(API+path,True)
        C.need(location is None,"No metadata redirect")
        with response:
            C.need(response.status==200,"Successful native metadata response")
            raw=response.read(4194305)
        C.need(len(raw)<=4194304,"Complete bounded native metadata")
        target=self.root/"providers"/name
        with target.open("xb") as out:out.write(raw);out.flush();os.fsync(out.fileno())
        C.match(target,C.pin(raw),4194304)
        return C.strict(raw)

    def providers(self):
        cfg=self.configuration
        run=run_metadata(self.metadata("/actions/runs/"+str(cfg["original"]["run"]),"run.json"),cfg)
        jobs={}
        for row in cfg["original"]["jobs"]:
            jobs[row["name"]]=job_metadata(self.metadata("/actions/jobs/"+str(row["id"]),row["name"]+".json"),row,cfg)
        artifacts={}
        for row in cfg["original"]["artifacts"]:
            artifacts[str(row["id"])]=artifact_metadata(self.metadata("/actions/artifacts/"+str(row["id"]),str(row["id"])+".json"),row,cfg)
        C.need(self.state["metadata_requests"]==10,"Complete run, three native jobs, six original artifacts")
        return {"run":run,"jobs":jobs,"artifacts":artifacts}

    def archive(self,want):
        key=str(want["id"])
        C.need(key not in self.state["original_ZIP_requests"] and key not in self.state["archives"],
               "Never retry an original artifact request")
        C.need(want in self.configuration["original"]["artifacts"]
               and type(want["bytes"]) is int and 0<want["bytes"]<=2147483648,"Only selected finite original archive")
        self.state["original_ZIP_requests"][key]=1;self.state["signed_requests"][key]=0;self.journal()
        response,location=self.open(API+"/actions/artifacts/"+key+"/zip",True,True)
        if location is not None:
            self.state["signed_requests"][key]=1;self.journal()
            response,next_location=self.open(location,False)
            C.need(next_location is None,"No signed redirect chain")
        path=self.root/"archives"/(key+".zip");amount=0
        deadline=min(self.deadline,time.monotonic()+900)
        with response, path.open("xb") as out:
            C.need(response.status==200,"Successful original archive body")
            while True:
                C.need(time.monotonic()<deadline,"Original archive download wall bound")
                block=response.read(1048576)
                if not block:break
                amount+=len(block);C.need(amount<=want["bytes"],"Exact original archive byte bound")
                out.write(block)
            out.flush();os.fsync(out.fileno())
        actual=C.file_pin(path,2147483648)
        C.need(actual["bytes"]==want["bytes"] and actual["sha256"]==want["sha256"],
               "Complete original raw ZIP identity")
        self.state["archives"][key]=actual;self.journal()
        return path,actual

    def finish(self):
        expected={str(r["id"]) for r in self.configuration["original"]["artifacts"]}
        C.need(set(self.state["archives"])==set(self.state["original_ZIP_requests"])==expected
               and all(v==1 for v in self.state["original_ZIP_requests"].values())
               and all(type(v) is int and v in (0,1) for v in self.state["signed_requests"].values()),
               "All six original containers retained exactly once")
        self.state["status"]="COMPLETE_ORIGINAL_ARCHIVE_CUSTODY_NO_NATIVE_ACCEPTANCE";self.journal()
        return copy.deepcopy(self.state)

def safe_member(info,cap):
    name=info.filename
    C.need(isinstance(info.orig_filename,str) and info.orig_filename==name,"Exact untruncated ZIP member name")
    C.need(isinstance(name,str) and name and "\0" not in name and "\\" not in name and ":" not in name
           and not name.startswith("/") and all(p not in ("",".","..") for p in name.rstrip("/").split("/")),
           "Safe exact ZIP member path")
    C.need(not info.flag_bits&1 and info.compress_type in (zipfile.ZIP_STORED,zipfile.ZIP_DEFLATED),
           "Ordinary unencrypted ZIP compression")
    mode=info.external_attr>>16;kind=stat.S_IFMT(mode)
    C.need(kind in (0,stat.S_IFREG,stat.S_IFDIR) and (info.is_dir() or not mode&0o111),
           "No link, special file, or executable product")
    C.need(type(info.file_size) is int and 0<=info.file_size<=cap,"Finite ordinary ZIP member")
    if info.is_dir():C.need(info.file_size==0 and kind in (0,stat.S_IFDIR),"Empty directory member")
    else:C.need(kind in (0,stat.S_IFREG),"Ordinary file member")
    return name

def extract_archive(path,destination,kind,targets,caps):
    destination=Path(destination)
    C.need(not destination.exists() and not destination.is_symlink(),"Fresh exact archive extraction")
    destination.mkdir(mode=0o700,parents=True);inventory=[];seen=set();total=0;files=0
    max_files=caps["max_files"]+1 if kind=="product" else 100002
    max_total=caps["max_total_bytes"]+16777216 if kind=="product" else 1073741824+16777216+65536
    with zipfile.ZipFile(path) as archive:
        members=archive.infolist()
        C.need(0<len(members)<=max_files*4,"Bounded complete ZIP member table")
        for info in members:
            name=safe_member(info,caps["max_file_bytes"] if kind=="product" else 1073741824)
            C.need(name not in seen,"No duplicate ZIP name");seen.add(name)
            if kind=="product":
                if name!="manifest.json":
                    C.need(name.startswith("payload/"),"Exact original product layout")
                    if not info.is_dir():P.output_module(name[8:],targets)
                else:C.need(not info.is_dir() and info.file_size<=16777216,"Complete finite product manifest")
            else:
                C.need(name.startswith("p196-public-evidence/") or
                       name in ("p196-public-evidence/","p196-public-runtime/",
                                "p196-public-runtime/diagnostic-census.json","public-shared-delivery.json"),
                       "Exact literal original diagnostic upload roots")
            total+=info.file_size;C.need(total<=max_total,"Complete expanded archive bound")
            if info.is_dir():
                with archive.open(info) as source:
                    C.need(source.read()==b"","Complete empty directory member and CRC read")
                inventory.append({"path":name,"directory":True,"bytes":0,"crc32":info.CRC});continue
            files+=1;C.need(files<=max_files,"Complete expanded file-count bound")
            target=destination/name;target.parent.mkdir(parents=True,exist_ok=True)
            amount=0
            with archive.open(info) as source,target.open("xb") as out:
                while True:
                    block=source.read(1048576)
                    if not block:break
                    amount+=len(block);C.need(amount<=info.file_size,"Exact expanded member byte count")
                    out.write(block)
                out.flush();os.fsync(out.fileno())
            C.need(amount==info.file_size,"Complete ZIP member and CRC read");os.chmod(target,0o644)
            inventory.append({"path":name,"directory":False,"identity":C.file_pin(target,caps["max_file_bytes"]),
                              "crc32":info.CRC,"compressed_bytes":info.compress_size})
    if kind=="product":
        C.need(set(p.name for p in destination.iterdir())=={"manifest.json","payload"},"Exact extracted original product")
    return {"schema":"p196.public-native.complete-original-archive-inventory.v1","members":inventory,
            "expanded_bytes":total,"files":files,"all_member_CRCs_read":True,"raw_archive":C.file_pin(path)}

def stream_receipt(root,relative,expected=None,cap=67108864):
    C.need(isinstance(relative,str) and not relative.startswith("/")
           and all(p not in ("",".","..") for p in relative.split("/")),"Exact diagnostic receipt path")
    path=Path(root)/relative
    raw,value=B.regular_json(path)
    if expected is not None:S.same(C.pin(raw),expected,"Exact retained receipt identity")
    C.successful(value)
    C.need(set(value["streams"])=={"stdout","stderr"},"Both complete original command streams")
    total=0
    for name,row in value["streams"].items():
        C.need(row["path"]==name+".log","Literal native separate stream path")
        pin={k:row[k] for k in ("bytes","sha256","git_blob")}
        C.match(path.parent/(name+".log"),pin,cap);total+=pin["bytes"]
    C.need(total<=cap,"Complete combined original stream bound")
    return value

def verify_diagnostic(root,index,configuration,held,manifest,runtime_key,earlier):
    root=Path(root);evidence=root/"p196-public-evidence"
    raw,census=B.regular_json(root/"p196-public-runtime/diagnostic-census.json")
    C.need(census.get("schema")=="p196.public-full.complete-diagnostics.v1"
           and census.get("native_scope")=="PASSED_PUBLIC_SHARED_BATCH_ONLY"
           and census.get("Root_acceptance") is None,"Original diagnostics preserve compilation-only scope")
    actual={}
    for path in sorted(evidence.rglob("*")):
        st=path.lstat();C.need(not stat.S_ISLNK(st.st_mode),"No diagnostic substituted path")
        if stat.S_ISDIR(st.st_mode):continue
        C.need(stat.S_ISREG(st.st_mode),"Ordinary original diagnostic file")
        name=path.relative_to(evidence).as_posix();actual[name]=C.file_pin(path,1073741824)
    S.same(actual,census["files"],"Every original diagnostic byte and no omitted/extra file")
    C.need(type(census["file_count"]) is int and census["file_count"]==len(actual)<=100000
           and type(census["total_bytes"]) is int and census["total_bytes"]==sum(p["bytes"] for p in actual.values())<=1073741824,
           "Original complete diagnostics retain their literal limits")
    def read(name):return B.regular_json(evidence/name)[1]
    execution=read("execution.json")
    provider={**configuration["original"]["provider"],"GITHUB_JOB":S.job(index)}
    S.same(execution["provider"],provider,"Whole original native provider and producer job")
    C.need(execution.get("schema")=="p196.public-full.execution.v1"
           and execution.get("status")=="PASSED_PUBLIC_SHARED_BATCH_ONLY"
           and execution.get("mode")=="compile" and type(execution.get("partition")) is int
           and execution["partition"]==index and execution.get("kernel_replay_acceptance") is False
           and execution.get("full_native_acceptance") is False and execution.get("Root_acceptance") is None
           and execution.get("final_repository_acceptance") is False
           and execution.get("private_restore") is False and execution.get("protected_cache_selected") is False
           and execution.get("remote_ref_writes") is False and execution.get("Serotine_ownership_granted") is False
           and execution.get("final_cleanup")=={"killed":[],"remaining":{}}
           and type(execution.get("elapsed_seconds")) in (int,float) and 0<=execution["elapsed_seconds"]<=20880,
           "Complete successful old compilation job without wider acceptance")
    old=held["original-inputs.json"];plan=held["original-plan.json"]
    S.same(execution["snapshot"],old["source"]["snapshot"],"Original source snapshot remains original")
    S.same(execution["public_artifact_manifest"],C.pin(C.encoded(manifest)),"Original execution binds whole product manifest")
    C.need(type(execution["fresh_compiled_modules"]) is int
           and execution["fresh_compiled_modules"]==len(plan["parts"][index]["targets"])
           and type(execution["duplicated_current_compilation"]) is int and execution["duplicated_current_compilation"]==0,
           "Exact original owned compilation count")
    before=read("inputs-before.json");after=read("inputs-after.json")
    S.same(before,old,"Complete original selected source inputs")
    S.same(after,{"source":old["source"],"files":old["files"],"unchanged":True},"Complete original source afterimage")
    S.same(read("compilation-partitions.json"),plan,"Whole original selected schedule")
    old_manifest=B.regular_json(B.OLD/"control_manifest.json")[1]
    controls=read("controls-before.json")
    S.same(controls,{"manifest":B.OLD_PINS["control_manifest.json"],"files":old_manifest["files"]},
           "Whole original literal driver and ten dependent controls")
    runtime=read("runtime-preparation.json")
    S.same(runtime["runtime_key"],runtime_key,"Every original compiler/lake/library identity equals fresh runtime")
    libraries=read("official-library-inventory.json")
    S.same(C.pin(C.encoded(libraries)),runtime_key["official_libraries"],"Complete original official library inventory")
    S.same(runtime["official_libraries"],runtime_key["official_libraries"],"Original runtime library pin")
    context=runtime["context_body"]
    S.same(C.pin(C.encoded(context)),runtime["context"],"Whole original immutable native context")
    S.same(context,manifest["native_context"],"Product manifest contains the exact original context")
    S.same(context["native_call_source"],B.OLD_PINS["public_native_call.py"],"Original wrapper source")
    C.need(context["checker"] is None and runtime["checker_native"] is None
           and runtime["protected_cache"] is False and runtime["native_acceptance"] is False,
           "Original compile-only preparation has no checker acceptance")
    for name in ("lean","audit"):
        target=context[name]
        S.same(target["native_identity"],runtime_key["compiler_native"],"Original official native binary")
        C.need(isinstance(target["native_path"],str) and Path(target["native_path"]).is_absolute()
               and isinstance(target["bounded_path"],str) and Path(target["bounded_path"]).is_absolute(),
               "Complete original job-local native paths")
        recipe=C.compiler_wrapper_bytes(target["native_path"]) if name=="lean" else C.wrapper_bytes(target["native_path"])
        S.same(target["bounded_identity"],C.pin(recipe),"Exact literal original wrapper and fixed native policy")
    S.same(context["audits"],B.regular_json(B.OLD/"public_input.json")[1]["audits"],"All five original audit selectors")
    rules=read("source-rules.json")
    modules={n:p["identity"]["sha256"] for n,p in old["files"].items() if n.startswith("lean/P196/") and n.endswith(".lean")}
    modules={n[5:-5].replace("/","."):p for n,p in modules.items()}
    C.need(rules["status"]=="passed" and rules["mode"]=="rules-only" and rules["errors"]==[]
           and rules["source_modules_sha256"]==modules
           and rules["source_tree_sha256"]==old["source"]["source_tree_sha256"]
           and all(rules["phases"][key]["status"]=="not-run" for key in ("build","kernel_replay","axioms")),
           "Original whole-source rules are not kernel replay")
    S.same(C.file_pin(evidence/"source-rules.json"),execution["source_rules"],"Original source-rules receipt")
    for name,expected,schema in (("owned-cases.json",25,"p196.public-full.owned-fixtures.v1"),
                                 ("shared-owned-cases.json",40,"p196.public-full.shared-owned-fixtures.v1")):
        row=read(name)
        C.need(row.get("schema")==schema and row.get("status")=="PASSED"
               and type(row.get("ran")) is int and row["ran"]==row["expected"]==expected
               and row.get("failures")==row.get("errors")==row.get("skipped")==[]
               and len(set(row["methods"]))==len(row["methods"])==expected,"Whole original 25 plus 40 fixtures")
    phases=execution.get("phases")
    C.need(isinstance(phases,list) and phases and len(phases)<=256,"Complete bounded phase lineage")
    seen=set();compile_phase=None
    for phase in phases:
        relative=phase["receipt"]
        C.need(relative not in seen and re.fullmatch(r"phases/[0-9]{3}-[a-z0-9-]+/receipt\.json",relative)
               and phase["status"]=="PASSED","Unique completed original phase")
        seen.add(relative)
        receipt=stream_receipt(evidence,relative,phase["identity"])
        if phase["name"]=="public-shared-compile":
            C.need(compile_phase is None,"One complete original owned compile phase");compile_phase=receipt
    actual_phase={str(p.relative_to(evidence)) for p in (evidence/"phases").glob("*/receipt.json")}
    C.need(seen==actual_phase,"No unreported original phase")
    S.same(compile_phase,manifest["compile_command"],"Product and complete original compile receipt agree")
    index_body=read("native-call-index.json");calls=[];compiled=[];bytes_total=0;call_rows=[]
    for directory in sorted((evidence/"calls").iterdir()):
        C.need(directory.is_dir() and not directory.is_symlink()
               and re.fullmatch("call-[0-9]{5}",directory.name)
               and set(p.name for p in directory.iterdir())=={"receipt.json","stdout.log","stderr.log"},
               "Complete original native-call directory")
        relative=directory.relative_to(evidence).as_posix()+"/receipt.json"
        value=stream_receipt(evidence,relative,cap=16777216);m=value["metadata"]
        C.need(m["kind"]=="lean" and m["object_before"] is None and m["object_after"] is None
               and m["literal_source"] is None,"No original checker or audit credit")
        S.same(m["native"],runtime_key["compiler_native"],"Every original call uses exact official compiler")
        S.same(m["context"],runtime["context"],"Every original call binds the exact retained context")
        bytes_total+=sum(v["bytes"] for v in value["streams"].values());calls.append(value)
        call_rows.append({"path":relative,"identity":C.file_pin(directory/"receipt.json",1048576),
                          "kind":m["kind"],"returncode":value["returncode"]})
        if m["compilation_module"] is not None:compiled.append(value)
    S.same(index_body,{"calls":call_rows,"count":len(calls),"stream_bytes":bytes_total},"Whole original native-call index")
    S.same(read("calls.json"),{"count":len(calls),"bytes":bytes_total,"reserved":0},"Original call budget is closed")
    C.need(bytes_total<=1073741824 and len(calls)<=32768,"Original native-call resource caps")
    S.same(compiled,manifest["compiled_calls"],"Whole original successful compilation receipts")
    S.validate_calls(compiled,context,plan,index,old["source"],runtime_key,S.module_pins(old["files"]))
    previous={str(i):C.pin(C.encoded(earlier[i])) for i in range(index)}
    prefix=read("public-object-prefix.json")
    S.same(prefix["manifests"],previous,"Original prefix manifest lineage")
    expected_files={}
    for i in range(index):
        for name,row in earlier[i]["files"].items():
            C.need(name not in expected_files,"One original prerequisite byte owner");expected_files[name]=row
        C.match(evidence/("shared-batch-%02d-manifest.json"%i),previous[str(i)],16777216)
    S.same(prefix["files"],dict(sorted(expected_files.items())),"Original actual restored prerequisite bytes")
    C.need(prefix["kernel_replay_acceptance"] is False and prefix["inherited_replay_keys"]==0,
           "No original prefix replay credit")
    expected_delivery={"schema":"p196.public-full.shared-artifact-delivery.v1",
        "repository":provider["GITHUB_REPOSITORY"],"head":provider["GITHUB_SHA"],
        "run_id":provider["GITHUB_RUN_ID"],"attempt":provider["GITHUB_RUN_ATTEMPT"],"parts":[]}
    products={a["partition"]:a for a in configuration["original"]["artifacts"] if a["kind"]=="product"}
    for i in range(index):
        a=products[i];expected_delivery["parts"].append({"partition":i,"producer_job":S.job(i),
          "artifact_id":str(a["id"]),"artifact_digest":a["sha256"],"artifact_name":a["name"]})
    S.same(read("artifact-delivery.json"),expected_delivery,"Original exact earlier artifact selection")
    S.same(B.regular_json(root/"public-shared-delivery.json")[1],expected_delivery,"Original outer delivery and native receipt")
    return {"partition":index,"execution":C.file_pin(evidence/"execution.json"),
            "diagnostic_census":C.pin(raw),"runtime_key":runtime_key,"compiled_modules":len(compiled),
            "call_stream_bytes":bytes_total,"old_replay_credit":0,"current_native_acceptance":False}
