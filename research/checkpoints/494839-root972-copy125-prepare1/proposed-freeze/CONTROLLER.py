#!/usr/bin/env python3
"""Isolated exact Root972 fixture33 and copy-only125 preparation; no native target entry."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import resource
import signal
import stat
import subprocess
import sys
import time
import traceback
import urllib.request
import zlib

REPOSITORY="taco-jpg/p196-algorithm"
PACKET="research/checkpoints/494839-root972-copy125-prepare1"
WORKFLOW=".github/workflows/research-root972-copy125-prepare1-once.yml"
PLAN_STATUS="ROOT_FROZEN_COPY125_PREPARATION"
PLAN_PIN={"git_blob":"3f6d7e84cd85b293b7d10b8f5d24884271b1237c","bytes":39357,"sha256":"2792c44d4efc5dced40e8f805075f75635026f3add3dd634d5395d93dd462b6d"}
WORKER_PIN={"git_blob":"cb87275354cbe02a7659017c45d2dcf0716c10a8","bytes":6938,"sha256":"b9a94d516069fde06a46f9e0c0261831b568b99e544a4e31a65750c5b488a800"}
AUTHORITY_PIN={"bytes":3587,"sha256":"778925c5f64fc6690008696754e09ee7bd3780877629b933e6a9fa0429341793","git_blob":"735638e0890ea0ed8c2f448ad7150362ef73a0bc"}
POLICY={"python_workers":3,"concurrent_workers":1,"wall_seconds_per_worker":300,"cpu_seconds_per_worker":300,"memory_bytes":6442450944,"output_file_bytes":33554432,"automatic_retry":False,"source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"full_prepare":True,"copy_125_objects":True,"target_activation":False,"ready_claim":"ONLY_AFTER_ACTUAL_UNCHANGED_PREPARE","canonical_pool_admission":False}
COPY_PLAN_PIN={"git_blob":"c5a2b64da1fd54a55677811fac4223d57c7f83f7","bytes":6453,"sha256":"aa7545b80d71e864403443196f70b08cb93e1c1c52fe4e5d562faa6bcc3773a0"}
PREPARE_WORKER_PIN={"git_blob":"56c65f54d7a583d75a9d6bbe6f52bcc0a225a065","bytes":8316,"sha256":"190075655b880108cee667f246e9d5449cf590e34e519b319bc061c4396a7dab"}
RESTORATION_HELPER_PIN={"git_blob":"36dac0d7bf40502a66bac949cf2dd6ee3e767303","bytes":17775,"sha256":"1bd535c32238a3de242c4cd8f00f2400149e87fb7b81aea0fb9a07ffbc06bd8b"}
BASE=Path("/workspace/scratch/5c8c105226cc")
CONSUMPTION=BASE/"local_first_entry_consumption"
FRESH_RESTORE=BASE/"fresh_restore"
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-root972-copy125-prepare1-"+os.environ["GITHUB_RUN_ID"])
OUT.mkdir(parents=True,exist_ok=False)
TRANSPORT=[]

def need(ok,message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
            "bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}

def checked(raw,pin):
    need(identity(raw)==pin,"Exact immutable input differs")
    return raw

def saved(path,value):
    path=Path(path);path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n",encoding="utf-8")

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        need(newurl.startswith("https://"),"HTTPS redirect required")
        nxt=super().redirect_request(req,fp,code,msg,headers,newurl)
        if nxt is not None:
            nxt.remove_header("Authorization")
        return nxt

OPENER=urllib.request.build_opener(SafeRedirect())

def api(path,maximum):
    req=urllib.request.Request("https://api.github.com/repos/"+REPOSITORY+"/"+path,
        headers={"Authorization":"Bearer "+os.environ["GITHUB_TOKEN"],
                 "Accept":"application/vnd.github+json","User-Agent":"p196-root972-fixtures33"})
    with OPENER.open(req,timeout=60) as response:
        raw=response.read(maximum+1)
    need(len(raw)<=maximum,"Response exceeds exact bounded transport")
    return json.loads(raw)

def blob(pin):
    doc=api("git/blobs/"+pin["git_blob"],max(65536,2*pin["bytes"]+4096))
    need(doc["sha"]==pin["git_blob"] and doc["encoding"]=="base64" and doc["size"]==pin["bytes"],"Blob metadata differs")
    raw=base64.b64decode("".join(doc["content"].split()),validate=True)
    checked(raw,pin)
    TRANSPORT.append({"pin":pin,"method":"GET_GIT_BLOB","requests":1,"retries":0})
    return raw

def content(path,ref):
    doc=api("contents/"+path+"?ref="+ref,1024*1024)
    need(doc["type"]=="file" and doc["encoding"]=="base64","Expected exact Git file")
    raw=base64.b64decode("".join(doc["content"].split()),validate=True)
    need(identity(raw)["git_blob"]==doc["sha"],"File Git identity differs")
    return raw

def activation_guard():
    need(PLAN_STATUS=="ROOT_FROZEN_COPY125_PREPARATION","Disabled copy-only preparation")
    need(os.environ["GITHUB_REPOSITORY"]==REPOSITORY and os.environ["GITHUB_EVENT_NAME"]=="push"
         and os.environ["GITHUB_REF"]=="refs/heads/main"
         and os.environ["GITHUB_RUN_NUMBER"]=="1" and os.environ["GITHUB_RUN_ATTEMPT"]=="1",
         "Not the selected first copy-only preparation run")
    raw=(Path(os.environ["RUNNER_TEMP"])/"root972-copy125-prepare1-ACTIVATE.json").read_bytes()
    head=os.environ["GITHUB_SHA"]
    need(raw==content(PACKET+"/ACTIVATE.json",head),"Activation bytes changed")
    a=json.loads(raw)
    expected={"schema":"P196_ROOT972_COPY125_PREPARATION_ACTIVATION_V1","status":"ROOT_ACTIVATED",
        "task":"root494839-root972-copy125-prepare1","controller":identity(Path(__file__).read_bytes()),
        "workflow":a.get("workflow"),"authority":AUTHORITY_PIN,"fixture_plan":PLAN_PIN,
        "fixture_worker":WORKER_PIN,"copy_plan":COPY_PLAN_PIN,"prepare_worker":PREPARE_WORKER_PIN,
        "stage_commit":a.get("stage_commit"),"target_execution_authorized":False,
        "execution_scope":"PYTHON_FIXTURES_AND_EXACT_COPY_ONLY_PREPARATION_NO_NATIVE_ENTRY"}
    need(a==expected,"Wrong exact copy-only activation")
    stage=a["stage_commit"]
    need(isinstance(stage,str) and re.fullmatch(r"[0-9a-f]{40}",stage),"Prepared stage identity")
    commit=api("commits/"+head,2*1024*1024)
    need([p["sha"] for p in commit["parents"]]==[stage],"Activation is not the exact sole child")
    need(len(commit["files"])==1 and commit["files"][0]["filename"]==PACKET+"/ACTIVATE.json" and
         commit["files"][0]["status"]=="added" and commit["files"][0]["sha"]==identity(raw)["git_blob"],
         "Activation changes more than the sole new activation file")
    authority_raw=blob(AUTHORITY_PIN);authority=json.loads(authority_raw)
    need(authority["schema"]=="P196_ROOT972_COPY125_PREPARATION_AUTHORITY_V1" and
         authority["status"]=="ROOT_FROZEN_COPY125_PREPARATION" and authority["execution_authorized"] is True and
         authority["owner"]=="/root" and authority["target_owner"]=="Root972" and
         authority["target_execution_authorized"] is False and authority["checker_execution_authorized"] is False and
         authority["fixture_plan"]==PLAN_PIN and authority["fixture_worker"]==WORKER_PIN and
         authority["copy_plan"]==COPY_PLAN_PIN and authority["prepare_worker"]==PREPARE_WORKER_PIN and
         authority["restoration_helper"]==RESTORATION_HELPER_PIN and authority["policy"]==POLICY,
         "Wrong exact fixture and copy-only authority")
    stage_files=[(PACKET+"/CONTROLLER.py",a["controller"]),(PACKET+"/AUTHORITY.json",AUTHORITY_PIN),
        (PACKET+"/INPUT_PLAN.json",PLAN_PIN),(PACKET+"/COPY_PLAN.json",COPY_PLAN_PIN),
        (PACKET+"/FIXTURE_WORKER.py",WORKER_PIN),(PACKET+"/PREPARE_WORKER.py",PREPARE_WORKER_PIN),
        (WORKFLOW,a["workflow"])]
    for path,pin in stage_files:checked(content(path,stage),pin)
    run=api("actions/runs/"+os.environ["GITHUB_RUN_ID"],262144)
    need(run["head_sha"]==head and run["run_attempt"]==run["run_number"]==1 and
         run["event"]=="push" and run["path"]==WORKFLOW and run["repository"]["full_name"]==REPOSITORY,
         "Exact separate copy-only workflow run")
    (OUT/"ACTIVATE.json").write_bytes(raw);(OUT/"AUTHORITY.json").write_bytes(authority_raw)
    saved(OUT/"ACTIVATION_CUSTODY.json",{"commit":commit,"run":run,"stage_files":[{"path":p,"pin":v} for p,v in stage_files],
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0})
    return authority

def safe(root,relative):
    p=PurePosixPath(relative)
    need(not p.is_absolute() and p.parts and all(x not in ("",".","..") for x in p.parts),"Unsafe input path")
    q=root
    for part in p.parts:
        q=q/part
        need(not q.is_symlink(),"Symlink input path")
    return q

def hydrate(plan):
    need(plan["schema"]=="P196_ROOT972_FIXTURE33_EXACT_INPUT_PLAN_V1" and plan["counts"]=={
        "files":114,"unique_blobs":100,"bytes":14395615,"tests":33},"Changed exact fixture input scope")
    roots={k:Path(v) for k,v in plan["roots"].items()}
    need(roots=={"local":BASE/"local_firstentry_646137_v2","intake":BASE/"f894_consumers_intake"},"Changed exact fixture roots")
    need(BASE.is_dir() and not BASE.is_symlink() and not any(BASE.iterdir()),"Fixture base is not empty")
    need(not CONSUMPTION.exists() and not FRESH_RESTORE.exists(),"Unexpected real execution/cache state")
    seen=set();cache={};actual=[]
    for row in plan["files"]:
        path=safe(roots[row["root"]],row["path"])
        need(path not in seen,"Repeated fixture path");seen.add(path)
        key=row["pin"]["git_blob"]
        if key not in cache:
            cache[key]=blob(row["pin"])
        raw=checked(cache[key],row["pin"]);raw.decode("utf-8")
        path.parent.mkdir(parents=True,exist_ok=True)
        with path.open("xb") as stream:
            stream.write(raw)
        path.chmod(row["permissions"])
        need(stat.S_IMODE(path.stat().st_mode)==row["permissions"],"Fixture mode differs")
        checked(path.read_bytes(),row["pin"])
        actual.append({"path":str(path),"pin":row["pin"],"permissions":row["permissions"]})
    need(len(actual)==114 and len(cache)==100,"Incomplete fixture hydration")
    saved(OUT/"TEXT_INPUT_READBACK.json",actual)
    return actual

def child_limits():
    resource.setrlimit(resource.RLIMIT_AS,(POLICY["memory_bytes"],POLICY["memory_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU,(POLICY["cpu_seconds_per_worker"],POLICY["cpu_seconds_per_worker"]))
    resource.setrlimit(resource.RLIMIT_FSIZE,(POLICY["output_file_bytes"],POLICY["output_file_bytes"]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    if hasattr(os,"sched_setaffinity"):
        cpus=os.sched_getaffinity(0);os.sched_setaffinity(0,{min(cpus)})

def run_suite(worker,plan_path,suite):
    folder=OUT/suite["id"];folder.mkdir()
    report=folder/"RESULT.json"
    argv=[sys.executable,"-B",str(worker),"--plan",str(plan_path),"--suite",suite["id"],"--report",str(report)]
    env={k:v for k,v in os.environ.items() if not any(x in k.upper() for x in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))}
    env["PYTHONHASHSEED"]="0"
    start=time.monotonic();timed_out=False
    with (folder/"STDOUT.txt").open("wb") as out,(folder/"STDERR.txt").open("wb") as err:
        process=subprocess.Popen(argv,stdout=out,stderr=err,env=env,cwd=str(OUT),
            preexec_fn=child_limits,start_new_session=True)
        saved(folder/"PYTHON_FIXTURE_PROCESS_STARTED.json",{"argv":argv,"pid":process.pid,
            "scope":"PYTHON_FIXTURES_ONLY","test_source":suite["pin"]})
        try:
            code=process.wait(timeout=POLICY["wall_seconds_per_worker"])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    result=json.loads(report.read_bytes()) if report.exists() else None
    ok=(not timed_out and code==0 and result is not None and result["status"]=="PASS_FIXTURES_ONLY"
        and result["tests_run"]==suite["expected_tests"] and not result["boundary_rejections"])
    receipt={"suite":suite["id"],"test_source":suite["pin"],"status":"PASS_FIXTURES_ONLY" if ok else "FAILED_FIXTURES_ONLY",
        "python_exit_code":code,"timed_out":timed_out,"seconds":time.monotonic()-start,
        "result":identity(report.read_bytes()) if report.exists() else None,
        "stdout":identity((folder/"STDOUT.txt").read_bytes()),"stderr":identity((folder/"STDERR.txt").read_bytes()),
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,
        "qualification":"This receipt counts only an unchanged Python test suite; it is not a Lean or provider receipt."}
    saved(folder/"RECEIPT.json",receipt)
    return receipt

def emit():
    for path in sorted(OUT.rglob("*")):
        if not path.is_file():
            continue
        raw=path.read_bytes();encoded=base64.b64encode(zlib.compress(raw,9)).decode("ascii")
        name=str(path.relative_to(OUT));parts=[encoded[i:i+8192] for i in range(0,len(encoded),8192)]
        print("P196_FIXTURE_FILE "+json.dumps({"path":name,"pin":identity(raw),"encoding":"zlib+base64","chunks":len(parts)}),flush=True)
        for index,part in enumerate(parts):
            print("P196_FIXTURE_CHUNK "+json.dumps({"path":name,"index":index,"data":part}),flush=True)
        print("P196_FIXTURE_FILE_END "+json.dumps({"path":name,"pin":identity(raw)}),flush=True)

"""Exact copy-only125 transport. No compiler, checker, proof replay or native target call."""
import importlib.util
import io
import re
import shutil
import tarfile
import types
import urllib.error
import urllib.parse
import zipfile

def core_pin(p):
    return {k:p[k] for k in ("git_blob","bytes","sha256")}

def exact_path(path,pin,mode=None):
    path=Path(path);need(path.is_file() and not path.is_symlink(),"Missing regular restored input")
    size=path.stat().st_size;h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(size).encode()+b"\0");n=0
    with path.open("rb") as f:
        while True:
            b=f.read(1048576)
            if not b: break
            n+=len(b);h.update(b);g.update(b)
    got={"git_blob":g.hexdigest(),"bytes":n,"sha256":h.hexdigest()}
    need(got==core_pin(pin),"Exact copied file identity differs")
    if mode is not None:need(stat.S_IMODE(path.stat().st_mode)==mode,"Exact copied file mode differs")
    return {"path":str(path),"pin":got,"permissions":stat.S_IMODE(path.stat().st_mode)}

def restore_destination(path):
    path=Path(path)
    need(path.is_absolute() and FRESH_RESTORE in path.parents and path.resolve()==path,
         "Restoration path is outside the isolated fresh cache")
    cur=FRESH_RESTORE
    for part in path.relative_to(FRESH_RESTORE).parts:
        need(part not in ("",".",".."),"Invalid restored component")
        cur=cur/part;need(not cur.is_symlink(),"Symlink restoration component")
    return path

def copy_raw(path,raw,pin,mode):
    path=restore_destination(path);checked(raw,core_pin(pin))
    need(not path.exists(),"Restored input already exists")
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    path.chmod(mode)
    return exact_path(path,pin,mode)

def download_exact(url,destination,pin,auth=False,label="fixed archive"):
    need(url.startswith("https://"),"HTTPS archive required")
    headers={"User-Agent":"p196-root972-copy125-data-only"}
    if auth:
        need(urllib.parse.urlsplit(url).hostname=="api.github.com","Token origin differs")
        headers["Authorization"]="Bearer "+os.environ["GITHUB_TOKEN"]
        headers["Accept"]="application/vnd.github+json"
    destination=Path(destination);need(not destination.exists(),"Archive already exists")
    destination.parent.mkdir(parents=True,exist_ok=True)
    row={"kind":"EXACT_COPY_ONLY_DOWNLOAD","label":label,"bytes":0,"status":"INCOMPLETE",
         "requests":1,"retries":0,"redirect_urls_recorded":False,"authorization_forwarded":False}
    TRANSPORT.append(row)
    try:
        request=urllib.request.Request(url,headers=headers)
        with OPENER.open(request,timeout=60) as response,destination.open("xb") as f:
            h=hashlib.sha256();count=0
            while True:
                b=response.read(1048576)
                if not b:break
                count+=len(b);need(count<=pin["bytes"],"Exact archive size exceeded")
                h.update(b);f.write(b)
            f.flush();os.fsync(f.fileno())
        need(count==pin["bytes"] and h.hexdigest()==pin["sha256"],"Exact archive identity differs")
        row.update({"bytes":count,"sha256":h.hexdigest(),"status":"COPIED_EXACT_BYTES"})
        return destination
    except urllib.error.HTTPError as e:
        row.update({"status":"FAILED","http_status":int(e.code)})
        raise RuntimeError("Exact copy-only download failed with HTTP "+str(e.code)) from None
    except urllib.error.URLError:
        row["status"]="FAILED_TRANSPORT"
        raise RuntimeError("Exact copy-only archive transport failed") from None

def original_artifact(spec,folder,label):
    ident=spec.get("artifact_id",spec.get("id"))
    metadata=api("actions/artifacts/"+str(ident),262144)
    need(metadata["id"]==ident and metadata["size_in_bytes"]==spec["bytes"] and
         metadata["digest"]=="sha256:"+spec["sha256"] and metadata["expired"] is False and
         metadata["workflow_run"]["id"]==spec["run_id"] and
         metadata["workflow_run"]["head_sha"]==spec["head"],"Original artifact metadata differs")
    if spec.get("name") is not None:need(metadata["name"]==spec["name"],"Original artifact name differs")
    saved(OUT/(label+"_ARTIFACT_METADATA.json"),metadata)
    return download_exact("https://api.github.com/repos/"+REPOSITORY+"/actions/artifacts/"+str(ident)+"/zip",
                          folder/(label+".zip"),spec,auth=True,label=label)

def stream_zip_member(archive,name,destination,pin,mode):
    need(not name.startswith("/") and "\\" not in name and
         all(x not in ("",".","..") for x in name.split("/")),"Unsafe selected ZIP path")
    destination=restore_destination(destination);need(not destination.exists(),"Selected restored member exists")
    with zipfile.ZipFile(archive) as z:
        entries=[x for x in z.infolist() if x.filename==name]
        need(len(entries)==1,"Missing or repeated exact original member")
        info=entries[0]
        need(not info.is_dir() and not info.flag_bits&1 and
             not stat.S_ISLNK(info.external_attr>>16) and info.file_size==pin["bytes"],
             "Unsafe or wrong-size selected original member")
        destination.parent.mkdir(parents=True,exist_ok=True)
        with z.open(info) as src,destination.open("xb") as dst:
            count=0
            while True:
                b=src.read(1048576)
                if not b:break
                count+=len(b);need(count<=pin["bytes"],"Oversize selected original member")
                dst.write(b)
            dst.flush();os.fsync(dst.fileno())
        need(count==pin["bytes"],"Truncated selected original member")
    destination.chmod(mode)
    return exact_path(destination,pin,mode)

def restore_copy125(plan):
    need(not FRESH_RESTORE.exists() and not CONSUMPTION.exists(),"Unexpected real cache or source consumption")
    FRESH_RESTORE.mkdir()
    archive_root=OUT.parent/("root972-copy125-archives-"+os.environ["GITHUB_RUN_ID"])
    archive_root.mkdir(exist_ok=False)
    raw=blob(plan["transport"]);closure=json.loads(raw)
    need(closure["provider_count"]==len(closure["rows"])==124 and
         closure["raw_totals"]["provider_sources"]==1481532 and
         closure["raw_totals"]["provider_objects"]==97609120,"Wrong exact original124 transport")
    donor=BASE/"local_firstentry_646137_v2/original/a0/HOSTED_RUNNER.py"
    checked(donor.read_bytes(),plan["donor_restorer"])
    sys.dont_write_bytecode=True
    ds=importlib.util.spec_from_file_location("original124_copy_code",donor)
    O=importlib.util.module_from_spec(ds);ds.loader.exec_module(O)
    oldplan=json.loads((donor.parent/"SELECTED124_DEPENDENCY_PLAN.json").read_bytes())
    providers=O.validate_closed_manifest(closure,oldplan)
    need(len(providers)==124,"Original closed-provider validator changed")
    class CarrierAdapter:
        def __init__(self):
            self.closure=closure;self.carrier_cache={};self.archive_path=None
            self.decode_historical=types.MethodType(O.Run.decode_historical,self)
            self.zip_member=types.MethodType(O.Run.zip_member,self)
            self.accepted_zip=types.MethodType(O.Run.accepted_zip,self)
            self.restore_one=types.MethodType(O.Run.restore_one,self)
        def physical_carrier(self,pin):
            exact={p["pin"]["git_blob"]:p["pin"] for p in closure["physical_git_inputs"]}
            need(pin["git_blob"] in exact and core_pin(exact[pin["git_blob"]])==core_pin(pin),
                 "Unselected physical original carrier")
            if pin["git_blob"] not in self.carrier_cache:self.carrier_cache[pin["git_blob"]]=blob(core_pin(pin))
            return checked(self.carrier_cache[pin["git_blob"]],core_pin(pin))
        def original_actions_archive(self):
            if self.archive_path is None:
                self.archive_path=original_artifact(plan["original334_archive"],archive_root,"ORIGINAL334")
            return self.archive_path
        def fetch_source(self,*args):
            raise RuntimeError("No ordinary-file route is selected in the exact original124 plan")
    adapter=CarrierAdapter();files=[];provider_rows=[]
    need(set(closure["topological_order"])==set(providers) and
         len(closure["topological_order"])==124,"Exact original124 dependency order")
    for module in closure["topological_order"]:
        row=providers[module]
        restored={}
        for kind,folder,suffix in (("source","sources",".lean"),("object","lib",".olean")):
            payload=adapter.restore_one(row,kind)
            destination=Path(plan["roots"]["providers"])/folder/(module.replace(".","/")+suffix)
            got=copy_raw(destination,payload,row["raw_"+kind],0o444);files.append(got);restored[kind]=got
        provider_rows.append({"module":module,"files":restored,
            "original_authority":row["original_authority"],"native_actions":0,"provider_builds":0,"provider_replays":0})
    need(sum(r["files"]["source"]["pin"]["bytes"] for r in provider_rows)==1481532 and
         sum(r["files"]["object"]["pin"]["bytes"] for r in provider_rows)==97609120,"Exact original124 copied totals")
    carrier_raw=blob(plan["local_f894_carrier"]);carrier=json.loads(carrier_raw)
    need(carrier["schema"]=="p196.lossless-original-olean-carrier.v1" and carrier["codec"]=="zlib-base64" and
         carrier["source"]=="f894740007f227d4f45507d8b9ca9620a8dc8d90" and
         carrier["raw"]==plan["local_f894_object"],"Wrong original F894 carrier")
    compressed=base64.b64decode(carrier["data"],validate=True)
    need(len(compressed)==carrier["compressed"]["bytes"] and hashlib.sha256(compressed).hexdigest()==carrier["compressed"]["sha256"],
         "Original F894 compressed identity differs")
    decoder=zlib.decompressobj();payload=decoder.decompress(compressed,carrier["raw"]["bytes"]+1)
    need(decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail,"Incomplete F894 compressed stream")
    checked(payload,carrier["raw"])
    module=carrier["module"];localroot=Path(plan["roots"]["local_provider"])
    source=BASE/"f894_consumers_intake/input/f894_original/source/P196/Direct196Overflow/BFiveNineTenFifteenFourSixth.lean.txt"
    source_raw=source.read_bytes();need(identity(source_raw)["git_blob"]==carrier["source"],"Original F894 source identity")
    localfiles={}
    for kind,folder,suffix,data,pin in (("source","sources",".lean",source_raw,identity(source_raw)),
                                       ("object","lib",".olean",payload,carrier["raw"])):
        got=copy_raw(localroot/folder/(module.replace(".","/")+suffix),data,pin,0o444)
        files.append(got);localfiles[kind]=got
    provider_rows.append({"module":module,"files":localfiles,"original_carrier":plan["local_f894_carrier"],
                         "native_actions":0,"provider_builds":0,"provider_replays":0})
    saved(OUT/"ACTUAL_PROVIDER_COPY125.json",{"schema":"P196_ROOT972_COPY_ONLY125_ACTUAL_RESTORATION_V1",
        "status":"EXACT_SOURCE_OBJECT_BYTES_COPIED","rows":provider_rows,"provider_count":125,
        "original124_transport":plan["transport"],"source_compiler_calls":0,"provider_compiler_calls":0,
        "checker_calls":0,"canonical_pool_admission":False})
    runtime_raw=blob(plan["runtime_readiness"]);R=json.loads(runtime_raw)
    need(R["status"]=="PASS_EXACT_RUNTIME_CUSTODY_NO_NATIVE" and not R["failures"] and
         R["toolchain"]==plan["roots"]["toolchain"] and R["checker_root"]==plan["roots"]["checker"] and
         len(R["records"])==1476 and len(R["official_checker_source_records"])==21,
         "Exact inherited runtime input manifest differs")
    toolchain=Path(plan["roots"]["toolchain"]);checkerroot=Path(plan["roots"]["checker"])
    selected={}
    checker_row=None
    for row in R["records"]:
        need(row["pass"] is True,"Prior runtime record was not qualified")
        p=Path(row["actual"]["path"])
        if toolchain in p.parents:
            relative=str(p.relative_to(toolchain));need(relative not in selected,"Duplicate selected SDK path")
            selected[relative]=row["actual"]
        else:
            need(p==checkerroot/".lake/build/bin/lean4checker" and checker_row is None,
                 "Unexpected runtime path")
            checker_row=row["actual"]
    need(len(selected)==1475 and checker_row is not None and core_pin(checker_row)==plan["checker_archive"]["object"],
         "Exact standard/runtime/checker partition")
    sdk=plan["official_sdk"];sdk_path=archive_root/"lean-4.19.0-linux.tar.zst"
    download_exact(sdk["url"],sdk_path,sdk,label="OFFICIAL_LEAN419_DATA")
    need(shutil.which("zstd") and sys.version_info>=(3,12),"Exact SDK data decompressor unavailable")
    utility_env={k:v for k,v in os.environ.items() if not any(x in k.upper() for x in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))}
    process=subprocess.Popen(["zstd","-d","-q","-c",str(sdk_path)],stdout=subprocess.PIPE,stderr=subprocess.PIPE,
                             env=utility_env,start_new_session=True)
    copied=set()
    try:
        with tarfile.open(fileobj=process.stdout,mode="r|") as tf:
            for item in tf:
                parts=PurePosixPath(item.name).parts
                need(parts and parts[0]=="lean-4.19.0-linux" and ".." not in parts and not item.name.startswith("/"),
                     "SDK archive root differs")
                relative="/".join(parts[1:])
                if relative not in selected:continue
                expected=selected[relative]
                need(relative not in copied and item.isfile() and item.size==expected["bytes"],
                     "Wrong or repeated selected SDK member")
                src=tf.extractfile(item);need(src is not None,"Selected SDK member is unreadable")
                data=src.read(expected["bytes"]+1)
                got=copy_raw(expected["path"],data,expected,expected["permissions"])
                files.append(got);copied.add(relative)
        process.stdout.close()
        utility_error=process.stderr.read(65537)
        need(len(utility_error)<=65536 and process.wait(timeout=60)==0,"SDK data decompression failed")
    except BaseException:
        if process.poll() is None:os.killpg(process.pid,signal.SIGKILL);process.wait()
        raise
    finally:
        if process.stdout is not None:process.stdout.close()
        if process.stderr is not None:process.stderr.close()
    need(copied==set(selected),"Incomplete exact SDK selection")
    saved(OUT/"SDK_DECOMPRESSION_PROCESS.json",{"utility":"zstd","utility_processes":1,"source_compiler_calls":0,
        "checker_calls":0,"selected_files":len(copied),"exact_archive":sdk,"stderr":identity(utility_error)})
    checker_archive=original_artifact(plan["checker_archive"],archive_root,"ORIGINAL_CHECKER")
    source_index=json.loads(blob(plan["checker_source_index"]))
    runtime_record=json.loads(blob(plan["checker_runtime_record"]))
    member=next((x for x in source_index["members"] if x["path"]==plan["checker_archive"]["member"]),None)
    need(member is not None and member["identity"]==plan["checker_archive"]["object"] and
         member["archive_locator"]["artifact_id"]==plan["checker_archive"]["id"] and
         runtime_record["checker_output"]["identity"]==plan["checker_archive"]["object"],
         "Original checker member provenance differs")
    files.append(stream_zip_member(checker_archive,plan["checker_archive"]["member"],checker_row["path"],
                                   checker_row,checker_row["permissions"]))
    archive_member=next((x for x in source_index["members"] if x["path"]=="official-checker.tar.gz"),None)
    need(archive_member is not None and archive_member["identity"]==runtime_record["checker_source_archive"]["identity"],
         "Original official checker source archive differs")
    with zipfile.ZipFile(checker_archive) as z:
        info=z.getinfo("official-checker.tar.gz")
        need(info.file_size==archive_member["identity"]["bytes"],"Checker source archive size differs")
        checker_sources=checked(z.read(info),archive_member["identity"])
    expected_sources={x["path"]:x["actual"] for x in R["official_checker_source_records"]}
    found=set()
    prefix="lean4checker-e11f65c651edd58d68ba260015d2bfde5102cd7f/"
    with tarfile.open(fileobj=io.BytesIO(checker_sources),mode="r:gz") as tf:
        for item in tf:
            if not item.name.startswith(prefix):continue
            relative=item.name[len(prefix):]
            if relative not in expected_sources:continue
            expected=expected_sources[relative]
            need(relative not in found and item.isfile() and item.size==expected["bytes"],
                 "Wrong official checker source member")
            src=tf.extractfile(item);need(src is not None,"Unreadable checker source member")
            data=src.read(expected["bytes"]+1)
            files.append(copy_raw(expected["path"],data,expected,expected["permissions"]));found.add(relative)
    need(found==set(expected_sources),"Incomplete original checker source custody")
    need(len(files)==250+1476+21 and len({x["path"] for x in files})==len(files),
         "Wrong complete copied-file scope")
    actual={"schema":"P196_ROOT972_COPY125_AND_RUNTIME_ACTUAL_V1","status":"EXACT_COPY125_AND_RUNTIME_RESTORED",
        "provider_modules":[x["module"] for x in provider_rows],"provider_rows":provider_rows,"files":files,
        "historical_runtime_readiness":plan["runtime_readiness"],"new_actual_copy_readback":True,
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"lean_version_probes":0,
        "target_entries":[],"utility_decompression_processes":1,"canonical_pool_admission":False}
    saved(OUT/"ACTUAL_RESTORATION.json",actual)
    return actual

def prepare_limits():
    resource.setrlimit(resource.RLIMIT_AS,(POLICY["memory_bytes"],POLICY["memory_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU,(900,900))
    resource.setrlimit(resource.RLIMIT_FSIZE,(POLICY["output_file_bytes"],POLICY["output_file_bytes"]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    if hasattr(os,"sched_setaffinity"):
        cpus=os.sched_getaffinity(0);os.sched_setaffinity(0,{min(cpus)})

def run_prepare_worker():
    folder=OUT/"copy_preparation";folder.mkdir()
    worker=OUT/"PREPARE_WORKER.py";worker.write_bytes(blob(PREPARE_WORKER_PIN))
    report=folder/"RESULT.json"
    argv=[sys.executable,"-B",str(worker),"--plan",str(OUT/"COPY_PLAN.json"),
          "--fixture-plan",str(OUT/"INPUT_PLAN.json"),"--restoration",str(OUT/"ACTUAL_RESTORATION.json"),
          "--report",str(report)]
    env={k:v for k,v in os.environ.items() if not any(x in k.upper() for x in ("TOKEN","SECRET","PASSWORD","CREDENTIAL"))}
    env["PYTHONHASHSEED"]="0"
    started=time.monotonic();timed_out=False
    with (folder/"STDOUT.txt").open("xb") as out,(folder/"STDERR.txt").open("xb") as err:
        process=subprocess.Popen(argv,stdout=out,stderr=err,env=env,cwd=OUT,
                                 preexec_fn=prepare_limits,start_new_session=True)
        saved(folder/"PYTHON_COPY_ONLY_PROCESS_STARTED.json",{"argv":argv,"pid":process.pid,
            "scope":"UNCHANGED_ADAPTER_PREPARE_FUNCTION_ONLY","source_compiler_calls":0,"checker_calls":0})
        try:code=process.wait(timeout=900)
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    result=json.loads(report.read_bytes()) if report.exists() else None
    ok=(not timed_out and code==0 and result is not None and
        result["status"]=="PASS_ACTUAL_COPY_ONLY_PREPARATION_UNENTERED" and
        result["provider_count"]==125 and result["target_execution_authorized"] is False and
        result["source_compiler_calls"]==result["provider_compiler_calls"]==result["checker_calls"]==0 and
        not result["boundary_rejections"])
    receipt={"status":"PASS_COPY_ONLY_PREPARATION" if ok else "FAILED_COPY_ONLY_PREPARATION",
        "exit_code":code,"timed_out":timed_out,"elapsed_seconds":time.monotonic()-started,
        "worker":PREPARE_WORKER_PIN,"result":identity(report.read_bytes()) if report.exists() else None,
        "stdout":identity((folder/"STDOUT.txt").read_bytes()),"stderr":identity((folder/"STDERR.txt").read_bytes()),
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"target_execution_authorized":False}
    saved(folder/"RECEIPT.json",receipt)
    return receipt,result

def main():
    authority=activation_guard()
    plan_raw=blob(PLAN_PIN);plan=json.loads(plan_raw)
    copy_raw_plan=blob(COPY_PLAN_PIN);copy_plan=json.loads(copy_raw_plan)
    need(plan["tests"]==authority["tests"] and copy_plan["fixture_plan"]==PLAN_PIN and
         copy_plan["fixture_worker"]==WORKER_PIN and copy_plan["native_entry_authorized"] is False and
         copy_plan["schema"]=="P196_ROOT972_COPY125_PREPARATION_PLAN_V1","Changed exact data-only scope")
    (OUT/"INPUT_PLAN.json").write_bytes(plan_raw);(OUT/"COPY_PLAN.json").write_bytes(copy_raw_plan)
    inputs=hydrate(plan)
    worker=OUT/"FIXTURE_WORKER.py";worker.write_bytes(blob(WORKER_PIN))
    results=[run_suite(worker,OUT/"INPUT_PLAN.json",suite) for suite in plan["tests"]]
    need(not CONSUMPTION.exists() and not FRESH_RESTORE.exists(),"Fixture crossed the real-cache boundary")
    for row in inputs:checked(Path(row["path"]).read_bytes(),row["pin"])
    fixtures_ok=all(r["status"]=="PASS_FIXTURES_ONLY" for r in results)
    if not fixtures_ok:
        saved(OUT/"SUMMARY.json",{"schema":"P196_ROOT972_COPY125_PREPARATION_SUMMARY_V1",
            "status":"FAILED_FIXTURES_NO_COPY_PREPARATION","fixtures":results,"provider_objects_copied":0,
            "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"ready":False,
            "target_execution_authorized":False,"targets_entered":[]})
        return 1
    resource.setrlimit(resource.RLIMIT_AS,(POLICY["memory_bytes"],POLICY["memory_bytes"]))
    if hasattr(os,"sched_setaffinity"):
        cpus=os.sched_getaffinity(0);os.sched_setaffinity(0,{min(cpus)})
    restoration=restore_copy125(copy_plan)
    receipt,actual=run_prepare_worker()
    need(not CONSUMPTION.exists(),"A source-consumption path was created")
    for row in inputs:checked(Path(row["path"]).read_bytes(),row["pin"])
    for row in restoration["files"]:exact_path(row["path"],row["pin"],row["permissions"])
    success=receipt["status"]=="PASS_COPY_ONLY_PREPARATION"
    ready_path=BASE/"local_firstentry_646137_v2/contexts/646137/READY.json"
    if success:
        need(ready_path.is_file() and identity(ready_path.read_bytes())==actual["ready"],"Actual READY changed")
        (OUT/"ACTUAL_READY.json").write_bytes(ready_path.read_bytes())
    summary={"schema":"P196_ROOT972_COPY125_PREPARATION_SUMMARY_V1",
        "status":"PASS_FIXTURE33_AND_ACTUAL_COPY_ONLY_PREPARATION" if success else "FAILED_COPY_ONLY_PREPARATION",
        "fixture_tests_expected":33,"fixtures":results,"copy_only_preparation":receipt,
        "provider_objects_copied":125,"copied_raw_runtime_and_provider_files":len(restoration["files"]),
        "python_worker_processes":3,"zstd_data_decompression_processes":1,
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"lean_version_probes":0,
        "ready":identity(ready_path.read_bytes()) if success else None,
        "targets_entered":[],"target_execution_authorized":False,"canonical_pool_admission":False,
        "historical_authority_qualification":copy_plan["historical_authority_qualification"],
        "qualification":"Actual33 Python tests and unchanged copy-only preparation. No original target, provider proof, Lean version probe or checker is executed. Root972 retains any later native entry decision."}
    saved(OUT/"SUMMARY.json",summary)
    return 0 if success else 1

if __name__=="__main__":
    result=1
    try:
        result=main()
    except BaseException as error:
        saved(OUT/"CONTROLLER_FAILURE.json",{"status":"FAILED_COPY_ONLY_PREPARATION_JOB","error_type":type(error).__name__,
            "error":str(error),"traceback":traceback.format_exc(),"source_compiler_calls":0,
            "provider_compiler_calls":0,"checker_calls":0,"targets_entered":[],"ready":False})
    finally:
        saved(OUT/"TRANSPORT.json",TRANSPORT)
        emit()
    sys.exit(result)
