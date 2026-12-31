#!/usr/bin/env python3
"""Copy125 prepare2: reuse original33 evidence, restore exact two raw objects, no native entry."""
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
PACKET="research/checkpoints/494839-root972-copy125-prepare2"
WORKFLOW=".github/workflows/research-root972-copy125-prepare2-once.yml"
PLAN_STATUS="DISABLED_PENDING_COMPLETE_CONTROL_PEER"
PLAN_PIN={"git_blob":"3f6d7e84cd85b293b7d10b8f5d24884271b1237c","bytes":39357,"sha256":"2792c44d4efc5dced40e8f805075f75635026f3add3dd634d5395d93dd462b6d"}
WORKER_PIN={"git_blob":"cb87275354cbe02a7659017c45d2dcf0716c10a8","bytes":6938,"sha256":"b9a94d516069fde06a46f9e0c0261831b568b99e544a4e31a65750c5b488a800"}
AUTHORITY_PIN={"git_blob":"4ac4afc239e304e9ae5f65fe646f0c9fda871830","bytes":4919,"sha256":"127305c1c04577dfb2565518698000277995bf4d170fb7d22f0067fef40047af"}
POLICY={"python_workers":1,"concurrent_workers":1,"wall_seconds_per_worker":300,"cpu_seconds_per_worker":300,"memory_bytes":6442450944,"output_file_bytes":33554432,"automatic_retry":False,"source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"full_prepare":True,"copy_125_objects":True,"target_activation":False,"ready_claim":"ONLY_AFTER_ACTUAL_UNCHANGED_PREPARE","canonical_pool_admission":False,"fixture_workers":0,"reused_original_fixture_tests":33}
COPY_PLAN_PIN={"git_blob":"b8bf65fa57af8793cb69bcbe6c1e0077361bb70d","bytes":8368,"sha256":"192f98d6dea2d03161e1e8433ec5c078c162b451fd16f84905a22d393245bd5f"}
PREPARE_WORKER_PIN={"git_blob":"56c65f54d7a583d75a9d6bbe6f52bcc0a225a065","bytes":8316,"sha256":"190075655b880108cee667f246e9d5449cf590e34e519b319bc061c4396a7dab"}
RESTORATION_HELPER_PIN={"git_blob":"5dadc3d39d52d9b7ab47c27d7f84f0444ca35e81","bytes":13494,"sha256":"c0ba2f97f05b9f1c61e654132c2d1501d458fab07d129cd61dd75d410cce6c60"}
MEASURED_HELPERS_PIN={"git_blob":"6ececac0ab0dbef8df2b4f3afe851125c48d7e7c","bytes":10349,"sha256":"37c25f61933dab1629f40b03ad67ef288b8eab5907dae493b7c12f5e8f494f0f"}
RAW_ROUTES_PIN={"git_blob":"d7043592ab65f7fd4c6bec52c05bda662fd49e03","bytes":20057,"sha256":"76243d054539bec2ff8208eaa4770786b8464f661dbbf90577794892a2f5d786"}
ORIGINAL33_REUSE_PIN={"git_blob":"718a2a5387ffc027cd26d89c2b816a92731d08cf","bytes":10585,"sha256":"7d8eb747d6e8e094f82061808040a6ce678df9dc24726a5d63f1d84513e51dda"}
BASE=Path("/workspace/scratch/5c8c105226cc")
CONSUMPTION=BASE/"local_first_entry_consumption"
FRESH_RESTORE=BASE/"fresh_restore"
OUT=Path(os.environ["RUNNER_TEMP"])/("p196-root972-copy125-prepare2-"+os.environ["GITHUB_RUN_ID"])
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
    need(PLAN_STATUS=="ROOT_FROZEN_COPY125_PREPARATION2","Disabled copy-only preparation")
    need(os.environ["GITHUB_REPOSITORY"]==REPOSITORY and os.environ["GITHUB_EVENT_NAME"]=="push"
         and os.environ["GITHUB_REF"]=="refs/heads/main"
         and os.environ["GITHUB_RUN_NUMBER"]=="1" and os.environ["GITHUB_RUN_ATTEMPT"]=="1",
         "Not the selected first copy-only preparation run")
    raw=(Path(os.environ["RUNNER_TEMP"])/"root972-copy125-prepare2-ACTIVATE.json").read_bytes()
    head=os.environ["GITHUB_SHA"]
    need(raw==content(PACKET+"/ACTIVATE.json",head),"Activation bytes changed")
    a=json.loads(raw)
    expected={"schema":"P196_ROOT972_COPY125_PREPARATION2_ACTIVATION_V1","status":"ROOT_ACTIVATED",
        "task":"root494839-root972-copy125-prepare2","controller":identity(Path(__file__).read_bytes()),
        "workflow":a.get("workflow"),"authority":AUTHORITY_PIN,"fixture_plan":PLAN_PIN,
        "fixture_worker":WORKER_PIN,"copy_plan":COPY_PLAN_PIN,"prepare_worker":PREPARE_WORKER_PIN,
        "original33_reuse":ORIGINAL33_REUSE_PIN,"raw_routes":RAW_ROUTES_PIN,
        "stage_commit":a.get("stage_commit"),"target_execution_authorized":False,
        "execution_scope":"REUSE_ORIGINAL33_AND_EXACT_COPY_ONLY_PREPARATION_NO_NATIVE_ENTRY"}
    need(a==expected,"Wrong exact copy-only activation")
    stage=a["stage_commit"]
    need(isinstance(stage,str) and re.fullmatch(r"[0-9a-f]{40}",stage),"Prepared stage identity")
    commit=api("commits/"+head,2*1024*1024)
    need([p["sha"] for p in commit["parents"]]==[stage],"Activation is not the exact sole child")
    need(len(commit["files"])==1 and commit["files"][0]["filename"]==PACKET+"/ACTIVATE.json" and
         commit["files"][0]["status"]=="added" and commit["files"][0]["sha"]==identity(raw)["git_blob"],
         "Activation changes more than the sole new activation file")
    authority_raw=blob(AUTHORITY_PIN);authority=json.loads(authority_raw)
    need(authority["schema"]=="P196_ROOT972_COPY125_PREPARATION2_AUTHORITY_V1" and
         authority["status"]=="ROOT_FROZEN_COPY125_PREPARATION2" and authority["execution_authorized"] is True and
         authority["owner"]=="/root" and authority["target_owner"]=="Root972" and
         authority["target_execution_authorized"] is False and authority["checker_execution_authorized"] is False and
         authority["fixture_plan"]==PLAN_PIN and authority["fixture_worker"]==WORKER_PIN and
         authority["copy_plan"]==COPY_PLAN_PIN and authority["prepare_worker"]==PREPARE_WORKER_PIN and
         authority["restoration_helper"]==RESTORATION_HELPER_PIN and authority["policy"]==POLICY and
         authority["measured_helpers"]==MEASURED_HELPERS_PIN and authority["raw_routes"]==RAW_ROUTES_PIN and
         authority["original33_reuse"]==ORIGINAL33_REUSE_PIN and
         authority["execution_scope"]=="REUSE_ORIGINAL33_AND_EXACT_COPY_ONLY_PREPARATION_NO_NATIVE_ENTRY",
         "Wrong exact fixture and copy-only authority")
    stage_files=[(PACKET+"/CONTROLLER.py",a["controller"]),(PACKET+"/AUTHORITY.json",AUTHORITY_PIN),
        (PACKET+"/INPUT_PLAN.json",PLAN_PIN),(PACKET+"/COPY_PLAN.json",COPY_PLAN_PIN),
        (PACKET+"/FIXTURE_WORKER.py",WORKER_PIN),(PACKET+"/PREPARE_WORKER.py",PREPARE_WORKER_PIN),
        (PACKET+"/RAW_ROUTES.json",RAW_ROUTES_PIN),(PACKET+"/ORIGINAL33_REUSE.json",ORIGINAL33_REUSE_PIN),
        (PACKET+"/MEASURED_HELPERS.py",MEASURED_HELPERS_PIN),(PACKET+"/RESTORATION_HELPER.py",RESTORATION_HELPER_PIN),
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

def reuse_original33(plan,authority):
    need(authority["original33_reuse"]==ORIGINAL33_REUSE_PIN,"Changed original33 reuse authority")
    descriptor_raw=blob(ORIGINAL33_REUSE_PIN);descriptor=json.loads(descriptor_raw)
    need(descriptor["schema"]=="P196_ROOT972_COPY125_PREPARE2_ORIGINAL33_REUSE_V1" and
         descriptor["input_plan"]==PLAN_PIN and descriptor["fixture_worker"]==WORKER_PIN and
         descriptor["counts"]=={"tests_previously_passed":33,"suites":2,"fixture_processes_in_prepare2":0,
             "new_fixture_tests":0,"raw_evidence_members":17},"Wrong exact original33 reuse")
    inventory_raw=blob(descriptor["inventory"]);inventory=json.loads(inventory_raw)
    review_raw=blob(descriptor["root_review"]);review=json.loads(review_raw)
    need(inventory["schema"]=="P196_ROOT494839_COPY125_ORIGINAL_CUSTODY_V1" and
         inventory["raw_files"]==len(inventory["files"])==20 and inventory["raw_bytes"]==163201 and
         inventory["all_raw_blobs_published"] is True and inventory["all_raw_identity_checks_passed"] is True,
         "Original fixture custody differs")
    need(review["status"]=="THIRTY_THREE_TESTS_PASS_RESTORATION_REJECTED" and
         review["inventory"]==descriptor["inventory"] and review["failure"]==descriptor["original_failure"] and
         review["ready"] is False and review["target_entries"]==[] and
         review["source_compiler_calls"]==review["provider_compiler_calls"]==review["checker_calls"]==0,
         "Original failed preparation was reclassified")
    for record in (descriptor,inventory,review):
        need(record["run"]==52952967906 and record["job"]==163946887642 and
             record["head"]=="c95ade4627f92dced936824c48e82e0cfc148fb9","Wrong original fixture run")
    indexed={row["path"]:core_pin(row) for row in inventory["files"]}
    need(len(indexed)==20 and len(descriptor["members"])==17,"Repeated original fixture member")
    original={};root=OUT/"prepare1_original"
    for row in descriptor["members"]:
        path=row["path"]
        need(path not in original and indexed.get(path)==row["pin"],"Unbound original fixture member")
        raw=blob(row["pin"]);destination=safe(root,path)
        destination.parent.mkdir(parents=True,exist_ok=True)
        with destination.open("xb") as stream:stream.write(raw)
        original[path]=raw
    (root/"ROOT_INVENTORY.json").write_bytes(inventory_raw)
    (root/"ROOT_REVIEW.json").write_bytes(review_raw)
    checked(original["INPUT_PLAN.json"],PLAN_PIN);checked(original["FIXTURE_WORKER.py"],WORKER_PIN)
    checked(original["AUTHORITY.json"],descriptor["authority"])
    checked(original["COPY_PLAN.json"],descriptor["original_copy_plan"])
    checked(original["CONTROLLER_FAILURE.json"],descriptor["original_failure"])
    oldplan=json.loads(original["INPUT_PLAN.json"])
    need(oldplan==plan and oldplan["tests"]==authority["tests"],"Original fixture inputs changed")
    oldact=json.loads(original["ACTIVATE.json"]);custody=json.loads(original["ACTIVATION_CUSTODY.json"])
    need(oldact["controller"]==descriptor["controller"] and oldact["authority"]==descriptor["authority"] and
         oldact["workflow"]==descriptor["workflow"] and oldact["fixture_plan"]==PLAN_PIN and
         oldact["fixture_worker"]==WORKER_PIN and oldact["copy_plan"]==descriptor["original_copy_plan"] and
         oldact["stage_commit"]==descriptor["stage"] and oldact["target_execution_authorized"] is False,
         "Original activation joins differ")
    need(custody["run"]["id"]==descriptor["run"] and custody["run"]["head_sha"]==descriptor["head"] and
         custody["commit"]["sha"]==descriptor["head"] and
         [p["sha"] for p in custody["commit"]["parents"]]==[descriptor["stage"]],
         "Original activation custody differs")
    failure=json.loads(original["CONTROLLER_FAILURE.json"])
    need(failure["status"]=="FAILED_COPY_ONLY_PREPARATION_JOB" and
         failure["error"]=="Original JSON file-carrier schema differs" and failure["error_type"]=="VerificationError" and
         failure["ready"] is False and failure["targets_entered"]==[] and
         failure["source_compiler_calls"]==failure["provider_compiler_calls"]==failure["checker_calls"]==0,
         "Original restoration failure was changed")
    results=[]
    need([s["id"] for s in descriptor["suites"]]==[s["id"] for s in plan["tests"]],"Original suite order differs")
    for suite,expected in zip(plan["tests"],descriptor["suites"]):
        prefix=suite["id"]+"/";receipt=json.loads(original[prefix+"RECEIPT.json"])
        result=json.loads(original[prefix+"RESULT.json"])
        started=json.loads(original[prefix+"PYTHON_FIXTURE_PROCESS_STARTED.json"])
        need(expected["expected_tests"]==suite["expected_tests"] and expected["test_source"]==suite["pin"] and
             receipt["suite"]==result["suite"]==suite["id"] and
             receipt["test_source"]==result["test_source"]==started["test_source"]==suite["pin"],
             "Original test source or suite differs")
        need(receipt["status"]==result["status"]=="PASS_FIXTURES_ONLY" and receipt["python_exit_code"]==0 and
             receipt["timed_out"] is False and result["schema"]=="P196_ROOT972_FIXTURE_SUITE_RECEIPT_V1" and
             result["tests_run"]==result["expected_tests"]==suite["expected_tests"] and
             result["tests"]==expected["expected_test_names"] and len(result["tests"])==suite["expected_tests"],
             "Original tests did not all pass")
        need(all(result[k]==[] for k in ("boundary_rejections","errors","failures","input_integrity_errors","skipped")) and
             result["expected_failures"]==result["unexpected_successes"]==0 and
             result["ready_created"] is False and result["real_consumption_exists"] is False and
             result["real_fresh_restore_exists"] is False and result["canonical_pool_admission"] is False,
             "Original test boundary is not clean")
        for record in (receipt,result):
            need(record["source_compiler_calls"]==record["provider_compiler_calls"]==record["checker_calls"]==0,
                 "Original fixture claimed a native action")
        for key,filename in (("result","RESULT.json"),("stdout","STDOUT.txt"),("stderr","STDERR.txt")):
            checked(original[prefix+filename],receipt[key])
        need(original[prefix+"STDERR.txt"]==b"" and started["scope"]=="PYTHON_FIXTURES_ONLY" and
             started["argv"][5:7]==["--suite",suite["id"]] and
             started["argv"][2].endswith("/p196-root972-copy125-prepare1-52952967906/FIXTURE_WORKER.py"),
             "Original process or stderr differs")
        original_review=next((r for r in review["fixture_receipts"] if r["suite"]==suite["id"]),None)
        need(original_review is not None and original_review["status"]=="PASS_FIXTURES_ONLY" and
             original_review["receipt"]==identity(original[prefix+"RECEIPT.json"]) and
             original_review["result"]==identity(original[prefix+"RESULT.json"]),"Root fixture qualification differs")
        results.append({"suite":suite["id"],"status":"REUSED_ORIGINAL_PASS_FIXTURES_ONLY",
            "original_run":descriptor["run"],"receipt":identity(original[prefix+"RECEIPT.json"]),
            "result":identity(original[prefix+"RESULT.json"]),"tests_previously_passed":suite["expected_tests"],
            "new_fixture_processes":0})
    saved(OUT/"ORIGINAL33_REUSE.json",{"schema":"P196_ROOT972_ORIGINAL33_REUSE_RECEIPT_V1",
        "descriptor":ORIGINAL33_REUSE_PIN,"results":results,"new_fixture_processes":0,"new_fixture_tests":0,
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"target_entries":[],
        "qualification":descriptor["original_synthetic_probes"]})
    return results

def prepare2_raw_routes(plan,providers):
    need(plan["raw_route_override"]==RAW_ROUTES_PIN,"Changed exact two-row override")
    descriptor_raw=blob(RAW_ROUTES_PIN);descriptor=json.loads(descriptor_raw)
    need(descriptor["schema"]=="P196_ROOT972_COPY125_PREPARE2_TWO_EXACT_RAW_ROUTES_V1" and
         descriptor["original_transport"]==plan["transport"] and descriptor["original_donor"]==plan["donor_restorer"] and
         descriptor["counts"]=={"intercepted_object_rows":2,"unchanged_source_routes":124,
            "unchanged_original_object_routes":122,"extra_f894_provider":1},"Wrong exact raw-route scope")
    matrix_raw=blob(descriptor["schema_matrix"]);matrix=json.loads(matrix_raw)
    decoded_raw=blob(descriptor["decoded_original_receipt"]);decoded=json.loads(decoded_raw)
    need(len(matrix)==10 and len(decoded)==len(descriptor["rows"])==2,"Wrong measured original schema set")
    routes={}
    for route in descriptor["rows"]:
        module=route["module"];row=route["original_row"]
        need(module not in routes and providers.get(module)==row and row["module"]==module and
             core_pin(row["raw_object"])==route["raw_object"] and
             row["object_transport"]["kind"]=="historical_encoded_object" and
             row["object_transport"]["codec"]=="json-zlib-base64-file",
             "Changed complete original row or exact raw identity")
        original=next((r for r in decoded if r["module"]==module),None)
        observed=next((r for r in matrix if r["module"]==module),None)
        need(original==route["decoded_record"] and observed is not None and
             original["schema"]==observed["schema"]==route["original_schema"] and
             original["member"]==observed["member"]==row["object_transport"]["member"] and
             core_pin(original["carrier"])==core_pin(observed["carrier"])==core_pin(row["object_transport"]["physical"][0]) and
             core_pin(original["object"])==core_pin(observed["raw"])==route["raw_object"] and
             original["source_compiler_calls"]==original["checker_calls"]==0,
             "Decoded original object does not match its retained carrier route")
        routes[module]=route
    need(set(routes)=={
        "P196.Actual196BSecondNongrowingRootOneGrowingRestriction",
        "P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness"},"Unexpected raw-route module")
    saved(OUT/"RAW_ROUTE_AUTHORITY.json",descriptor)
    (OUT/"ORIGINAL_SCHEMA_MATRIX.json").write_bytes(matrix_raw)
    (OUT/"ORIGINAL_RAW_DECODE_RECEIPT.json").write_bytes(decoded_raw)
    return routes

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
    raw_routes=prepare2_raw_routes(plan,providers)
    class CarrierAdapter:
        def __init__(self):
            self.closure=closure;self.carrier_cache={};self.archive_path=None
            self.decode_historical=types.MethodType(O.Run.decode_historical,self)
            self.zip_member=types.MethodType(O.Run.zip_member,self)
            self.accepted_zip=types.MethodType(O.Run.accepted_zip,self)
            self.original_restore_one=types.MethodType(O.Run.restore_one,self)
            self.raw_restored=[]
        def restore_one(self,row,kind):
            module=row["module"]
            if module in raw_routes:
                selected=raw_routes[module]
                need(row==selected["original_row"],"Raw interception row changed")
                if kind=="object":
                    need(module not in self.raw_restored,"Repeated exact raw interception")
                    raw=blob(selected["raw_object"])
                    checked(raw,core_pin(row["raw_object"]))
                    self.raw_restored.append(module)
                    return raw
            return self.original_restore_one(row,kind)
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
    need(len(adapter.raw_restored)==2 and set(adapter.raw_restored)==set(raw_routes),
         "The two exact raw objects were not both copied")
    saved(OUT/"RAW_ROUTE_READBACK.json",{"schema":"P196_ROOT972_COPY125_PREPARE2_RAW_READBACK_V1",
        "authority":RAW_ROUTES_PIN,"rows":[{"module":module,"original_transport":raw_routes[module]["original_row"]["object_transport"],
            "raw_object":raw_routes[module]["raw_object"],"method":"GET_EXACT_ORIGINAL_RAW_GIT_OBJECT"}
            for module in adapter.raw_restored],
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"targets_entered":[],
        "remaining_original_object_routes":122,"original_donor_changed":False,"original_schema_rewritten":False})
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
         copy_plan["schema"]=="P196_ROOT972_COPY125_PREPARATION_PLAN_V1" and
         copy_plan["task"]=="root494839-root972-copy125-prepare2" and
         copy_plan["raw_route_override"]==RAW_ROUTES_PIN and copy_plan["original33_reuse"]==ORIGINAL33_REUSE_PIN and
         copy_plan["measured_helpers"]==MEASURED_HELPERS_PIN,"Changed exact data-only successor scope")
    (OUT/"INPUT_PLAN.json").write_bytes(plan_raw);(OUT/"COPY_PLAN.json").write_bytes(copy_raw_plan)
    results=reuse_original33(plan,authority)
    inputs=hydrate(plan)
    need(not CONSUMPTION.exists() and not FRESH_RESTORE.exists(),"Original evidence reuse crossed real-cache boundary")
    for row in inputs:checked(Path(row["path"]).read_bytes(),row["pin"])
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
    summary={"schema":"P196_ROOT972_COPY125_PREPARATION2_SUMMARY_V1",
        "status":"PASS_ORIGINAL33_REUSE_AND_ACTUAL_COPY_ONLY_PREPARATION" if success else "FAILED_COPY_ONLY_PREPARATION",
        "original_fixture_tests_reused":33,"new_fixture_tests":0,"original_fixtures":results,
        "copy_only_preparation":receipt,"provider_objects_copied":125,
        "exact_original_raw_object_interceptions":2,"copied_raw_runtime_and_provider_files":len(restoration["files"]),
        "python_worker_processes":1,"fixture_worker_processes":0,"zstd_data_decompression_processes":1,
        "source_compiler_calls":0,"provider_compiler_calls":0,"checker_calls":0,"lean_version_probes":0,
        "ready":identity(ready_path.read_bytes()) if success else None,
        "targets_entered":[],"target_execution_authorized":False,"canonical_pool_admission":False,
        "historical_authority_qualification":copy_plan["historical_authority_qualification"],
        "qualification":"The exact original33 test receipts are reused without reexecution. Actual new work is two exact raw-object route checks and unchanged copy-only preparation. No original target, provider proof, Lean version probe or checker is executed. Root972 retains any later native entry decision."}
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
