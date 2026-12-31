#!/usr/bin/env python3
"""Publish fourteen fixed original evidence members from the successfulActual1902 run.
This separate reviewed scope writes only immutable Git blobs. It acquires one
original artifact, never executes its files, and never writes refs, branches,
commits, trees or workflows. The successful Trace donor remains unchanged.
"""
import base64
import hashlib
import io
import json
import os
import re
import signal
import stat
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from pathlib import Path, PurePosixPath

REPO="taco-jpg/p196-algorithm"
RUN=53009048897
JOB=164133966168
HEAD="1b07b738772b860cf421addb1d8ca766aa9535e3"
ARTIFACT=18348515696
SIZE=7051431
DIGEST="fa7b28eb3445da6c12b8698b89f9b0c52fd9b4fdaf4fa12103ad871ee59cb2b8"
EXPECTED_FILES=None
SOURCE="1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb"
MODULE="P196.Direct196Overflow.BActualFourEighteenFiveHighBlock"
PACKET="research/checkpoints/root972-hosted1902d4-evidence-publish1"
CONTROL=PACKET+"/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-hosted1902d4-evidence-publish1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-hosted1902d4-evidence-publish1"
API="https://api.github.com/repos/"+REPO
POST_URL="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs"
TOKEN=os.environ["GITHUB_TOKEN"]
DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0,"automatic_retry":False}
PUBLICATION_QUEUE=[]
POST_ATTEMPTS=[]
PUBLISHED=[]
PREWRITE_AUTHORIZED=False
LOG_BYTES=0
MAX_LOG_BYTES=65536
PLAN_PIN={"bytes":27409,"sha256":"73ce774a1e8e0666150407ee589309040a3f78d6cbfc07bd79a04f9e0c281cef","git_blob":"4cee46729132f74ce409a3d10ac85a99e01aa4f5"}
ORIGINAL=json.loads("{\"run\":53009048897,\"job\":164133966168,\"head\":\"1b07b738772b860cf421addb1d8ca766aa9535e3\",\"run_attempt\":1,\"conclusion\":\"success\",\"artifact\":18348515696,\"archive_bytes\":7051431,\"archive_sha256\":\"fa7b28eb3445da6c12b8698b89f9b0c52fd9b4fdaf4fa12103ad871ee59cb2b8\",\"expected_file_count\":null}")
SELECTORS=[["report","local_firstentry_646137_v2/contexts/1902d4/evidence/LEAN_VERIFICATION.json"],["completion","local_firstentry_646137_v2/contexts/1902d4/evidence/COMPLETION.json"],["source_consumption","local_first_entry_consumption/1902d4f0bf4a1e76369bb1eb001fddd6351ae3bb.json"],["ready","local_firstentry_646137_v2/contexts/1902d4/READY.json"],["stage_compile","local_firstentry_646137_v2/contexts/1902d4/evidence/logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_compile.log"],["stage_default_replay","local_firstentry_646137_v2/contexts/1902d4/evidence/logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_default_same_object_replay.log"],["stage_imported_axiom_audit","local_firstentry_646137_v2/contexts/1902d4/evidence/logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_imported_axiom_audit.log"],["stage_full_literal_audit","local_firstentry_646137_v2/contexts/1902d4/evidence/logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_full_literal_audit.log"],["accepted_object","local_firstentry_646137_v2/contexts/1902d4/evidence/objects/P196/Direct196Overflow/BActualFourEighteenFiveHighBlock.olean"],["work_object","local_firstentry_646137_v2/contexts/1902d4/work/objects/P196/Direct196Overflow/BActualFourEighteenFiveHighBlock.olean"],["original_preflight_process","p196-root972-hosted1902d4-repair1-53009048897/pure_original_preflight/PROCESS_RESULT.json"],["copied_preflight_process","p196-root972-hosted1902d4-repair1-53009048897/pure_copied_provider_preflight/PROCESS_RESULT.json"],["native_observation","p196-root972-hosted1902d4-repair1-53009048897/NATIVE_OBSERVATION.json"],["native_process","p196-root972-hosted1902d4-repair1-53009048897/native_entry/PROCESS_RESULT.json"]]
STAGE_LOGS=[{"kind":"compile","label":"01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_compile","log_path":"logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_compile.log","expected_log":{"bytes":268,"sha256":"5c9c1e92f5dd3fa117bd57a9715644f8bb4102c64e1b82f97e94b1e74f004cb9","git_blob":"5f04170635188530c2f8887ab311e9d8f830c928"},"expected_queries":2},{"kind":"default_replay","label":"01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_default_same_object_replay","log_path":"logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_default_same_object_replay.log","expected_log":{"bytes":0,"sha256":"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","git_blob":"e69de29bb2d1d6434b8b29ae775ad8c2e48c5391"},"expected_queries":0},{"kind":"imported_axiom_audit","label":"01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_imported_axiom_audit","log_path":"logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_imported_axiom_audit.log","expected_log":{"bytes":991,"sha256":"f5d38be72274087562e430073e0381e08867444ab4cd752ff4efe5438c1bc9f9","git_blob":"463357086b279d195f8d5df292e64e83b00fbcb8"},"expected_queries":4},{"kind":"full_literal_audit","label":"01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_full_literal_audit","log_path":"logs/01_P196.Direct196Overflow.BActualFourEighteenFiveHighBlock_full_literal_audit.log","expected_log":{"bytes":268,"sha256":"5c9c1e92f5dd3fa117bd57a9715644f8bb4102c64e1b82f97e94b1e74f004cb9","git_blob":"5f04170635188530c2f8887ab311e9d8f830c928"},"expected_queries":2}]
WRITE_POLICY=json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"method\":\"POST\",\"endpoint\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs\",\"encoding\":\"base64\",\"maximum_original_roles\":14,\"maximum_post_attempts_including_manifest\":15,\"deduplicate_identical_raw_bytes\":true,\"manifest_last\":true,\"all_original_members_verified_before_first_post\":true,\"whole_git_blob_readback_after_each_post\":true,\"automatic_retry\":false,\"unknown_outcome\":\"STOP_NO_RETRY_PRESERVE_ATTEMPT\",\"other_git_writes\":0}")
LIMITS=json.loads("{\"archive_entries\":1024,\"archive_total_raw_bytes\":134217728,\"member_raw_bytes\":16777216,\"member_path_bytes\":1024,\"publication_manifest_bytes\":1048576,\"total_selected_original_bytes\":33554432,\"post_response_bytes\":65536,\"controlled_terminal_bytes\":65536}")
IO_POLICY=json.loads("{\"git_blob_posts_maximum\":15,\"other_git_writes\":0,\"original_artifact_download_requests\":1,\"wrapper_artifact_download_requests\":0,\"job_log_requests\":0,\"compiler_calls\":0,\"provider_calls\":0,\"runtime_calls\":0,\"test_calls\":0,\"target_calls\":0,\"automatic_retry\":false}")

def need(value,message):
    if not value: raise RuntimeError(message)

def serial(value):
    return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")

def pin(data):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
            "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None

def request(path,maximum=2097152):
    need(path.startswith("/") and not path.startswith("//"),"Repository-relative API path required")
    headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
             "X-GitHub-Api-Version":"2022-11-28"}
    req=urllib.request.Request(API+path,headers=headers,method="GET")
    with urllib.request.build_opener(NoRedirect).open(req,timeout=180) as response:
        data=response.read(maximum+1)
    need(len(data)<=maximum,"Repository response bound exceeded")
    return data

def api(path,maximum=2097152): return json.loads(request(path,maximum))

def file_at(path,rev):
    value=api("/contents/"+urllib.parse.quote(path,safe="/")+"?ref="+rev)
    need(value["type"]=="file" and value["encoding"]=="base64","Expected exact control file")
    raw=base64.b64decode(value["content"])
    need(pin(raw)["git_blob"]==value["sha"],"Control byte identity differs")
    return raw,value["sha"]

def read_blob(expected):
    value=api("/git/blobs/"+expected["git_blob"],2*expected["bytes"]+4096)
    need(value["sha"]==expected["git_blob"] and value["size"]==expected["bytes"] and value["encoding"]=="base64","Stored blob envelope differs")
    raw=base64.b64decode("".join(value["content"].split()),validate=True)
    need(pin(raw)==expected,"Stored blob bytes differ")
    return raw

def download():
    """One exact original-artifact GET; no original-job log request or automatic retry."""
    DOWNLOAD_CAPTURE["artifact_api_requests"]+=1
    need(DOWNLOAD_CAPTURE["artifact_api_requests"]==1,"Original artifact request budget exceeded")
    req=urllib.request.Request(API+"/actions/artifacts/"+str(ARTIFACT)+"/zip",
        headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json"})
    try:
        with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
            data=response.read(SIZE+1)
    except urllib.error.HTTPError as exc:
        need(exc.code in (301,302,303,307,308),"Artifact download did not return a redirect")
        url=exc.headers.get("Location","")
        parsed=urllib.parse.urlsplit(url)
        need(parsed.scheme=="https" and bool(parsed.hostname),"Invalid artifact redirect")
        DOWNLOAD_CAPTURE["signed_download_requests"]=1
        # The signed-host request deliberately has no GitHub authorization header.
        with urllib.request.urlopen(urllib.request.Request(url),timeout=180) as response:
            data=response.read(SIZE+1)
    need(len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST,"Archive size/digest differs")
    return data

def save_local(path,raw):
    target=OUT.joinpath(*PurePosixPath(path).parts)
    target.parent.mkdir(parents=True,exist_ok=True)
    with target.open("xb") as output: output.write(raw)
    return pin(raw)

def member_pin(reader,item,retain):
    sha=hashlib.sha256()
    git=hashlib.sha1(b"blob "+str(item.file_size).encode()+b"\0")
    count=0
    pieces=[] if retain else None
    with reader.open(item) as stream:
        while True:
            piece=stream.read(65536)
            if not piece: break
            count+=len(piece)
            need(count<=item.file_size,"Member exceeds declared length")
            sha.update(piece)
            git.update(piece)
            if retain: pieces.append(piece)
    need(count==item.file_size,"Member size differs")
    result={"git_blob":git.hexdigest(),"bytes":count,"sha256":sha.hexdigest()}
    return result,b"".join(pieces) if retain else None

def exact_pin(value):
    need(isinstance(value,dict) and set(value)=={"git_blob","bytes","sha256"},"Exact pin triple required")
    need(isinstance(value["bytes"],int) and not isinstance(value["bytes"],bool) and 0<=value["bytes"]<=1048576,
         "Control payload bound exceeded")
    need(re.fullmatch("[0-9a-f]{40}",value["git_blob"]) and re.fullmatch("[0-9a-f]{64}",value["sha256"]),
         "Control hash syntax differs")
    return value

def validate_members(items):
    need(0<len(items)<=1024 and sum(x.file_size for x in items)<=134217728,"Archive inventory bound exceeded")
    names={}
    for item in items:
        name=item.filename
        need(item.orig_filename==name and name and len(name.encode("utf-8"))<=1024,
             "Truncated or excessive member path")
        need("\0" not in name and "\\" not in name and ":" not in name and not name.startswith("/"),
             "Unsafe archive member path")
        parts=(name[:-1] if item.is_dir() and name.endswith("/") else name).split("/")
        need(all(part not in ("",".","..") for part in parts),"Noncanonical archive member path")
        canonical="/".join(parts)
        need(canonical not in names,"Duplicate archive member")
        mode=item.external_attr>>16
        need(stat.S_IFMT(mode) in (0,stat.S_IFREG,stat.S_IFDIR) and not stat.S_ISLNK(mode),
             "Symlink or special archive member")
        need(not(item.flag_bits&1),"Encrypted archive member")
        need(0<=item.file_size<=16777216 and (not item.is_dir() or item.file_size==0),
             "Member size or directory length differs")
        need(stat.S_IFMT(mode)!=stat.S_IFDIR or item.is_dir(),"Inconsistent directory mode")
        names[canonical]=item
    for name in names:
        parts=name.split("/")
        for index in range(1,len(parts)):
            parent=names.get("/".join(parts[:index]))
            need(parent is None or parent.is_dir(),"Archive file/parent collision")
    if EXPECTED_FILES is not None:
        need(sum(not item.is_dir() for item in items)==EXPECTED_FILES,"Pinned original file count differs")

def guard():
    need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")
    need(os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_REF")=="refs/heads/main",
         "Only the reviewed main push activation is permitted")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_RUN_NUMBER")=="1",
         "Publication rerun or prior workflow run disabled")
    trigger=os.environ["GITHUB_SHA"]
    source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script identity differs")
    plan_raw=read_blob(PLAN_PIN)
    plan=json.loads(plan_raw)
    need(plan["schema"]=="P196_ROOT972_HOSTED1902D4_BLOB_PUBLICATION_PLAN_V1",
         "Publication plan schema differs")
    need(plan["original_artifact"]==ORIGINAL and plan["write_policy"]==WRITE_POLICY and
         plan["io_policy"]==IO_POLICY and plan["limits"]==LIMITS and
         plan["permissions"]=={"contents":"write","actions":"read"},
         "Explicit reviewed write scope differs")
    need([(r["role"],r["unique_component_suffix"]) for r in plan["selections"]]==
         [(r[0],r[1]) for r in SELECTORS] and plan["stages"]==STAGE_LOGS,
         "Selected exact original evidence paths differ")
    need(plan["original"]["artifact"]==ARTIFACT and
         plan["original"]["run"]==RUN and
         plan["original"]["head"]==HEAD and
         plan["original"]["target_source"]==SOURCE and plan["original"]["target_module"]==MODULE,
         "Original evidence identity differs")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    parent=control["expected_parent"]
    need(isinstance(parent,str) and re.fullmatch("[0-9a-f]{40}",parent),"Actual parent pin required")
    workflow_pin=exact_pin(control["workflow"])
    peer_pin=exact_pin(control["independent_peer"])
    expected={"schema":"P196_ROOT972_HOSTED1902D4_BLOB_PUBLICATION_ACTIVATION_V1",
        "status":"ROOT_AUTHORIZED_FIXED_1902D4_EVIDENCE_BLOB_WRITES",
        "script":source,"workflow":workflow_pin,"plan":PLAN_PIN,"independent_peer":peer_pin,
        "expected_parent":parent,"original_artifact":ORIGINAL,"write_policy":WRITE_POLICY,"io_policy":IO_POLICY}
    need(control==expected,"Exact immutable bounded-write activation differs")
    event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    need(event["before"]==parent and event["after"]==trigger and event["ref"]=="refs/heads/main",
         "Event parent/head differs")
    head=api("/git/commits/"+trigger)
    need(head["sha"]==trigger and [p["sha"] for p in head["parents"]]==[parent],
         "Activation must have its exact sole parent")
    diff=api("/compare/"+parent+"..."+trigger)
    need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and
         diff["files"][0]["sha"]==control_blob and diff["files"][0]["status"]=="added",
         "Activation must add only its control")
    workflow_raw,_=file_at(WORKFLOW,trigger)
    need(pin(workflow_raw)==workflow_pin,"Workflow pin differs")
    for path,want in [(WORKFLOW,workflow_pin),(PACKET+"/PUBLISH.py",source),(PACKET+"/PLAN.json",PLAN_PIN)]:
        raw,_=file_at(path,parent)
        need(pin(raw)==want,"Immutable staged file differs")
    peer_raw=read_blob(peer_pin)
    peer=json.loads(peer_raw)
    need(peer["status"]=="PASS_HOSTED1902D4_BOUNDED_BLOB_PUBLICATION_REVIEW" and
         peer["failed"]==0 and peer["script"]==source and peer["workflow"]==workflow_pin and
         peer["plan"]==PLAN_PIN and peer["write_policy"]==WRITE_POLICY,
         "Distinct review does not bind the exact explicit write controls")
    for name,raw in [("ACTIVATE.json",control_raw),("PLAN.json",plan_raw),("PEER.json",peer_raw),
                     ("PUBLISH.py",Path(__file__).read_bytes()),("WORKFLOW.yml",workflow_raw)]:
        save_local("metadata/"+name,raw)
    run=api("/actions/runs/"+str(RUN))
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]=="success",
         "Original run metadata differs")
    job=api("/actions/jobs/"+str(JOB))
    need(job["id"]==JOB and job["run_id"]==RUN and job["head_sha"]==HEAD and
         job["run_attempt"]==1 and job["status"]=="completed" and job["conclusion"]=="success",
         "Original job metadata differs")
    artifact=api("/actions/artifacts/"+str(ARTIFACT))
    need(artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE and not artifact["expired"] and
         artifact["digest"]=="sha256:"+DIGEST and artifact["workflow_run"]["id"]==RUN and
         artifact["workflow_run"]["head_sha"]==HEAD,"Original artifact metadata differs")
    metadata={}
    for name,value in [("ORIGINAL_RUN.json",run),("ORIGINAL_JOB.json",job),("ORIGINAL_ARTIFACT.json",artifact)]:
        metadata[name]=save_local("metadata/"+name,serial(value))
    save_local("PUBLICATION_STARTED.json",serial({"original_artifact":ORIGINAL,
        "publication_run":int(os.environ["GITHUB_RUN_ID"]),"publication_head":trigger,
        "script":source,"plan":PLAN_PIN,"write_policy":WRITE_POLICY,
        "original_artifact_requests":0,"original_payload_execution":False}))
    return plan,source,trigger,metadata

def unique_suffix(items,suffix):
    pieces=suffix.split("/")
    need(all(p not in ("",".","..") for p in pieces) and not suffix.startswith("/") and
         "\\" not in suffix and ":" not in suffix,"Invalid selection suffix")
    matches=[item for item in items if not item.is_dir() and
             (item.filename==suffix or item.filename.endswith("/"+suffix))]
    need(len(matches)==1,"Required evidence suffix is absent or ambiguous: "+suffix)
    return matches[0]

def bind_original(raw,want,label):
    measured=pin(raw)
    need(isinstance(want,dict) and measured["bytes"]==want["bytes"] and
         measured["sha256"]==want["sha256"],"Original evidence pin differs: "+label)
    for key in ("git_blob","logical_git_blob"):
        if key in want:
            need(measured["git_blob"]==want[key],"Original Git identity differs: "+label)
    return measured

def object_pin_from_original_report(report_raw,original):
    """Recover only the SHA256 recorded in the fixed complete original report."""
    bind_original(report_raw,original["expected_report"],"complete report SHA256 authority")
    expected=original["expected_object"]
    need(expected=={"bytes":266224,"sha256":None,
                    "git_blob":"c468f1601a5d107b23d9df886eaeca23fce3e7c5"},
         "The known original object anchor differs")
    report=json.loads(report_raw)
    rows=[row for row in report["generated_objects_preserved"] if row["module"]==MODULE]
    need(len(rows)==1,"A unique original accepted object row is required")
    row=rows[0]
    need(row["path"]=="objects/P196/Direct196Overflow/BActualFourEighteenFiveHighBlock.olean" and
         row["component_accepted"] is True and row["bytes"]==expected["bytes"] and
         row["logical_git_blob"]==expected["git_blob"] and
         isinstance(row["sha256"],str) and re.fullmatch("[0-9a-f]{64}",row["sha256"]),
         "Pinned original object record differs")
    return {"bytes":expected["bytes"],"sha256":row["sha256"],"git_blob":expected["git_blob"]}

def choose_and_bind(reader,items,plan):
    """Verify the fixed fourteen outputs and their original context before any POST."""
    specs=plan["selections"]+plan["auxiliary_verification"]
    picked={spec["role"]:unique_suffix(items,spec["unique_component_suffix"]) for spec in specs}
    need(len(picked)==len(specs) and len({x.filename for x in picked.values()})==len(picked),
         "Selected and auxiliary roles alias a ZIP path")
    retained_names={x.filename for x in picked.values()}
    raw_by_name={}
    inventory=[]
    for item in sorted(items,key=lambda x:x.filename):
        measured,raw=member_pin(reader,item,item.filename in retained_names)
        inventory.append({"name":item.filename,**measured,"is_directory":item.is_dir(),
             "zip_crc32":item.CRC,"compressed_bytes":item.compress_size,
             "compression":item.compress_type,"flags":item.flag_bits,
             "external_attr":item.external_attr,"header_offset":item.header_offset,
             "date_time":list(item.date_time)})
        if raw is not None:
            raw_by_name[item.filename]=raw
    recovered_object_pin=object_pin_from_original_report(
        raw_by_name[picked["report"].filename],plan["original"])
    all_verified={}
    for spec in specs:
        role=spec["role"]
        item=picked[role]
        raw=raw_by_name[item.filename]
        actual=save_local("original/"+item.filename,raw)
        if role in ("accepted_object","work_object"):
            need(spec["expected"]==plan["original"]["expected_object"],"Object anchor selection differs")
            bind_original(raw,recovered_object_pin,role+" pinned complete-report object bytes")
        elif spec["expected"] is not None:
            bind_original(raw,spec["expected"],role+" fixed original bytes")
        all_verified[role]={"role":role,"member":item.filename,"original":actual,"raw":raw}
    selected={role:all_verified[role] for role,_suffix in SELECTORS}
    raw=lambda role:all_verified[role]["raw"]
    original=plan["original"]
    report=json.loads(raw("report"))
    completion=json.loads(raw("completion"))
    marker=json.loads(raw("source_consumption"))
    ready=json.loads(raw("ready"))
    config=json.loads(raw("config"))
    guard_record=json.loads(raw("guard"))
    target=json.loads(raw("target"))
    source_plan=json.loads(raw("plan"))
    report_pin=bind_original(raw("report"),completion["result"],"completion result")
    bind_original(raw("source_consumption"),completion["source_consumption"],"completion consumption")
    bind_original(raw("source_consumption"),report["source_consumption"]["pin"],"report consumption")
    need(completion["module"]==MODULE and completion["source"]==SOURCE and
         marker["module"]==MODULE and marker["source"]==SOURCE and
         marker["automatic_reentry_allowed"] is False,
         "Original completion or consumption target differs")
    need(completion["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and completion["accepted"] is True and
         completion["actual_stages"]==completion["started_stages"]==4 and
         completion["not_run_stages"]==[] and completion["provider_executions"]==0 and
         report["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and
         report["target_order"]==report["accepted_modules"]==[MODULE] and
         report["final_input_integrity_errors"]==report["local_final_integrity_errors"]==[],
         "Pinned original successful outcome differs")
    bind_original(raw("ready"),marker["ready"],"consumption ready")
    bind_original(raw("ready"),marker["copied_provider_ready"],"consumption copied-provider ready")
    bind_original(raw("ready"),report["copied_provider_context"]["ready"],"report copied-provider ready")
    for key in ("config","adapter"):
        bind_original(raw(key),marker[key],"consumption "+key)
        bind_original(raw(key),ready[key],"ready "+key)
    bind_original(raw("guard"),marker["fresh_authority"],"consumption fresh authority")
    bind_original(raw("guard"),marker["reservation"],"consumption reservation")
    bind_original(raw("guard"),marker["current_consumption"],"consumption selected guard")
    bind_original(raw("guard"),config["fresh_authority"]["pin"],"configuration authority")
    need(config["target"]=="1902d4" and config["adapter_pin"]==original["expected_adapter"] and
         config["context"]==ready["context"]==marker["context"] and
         guard_record["target"]==SOURCE and guard_record["module"]==MODULE,
         "Original source control or context differs")
    need(ready["schema"]=="p196.root972.copied-provider-preparation.v1" and
         ready["status"]=="PASS_COPY_ONLY_COPIED_PROVIDER_PREPARATION_UNENTERED" and
         ready["source"]==SOURCE and ready["module"]==MODULE and ready["provider_count"]==85 and
         len(ready["restored_accepted_objects"])==85 and len(ready["runtime_records"])==1497 and
         len(ready["context_files"])==173 and report["copied_provider_context"]["effective_provider_count"]==85,
         "Original exact copied-provider preparation differs")
    spec=ready["selected_target"]
    need(target["module"]==spec["module"]==MODULE and
         target["source_git_sha1"]==spec["source_git_sha1"]==SOURCE,
         "Original target/source selection differs")
    source_bindings={}
    for role,prefix in (("source","source"),("audit","audit"),("imported_axiom","imported_axiom")):
        measured=bind_original(raw(role),config["inputs"][role]["pin"],"configuration "+role)
        need(measured["git_blob"]==target[prefix+"_git_sha1"]==spec[prefix+"_git_sha1"] and
             [measured["bytes"],measured["sha256"]]==target[prefix+"_pin"]==spec[prefix+"_pin"],
             "Original target file pin differs")
        need(target[prefix+"_queries"]==spec[prefix+"_queries"],"Original ordered query contract differs")
        rows=[x for x in ready["context_files"] if x["path"]=="work/source/"+target[prefix+"_relative_path"]]
        need(len(rows)==1 and rows[0]["bytes"]==measured["bytes"] and
             rows[0]["sha256"]==measured["sha256"] and rows[0]["permissions"]==0o444,
             "Original prepared source/audit context identity differs")
        source_bindings[role]=measured
    need([len(target["source_queries"]),len(target["imported_axiom_queries"]),len(target["audit_queries"])]==
         [2,4,2] and target["literal_declarations"]==2 and target["required_leaf_stage_count"]==4 and
         target["required_leaf_stage_order"]==[x["kind"] for x in STAGE_LOGS] and
         pin(raw("plan"))["git_blob"]==target["source_plan_git_sha1"],
         "Original source/audit event or plan contract differs")
    providers=config["provider_basis"]["providers"]
    need(set(providers)==set(source_plan["providers"]) and len(providers)==85,
         "Original provider metadata keys differ")
    provider_bindings=[]
    for module,want in providers.items():
        rows=[x for x in ready["restored_accepted_objects"] if x["module"]==module]
        need(len(rows)==1,"Original copied provider row differs")
        row=rows[0]
        need(row["provider_compilation_or_replay"] is False and
             row["source_git_blob"]==want["source"]["git_blob"] and
             row["source_identity"]["bytes"]==want["source"]["bytes"] and
             row["source_identity"]["sha256"]==want["source"]["sha256"] and
             row["object_git_blob"]==want["object"]["git_blob"] and
             row["bytes"]==want["object"]["bytes"] and row["sha256"]==want["object"]["sha256"] and
             all(source_plan["providers"][module]["source"][key]==want["source"][key]
                 for key in ("bytes","sha256","git_blob")) and
             all(source_plan["providers"][module]["object"][key]==want["object"][key]
                 for key in ("bytes","sha256","git_blob")),
             "Original85 copied provider identities differ")
        provider_bindings.append({"module":module,"source":want["source"],"object":want["object"],
             "qualification":"Original metadata identity only; no provider object acquisition or replay."})
    stage_bindings=[]
    need(len(report["stages"])==4 and [x["kind"] for x in report["stages"]]==[x["kind"] for x in STAGE_LOGS],
         "Original four-stage order differs")
    for spec in STAGE_LOGS:
        rows=[r for r in report["stages"] if r.get("label")==spec["label"]]
        need(len(rows)==1 and rows[0]["kind"]==spec["kind"] and rows[0]["role"]=="leaf" and
             rows[0]["log"]["path"]==spec["log_path"],"Original stage/log binding differs")
        row=rows[0]
        got=bind_original(raw("stage_"+spec["kind"]),row["log"],"stage "+spec["kind"])
        need(row["status"]=="PASS" and row["returncode"]==0 and row["started"] is True,
             "Original successful stage outcome differs")
        stage_bindings.append({"kind":spec["kind"],"label":spec["label"],"log":got,
             "recorded_status":row["status"],"recorded_returncode":row["returncode"],
             "recorded_started":row["started"],"expected_query_events":spec["expected_queries"]})
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==MODULE]
    expected_object_path="objects/P196/Direct196Overflow/BActualFourEighteenFiveHighBlock.olean"
    need(len(objects)==1 and objects[0]["path"]==expected_object_path and objects[0]["component_accepted"] is True,
         "Preserved original accepted object binding differs")
    archived=bind_original(raw("accepted_object"),objects[0],"preserved original object")
    work=bind_original(raw("work_object"),objects[0],"original work object")
    need(archived==work and raw("accepted_object")==raw("work_object"),"Original object copies differ")
    modules=[m for m in report["modules"] if m["module"]==MODULE]
    need(len(modules)==1 and modules[0]["accepted"] is True,"Original accepted module record differs")
    bind_original(raw("accepted_object"),modules[0]["compiled_object"],"compiled original object")
    need([modules[0]["source_query_count"],modules[0]["imported_axiom_query_count"],
          modules[0]["full_audit_query_count"]]==[2,4,2],
         "Original module query count differs")
    preflight_links=[]
    for role,stderr_role,count in (("original_preflight_process","original_preflight_stderr",14),
                                   ("copied_preflight_process","copied_preflight_stderr",8)):
        process=json.loads(raw(role))
        transcript=raw(stderr_role).decode("utf-8")
        need(process["exit_code"]==0 and process["processes_started"]==1 and
             process["reaped"] is True and process["timed_out"] is False and
             process["interrupted_or_failed"] is False,
             "Original pure preflight process outcome differs")
        need(re.search(r"Ran "+str(count)+r" tests in ",transcript) and transcript.rstrip().endswith("OK"),
             "Original complete pure test transcript differs")
        preflight_links.append({"record":pin(raw(role)),"transcript":pin(raw(stderr_role)),
             "original_test_count":count,"qualification":"Original historical run only; no test invocation."})
    preparation=json.loads(raw("preparation_observation"))
    dispatch=json.loads(raw("native_dispatch"))
    for record in (preparation,dispatch):
        need(record["source"]==SOURCE and record["config"]==original["expected_config"] and
             record["adapter"]==original["expected_adapter"],"Original dispatch/preparation context differs")
    bind_original(raw("ready"),preparation["ready"],"preparation observation")
    bind_original(raw("ready"),dispatch["actual_preparation_ready"],"native dispatch")
    observation=json.loads(raw("native_observation"))
    bind_original(raw("report"),observation["report"],"native observation report")
    bind_original(raw("completion"),observation["completion"],"native observation completion")
    bind_original(raw("source_consumption"),observation["source_consumption"],"native observation consumption")
    process=json.loads(raw("native_process"))
    need(observation["process"]==process and process["exit_code"]==0 and process["reaped"] is True and
         process["timed_out"] is False and observation["status"]=="PASS_NATIVE_RECEIPTS",
         "Original native process record differs")
    copies=[{"role":role,"original_member":selected[role]["member"],"original":selected[role]["original"]}
            for role,_suffix in SELECTORS]
    need(len(copies)==14 and sum(x["original"]["bytes"] for x in copies)<=33554432,
         "Total original publication set exceeds its bound")
    auxiliary=[{"role":spec["role"],"original_member":all_verified[spec["role"]]["member"],
                "original":all_verified[spec["role"]]["original"]} for spec in plan["auxiliary_verification"]]
    links={"complete_report":report_pin,"object_sha256_authority":{
            "report":report_pin,"known_anchor":original["expected_object"],"recovered":recovered_object_pin},
        "stage_logs":stage_bindings,"matching_object":archived,
        "preserved_object_record":objects[0],"source_audits":source_bindings,"providers":provider_bindings,
        "original_ready":pin(raw("ready")),"original_config":pin(raw("config")),
        "original_adapter":pin(raw("adapter")),"original_guard":pin(raw("guard")),
        "original_source_plan":pin(raw("plan")),"original_target":pin(raw("target")),
        "original_report_status":report["status"],"original_completion_accepted":completion["accepted"],
        "preflights":preflight_links,
        "qualification":"All values describe the immutable original run. This publisher acquires evidence bytes only; it performs no native, provider or test execution and issues no new acceptance or registry promotion."}
    return selected,copies,inventory,auxiliary,links

def verified_original(raw,plan):
    """Read only the fixed successful original archive; no nested recovery archive."""
    with zipfile.ZipFile(io.BytesIO(raw)) as reader:
        items=reader.infolist()
        validate_members(items)
        selected,copies,inventory,auxiliary,links=choose_and_bind(reader,items,plan)
    archive_pin=bind_original(raw,{"bytes":SIZE,"sha256":DIGEST},"complete original archive")
    save_local("ORIGINAL_INVENTORY.json",serial({"archive":archive_pin,"members":inventory}))
    save_local("VERIFIED_ORIGINAL_LINKS.json",serial(links))
    return selected,copies,archive_pin,inventory,auxiliary,links

def emit(kind,value):
    global LOG_BYTES
    line="P196_BLOB1902D4_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))
    size=len(line.encode("utf-8"))+1
    need(size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES,"Compact publication log bound exceeded")
    LOG_BYTES+=size
    print(line,flush=True)

def publish_one(index):
    """Exactly one bounded POST to the fixed repository endpoint; never retry."""
    need(PREWRITE_AUTHORIZED,"All original byte verification must precede every POST")
    need(index==len(POST_ATTEMPTS) and 0<=index<len(PUBLICATION_QUEUE)<=15,
         "Publication order or attempt budget differs")
    entry=PUBLICATION_QUEUE[index]
    raw=entry["raw"]
    expected=entry["original"]
    need(pin(raw)==expected and len(raw)<=16777216,"Fixed publication payload changed")
    need(POST_URL=="https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs" and
         API=="https://api.github.com/repos/taco-jpg/p196-algorithm",
         "Only the fixed repository Git-blob endpoint is writable")
    wire=json.dumps({"content":base64.b64encode(raw).decode("ascii"),"encoding":"base64"},
                    ensure_ascii=True,separators=(",",":")).encode("ascii")
    need(len(wire)<=22369752,"Git-blob request body bound exceeded")
    attempt={"index":index,"roles":entry["roles"],"original":expected,
        "method":"POST","endpoint":POST_URL,"encoding":"base64","wire":pin(wire),
        "outcome_if_interrupted":"UNKNOWN_NO_RETRY","automatic_retry":False}
    save_local("publication/"+str(index).zfill(2)+".started.json",serial(attempt))
    POST_ATTEMPTS.append(attempt)
    req=urllib.request.Request(POST_URL,data=wire,headers={
        "Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
        "Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"},method="POST")
    with urllib.request.build_opener(NoRedirect).open(req,timeout=180) as response:
        status=response.status
        response_raw=response.read(65537)
    need(status==201 and len(response_raw)<=65536,"Git-blob response status or bound differs")
    save_local("publication/"+str(index).zfill(2)+".response.json",response_raw)
    value=json.loads(response_raw)
    need(value["sha"]==expected["git_blob"],"Git-blob response identity differs")
    remote_raw=read_blob(expected)
    need(remote_raw==raw,"Whole Git-blob readback differs")
    verified={"index":index,"roles":entry["roles"],"original":expected,
        "remote_api":POST_URL+"/"+expected["git_blob"],"post_status":status,
        "post_response":pin(response_raw),"whole_readback_verified":True}
    save_local("publication/"+str(index).zfill(2)+".verified.json",serial(verified))
    PUBLISHED.append(verified)
    emit("MEMBER",verified)
    return verified

def interrupted(_signum,_frame):
    raise InterruptedError("Publication interrupted; no automatic retry")

def main():
    global PUBLICATION_QUEUE,PREWRITE_AUTHORIZED
    OUT.mkdir(parents=True,exist_ok=False)
    plan,source,trigger,metadata=guard()
    original_raw=download()
    archive_pin=save_local("archive/HOSTED1902D4_VERIFIED_ORIGINAL.zip",original_raw)
    selected,copies,verified_archive,inventory,auxiliary,links=verified_original(original_raw,plan)
    need(archive_pin==verified_archive,"Saved original archive identity differs")
    queue=[]
    aliases=[]
    seen={}
    for row in copies:
        role=row["role"]
        raw=selected[role]["raw"]
        key=row["original"]["git_blob"]
        if key in seen:
            prior=queue[seen[key]]
            need(prior["original"]==row["original"] and prior["raw"]==raw,
                 "Git identity alias has different original bytes")
            prior["roles"].append(role)
            aliases.append({"role":role,"same_post_as":prior["roles"][0],"original":row["original"]})
        else:
            seen[key]=len(queue)
            queue.append({"roles":[role],"original":row["original"],"raw":raw})
    need(len(copies)==14 and 1<=len(queue)<=14,"Fixed original publication set differs")
    manifest={"schema":"P196_ROOT972_HOSTED1902D4_ORIGINAL_BLOB_MANIFEST_V1",
        "status":"ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION",
        "repository":REPO,"original_artifact":ORIGINAL,"original_archive":archive_pin,
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,
        "target_module":MODULE,"target_source":SOURCE,
        "selected":copies,"identical_payload_aliases":aliases,
        "original_links":links,"original_inventory":inventory,
        "auxiliary_original_members_verified_not_posted":auxiliary,
        "publication_run":int(os.environ["GITHUB_RUN_ID"]),"publication_head":trigger,
        "script":source,"plan":PLAN_PIN,"metadata":metadata,
        "write_policy":WRITE_POLICY,"io_policy":IO_POLICY,
        "qualification":"All fourteen fixed original members, source/audit/context identities and both object copies were checked before the first write. These content-addressed identities describe original evidence. Remote POST/readback outcomes are recorded separately; this manifest does not claim any pending write succeeded. No execution, gate replay, new acceptance or registry promotion occurs."}
    manifest_raw=serial(manifest)
    need(len(manifest_raw)<=1048576,"Publication manifest bound exceeded")
    manifest_pin=save_local("PUBLICATION_MANIFEST.json",manifest_raw)
    need(manifest_pin["git_blob"] not in seen,"Manifest aliases an original payload")
    queue.append({"roles":["manifest"],"original":manifest_pin,"raw":manifest_raw})
    need(len(queue)<=15 and all(pin(x["raw"])==x["original"] for x in queue),
         "Complete prewrite queue identity or count differs")
    PUBLICATION_QUEUE=queue
    prewrite={"status":"PASS_ALL_FIXED_ORIGINAL_BYTES_AND_LINKS_VERIFIED",
        "original_archive":archive_pin,"selected":copies,"manifest":manifest_pin,
        "unique_original_payloads":len(queue)-1,
        "post_queue":[{"index":i,"roles":x["roles"],"original":x["original"]} for i,x in enumerate(queue)],
        "write_policy":WRITE_POLICY,"post_attempts":0,"original_artifact_requests":1,
        "native_calls":0,"test_calls":0,"download":DOWNLOAD_CAPTURE}
    save_local("PREWRITE_VERIFIED.json",serial(prewrite))
    PREWRITE_AUTHORIZED=True
    for index in range(len(PUBLICATION_QUEUE)):
        publish_one(index)
    need(len(PUBLISHED)==len(queue) and PUBLISHED[-1]["roles"]==["manifest"],
         "Complete original-member and final-manifest publication differs")
    summary={"status":"PASS_FIXED_ORIGINAL_GIT_BLOB_PUBLICATION",
        "original_artifact":ORIGINAL,"original_archive":archive_pin,
        "selected_original_members":14,"unique_original_payloads":len(queue)-1,
        "post_attempts":len(POST_ATTEMPTS),"verified_blobs":len(PUBLISHED),
        "manifest":manifest_pin,"manifest_api":POST_URL+"/"+manifest_pin["git_blob"],
        "complete_original_report":selected["report"]["original"],
        "matching_original_object":selected["accepted_object"]["original"],
        "all_fourteen_members_and_links_verified_before_first_post":True,
        "every_post_has_whole_readback":True,"original_artifact_requests":1,
        "wrapper_artifact_requests":0,"original_job_log_requests":0,"other_git_writes":0,
        "native_calls":0,"test_calls":0,"automatic_retry":False,"download":DOWNLOAD_CAPTURE,
        "qualification":"Publication and byte custody only. All native outcomes belong to the original run; no source, provider, runtime, compiler or test was executed."}
    save_local("PUBLICATION_COMPLETE.json",serial(summary))
    emit("COMPLETE",summary)
    return 0

if __name__=="__main__":
    signal.signal(signal.SIGTERM,interrupted)
    try:
        raise SystemExit(main())
    except SystemExit:
        raise
    except BaseException as error:
        record={"status":"FAILED_OR_INCOMPLETE_BOUNDED_BLOB_PUBLICATION",
            "error_type":type(error).__name__,
            "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
            "owned_message":str(error)[:500] if type(error) is RuntimeError else None,
            "original_artifact":ORIGINAL,"download":DOWNLOAD_CAPTURE,
            "post_attempts":len(POST_ATTEMPTS),"verified_blob_count":len(PUBLISHED),
            "last_attempt":POST_ATTEMPTS[-1] if POST_ATTEMPTS else None,
            "last_attempt_outcome":("NOT_STARTED" if not POST_ATTEMPTS else
                "VERIFIED" if len(POST_ATTEMPTS)==len(PUBLISHED) else "UNKNOWN_OR_UNCONFIRMED_NO_RETRY"),
            "all_original_bytes_verified_before_writes":PREWRITE_AUTHORIZED,
            "original_archive_preserved":(OUT/"archive/HOSTED1902D4_VERIFIED_ORIGINAL.zip").is_file(),
            "original_artifact_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],
            "wrapper_artifact_requests":0,"job_log_requests":0,"other_git_writes":0,
            "compiler_calls":0,"provider_calls":0,"runtime_calls":0,"test_calls":0,"target_calls":0,
            "automatic_retry":False}
        try:
            save_local("PUBLICATION_FAILURE.json",serial(record))
        except BaseException:
            pass
        try:
            emit("STOPPED",record)
        except BaseException:
            pass
        raise SystemExit(1)
