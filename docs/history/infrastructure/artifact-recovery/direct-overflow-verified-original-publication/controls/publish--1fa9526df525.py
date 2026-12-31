#!/usr/bin/env python3
"""Publish only verified original evidence from one fixed recovery wrapper.
This is a separately authorized Git-blob write scope. It never executes
archived files and never writes refs, branches, commits, trees or workflows.
The predecessor read-only recovery contract is unchanged.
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
RUN=52978967837
JOB=164033139345
HEAD="45d59619bcc9b4361727e04d38a5d0fb1d481d6b"
ARTIFACT=18335453247
SIZE=4359724
DIGEST="b6d167d6243734285ed4c89c45d72fa3dfd829e081efd12f74125df45fb795d2"
EXPECTED_FILES=None
SOURCE="646137d668645465989a23a11863737669216e09"
MODULE="P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth"
PACKET="research/checkpoints/root972-hosted646137-evidence-publish1"
CONTROL=PACKET+"/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-hosted646137-evidence-publish1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-hosted646137-evidence-publish1"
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
PLAN_PIN={"bytes":10078,"sha256":"4db7c08b85f481b5afada8c77d595d12b1b0e1378b15c410c377db20b4890350","git_blob":"0488441d110eb2850737c6e8a185908225bb0f16"}
WRAPPER={"run":52978967837,"job":164033139345,"head":"45d59619bcc9b4361727e04d38a5d0fb1d481d6b","run_attempt":1,"conclusion":"failure","artifact":18335453247,"archive_bytes":4359724,"archive_sha256":"b6d167d6243734285ed4c89c45d72fa3dfd829e081efd12f74125df45fb795d2","expected_file_count":44}
SELECTORS=[["report","local_firstentry_646137_v2/contexts/646137/evidence/LEAN_VERIFICATION.json"],["completion","local_firstentry_646137_v2/contexts/646137/evidence/COMPLETION.json"],["source_consumption","local_first_entry_consumption/646137d668645465989a23a11863737669216e09.json"],["authority_rebind","local_firstentry_646137_v2/contexts/646137/AUTHORITY_REBIND.json"],["stage_compile","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_compile.log"],["stage_default_replay","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_default_same_object_replay.log"],["stage_imported_axiom_audit","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_imported_axiom_audit.log"],["stage_full_literal_audit","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_full_literal_audit.log"],["accepted_object","local_firstentry_646137_v2/contexts/646137/evidence/objects/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenFourSixth.olean"],["work_object","local_firstentry_646137_v2/contexts/646137/work/objects/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenFourSixth.olean"],["receipt_regression","p196-root972-hosted646137-52973677783/receipt_schema_preflight/REGRESSION.json"],["receipt_preflight","p196-root972-hosted646137-52973677783/RECEIPT_SCHEMA_PREFLIGHT.json"],["native_observation","p196-root972-hosted646137-52973677783/NATIVE_OBSERVATION.json"],["native_process","p196-root972-hosted646137-52973677783/native_entry/PROCESS_RESULT.json"]]
STAGE_LOGS=[{"kind":"compile","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_compile","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_compile.log"},{"kind":"default_replay","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_default_same_object_replay","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_default_same_object_replay.log"},{"kind":"imported_axiom_audit","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_imported_axiom_audit","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_imported_axiom_audit.log"},{"kind":"full_literal_audit","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_full_literal_audit","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_full_literal_audit.log"}]
WRITE_POLICY=json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"method\":\"POST\",\"endpoint\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs\",\"encoding\":\"base64\",\"maximum_original_roles\":14,\"maximum_post_attempts_including_manifest\":15,\"deduplicate_identical_raw_bytes\":true,\"manifest_last\":true,\"all_original_members_verified_before_first_post\":true,\"whole_git_blob_readback_after_each_post\":true,\"automatic_retry\":false,\"unknown_outcome\":\"STOP_NO_RETRY_PRESERVE_ATTEMPT\",\"other_git_writes\":0}")
LIMITS=json.loads("{\"archive_entries\":256,\"archive_total_raw_bytes\":33554432,\"member_raw_bytes\":16777216,\"member_path_bytes\":1024,\"publication_manifest_bytes\":1048576,\"total_selected_original_bytes\":33554432,\"post_response_bytes\":65536,\"controlled_terminal_bytes\":65536}")
IO_POLICY=json.loads("{\"git_blob_posts_maximum\":15,\"other_git_writes\":0,\"wrapper_artifact_download_requests\":1,\"original_artifact_download_requests\":0,\"job_log_requests\":0,\"compiler_calls\":0,\"provider_calls\":0,\"runtime_calls\":0,\"test_calls\":0,\"target_calls\":0,\"automatic_retry\":false}")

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
    need(0<len(items)<=256 and sum(x.file_size for x in items)<=33554432,"Archive inventory bound exceeded")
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
    need(plan["schema"]=="P196_ROOT972_HOSTED646137_BLOB_PUBLICATION_PLAN_V1",
         "Publication plan schema differs")
    need(plan["wrapper"]==WRAPPER and plan["write_policy"]==WRITE_POLICY and
         plan["io_policy"]==IO_POLICY and plan["limits"]==LIMITS and
         plan["permissions"]=={"contents":"write","actions":"read"},
         "Explicit reviewed write scope differs")
    need([(r["role"],r["unique_component_suffix"]) for r in plan["selections"]]==
         [(r[0],r[1]) for r in SELECTORS] and plan["stages"]==STAGE_LOGS,
         "Selected exact original evidence paths differ")
    need(plan["original"]["artifact"]==18333651087 and
         plan["original"]["run"]==52973677783 and
         plan["original"]["head"]=="511c089c41942268125e0cf7ac8730cb350866dc" and
         plan["original"]["target_source"]==SOURCE and plan["original"]["target_module"]==MODULE,
         "Original evidence identity differs")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    parent=control["expected_parent"]
    need(isinstance(parent,str) and re.fullmatch("[0-9a-f]{40}",parent),"Actual parent pin required")
    workflow_pin=exact_pin(control["workflow"])
    peer_pin=exact_pin(control["independent_peer"])
    expected={"schema":"P196_ROOT972_HOSTED646137_BLOB_PUBLICATION_ACTIVATION_V1",
        "status":"ROOT_AUTHORIZED_FIXED_646137_EVIDENCE_BLOB_WRITES",
        "script":source,"workflow":workflow_pin,"plan":PLAN_PIN,"independent_peer":peer_pin,
        "expected_parent":parent,"wrapper":WRAPPER,"write_policy":WRITE_POLICY,"io_policy":IO_POLICY}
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
    need(peer["status"]=="PASS_HOSTED646137_BOUNDED_BLOB_PUBLICATION_REVIEW" and
         peer["failed"]==0 and peer["script"]==source and peer["workflow"]==workflow_pin and
         peer["plan"]==PLAN_PIN and peer["write_policy"]==WRITE_POLICY,
         "Distinct review does not bind the exact explicit write controls")
    for name,raw in [("ACTIVATE.json",control_raw),("PLAN.json",plan_raw),("PEER.json",peer_raw),
                     ("PUBLISH.py",Path(__file__).read_bytes()),("WORKFLOW.yml",workflow_raw)]:
        save_local("metadata/"+name,raw)
    run=api("/actions/runs/"+str(RUN))
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]=="failure",
         "Wrapper run metadata differs")
    job=api("/actions/jobs/"+str(JOB))
    need(job["id"]==JOB and job["run_id"]==RUN and job["head_sha"]==HEAD and
         job["run_attempt"]==1 and job["status"]=="completed" and job["conclusion"]=="failure",
         "Wrapper job metadata differs")
    artifact=api("/actions/artifacts/"+str(ARTIFACT))
    need(artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE and not artifact["expired"] and
         artifact["digest"]=="sha256:"+DIGEST and artifact["workflow_run"]["id"]==RUN and
         artifact["workflow_run"]["head_sha"]==HEAD,"Wrapper artifact metadata differs")
    metadata={}
    for name,value in [("WRAPPER_RUN.json",run),("WRAPPER_JOB.json",job),("WRAPPER_ARTIFACT.json",artifact)]:
        metadata[name]=save_local("metadata/"+name,serial(value))
    save_local("PUBLICATION_STARTED.json",serial({"wrapper":WRAPPER,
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

def choose_and_bind(reader,items,plan):
    picked={role:unique_suffix(items,suffix) for role,suffix in SELECTORS}
    need(len({x.filename for x in picked.values()})==len(picked),"Selected roles alias a ZIP path")
    selected_names={x.filename for x in picked.values()}
    raw_by_name={}
    inventory=[]
    for item in sorted(items,key=lambda x:x.filename):
        measured,raw=member_pin(reader,item,item.filename in selected_names)
        inventory.append({"name":item.filename,**measured,"is_directory":item.is_dir(),
             "zip_crc32":item.CRC,"compressed_bytes":item.compress_size,
             "compression":item.compress_type,"flags":item.flag_bits,
             "external_attr":item.external_attr,"header_offset":item.header_offset,
             "date_time":list(item.date_time)})
        if raw is not None:
            raw_by_name[item.filename]=raw
    selected={}
    for role,item in picked.items():
        raw=raw_by_name[item.filename]
        actual=save_local("original/"+item.filename,raw)
        selected[role]={"role":role,"member":item.filename,"original":actual,"raw":raw}
    raw=lambda role:selected[role]["raw"]
    report_pin=bind_original(raw("report"),plan["original"]["expected_report"],"complete report")
    report=json.loads(raw("report"))
    completion=json.loads(raw("completion"))
    marker=json.loads(raw("source_consumption"))
    bind_original(raw("report"),completion["result"],"completion result")
    bind_original(raw("source_consumption"),completion["source_consumption"],"completion source consumption")
    bind_original(raw("source_consumption"),report["source_consumption"]["pin"],"report source consumption")
    need(completion["module"]==MODULE and completion["source"]==SOURCE and
         marker["module"]==MODULE and marker["source"]==SOURCE,
         "Original completion or consumption target differs")
    bind_original(raw("authority_rebind"),plan["original"]["expected_rebind"],"expected fresh rebind")
    bind_original(raw("authority_rebind"),report["authority_rebind"]["pin"],"report fresh rebind")
    bind_original(raw("authority_rebind"),marker["authority_rebind"],"consumption fresh rebind")
    stage_bindings=[]
    need(len(report["stages"])==4,"Original report stage count differs")
    for spec in STAGE_LOGS:
        rows=[r for r in report["stages"] if r.get("label")==spec["label"]]
        need(len(rows)==1 and rows[0]["kind"]==spec["kind"] and rows[0]["role"]=="leaf" and
             rows[0]["log"]["path"]==spec["log_path"],"Original stage/log binding differs")
        row=rows[0]
        got=bind_original(raw("stage_"+spec["kind"]),row["log"],"stage "+spec["kind"])
        stage_bindings.append({"kind":spec["kind"],"label":spec["label"],"log":got,
             "recorded_status":row["status"],"recorded_returncode":row["returncode"],
             "recorded_started":row["started"]})
    objects=[r for r in report["generated_objects_preserved"] if r["module"]==MODULE]
    expected_object_path="objects/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenFourSixth.olean"
    need(len(objects)==1 and objects[0]["path"]==expected_object_path,"Preserved object binding differs")
    archived=bind_original(raw("accepted_object"),objects[0],"preserved object")
    work=bind_original(raw("work_object"),objects[0],"original work object")
    need(archived==work and raw("accepted_object")==raw("work_object"),"Original object copies differ")
    modules=[m for m in report["modules"] if m["module"]==MODULE]
    need(len(modules)==1,"Original module record differs")
    bind_original(raw("accepted_object"),modules[0]["compiled_object"],"compiled object")
    regression=json.loads(raw("receipt_regression"))
    need(regression["schema"]=="P196_PURE_RECEIPT_REPAIR_REGRESSION_V1" and
         regression["status"]=="PASS" and regression["check_count"]==359 and
         regression["failure_count"]==0 and len(regression["checks"])==359 and
         all(c["ok"] is True for c in regression["checks"]) and
         regression["native_processes"]==regression["provider_entries"]==regression["network_actions"]==0,
         "Original 359-check regression record differs")
    preflight=json.loads(raw("receipt_preflight"))
    bind_original(raw("receipt_regression"),preflight["report"],"original regression wrapper")
    observation=json.loads(raw("native_observation"))
    bind_original(raw("report"),observation["report"],"native observation report")
    bind_original(raw("completion"),observation["completion"],"native observation completion")
    bind_original(raw("source_consumption"),observation["source_consumption"],"native observation consumption")
    process=json.loads(raw("native_process"))
    need(observation["process"]==process,"Original native process record differs")
    links={"complete_report":report_pin,"stage_logs":stage_bindings,"matching_object":archived,
       "preserved_object_record":objects[0],"original_report_status":report.get("status"),
       "original_completion_accepted":completion.get("accepted"),
       "original_regression_checks":359,"original_regression_status":regression["status"],
       "qualification":"Existing original receipt fields are copied and linked; this recovery performs no native or test execution and issues no new acceptance."}
    return selected,inventory,links

def verified_wrapper(raw,plan):
    """Read the fixed wrapper and its already-preserved original bytes only."""
    with zipfile.ZipFile(io.BytesIO(raw)) as wrapper_reader:
        items=wrapper_reader.infolist()
        validate_members(items)
        need(sum(not x.is_dir() for x in items)==44,"Fixed wrapper file count differs")
        wrapper_inventory=[]
        wrapper_bytes={}
        for item in sorted(items,key=lambda x:x.filename):
            measured,body=member_pin(wrapper_reader,item,True)
            wrapper_inventory.append({"name":item.filename,**measured,"is_directory":item.is_dir(),
                "zip_crc32":item.CRC,"compressed_bytes":item.compress_size,
                "compression":item.compress_type,"flags":item.flag_bits,
                "external_attr":item.external_attr,"header_offset":item.header_offset,
                "date_time":list(item.date_time)})
            wrapper_bytes[item.filename]=body
        def member(suffix):
            item=unique_suffix(items,suffix)
            return item.filename,wrapper_bytes[item.filename]
        archive_member,archive_raw=member("archive/HOSTED646137_VERIFIED_ORIGINAL.zip")
        original=plan["original"]
        archive_pin=bind_original(archive_raw,{"bytes":original["archive_bytes"],
            "sha256":original["archive_sha256"]},"embedded original archive")
        save_local("archive/HOSTED646137_VERIFIED_ORIGINAL.zip",archive_raw)
        with zipfile.ZipFile(io.BytesIO(archive_raw)) as original_reader:
            original_items=original_reader.infolist()
            validate_members(original_items)
            selected,original_inventory,links=choose_and_bind(original_reader,original_items,plan)
        original_metadata={}
        for name in ["MANIFEST.json","RECOVERY_SUMMARY.json","RECOVERY_FAILURE.json",
                     "INVENTORY.json","SELECTION_LINKS.json"]:
            member_name,body=member(name)
            measured=save_local("wrapper_metadata/"+name,body)
            original_metadata[name]={"member":member_name,"pin":measured,"value":json.loads(body)}
        manifest=original_metadata["MANIFEST.json"]["value"]
        summary=original_metadata["RECOVERY_SUMMARY.json"]["value"]
        failure=original_metadata["RECOVERY_FAILURE.json"]["value"]
        need((manifest["original_run"],manifest["original_job"],manifest["original_head"],manifest["artifact_id"])==
             (original["run"],original["job"],original["head"],original["artifact"]),
             "Wrapper manifest original identity differs")
        need(manifest["recovery_run"]==RUN and manifest["recovery_head"]==HEAD,
             "Wrapper manifest capture identity differs")
        need(manifest["archive"]==archive_pin and manifest["members"]==original_inventory and
             manifest["links"]==links,"Original manifest full inventory or receipt links differ")
        need(summary["archive"]==archive_pin and
             summary["manifest"]==original_metadata["MANIFEST.json"]["pin"] and
             summary["selected_files"]==14,"Original summary binding differs")
        need(original_metadata["INVENTORY.json"]["value"]=={"archive":archive_pin,"members":original_inventory} and
             original_metadata["SELECTION_LINKS.json"]["value"]==links,
             "Preserved original inventory or selection links differ")
        need(failure["status"]=="FAILED_COPY_ONLY_RECOVERY_PRESERVED" and
             failure["owned_message"]=="One compressed evidence payload exceeds the decoder bound; full archive and selected bytes preserved" and
             failure["original_run"]==original["run"] and failure["original_artifact"]==original["artifact"] and
             failure["archive_preserved"] is True and failure["git_writes"]==0 and
             failure["download"]["artifact_api_requests"]==1,
             "Measured predecessor projection failure differs")
        need(len(manifest["selected"])==14 and
             [r["role"] for r in manifest["selected"]]==[r[0] for r in SELECTORS],
             "Saved fourteen-role manifest differs")
        copies=[]
        for role,_suffix in SELECTORS:
            chosen=selected[role]
            records=[r for r in manifest["selected"] if r["role"]==role]
            need(len(records)==1 and records[0]["member"]==chosen["member"] and
                 records[0]["original"]==chosen["original"] and
                 records[0]["path"]=="original/"+chosen["member"],
                 "Saved selected member identity differs")
            saved_member,saved_raw=member("original/"+chosen["member"])
            need(pin(saved_raw)==chosen["original"] and saved_raw==chosen["raw"],
                 "Saved wrapper copy differs from its embedded original")
            copies.append({"role":role,"original_member":chosen["member"],
                "wrapper_member":saved_member,"original":chosen["original"]})
        need(sum(x["original"]["bytes"] for x in copies)<=33554432,
             "Total selected original bytes exceed the publication bound")
    save_local("WRAPPER_INVENTORY.json",serial({"wrapper":pin(raw),"members":wrapper_inventory}))
    save_local("VERIFIED_ORIGINAL_LINKS.json",serial(links))
    return selected,copies,archive_pin,archive_member,wrapper_inventory,original_inventory,original_metadata,links

def emit(kind,value):
    global LOG_BYTES
    line="P196_BLOB646_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))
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
    wrapper_raw=download()
    wrapper_pin=save_local("archive/RECOVERY1_WRAPPER.zip",wrapper_raw)
    selected,copies,archive_pin,archive_member,wrapper_inventory,original_inventory,original_metadata,links=verified_wrapper(wrapper_raw,plan)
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
    manifest={"schema":"P196_ROOT972_HOSTED646137_ORIGINAL_BLOB_MANIFEST_V1",
        "status":"ORIGINAL_BYTES_VERIFIED_BEFORE_PUBLICATION",
        "repository":REPO,"wrapper":WRAPPER,"wrapper_archive":wrapper_pin,
        "embedded_original_archive":{"wrapper_member":archive_member,"original":archive_pin},
        "original_run":plan["original"]["run"],"original_job":plan["original"]["job"],
        "original_head":plan["original"]["head"],"original_artifact":plan["original"]["artifact"],
        "target_module":MODULE,"target_source":SOURCE,
        "selected":copies,"identical_payload_aliases":aliases,
        "original_links":links,"wrapper_inventory":wrapper_inventory,
        "original_inventory":original_inventory,
        "predecessor_metadata":{name:{"member":r["member"],"pin":r["pin"]} for name,r in original_metadata.items()},
        "publication_run":int(os.environ["GITHUB_RUN_ID"]),"publication_head":trigger,
        "script":source,"plan":PLAN_PIN,"metadata":metadata,
        "write_policy":WRITE_POLICY,"io_policy":IO_POLICY,
        "qualification":"All fourteen original members and both object copies were checked before the first write. These content-addressed identities describe original evidence. Remote POST/readback outcomes are recorded separately; this manifest does not claim that any pending write has succeeded. No execution, gate replay, new acceptance or registry promotion occurs."}
    manifest_raw=serial(manifest)
    need(len(manifest_raw)<=1048576,"Publication manifest bound exceeded")
    manifest_pin=save_local("PUBLICATION_MANIFEST.json",manifest_raw)
    need(manifest_pin["git_blob"] not in seen,"Manifest aliases an original payload")
    queue.append({"roles":["manifest"],"original":manifest_pin,"raw":manifest_raw})
    need(len(queue)<=15 and all(pin(x["raw"])==x["original"] for x in queue),
         "Complete prewrite queue identity or count differs")
    PUBLICATION_QUEUE=queue
    prewrite={"status":"PASS_ALL_FIXED_ORIGINAL_BYTES_AND_LINKS_VERIFIED",
        "wrapper":wrapper_pin,"embedded_original_archive":archive_pin,
        "selected":copies,"manifest":manifest_pin,"unique_original_payloads":len(queue)-1,
        "post_queue":[{"index":i,"roles":x["roles"],"original":x["original"]} for i,x in enumerate(queue)],
        "write_policy":WRITE_POLICY,"post_attempts":0,"original_artifact_requests":0,
        "native_calls":0,"test_calls":0,"download":DOWNLOAD_CAPTURE}
    save_local("PREWRITE_VERIFIED.json",serial(prewrite))
    PREWRITE_AUTHORIZED=True
    for index in range(len(PUBLICATION_QUEUE)):
        publish_one(index)
    need(len(PUBLISHED)==len(queue) and PUBLISHED[-1]["roles"]==["manifest"],
         "Complete original-member and final-manifest publication differs")
    summary={"status":"PASS_FIXED_ORIGINAL_GIT_BLOB_PUBLICATION",
        "wrapper":WRAPPER,"wrapper_archive":wrapper_pin,"embedded_original_archive":archive_pin,
        "selected_original_members":14,"unique_original_payloads":len(queue)-1,
        "post_attempts":len(POST_ATTEMPTS),"verified_blobs":len(PUBLISHED),
        "manifest":manifest_pin,"manifest_api":POST_URL+"/"+manifest_pin["git_blob"],
        "complete_original_report":selected["report"]["original"],
        "matching_original_object":selected["accepted_object"]["original"],
        "all_fourteen_members_and_links_verified_before_first_post":True,
        "every_post_has_whole_readback":True,"original_artifact_requests":0,
        "original_job_log_requests":0,"other_git_writes":0,"native_calls":0,"test_calls":0,
        "automatic_retry":False,"download":DOWNLOAD_CAPTURE,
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
            "wrapper":WRAPPER,"download":DOWNLOAD_CAPTURE,
            "post_attempts":len(POST_ATTEMPTS),"verified_blob_count":len(PUBLISHED),
            "last_attempt":POST_ATTEMPTS[-1] if POST_ATTEMPTS else None,
            "last_attempt_outcome":("NOT_STARTED" if not POST_ATTEMPTS else
                "VERIFIED" if len(POST_ATTEMPTS)==len(PUBLISHED) else "UNKNOWN_OR_UNCONFIRMED_NO_RETRY"),
            "all_original_bytes_verified_before_writes":PREWRITE_AUTHORIZED,
            "wrapper_archive_preserved":(OUT/"archive/RECOVERY1_WRAPPER.zip").is_file(),
            "embedded_original_archive_preserved":(OUT/"archive/HOSTED646137_VERIFIED_ORIGINAL.zip").is_file(),
            "original_artifact_requests":0,"job_log_requests":0,"other_git_writes":0,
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
