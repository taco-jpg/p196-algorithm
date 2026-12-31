"""Copy selected exact original four-gate evidence; never execute original payloads."""
import base64, hashlib, io, json, os, re, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile, zlib
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
RUN=52973677783
JOB=164015545146
HEAD="511c089c41942268125e0cf7ac8730cb350866dc"
ARTIFACT=18333651087
SIZE=2767774
DIGEST="ba1235a5ef5c9b57076163340f77702545c5fdbad33c4732adbadd609f084309"
ARCHIVE_EXPECTED={"bytes":SIZE,"sha256":DIGEST}
EXPECTED_FILES=None
PLAN_PIN={"bytes":8527,"sha256":"c4ba00fa16ba7e53460f0834e1c11e5d81c7207c3f132d81bbf3cd75cdbc0457","git_blob":"c6d781a9ac1ec9275692c206de2a69d45546f0b6"}
SOURCE="646137d668645465989a23a11863737669216e09"
MODULE="P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth"
PACKET="research/checkpoints/root972-hosted646137-verified-recovery1"
CONTROL=PACKET+"/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-hosted646137-verified-recovery1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-hosted646137-verified-recovery1"
API="https://api.github.com/repos/"+REPO
TOKEN=os.environ["GITHUB_TOKEN"]
DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0,"automatic_retry":False}
CHUNK_BYTES=6144
MAX_LOG_BYTES=524288
MAX_COMPRESSED_BYTES=262144
LOG_BYTES=0
SELECTORS=[["report","local_firstentry_646137_v2/contexts/646137/evidence/LEAN_VERIFICATION.json"],["completion","local_firstentry_646137_v2/contexts/646137/evidence/COMPLETION.json"],["source_consumption","local_first_entry_consumption/646137d668645465989a23a11863737669216e09.json"],["authority_rebind","local_firstentry_646137_v2/contexts/646137/AUTHORITY_REBIND.json"],["stage_compile","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_compile.log"],["stage_default_replay","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_default_same_object_replay.log"],["stage_imported_axiom_audit","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_imported_axiom_audit.log"],["stage_full_literal_audit","local_firstentry_646137_v2/contexts/646137/evidence/logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_full_literal_audit.log"],["accepted_object","local_firstentry_646137_v2/contexts/646137/evidence/objects/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenFourSixth.olean"],["work_object","local_firstentry_646137_v2/contexts/646137/work/objects/P196/Direct196Overflow/BTwoFourteenFourteenSeventeenFourSixth.olean"],["receipt_regression","p196-root972-hosted646137-52973677783/receipt_schema_preflight/REGRESSION.json"],["receipt_preflight","p196-root972-hosted646137-52973677783/RECEIPT_SCHEMA_PREFLIGHT.json"],["native_observation","p196-root972-hosted646137-52973677783/NATIVE_OBSERVATION.json"],["native_process","p196-root972-hosted646137-52973677783/native_entry/PROCESS_RESULT.json"]]
STAGE_LOGS=[{"kind":"compile","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_compile","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_compile.log"},{"kind":"default_replay","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_default_same_object_replay","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_default_same_object_replay.log"},{"kind":"imported_axiom_audit","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_imported_axiom_audit","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_imported_axiom_audit.log"},{"kind":"full_literal_audit","label":"01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_full_literal_audit","log_path":"logs/01_P196.Direct196Overflow.BTwoFourteenFourteenSeventeenFourSixth_full_literal_audit.log"}]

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
         "Recovery rerun or prior workflow run disabled")
    trigger=os.environ["GITHUB_SHA"]
    source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script identity differs")
    plan_raw=read_blob(PLAN_PIN)
    plan=json.loads(plan_raw)
    need(plan["schema"]=="P196_ROOT972_HOSTED646137_VERIFIED_RECOVERY_PLAN_V1","Plan schema differs")
    original=plan["original"]
    need((original["run"],original["job"],original["head"],original["run_attempt"],
          original["artifact"],original["archive_bytes"],original["archive_sha256"])==
         (RUN,JOB,HEAD,1,ARTIFACT,SIZE,DIGEST),"Original archive binding differs")
    need(original["expected_file_count"] is None and
         [(r["role"],r["unique_component_suffix"]) for r in plan["selections"]]==
         [(r[0],r[1]) for r in SELECTORS] and plan["stages"]==STAGE_LOGS,
         "Selected exact evidence paths differ")
    need(plan["limits"]=={"archive_entries":256,"archive_total_raw_bytes":33554432,
         "member_raw_bytes":16777216,"member_path_bytes":1024,
         "compressed_bytes_per_file":262144,"total_emitted_compressed_bytes":262144,
         "base64_chunk_raw_bytes":6144,"controlled_terminal_bytes":524288,"frame_line_bytes":16384},
         "Reviewed bounds differ")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    parent=control["expected_parent"]
    need(isinstance(parent,str) and re.fullmatch("[0-9a-f]{40}",parent),"Actual parent pin required")
    workflow_pin=exact_pin(control["workflow"])
    peer_pin=exact_pin(control["independent_peer"])
    expected={"schema":"P196_ROOT972_HOSTED646137_VERIFIED_RECOVERY_ACTIVATION_V1",
        "status":"ROOT_AUTHORIZED_HOSTED646137_FIXED_COPY_ONLY",
        "script":source,"workflow":workflow_pin,"plan":PLAN_PIN,"independent_peer":peer_pin,
        "expected_parent":parent,"original_run":RUN,"original_job":JOB,"original_head":HEAD,
        "original_run_attempt":1,"artifact_id":ARTIFACT,"archive":ARCHIVE_EXPECTED,
        "io_policy":plan["io_policy"]}
    need(control==expected,"Exact immutable activation contract differs")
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
    for path,want in [(WORKFLOW,workflow_pin),(PACKET+"/CAPTURE.py",source),(PACKET+"/PLAN.json",PLAN_PIN)]:
        raw,_=file_at(path,parent)
        need(pin(raw)==want,"Immutable staged file differs")
    peer_raw=read_blob(peer_pin)
    peer=json.loads(peer_raw)
    need(peer["status"]=="PASS_HOSTED646137_VERIFIED_RECOVERY_REVIEW" and peer["failed"]==0 and
         peer["script"]==source and peer["workflow"]==workflow_pin and peer["plan"]==PLAN_PIN,
         "Distinct review does not bind the exact controls")
    for name,raw in [("ACTIVATE.json",control_raw),("PLAN.json",plan_raw),("PEER.json",peer_raw),
                     ("CAPTURE.py",Path(__file__).read_bytes()),("WORKFLOW.yml",workflow_raw)]:
        save_local("metadata/"+name,raw)
    run=api("/actions/runs/"+str(RUN))
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]=="success","Original run metadata differs")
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
    save_local("CAPTURE_STARTED.json",serial({"original_run":RUN,"original_job":JOB,"artifact":ARTIFACT,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,
        "script":source,"plan":PLAN_PIN,"io_policy":plan["io_policy"],"original_payload_execution":False}))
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

def compressed_payload(role,path,raw):
    need(0<=len(raw)<=16777216,"Selected raw evidence exceeds decoder bound")
    packed=zlib.compress(raw,9)
    original_pin=pin(raw)
    compressed_pin=save_local("compressed/"+role+".zlib",packed)
    return {"role":role,"path":path,"original":original_pin,"compressed":compressed_pin,
            "codec":"zlib","packed":packed}

def public_payload(payload):
    return {k:v for k,v in payload.items() if k!="packed"}

def framed(kind,value):
    line="P196_COMPRESSED646_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))
    need(len(line.encode("utf-8"))+1<=16384,"Compressed frame line exceeds bound")
    return line

def payload_frames(payload):
    packed=payload["packed"]
    chunks=max(1,(len(packed)+CHUNK_BYTES-1)//CHUNK_BYTES)
    header={**public_payload(payload),"chunks":chunks,"chunk_bytes":CHUNK_BYTES}
    result=[framed("FILE_BEGIN",header)]
    for seq in range(chunks):
        block=packed[seq*CHUNK_BYTES:(seq+1)*CHUNK_BYTES]
        result.append(framed("CHUNK",{"path":payload["path"],"sequence":seq,"chunks":chunks,
            "offset":seq*CHUNK_BYTES,"bytes":len(block),"sha256":hashlib.sha256(block).hexdigest(),
            "compressed_sha256":payload["compressed"]["sha256"],
            "base64":base64.b64encode(block).decode("ascii")}))
    result.append(framed("FILE_END",header))
    return result

def main():
    global LOG_BYTES
    OUT.mkdir(parents=True,exist_ok=False)
    plan,source,trigger,metadata=guard()
    archive_raw=download()
    archive_pin=save_local("archive/HOSTED646137_VERIFIED_ORIGINAL.zip",archive_raw)
    with zipfile.ZipFile(io.BytesIO(archive_raw)) as reader:
        items=reader.infolist()
        validate_members(items)
        selected,inventory,links=choose_and_bind(reader,items,plan)
    save_local("INVENTORY.json",serial({"archive":archive_pin,"members":inventory}))
    save_local("SELECTION_LINKS.json",serial(links))
    payloads=[]
    descriptors=[]
    seen={}
    for role,_suffix in SELECTORS:
        row=selected[role]
        key=(row["original"]["bytes"],row["original"]["sha256"],row["original"]["git_blob"])
        path="original/"+row["member"]
        if key in seen:
            canonical=seen[key]
            need(row["raw"]==selected[canonical["role"]]["raw"],"Identical pin alias has different bytes")
            descriptors.append({"role":role,"member":row["member"],"path":path,
                "original":row["original"],"compressed":canonical["compressed"],
                "compressed_payload_path":canonical["path"],"alias_of_role":canonical["role"],
                "qualification":"Both original members were read and compared byte for byte; one identical payload is logged."})
        else:
            payload=compressed_payload(role,path,row["raw"])
            seen[key]=payload
            payloads.append(payload)
            descriptors.append({"role":role,"member":row["member"],**public_payload(payload),
                "compressed_payload_path":path,"alias_of_role":None})
    selected_compressed=sum(p["compressed"]["bytes"] for p in payloads)
    manifest={"schema":"P196_ROOT972_HOSTED646137_VERIFIED_RECOVERY_MANIFEST_V1",
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"artifact_id":ARTIFACT,
        "archive":archive_pin,"archive_local_path":"archive/HOSTED646137_VERIFIED_ORIGINAL.zip",
        "members":inventory,"selected":descriptors,"links":links,"metadata":metadata,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,
        "script":source,"plan":PLAN_PIN,"io_policy":plan["io_policy"],"download":DOWNLOAD_CAPTURE,
        "expected_file_count_before_acquisition":None,
        "measured_file_count":sum(not r["is_directory"] for r in inventory),
        "decode_contract":{"codec":"zlib","per_file_compressed_max":262144,"raw_file_max":16777216,
             "base64_parts_max_characters":8192,"verify_original_and_compressed_full_pins":True,
             "aliases_require_identical_original_full_pin":True},
        "qualification":"Original bytes only. No source, provider, compiler, runtime, test or native entry was invoked. Archive member modes are recorded, not restored or executed. All original members remain in the preserved original ZIP."}
    manifest_raw=serial(manifest)
    manifest_pin=save_local("MANIFEST.json",manifest_raw)
    manifest_payload=compressed_payload("manifest","MANIFEST.json",manifest_raw)
    payloads.append(manifest_payload)
    summary={"schema":"P196_ROOT972_HOSTED646137_VERIFIED_RECOVERY_SUMMARY_V1",
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"artifact_id":ARTIFACT,
        "archive":archive_pin,"manifest":manifest_pin,"selected_files":len(descriptors),
        "unique_selected_payloads":len(seen),"selected_compressed_bytes":selected_compressed,
        "measured_original_files":manifest["measured_file_count"],
        "complete_original_report":selected["report"]["original"],
        "matching_original_object":selected["accepted_object"]["original"],
        "original_receipt_links_verified":True,"original_regression_checks":359,
        "original_report_status":links["original_report_status"],
        "original_completion_accepted":links["original_completion_accepted"],
        "decoder_adapter":plan["compression"]["decoder_adapter"],
        "io_policy":plan["io_policy"],"download":DOWNLOAD_CAPTURE,
        "qualification":"This is a copy-only custody result. Recorded native outcomes belong to the original run; no gate is repeated and no new acceptance or registry promotion is issued. Full archive is retained even if terminal projection bounds fail."}
    summary_raw=serial(summary)
    summary_pin=save_local("RECOVERY_SUMMARY.json",summary_raw)
    summary_payload=compressed_payload("summary","RECOVERY_SUMMARY.json",summary_raw)
    payloads.append(summary_payload)
    total_compressed=sum(p["compressed"]["bytes"] for p in payloads)
    frame_info={"payloads":[public_payload(p) for p in payloads],
        "total_emitted_compressed_bytes":total_compressed,
        "maximum_total_compressed_bytes":MAX_COMPRESSED_BYTES,
        "maximum_controlled_log_bytes":MAX_LOG_BYTES,
        "original_archive_preserved":True}
    save_local("COMPRESSED_PAYLOADS.json",serial(frame_info))
    need(all(p["compressed"]["bytes"]<=262144 for p in payloads),
         "One compressed evidence payload exceeds the decoder bound; full archive and selected bytes preserved")
    need(total_compressed<=MAX_COMPRESSED_BYTES,
         "Total compressed terminal projection exceeds bound; full archive and selected bytes preserved")
    frames=[]
    for payload in payloads:
        frames.extend(payload_frames(payload))
    projected=sum(len(line.encode("utf-8"))+1 for line in frames)
    complete={"manifest":{"original":manifest_pin,"compressed":manifest_payload["compressed"],"path":"MANIFEST.json"},
        "summary":{"original":summary_pin,"compressed":summary_payload["compressed"],"path":"RECOVERY_SUMMARY.json"},
        "archive":archive_pin,"payload_count":len(payloads),"selected_files":len(descriptors),
        "total_compressed_bytes":total_compressed,"payload_frame_bytes":projected,
        "original_artifact":ARTIFACT,"original_run":RUN,"download":DOWNLOAD_CAPTURE,
        "original_execution_repeated":False}
    frames.append(framed("COMPLETE",complete))
    projected=sum(len(line.encode("utf-8"))+1 for line in frames)
    need(projected<=MAX_LOG_BYTES,"Framed compressed terminal projection exceeds bound; archive preserved")
    save_local("FRAMING.json",serial({"status":"READY_EXACT_BOUNDED_FRAMES","frame_count":len(frames),
        "controlled_log_bytes":projected,"compressed_bytes":total_compressed,"manifest":manifest_pin,"summary":summary_pin}))
    for line in frames:
        LOG_BYTES+=len(line.encode("utf-8"))+1
        print(line,flush=True)
    return 0

if __name__=="__main__":
    try:
        raise SystemExit(main())
    except SystemExit:
        raise
    except BaseException as error:
        record={"status":"FAILED_COPY_ONLY_RECOVERY_PRESERVED","error_type":type(error).__name__,
            "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
            "owned_message":str(error)[:500] if type(error) is RuntimeError else None,
            "original_run":RUN,"original_artifact":ARTIFACT,"download":DOWNLOAD_CAPTURE,
            "controlled_log_bytes":LOG_BYTES,"archive_preserved":(OUT/"archive/HOSTED646137_VERIFIED_ORIGINAL.zip").is_file(),
            "original_job_log_requests":0,"compiler_calls":0,"provider_calls":0,"runtime_calls":0,
            "test_calls":0,"target_calls":0,"git_writes":0,"automatic_retry":False}
        try:
            save_local("RECOVERY_FAILURE.json",serial(record))
        except BaseException:
            pass
        line=framed("STOPPED",record)
        if LOG_BYTES+len(line.encode("utf-8"))+1<=MAX_LOG_BYTES:
            print(line,flush=True)
        raise SystemExit(1)
