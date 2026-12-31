"""Recover the exact original Native66 artifact; emit critical original bytes without Git writes or compilation."""
import base64, collections, hashlib, io, json, os, re, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
RUN=52913307629
JOB=163815700704
HEAD="f5f192e5493a4e0039751fa65706f2d4915f6272"
ARTIFACT=18308803861
SIZE=7852892
DIGEST="19ee4d88a0f4c5bc6f0ca27490ebbf3f69b5911fe429d045044b27b54390c5ff"
ARCHIVE_EXPECTED={"bytes":SIZE,"sha256":DIGEST}
METADATA_PINS={"ORIGINAL_RUN.json":{"git_blob":"b5216a0cfbfcbb0b373c14d701c11d1a5a4c016f","bytes":12522,"sha256":"7a9aecdfbc66ffcdcb9d4f73bbe12eca247239c92f4fdd19aff591aec1c23ff4"},"ORIGINAL_JOBS.json":{"git_blob":"cdd51d98eb8d4d4947b982450c11ab13b4a90417","bytes":1407,"sha256":"a3ac1481741d3e11a16a5a9156581bde879087f3ccb5a082f0a8710a06012664"},"ORIGINAL_ARTIFACT.json":{"git_blob":"dc4e9af2529f251479f360619030d99a4faa8460","bytes":744,"sha256":"0996eaf330d82123d13cbf9e988f4c5a3bf20335b45625e38dc164d284955f1d"},"ORIGINAL_ACCESS.json":{"git_blob":"c6ac7f81f842803a825481dfd9ada2f72f0e5380","bytes":1245,"sha256":"184d08cbf2d8d996a2619ae762c8f27eb18d11d5aeeb8eb4700195f74cd5c6da"}}
DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0,"automatic_retry":False}
PRIORITY_TOP=["CONTROLLER_FAILURE.json","BATCH_RECEIPT.json"]
CHUNK_BYTES=6144
MAX_LOG_BYTES=67108864
CONTROL="research/checkpoints/494839-native66-recovery/ACTIVATE.json"
WORKFLOW=".github/workflows/research-494839-native66-evidence-recovery.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-native66-recovery"
SOURCE_FILES={"SOURCE_CONSUMED.json","RECEIPT.json","STDOUT.txt","STDERR.txt","UNINVOKED.json","SOURCE.lean.txt","SOURCE.txt","SOURCE","INSTALLED_SUPPLIER.json"}
TOP_FILES={"BATCH_RECEIPT.json","CONTROLLER_FAILURE.json","AUTHORIZATION.json","RESTORE_MANIFEST.json","RESTORE_RECEIPT.json","RUNTIME.json","OFFICIAL_SDK_IMPORTS.json"}

LOG_BYTES=0
API="https://api.github.com/repos/"+REPO
TOKEN=os.environ["GITHUB_TOKEN"]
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

def log_record(kind,value):
    global LOG_BYTES
    line="P196_RECOVERY02_"+kind+" "+json.dumps(value,ensure_ascii=True,separators=(",",":"))
    size=len(line.encode("utf-8"))+1
    need(size<=16384 and LOG_BYTES+size<=MAX_LOG_BYTES,"Recovery log bound exceeded")
    LOG_BYTES+=size
    print(line,flush=True)
def save_local(path,raw):
    target=OUT.joinpath(*PurePosixPath(path).parts)
    target.parent.mkdir(parents=True,exist_ok=True)
    with target.open("xb") as output: output.write(raw)
    return pin(raw)
def emit(path,raw):
    p=save_local(path,raw)
    count=max(1,(len(raw)+CHUNK_BYTES-1)//CHUNK_BYTES)
    log_record("FILE_BEGIN",{"path":path,**p,"chunks":count,"chunk_bytes":CHUNK_BYTES})
    for seq in range(count):
        piece=raw[seq*CHUNK_BYTES:(seq+1)*CHUNK_BYTES]
        log_record("CHUNK",{"path":path,"file_sha256":p["sha256"],"sequence":seq,"chunks":count,
            "offset":seq*CHUNK_BYTES,"bytes":len(piece),"sha256":hashlib.sha256(piece).hexdigest(),
            "base64":base64.b64encode(piece).decode("ascii")})
    log_record("FILE_END",{"path":path,**p,"chunks":count})
    return p
def is_critical(name):
    path=PurePosixPath(name)
    in_source=any(re.fullmatch(r"source_[0-9]+",part) for part in path.parts[:-1])
    return (in_source and path.name in SOURCE_FILES) or (len(path.parts)==1 and path.name in TOP_FILES)
def member_order(item):
    name=item.filename
    if name in PRIORITY_TOP: return (0,PRIORITY_TOP.index(name),name)
    if is_critical(name) and PurePosixPath(name).name in ("STDOUT.txt","STDERR.txt"):
        return (1,0 if PurePosixPath(name).name=="STDOUT.txt" else 1,name)
    return (2 if is_critical(name) else 3,0,name)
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

def main():
    need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","Recovery rerun disabled")
    trigger=os.environ["GITHUB_SHA"]
    source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script pin differs")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    need(control["status"]=="ROOT_AUTHORIZED_NATIVE66_READ_ONLY_RECOVERY","Recovery not authorized")
    need(control["script"]==source,"Control/script mismatch")
    need(control["original_run"]==RUN and control["original_job"]==JOB and control["original_head"]==HEAD,"Original binding differs")
    need(control["artifact_id"]==ARTIFACT and control["artifact_bytes"]==SIZE and control["artifact_sha256"]==DIGEST,"Archive binding differs")
    need(control["schema"]=="P196_NATIVE66_READ_ONLY_RECOVERY_ACTIVATION_V1" and control["original_run_attempt"]==1,"Activation schema differs")
    need(control["archive"]==ARCHIVE_EXPECTED and control["original_metadata"]==METADATA_PINS,"Immutable custody pins differ")
    need(control["io_policy"]=={"git_writes":0,"original_endpoint_requests":1,"original_job_log_requests":0,"compiler_calls":0,"provider_calls":0,"automatic_retry":False},"Recovery policy differs")
    need(control.get("independent_peer") is not None,"Independent peer binding required")
    parent=control["expected_parent"]
    head=api("/git/commits/"+trigger)
    need([p["sha"] for p in head["parents"]]==[parent],"Activation parent differs")
    diff=api("/compare/"+parent+"..."+trigger)
    need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob,"Activation must change only control")
    workflow_raw,_=file_at(WORKFLOW,trigger)
    need(pin(workflow_raw)==control["workflow"],"Workflow pin differs")
    metadata_raw={name:read_blob(p) for name,p in METADATA_PINS.items()}
    run=json.loads(metadata_raw["ORIGINAL_RUN.json"])
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="failure","Original run differs")
    jobs=json.loads(metadata_raw["ORIGINAL_JOBS.json"])
    selected=[j for j in jobs["jobs"] if j["id"]==JOB]
    need(len(selected)==1 and selected[0]["run_id"]==RUN and selected[0]["status"]=="completed" and selected[0]["conclusion"]=="failure","Original job differs")
    artifact=json.loads(metadata_raw["ORIGINAL_ARTIFACT.json"])
    need(artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE and not artifact["expired"] and artifact["digest"]=="sha256:"+DIGEST,"Preserved artifact metadata differs")
    need(artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD,"Artifact owner differs")
    access=json.loads(metadata_raw["ORIGINAL_ACCESS.json"])
    need(access["run"]==RUN and access["job"]==JOB and access["head"]==HEAD,"Original access record differs")
    need(access["completed_run"]==METADATA_PINS["ORIGINAL_RUN.json"] and access["completed_jobs"]==METADATA_PINS["ORIGINAL_JOBS.json"] and access["artifact_metadata"]==METADATA_PINS["ORIGINAL_ARTIFACT.json"],"Authenticated metadata provenance differs")
    need(access["job_log_requests"]==2 and access["job_log_results"]==["Transport closed","Transport closed"],"Original log-attempt provenance differs")
    data=download()
    OUT.mkdir(parents=True,exist_ok=False)
    archive_pin=save_local("archive/NATIVE66_ORIGINAL.zip",data)
    reader=zipfile.ZipFile(io.BytesIO(data))
    items=reader.infolist()
    members=[x for x in items if not x.is_dir()]
    need(0<len(members)<=20000 and len(items)<=20000 and sum(x.file_size for x in items)<=536870912,"Archive bound exceeded")
    names=set()
    for item in items:
        name=item.filename
        path=PurePosixPath(name)
        need(name and len(name)<=1024 and "\\" not in name and not path.is_absolute() and ".." not in path.parts and "." not in path.parts,"Unsafe member path")
        canonical=str(path)+("/" if item.is_dir() else "")
        need(canonical==name and name not in names,"Duplicate or noncanonical member path")
        need(not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16),"Encrypted or symlink member")
        need(not item.is_dir() or item.file_size==0,"Nonempty directory entry")
        names.add(name)
    need(sum(item.file_size for item in members if is_critical(item.filename))<=33554432,"Critical text payload exceeds bound")
    records=[]
    critical=[]
    batch=None
    batch_pin=None
    failure=None
    consumed=[]
    # Original failure/batch and source streams precede bulk metadata; completion requires every member.
    for item in sorted(items,key=member_order):
        keep=not item.is_dir() and is_critical(item.filename)
        p,raw=member_pin(reader,item,keep)
        record={"name":item.filename,**p,"is_directory":item.is_dir(),"zip_crc32":item.CRC,
            "compressed_bytes":item.compress_size,"compression":item.compress_type,
            "flags":item.flag_bits,"external_attr":item.external_attr,"header_offset":item.header_offset,
            "date_time":list(item.date_time),"critical":keep}
        records.append(record)
        if keep:
            emitted=emit("critical/"+item.filename,raw)
            need(emitted==p,"Emitted member pin differs")
            critical.append({"name":item.filename,**p})
        if item.filename=="BATCH_RECEIPT.json":
            need(batch is None and raw is not None,"Duplicate or unreadable original batch")
            batch_pin=p
            batch=json.loads(raw)
        if item.filename=="CONTROLLER_FAILURE.json":
            need(failure is None and raw is not None,"Controller failure record differs")
            failure=json.loads(raw)
        if PurePosixPath(item.filename).name=="SOURCE_CONSUMED.json": consumed.append(item.filename)
    records.sort(key=lambda x:x["name"])
    critical.sort(key=lambda x:x["name"])
    consumed.sort()
    metadata={}
    for name,raw in metadata_raw.items(): metadata[name]=emit("metadata/"+name,raw)
    metadata["RECOVERY_ACTIVATE.json"]=emit("metadata/RECOVERY_ACTIVATE.json",control_raw)
    metadata["recover_original.py"]=emit("metadata/recover_original.py",Path(__file__).read_bytes())
    metadata["RECOVERY_WORKFLOW.yml"]=emit("metadata/RECOVERY_WORKFLOW.yml",workflow_raw)
    original_results=batch.get("results") if isinstance(batch,dict) else None
    original_uninvoked=batch.get("uninvoked") if isinstance(batch,dict) else None
    statuses=dict(collections.Counter(r.get("status","MISSING_STATUS") for r in original_results)) if isinstance(original_results,list) else None
    uninvoked_count=len(original_uninvoked) if isinstance(original_uninvoked,list) else None
    manifest={"schema":"P196_NATIVE66_READ_ONLY_RECOVERY_ALL_MEMBERS_V1",
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"artifact_id":ARTIFACT,"archive":archive_pin,
        "original_metadata":METADATA_PINS,"metadata":metadata,
        "archive_carrier":{"kind":"recovery_upload_artifact","local_path":"archive/NATIVE66_ORIGINAL.zip","git_blob_published":False},
        "batch":batch_pin,"members":records,"critical_files":critical,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,"script":source,
        "git_writes":0,"original_endpoint_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],"original_job_log_requests":0,
        "compiler_calls":0,"provider_calls":0,"canonical_adoption":False}
    manifest_pin=emit("MANIFEST.json",serial(manifest))
    summary={"schema":"P196_NATIVE66_READ_ONLY_RECOVERY_SUMMARY_V1",
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"artifact_id":ARTIFACT,"archive":archive_pin,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,
        "manifest":manifest_pin,"original_member_count":len(records),"file_member_count":len(members),
        "original_raw_bytes":sum(x.file_size for x in items),"critical_file_count":len(critical),
        "critical_raw_bytes":sum(x["bytes"] for x in critical),"original_consumption_files":consumed,
        "emission_priority":["CONTROLLER_FAILURE.json","BATCH_RECEIPT.json","all source STDOUT.txt","all source STDERR.txt","remaining critical files","metadata","manifest and summary"],
        "batch_present":batch is not None,"raw_reported_statuses":statuses,"raw_reported_uninvoked_count":uninvoked_count,
        "original_controller_failure":failure,"git_writes":0,"original_endpoint_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],
        "original_job_log_requests":0,"recovery_compiler_calls":0,"recovery_provider_calls":0,
        "automatic_retry":False,"canonical_adoption":False,
        "download":DOWNLOAD_CAPTURE,"archive_local_path":"archive/NATIVE66_ORIGINAL.zip","archive_git_blob_published":False,
        "qualification":"Exact original artifact inspection and original-byte emission only. Both prior original job-log requests returned Transport closed. No source-entry status is inferred from workflow failure or missing batch; original evidence requires independent reconciliation."}
    summary_pin=emit("RECOVERY_SUMMARY.json",serial(summary))
    log_record("COMPLETE",{"manifest":manifest_pin,"summary":summary_pin,"archive":archive_pin,
        "members":len(records),"critical_files":len(critical),"raw_reported_statuses":statuses,
        "raw_reported_uninvoked_count":uninvoked_count,"git_writes":0,"original_endpoint_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],
        "original_job_log_requests":0,"compiler_calls":0,"provider_calls":0,"automatic_retry":False,
        "local_artifact_directory":str(OUT),"canonical_adoption":False})
if __name__=="__main__":
    try: main()
    except Exception as exc:
        print("P196_RECOVERY02_STOPPED "+json.dumps({"type":type(exc).__name__,"message":str(exc),
            "git_writes":0,"original_endpoint_requests":DOWNLOAD_CAPTURE["artifact_api_requests"],"original_job_log_requests":0,
            "compiler_calls":0,"provider_calls":0,"automatic_retry":False}),flush=True)
        raise
