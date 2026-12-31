"""Inspect the preserved Native64 ZIP; emit exact critical bytes without Git writes or compilation."""
import base64, collections, hashlib, io, json, os, re, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
RUN=52899638109
JOB=163771010839
HEAD="de643e2ee28598ec1c566d301696a7cda7c55a25"
ARTIFACT=18302819255
SIZE=31382091
DIGEST="ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"
ARCHIVE_PIN={"git_blob":"53fa2d0edde72dfe2a560acc9276f9cff02aa09f","bytes":31382091,"sha256":"ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"}
METADATA_PINS={"ORIGINAL_RUN.json":{"git_blob":"50d1c92e30e088af76f59dfd033c71c13376f50c","bytes":12486,"sha256":"bdba791b694f7479f16584527a9cbf5f844b431ce9615ef461406b13052b1074"},"ORIGINAL_JOBS.json":{"git_blob":"778d2b73618baba961c3a04a620fc8862790efcf","bytes":2194,"sha256":"60f226ea6c84fa2c8bd95b1ee0107ba3e3ed1cf019b07c9026838895ef79e1e2"},"ORIGINAL_ARTIFACT.json":{"git_blob":"b5544b93a9c2f1c4b8d0f773c697b243c4b13338","bytes":711,"sha256":"73818370886aeb9e2719609b35ea065a1cd09d60b893df50ae770542d152fb54"}}
PARTIAL_PIN={"git_blob":"0ef314810d60a26e21c5556adcf57a5e056115c7","bytes":76251,"sha256":"b1f39b6842841ad27421d6a5dda62bd0150c3ab6359c2bf76bc2c2e56d19f95e"}
BATCH_PIN={"git_blob":"7d8ae068b63fc97f2f19611aa67aac5acde92109","bytes":101530,"sha256":"a96eaf37f1a33e6af498360c1ad501eecd4b875f3a37da773ff96f01a43ab473"}
CHUNK_BYTES=6144
MAX_LOG_BYTES=67108864
CONTROL="research/checkpoints/494839-native64-recovery02/ACTIVATE.json"
WORKFLOW=".github/workflows/research-494839-native64-evidence-recovery02.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-native64-recovery02"
SOURCE_FILES={"SOURCE_CONSUMED.json","RECEIPT.json","STDOUT.txt","STDERR.txt","UNINVOKED.json","SOURCE.lean.txt","SOURCE.txt","SOURCE","INSTALLED_SUPPLIER.json"}
TOP_FILES={"BATCH_RECEIPT.json","CONTROLLER_FAILURE.json","AUTHORIZATION.json","RESTORE_MANIFEST.json","RESTORE_RECEIPT.json","RUNTIME.json","OFFICIAL_SDK_IMPORTS.json"}
PRIORITY_STDOUT=["source_69/STDOUT.txt","source_2/STDOUT.txt","source_23/STDOUT.txt","source_42/STDOUT.txt","source_45/STDOUT.txt","source_47/STDOUT.txt","source_64/STDOUT.txt"]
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
    if name in PRIORITY_STDOUT: return (0,PRIORITY_STDOUT.index(name),name)
    return (1 if is_critical(name) else 2,0,name)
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
    need(control["status"]=="ROOT_AUTHORIZED_NATIVE64_READ_ONLY_RECOVERY02","Recovery not authorized")
    need(control["script"]==source,"Control/script mismatch")
    need(control["original_run"]==RUN and control["original_job"]==JOB and control["original_head"]==HEAD,"Original binding differs")
    need(control["artifact_id"]==ARTIFACT and control["artifact_bytes"]==SIZE and control["artifact_sha256"]==DIGEST,"Archive binding differs")
    need(control["schema"]=="P196_NATIVE64_READ_ONLY_RECOVERY02_ACTIVATION_V1" and control["original_run_attempt"]==1,"Activation schema differs")
    need(control["archive"]==ARCHIVE_PIN and control["original_metadata"]==METADATA_PINS,"Immutable custody pins differ")
    need(control["partial_recovery"]==PARTIAL_PIN and control["batch"]==BATCH_PIN,"Prior preservation binding differs")
    need(control["io_policy"]=={"git_writes":0,"original_endpoint_requests":0,"original_job_log_requests":0,"compiler_calls":0,"provider_calls":0,"automatic_retry":False},"Recovery policy differs")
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
    need(len(selected)==1 and selected[0]["run_id"]==RUN and selected[0]["head_sha"]==HEAD and selected[0]["run_attempt"]==1 and selected[0]["status"]=="completed" and selected[0]["conclusion"]=="failure","Original job differs")
    artifact=json.loads(metadata_raw["ORIGINAL_ARTIFACT.json"])
    need(artifact["id"]==ARTIFACT and artifact["size_in_bytes"]==SIZE and not artifact["expired"] and artifact["digest"]=="sha256:"+DIGEST,"Preserved artifact metadata differs")
    need(artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD,"Artifact owner differs")
    partial_raw=read_blob(PARTIAL_PIN)
    partial=json.loads(partial_raw)
    saved={row["path"]:{key:row[key] for key in ("git_blob","bytes","sha256")} for row in partial["preserved_entries"]}
    need(saved["archive/NATIVE64_ORIGINAL.zip"]==ARCHIVE_PIN,"Prior preserved archive differs")
    need(all(saved["metadata/"+name]==p for name,p in METADATA_PINS.items()),"Prior preserved metadata differs")
    need(saved["members/BATCH_RECEIPT.json"]==BATCH_PIN,"Prior preserved batch differs")
    data=read_blob(ARCHIVE_PIN)
    need(len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST,"Archive size/digest differs")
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
    OUT.mkdir(parents=True,exist_ok=False)
    records=[]
    critical=[]
    batch=None
    failure=None
    consumed=[]
    # Priority original stdout precedes bulk metadata; completion still requires every archive member.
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
            need(batch is None and p==BATCH_PIN and raw is not None,"Exact original batch differs")
            batch=json.loads(raw)
        if item.filename=="CONTROLLER_FAILURE.json":
            need(failure is None and raw is not None,"Controller failure record differs")
            failure=json.loads(raw)
        if PurePosixPath(item.filename).name=="SOURCE_CONSUMED.json": consumed.append(item.filename)
    need(batch is not None,"Preserved original batch missing from archive")
    records.sort(key=lambda x:x["name"])
    critical.sort(key=lambda x:x["name"])
    consumed.sort()
    metadata={}
    for name,raw in metadata_raw.items(): metadata[name]=emit("metadata/"+name,raw)
    metadata["PARTIAL_RECOVERY.json"]=emit("metadata/PARTIAL_RECOVERY.json",partial_raw)
    metadata["RECOVERY_ACTIVATE.json"]=emit("metadata/RECOVERY_ACTIVATE.json",control_raw)
    metadata["recover_original.py"]=emit("metadata/recover_original.py",Path(__file__).read_bytes())
    metadata["RECOVERY_WORKFLOW.yml"]=emit("metadata/RECOVERY_WORKFLOW.yml",workflow_raw)
    original_results=batch.get("results")
    original_uninvoked=batch.get("uninvoked")
    statuses=dict(collections.Counter(r.get("status","MISSING_STATUS") for r in original_results)) if isinstance(original_results,list) else None
    uninvoked_count=len(original_uninvoked) if isinstance(original_uninvoked,list) else None
    manifest={"schema":"P196_NATIVE64_READ_ONLY_RECOVERY02_ALL_MEMBERS_V1",
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"artifact_id":ARTIFACT,"archive":ARCHIVE_PIN,
        "original_metadata":METADATA_PINS,"metadata":metadata,"partial_recovery":PARTIAL_PIN,
        "batch":BATCH_PIN,"members":records,"critical_files":critical,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,"script":source,
        "git_writes":0,"original_endpoint_requests":0,"original_job_log_requests":0,
        "compiler_calls":0,"provider_calls":0,"canonical_adoption":False}
    manifest_pin=emit("MANIFEST.json",serial(manifest))
    summary={"schema":"P196_NATIVE64_READ_ONLY_RECOVERY02_SUMMARY_V1",
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"artifact_id":ARTIFACT,"archive":ARCHIVE_PIN,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,
        "manifest":manifest_pin,"original_member_count":len(records),"file_member_count":len(members),
        "original_raw_bytes":sum(x.file_size for x in items),"critical_file_count":len(critical),
        "critical_raw_bytes":sum(x["bytes"] for x in critical),"original_consumption_files":consumed,
        "priority_stdout_order":PRIORITY_STDOUT,"priority_stdout_missing":[x for x in PRIORITY_STDOUT if x not in names],
        "batch_present":True,"raw_reported_statuses":statuses,"raw_reported_uninvoked_count":uninvoked_count,
        "original_controller_failure":failure,"git_writes":0,"original_endpoint_requests":0,
        "original_job_log_requests":0,"recovery_compiler_calls":0,"recovery_provider_calls":0,
        "automatic_retry":False,"canonical_adoption":False,
        "qualification":"Exact preserved ZIP inspection and original-byte emission only. HTTP403 was observed during the prior Git upload; its cause is not established. Reported source statuses remain pending independent reconciliation."}
    summary_pin=emit("RECOVERY_SUMMARY.json",serial(summary))
    log_record("COMPLETE",{"manifest":manifest_pin,"summary":summary_pin,"archive":ARCHIVE_PIN,
        "members":len(records),"critical_files":len(critical),"raw_reported_statuses":statuses,
        "raw_reported_uninvoked_count":uninvoked_count,"git_writes":0,"original_endpoint_requests":0,
        "original_job_log_requests":0,"compiler_calls":0,"provider_calls":0,"automatic_retry":False,
        "local_artifact_directory":str(OUT),"canonical_adoption":False})
if __name__=="__main__":
    try: main()
    except Exception as exc:
        print("P196_RECOVERY02_STOPPED "+json.dumps({"type":type(exc).__name__,"message":str(exc),
            "git_writes":0,"original_endpoint_requests":0,"original_job_log_requests":0,
            "compiler_calls":0,"provider_calls":0,"automatic_retry":False}),flush=True)
        raise
