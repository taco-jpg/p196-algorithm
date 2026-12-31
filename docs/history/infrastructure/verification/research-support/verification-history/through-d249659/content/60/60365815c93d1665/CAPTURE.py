"""Capture one exact original hosted646137 evidence artifact without any original execution."""
import base64, collections, hashlib, io, json, os, re, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
RUN=52965083554
JOB=163987087628
HEAD="50cc469697dd7c3c705830621913338d4dd2dfe0"
ARTIFACT=18329177851
SIZE=1558077
DIGEST="026d18a7675990e9eb6e95bfe5e7627b54977882696101dc7bc6c1cad7bbe4be"
ARCHIVE_EXPECTED={"bytes":SIZE,"sha256":DIGEST}
EXPECTED_FILES=99
PLAN_PIN={"bytes":3003,"sha256":"e21fe877abbed6d8068e4b506f756c10ad4068f592375c7d76e792549e78d67e","git_blob":"6e989d713d36d6054c6265ff6e7c18c036c06759"}
METADATA_PINS={"ORIGINAL_RUN.json":{"bytes":12507,"sha256":"8f01da50909fa60d98c6e6dd6890f051511b96b5af8be1329fdb276dd51254ef","git_blob":"c3dbf24695c17109adfc6bc98b855b111c0da227"},"ORIGINAL_JOBS.json":{"bytes":1872,"sha256":"c33fc01149cbec39f64ebb1d0965a643f1776cb9c32a3499d540aef8e8a322a3","git_blob":"9ad9ba5d4020a40e337df75064904627333c15dd"},"ORIGINAL_ARTIFACTS.json":{"bytes":746,"sha256":"101c405668b4e09c0fa68b07280622a8899d99acf67d1ae1b90e0884862ff737","git_blob":"5e9e8a04d92b84031756f32ff52631f0dbc93755"}}
DOWNLOAD_CAPTURE={"artifact_api_requests":0,"signed_download_requests":0,"automatic_retry":False}
CHUNK_BYTES=6144
MAX_LOG_BYTES=67108864
CONTROL="research/checkpoints/root972-hosted646137-capture1/ACTIVATE.json"
WORKFLOW=".github/workflows/research-root972-hosted646137-evidence-capture1.yml"
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-root972-hosted646137-capture1"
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

def member_order(item):
    priority=["ENVELOPE_FAILURE.json","PROCESS_RESULT.json","STDERR.txt","STDOUT.txt",
              "LEAN_VERIFICATION.json","COMPLETION.json","TRANSPORT.json"]
    name=PurePosixPath(item.filename).name
    return (0,priority.index(name),item.filename) if name in priority else (1,0,item.filename)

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
    need(sum(not item.is_dir() for item in items)==EXPECTED_FILES,"Original 99-file inventory differs")

def main():
    OUT.mkdir(parents=True,exist_ok=False)
    need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")
    need(os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_REF")=="refs/heads/main",
         "Only the original main push activation is permitted")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_RUN_NUMBER")=="1",
         "Recovery rerun or prior workflow run disabled")
    trigger=os.environ["GITHUB_SHA"]
    source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script pin differs")
    plan_raw=read_blob(PLAN_PIN)
    plan=json.loads(plan_raw)
    need(plan["schema"]=="P196_ROOT972_HOSTED646137_EVIDENCE_CAPTURE_PLAN_V1","Plan schema differs")
    need(plan["original"]["metadata"]==METADATA_PINS and plan["original"]["file_count"]==EXPECTED_FILES,
         "Original metadata contract differs")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    parent=control["expected_parent"]
    need(isinstance(parent,str) and re.fullmatch("[0-9a-f]{40}",parent),"Actual parent pin required")
    workflow_pin=exact_pin(control["workflow"])
    peer_pin=exact_pin(control["independent_peer"])
    expected={"schema":"P196_ROOT972_HOSTED646137_EVIDENCE_CAPTURE_ACTIVATION_V1",
        "status":"ROOT_AUTHORIZED_HOSTED646137_READ_ONLY_CAPTURE","script":source,
        "workflow":workflow_pin,"plan":PLAN_PIN,"independent_peer":peer_pin,"expected_parent":parent,
        "original_run":RUN,"original_job":JOB,"original_head":HEAD,"original_run_attempt":1,
        "artifact_id":ARTIFACT,"artifact_bytes":SIZE,"artifact_sha256":DIGEST,
        "archive":ARCHIVE_EXPECTED,"original_metadata":METADATA_PINS,"io_policy":plan["io_policy"]}
    need(control==expected,"Exact immutable activation contract differs")
    event=json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    need(event["before"]==parent and event["after"]==trigger and event["ref"]=="refs/heads/main",
         "Event parent/head differs")
    head=api("/git/commits/"+trigger)
    need(head["sha"]==trigger and [p["sha"] for p in head["parents"]]==[parent],"Activation parent differs")
    diff=api("/compare/"+parent+"..."+trigger)
    need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and
         diff["files"][0]["sha"]==control_blob and diff["files"][0]["status"]=="added",
         "Activation must add only its control")
    workflow_raw,_=file_at(WORKFLOW,trigger)
    need(pin(workflow_raw)==workflow_pin,"Workflow pin differs")
    for path,want in [(WORKFLOW,workflow_pin),
                      ("research/checkpoints/root972-hosted646137-capture1/CAPTURE.py",source),
                      ("research/checkpoints/root972-hosted646137-capture1/PLAN.json",PLAN_PIN)]:
        raw,_=file_at(path,parent)
        need(pin(raw)==want,"Immutable stage file differs")
    peer_raw=read_blob(peer_pin)
    peer=json.loads(peer_raw)
    need(peer["status"]=="PASS_HOSTED646137_EVIDENCE_CAPTURE_REVIEW" and peer["failed"]==0 and
         peer["script"]==source and peer["workflow"]==workflow_pin and peer["plan"]==PLAN_PIN,
         "Distinct capture review does not bind exact controls")
    metadata_raw={name:read_blob(p) for name,p in METADATA_PINS.items()}
    run=json.loads(metadata_raw["ORIGINAL_RUN.json"])
    need(run["id"]==RUN and run["head_sha"]==HEAD and run["run_attempt"]==1 and
         run["status"]=="completed" and run["conclusion"]=="failure","Original run differs")
    jobs=json.loads(metadata_raw["ORIGINAL_JOBS.json"])
    selected=[j for j in jobs["jobs"] if j["id"]==JOB]
    need(len(selected)==1 and selected[0]["run_id"]==RUN and selected[0]["head_sha"]==HEAD and
         selected[0]["run_attempt"]==1 and selected[0]["status"]=="completed" and
         selected[0]["conclusion"]=="failure","Original job differs")
    artifacts=json.loads(metadata_raw["ORIGINAL_ARTIFACTS.json"])
    selected_artifacts=[a for a in artifacts["artifacts"] if a["id"]==ARTIFACT]
    need(len(selected_artifacts)==1,"Original artifact identity missing or repeated")
    artifact=selected_artifacts[0]
    need(artifact["size_in_bytes"]==SIZE and not artifact["expired"] and
         artifact["digest"]=="sha256:"+DIGEST and artifact["workflow_run"]["id"]==RUN and
         artifact["workflow_run"]["head_sha"]==HEAD,"Original artifact metadata differs")
    save_local("CAPTURE_STARTED.json",serial({"original_run":RUN,"original_job":JOB,"artifact":ARTIFACT,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,
        "script":source,"plan":PLAN_PIN,"policy":plan["io_policy"],"native_outcome":"NOT_INTERPRETED"}))
    data=download()
    archive_pin=save_local("archive/HOSTED646137_ORIGINAL.zip",data)
    records=[]
    text_files=[]
    binary_files=[]
    diagnostic_paths=[]
    with zipfile.ZipFile(io.BytesIO(data)) as reader:
        items=reader.infolist()
        validate_members(items)
        for item in sorted(items,key=member_order):
            p,raw=member_pin(reader,item,not item.is_dir())
            record={"name":item.filename,**p,"is_directory":item.is_dir(),"zip_crc32":item.CRC,
                "compressed_bytes":item.compress_size,"compression":item.compress_type,
                "flags":item.flag_bits,"external_attr":item.external_attr,
                "header_offset":item.header_offset,"date_time":list(item.date_time)}
            if item.is_dir():
                record.update({"utf8_emitted":False,"classification":"directory"})
                records.append(record)
                continue
            filename="original/"+item.filename
            if PurePosixPath(item.filename).suffix==".olean":
                text=None
                classification="binary_olean"
            else:
                try:
                    text=raw.decode("utf-8",errors="strict")
                    classification="exact_utf8"
                except UnicodeDecodeError:
                    text=None
                    classification="binary_non_utf8"
            if text is not None:
                measured=emit(filename,raw)
                text_files.append({"name":item.filename,**p})
                if PurePosixPath(item.filename).name in ("ENVELOPE_FAILURE.json","PROCESS_RESULT.json") and len(raw)<=2048:
                    log_record("ORIGINAL_DIAGNOSTIC",{"path":item.filename,**p,"text_utf8":text})
                    diagnostic_paths.append(item.filename)
            else:
                measured=save_local(filename,raw)
                binary_files.append({"name":item.filename,**p,"classification":classification})
                log_record("BINARY_IDENTITY",{"path":item.filename,**p,"classification":classification})
            need(measured==p,"Captured original member identity differs")
            record.update({"utf8_emitted":text is not None,"classification":classification})
            records.append(record)
    records.sort(key=lambda x:x["name"])
    text_files.sort(key=lambda x:x["name"])
    binary_files.sort(key=lambda x:x["name"])
    metadata={}
    for name,raw in metadata_raw.items():metadata[name]=emit("metadata/"+name,raw)
    for name,raw in [("CAPTURE_ACTIVATE.json",control_raw),("CAPTURE_PLAN.json",plan_raw),
                     ("CAPTURE_PEER.json",peer_raw),("CAPTURE.py",Path(__file__).read_bytes()),
                     ("CAPTURE_WORKFLOW.yml",workflow_raw)]:
        metadata[name]=emit("metadata/"+name,raw)
    manifest={"schema":"P196_ROOT972_HOSTED646137_CAPTURE_MEMBERS_V1","original_run":RUN,"original_job":JOB,
        "original_head":HEAD,"artifact_id":ARTIFACT,"archive":archive_pin,"original_metadata":METADATA_PINS,
        "members":records,"utf8_files":text_files,"binary_files":binary_files,"metadata":metadata,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,"script":source,
        "io_policy":plan["io_policy"],"download":DOWNLOAD_CAPTURE,"native_outcome":"NOT_INTERPRETED",
        "archive_local_path":"archive/HOSTED646137_ORIGINAL.zip","git_blob_published":False}
    manifest_pin=emit("MANIFEST.json",serial(manifest))
    summary={"schema":"P196_ROOT972_HOSTED646137_CAPTURE_SUMMARY_V1","original_run":RUN,"original_job":JOB,
        "original_head":HEAD,"artifact_id":ARTIFACT,"archive":archive_pin,"manifest":manifest_pin,
        "file_count":sum(not r["is_directory"] for r in records),"entry_count":len(records),
        "original_raw_bytes":sum(r["bytes"] for r in records),"utf8_file_count":len(text_files),
        "utf8_raw_bytes":sum(r["bytes"] for r in text_files),"binary_files":binary_files,
        "direct_diagnostic_paths":diagnostic_paths,"recovery_run":int(os.environ["GITHUB_RUN_ID"]),
        "recovery_head":trigger,"io_policy":plan["io_policy"],"download":DOWNLOAD_CAPTURE,
        "native_outcome":"NOT_INTERPRETED",
        "qualification":"Exact original evidence only. Workflow failure, artifact contents or missing files are not interpreted as an unentered source or a Lean failure. Root must reconcile original receipts. No original job log request, test, rebind, runtime, provider or target invocation."}
    summary_pin=emit("CAPTURE_SUMMARY.json",serial(summary))
    log_record("COMPLETE",{"manifest":manifest_pin,"summary":summary_pin,"archive":archive_pin,
        "files":EXPECTED_FILES,"utf8_files":len(text_files),"binary_files":len(binary_files),
        "io_policy":plan["io_policy"],"download":DOWNLOAD_CAPTURE,"native_outcome":"NOT_INTERPRETED"})
if __name__=="__main__":
    try:
        main()
    except BaseException as error:
        record={"status":"FAILED_CAPTURE_PRESERVED","error_type":type(error).__name__,
            "http_status":int(error.code) if isinstance(error,urllib.error.HTTPError) else None,
            "owned_message":str(error)[:500] if type(error) is RuntimeError else None,
            "download":DOWNLOAD_CAPTURE,"native_outcome":"NOT_INTERPRETED",
            "original_job_log_requests":0,"compiler_calls":0,"provider_calls":0,
            "runtime_calls":0,"test_calls":0,"target_calls":0,"git_writes":0,"automatic_retry":False}
        try:save_local("CAPTURE_FAILURE.json",serial(record))
        except BaseException:pass
        print("P196_RECOVERY02_STOPPED "+json.dumps(record,separators=(",",":")),flush=True)
        raise SystemExit(1)
