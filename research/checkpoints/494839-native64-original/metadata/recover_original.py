"""Preserve original Native64 artifact bytes; never invoke a compiler or provider."""
import base64, collections, hashlib, io, json, os, stat, sys, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO="taco-jpg/p196-algorithm"
RUN=52899638109
JOB=163771010839
HEAD="de643e2ee28598ec1c566d301696a7cda7c55a25"
ARTIFACT=18302819255
SIZE=31382091
DIGEST="ff02c0dd3e7d7d425d806b7f095787b80eeee4881c84f76aabfbc7ba381f275e"
MAX_JOB_LOG_BYTES=67108864
CONTROL="research/checkpoints/494839-native64-recovery/ACTIVATE.json"
WORKFLOW=".github/workflows/research-494839-native64-evidence-recovery.yml"
OUT="research/checkpoints/494839-native64-original"
API="https://api.github.com/repos/"+REPO
TOKEN=os.environ["GITHUB_TOKEN"]
def need(value,message):
    if not value: raise RuntimeError(message)
def serial(value):
    return (json.dumps(value,ensure_ascii=False,indent=2)+"\n").encode("utf-8")
def pin(data):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
            "bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
def request(path,payload=None):
    need(path.startswith("/") and not path.startswith("//"),"Repository-relative API path required")
    body=None if payload is None else json.dumps(payload).encode()
    headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
             "X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"}
    req=urllib.request.Request(API+path,data=body,headers=headers,method="GET" if payload is None else "POST")
    with urllib.request.urlopen(req,timeout=120) as response: return response.read()
def api(path,payload=None): return json.loads(request(path,payload))
def file_at(path,rev):
    value=api("/contents/"+urllib.parse.quote(path,safe="/")+"?ref="+rev)
    need(value["type"]=="file" and value["encoding"]=="base64","Expected exact control file")
    raw=base64.b64decode(value["content"])
    need(pin(raw)["git_blob"]==value["sha"],"Control byte identity differs")
    return raw,value["sha"]
def put(data):
    p=pin(data)
    value=api("/git/blobs",{"content":base64.b64encode(data).decode(),"encoding":"base64"})
    need(value["sha"]==p["git_blob"],"Published blob differs")
    return p
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
def download():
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
        # Do not send the GitHub token to the signed download host.
        with urllib.request.urlopen(urllib.request.Request(url),timeout=180) as response:
            data=response.read(SIZE+1)
    need(len(data)==SIZE and hashlib.sha256(data).hexdigest()==DIGEST,"Archive size/digest differs")
    return data

def download_job_log():
    """One optional original-job log GET; never retry or infer source outcomes."""
    capture={"job_id":JOB,"api_path":"/actions/jobs/"+str(JOB)+"/logs",
        "max_bytes":MAX_JOB_LOG_BYTES,"authorized_api_requests":1,
        "signed_download_requests":0,"automatic_retry":False,"full_log_preserved":False}
    def read_log(response):
        data=response.read(MAX_JOB_LOG_BYTES+1)
        capture["bytes_read"]=len(data)
        capture["content_type"]=response.headers.get("Content-Type")
        declared=response.headers.get("Content-Length")
        capture["content_length"]=declared
        if len(data)>MAX_JOB_LOG_BYTES:
            capture["status"]="UNAVAILABLE_SIZE_BOUND_EXCEEDED"
            return None
        if declared is not None:
            need(declared.isdigit() and int(declared)==len(data),"Original log response was incomplete")
        if not data:
            capture["status"]="UNAVAILABLE_EMPTY_RESPONSE"
            return None
        capture["status"]="DOWNLOADED_FULL_ORIGINAL_JOB_LOG"
        return data
    try:
        req=urllib.request.Request(API+capture["api_path"],
            headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json"})
        try:
            with urllib.request.build_opener(NoRedirect).open(req,timeout=120) as response:
                data=read_log(response)
        except urllib.error.HTTPError as exc:
            if exc.code not in (301,302,303,307,308): raise
            parsed=urllib.parse.urlsplit(exc.headers.get("Location",""))
            need(parsed.scheme=="https" and bool(parsed.hostname),"Invalid original log redirect")
            capture["signed_download_requests"]=1
            # The GitHub token is absent from the signed-host request.
            with urllib.request.urlopen(urllib.request.Request(parsed.geturl()),timeout=180) as response:
                data=read_log(response)
        return data,capture
    except Exception as exc:
        capture["status"]="UNAVAILABLE_REQUEST_FAILED"
        capture["error_type"]=type(exc).__name__
        capture["http_status"]=getattr(exc,"code",None)
        return None,capture

def main():
    need(os.environ.get("GITHUB_REPOSITORY")==REPO,"Repository differs")
    need(os.environ.get("GITHUB_RUN_ATTEMPT")=="1","Recovery rerun disabled")
    trigger=os.environ["GITHUB_SHA"]
    source=pin(Path(__file__).read_bytes())
    need(len(sys.argv)==2 and source["git_blob"]==sys.argv[1],"Script pin differs")
    control_raw,control_blob=file_at(CONTROL,trigger)
    control=json.loads(control_raw)
    need(control["status"]=="ROOT_AUTHORIZED_NATIVE64_EVIDENCE_RECOVERY","Recovery not authorized")
    need(control["script"]==source,"Control/script mismatch")
    need(control["original_run"]==RUN and control["original_job"]==JOB and control["original_head"]==HEAD,"Original binding differs")
    need(control["artifact_id"]==ARTIFACT and control["artifact_bytes"]==SIZE and control["artifact_sha256"]==DIGEST,"Archive binding differs")
    parent=control["expected_parent"]
    head=api("/git/commits/"+trigger)
    need([p["sha"] for p in head["parents"]]==[parent],"Activation parent differs")
    diff=api("/compare/"+parent+"..."+trigger)
    need(len(diff["files"])==1 and diff["files"][0]["filename"]==CONTROL and diff["files"][0]["sha"]==control_blob,"Activation must change only control")
    workflow_raw,_=file_at(WORKFLOW,trigger)
    need(pin(workflow_raw)==control["workflow"],"Workflow pin differs")
    run_raw=request("/actions/runs/"+str(RUN))
    run=json.loads(run_raw)
    need(run["head_sha"]==HEAD and run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="failure","Original run differs")
    jobs_raw=request("/actions/runs/"+str(RUN)+"/jobs?per_page=100")
    jobs=json.loads(jobs_raw)
    selected=[j for j in jobs["jobs"] if j["id"]==JOB]
    need(len(selected)==1 and selected[0]["status"]=="completed","Original job differs")
    artifact_raw=request("/actions/artifacts/"+str(ARTIFACT))
    artifact=json.loads(artifact_raw)
    need(artifact["size_in_bytes"]==SIZE and not artifact["expired"] and artifact["digest"]=="sha256:"+DIGEST,"Artifact metadata differs")
    need(artifact["workflow_run"]["id"]==RUN and artifact["workflow_run"]["head_sha"]==HEAD,"Artifact owner differs")
    data=download()
    reader=zipfile.ZipFile(io.BytesIO(data))
    members=[x for x in reader.infolist() if not x.is_dir()]
    need(0<len(members)<=20000 and sum(x.file_size for x in members)<=536870912,"Archive bound exceeded")
    names=set()
    for item in members:
        name=item.filename
        path=PurePosixPath(name)
        need(name and "\\" not in name and not path.is_absolute() and ".." not in path.parts and "." not in path.parts,"Unsafe member path")
        need(str(path)==name and name not in names,"Duplicate or noncanonical member path")
        need(not(item.flag_bits&1) and not stat.S_ISLNK(item.external_attr>>16),"Encrypted or symlink member")
        names.add(name)
    entries=[]
    records=[]
    def preserve(path,raw):
        p=put(raw)
        entries.append({"path":OUT+"/"+path,"mode":"100644","type":"blob","sha":p["git_blob"]})
        print("P196_RECOVERY_MEMBER "+json.dumps({"path":path,**p},separators=(",",":")),flush=True)
        return p
    metadata={}
    for name,raw in [("ORIGINAL_RUN.json",run_raw),("ORIGINAL_JOBS.json",jobs_raw),
                     ("ORIGINAL_ARTIFACT.json",artifact_raw),("RECOVERY_ACTIVATE.json",control_raw),
                     ("recover_original.py",Path(__file__).read_bytes()),("RECOVERY_WORKFLOW.yml",workflow_raw)]:
        metadata[name]=preserve("metadata/"+name,raw)
    archive_pin=preserve("archive/NATIVE64_ORIGINAL.zip",data)
    batch=None
    failure=None
    consumed=[]
    for item in sorted(members,key=lambda x:x.filename):
        raw=reader.read(item)
        need(len(raw)==item.file_size,"Member size differs")
        p=preserve("members/"+item.filename,raw)
        records.append({"name":item.filename,**p,"zip_crc32":item.CRC})
        basename=PurePosixPath(item.filename).name
        if basename=="BATCH_RECEIPT.json":
            need(batch is None,"Multiple batch receipts")
            batch=json.loads(raw)
        if basename=="CONTROLLER_FAILURE.json":
            need(failure is None,"Multiple controller failure records")
            failure=json.loads(raw)
        if basename=="SOURCE_CONSUMED.json": consumed.append(item.filename)
    job_log_raw,job_log_capture=download_job_log()
    if job_log_raw is not None:
        job_log_capture["blob"]=preserve("logs/ORIGINAL_JOB.log",job_log_raw)
        job_log_capture["full_log_preserved"]=True
        job_log_capture["status"]="PRESERVED_FULL_ORIGINAL_JOB_LOG"
    metadata["ORIGINAL_JOB_LOG_CAPTURE.json"]=preserve("metadata/ORIGINAL_JOB_LOG_CAPTURE.json",serial(job_log_capture))
    original_results=batch.get("results") if isinstance(batch,dict) else None
    original_uninvoked=batch.get("uninvoked") if isinstance(batch,dict) else None
    statuses=dict(collections.Counter(r.get("status","MISSING_STATUS") for r in original_results)) if isinstance(original_results,list) else None
    uninvoked_count=len(original_uninvoked) if isinstance(original_uninvoked,list) else None
    summary={"schema":"P196_NATIVE64_ORIGINAL_EVIDENCE_RECOVERY_V1","original_run":RUN,"original_job":JOB,
        "original_head":HEAD,"artifact_id":ARTIFACT,"archive":archive_pin,
        "recovery_run":int(os.environ["GITHUB_RUN_ID"]),"recovery_head":trigger,
        "original_member_count":len(records),"original_consumption_files":consumed,
        "original_job_log":job_log_capture,
        "batch_present":batch is not None,"original_result_statuses":statuses,"original_uninvoked_count":uninvoked_count,
        "original_controller_failure":failure,"recovery_compiler_calls":0,"recovery_provider_calls":0,
        "original_run_rerun":False,"canonical_adoption":False,
        "qualification":"Exact original-byte preservation only; no new proof or theorem acceptance."}
    summary_pin=preserve("RECOVERY_SUMMARY.json",serial(summary))
    manifest={"schema":"P196_NATIVE64_ORIGINAL_MEMBER_MANIFEST_V1","original_run":RUN,"original_job":JOB,
        "original_head":HEAD,"artifact_id":ARTIFACT,"archive":archive_pin,"metadata":metadata,
        "summary":summary_pin,"members":records,"tree_entries":entries.copy(),"script":source,
        "canonical_adoption":False}
    manifest_pin=preserve("MANIFEST.json",serial(manifest))
    ref=api("/git/ref/heads/main")
    base=ref["object"]["sha"]
    base_commit=api("/git/commits/"+base)
    tree=api("/git/trees",{"base_tree":base_commit["tree"]["sha"],"tree":entries})
    commit=api("/git/commits",{"message":"research: preserve original Native64 evidence without proof replay",
        "tree":tree["sha"],"parents":[base]})
    print("P196_RECOVERY_COMPLETE "+json.dumps({"commit":commit["sha"],"parent":base,"tree":tree["sha"],
        "manifest":manifest_pin,"summary":summary_pin,"entries":len(entries),"status_counts":statuses,
        "consumption_files":len(consumed),"batch_present":batch is not None,"uninvoked":uninvoked_count,
        "controller_failure":failure,"ref_updates":0},separators=(",",":")),flush=True)
if __name__=="__main__":
    try: main()
    except Exception as exc:
        print("P196_RECOVERY_STOPPED "+json.dumps({"type":type(exc).__name__,"message":str(exc),
            "compiler_calls":0,"provider_calls":0,"automatic_retry":False}),flush=True)
        raise
