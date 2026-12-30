#!/usr/bin/env python3
"""Read one original failed artifact log. No Lean, provider, subprocess or Git writes."""
import base64, hashlib, io, json, os, time, urllib.error, urllib.parse, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
SPEC = {"run_id":52766601845,"job_id":163320467397,"head":"f3f9d7641c8ac9edcc2372ad89983c605e6f3339","attempt":1,"artifact_id":18246024478,"artifact_bytes":1952082,"artifact_sha256":"a9e84fe17625b3bcab4d05c5b4c062babde3ff4b45f26cc2fe92fcb224f1769c","log_suffix":"logs/01_OneEightLow111FiveThreeThreeUpperTwelveContinuationCore_compile.log","log_bytes":24655,"log_sha256":"b9d2ed69e12b62dd6dbdbb8d9ea5b6f72bce9bbf6fcac69bd2ab849e39f0b1b8"}
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
DEADLINE_NS = BOOTSTRAP_START_NS + 210 * 10**9
API = "https://api.github.com/repos/" + REPO
def require(ok,label):
    if not ok: raise ValueError(label)
def digest(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
      "git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}
def remaining():
    left=(DEADLINE_NS-time.monotonic_ns())/10**9
    require(left>0,"DATA_DEADLINE")
    require(time.time_ns()//1000000<ACTIVATION["task"]["expiresAt"],"CURRENT_DATA_LEASE")
    return left
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
HTTP=urllib.request.build_opener(NoRedirect())
def read(response,limit):
    require(response.status==200,"HTTP_STATUS")
    require(response.headers.get("Content-Encoding") in (None,"","identity"),"HTTP_IDENTITY")
    raw=bytearray()
    while True:
        remaining()
        part=response.read(min(65536,limit+1-len(raw)))
        if not part: break
        raw.extend(part)
        require(len(raw)<=limit,"HTTP_BOUND")
    return bytes(raw)
def api(path):
    allowed={"/actions/runs/"+str(SPEC["run_id"]),"/actions/jobs/"+str(SPEC["job_id"]),
      "/actions/artifacts/"+str(SPEC["artifact_id"])}
    require(path in allowed,"FIXED_METADATA_ENDPOINT")
    req=urllib.request.Request(API+path,headers={"Authorization":"Bearer "+TOKEN,
      "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
      "User-Agent":"P196-original-log-DATA07"})
    with HTTP.open(req,timeout=min(30,remaining())) as response: raw=read(response,512*1024)
    return json.loads(raw.decode("utf-8")),digest(raw)
def archive():
    req=urllib.request.Request(API+"/actions/artifacts/"+str(SPEC["artifact_id"])+"/zip",
      headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
      "X-GitHub-Api-Version":"2022-11-28","User-Agent":"P196-original-log-DATA07"})
    try: response=HTTP.open(req,timeout=min(30,remaining()))
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),"ARCHIVE_REDIRECT_STATUS")
        location=error.headers.get("Location")
        error.close()
        require(isinstance(location,str) and len(location)<=32768 and
          not any(c in location for c in "\r\n\0"),"ARCHIVE_REDIRECT_VALUE")
        p=urllib.parse.urlsplit(location)
        require(p.scheme=="https" and p.username is None and p.password is None and
          p.port in (None,443) and isinstance(p.hostname,str) and
          p.hostname.endswith(".blob.core.windows.net") and not p.fragment,"EXACT_STORAGE_ORIGIN")
        req=urllib.request.Request(location,headers={"User-Agent":"P196-original-log-DATA07"})
        response=HTTP.open(req,timeout=min(40,remaining()))
    with response: raw=read(response,SPEC["artifact_bytes"])
    require(len(raw)==SPEC["artifact_bytes"] and hashlib.sha256(raw).hexdigest()==SPEC["artifact_sha256"],"ORIGINAL_ARCHIVE_DIGEST")
    return raw
def main():
    require(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF_NAME")=="main" and
      os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_RUN_ATTEMPT")=="1","CURRENT_MAIN_FIRST_ATTEMPT")
    require(16<=len(TOKEN)<=4096,"MASKED_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and ACTIVATION["status"]=="ROOT_APPROVED_FIXED_ORIGINAL_LOG_DATA07" and
      ACTIVATION["fixed_spec"]==SPEC and ACTIVATION["native_runs"]==0 and
      ACTIVATION["provider_runs"]==0 and ACTIVATION["git_writes"]==0,"FIXED_DATA_SCOPE")
    task=ACTIVATION["task"]
    require(task["agentNumber"]==797 and task["owner"]=="bowen" and task["status"]=="active" and
      task["resultEventId"] is None and task["taskId"]==ACTIVATION["approved_task_id"] and
      type(task["fence"]) is int and task["fence"]>=1,"CURRENT_ROOT_CLAIM")
    require(ACTIVATION["approved_controller"]==digest(WORKER_SOURCE) and
      ACTIVATION["approved_workflow"]==digest(WORKFLOW_SOURCE) and
      ACTIVATION["current_data_review"]==digest(REVIEW_SOURCE),"CURRENT_EXACT_CODE_AND_REVIEW")
    remaining()
    run,rpin=api("/actions/runs/"+str(SPEC["run_id"]))
    job,jpin=api("/actions/jobs/"+str(SPEC["job_id"]))
    art,apin=api("/actions/artifacts/"+str(SPEC["artifact_id"]))
    require(run["id"]==SPEC["run_id"] and run["head_sha"]==SPEC["head"] and
      run["run_attempt"]==1 and run["status"]=="completed" and run["conclusion"]=="failure","ORIGINAL_FAILED_RUN")
    require(job["id"]==SPEC["job_id"] and job["run_id"]==SPEC["run_id"] and
      job["status"]=="completed" and job["conclusion"]=="failure","ORIGINAL_FAILED_JOB")
    require(art["id"]==SPEC["artifact_id"] and art["workflow_run"]["id"]==SPEC["run_id"] and
      art["workflow_run"]["head_sha"]==SPEC["head"] and art["size_in_bytes"]==SPEC["artifact_bytes"] and
      art["digest"]=="sha256:"+SPEC["artifact_sha256"] and art["expired"] is False,"ORIGINAL_ARTIFACT")
    raw=archive()
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        infos=z.infolist()
        require(len(infos)<=100 and sum(x.file_size for x in infos)<=16*1024*1024,"ZIP_DECLARED_BOUND")
        matches=[x for x in infos if x.filename==SPEC["log_suffix"] or x.filename.endswith("/"+SPEC["log_suffix"])]
        require(len(matches)==1 and matches[0].file_size==SPEC["log_bytes"],"EXACT_UNIQUE_LOG_MEMBER")
        log=z.read(matches[0])
        member=matches[0].filename
    require(len(log)==SPEC["log_bytes"] and hashlib.sha256(log).hexdigest()==SPEC["log_sha256"],"ORIGINAL_COMPLETE_LOG_DIGEST")
    log.decode("utf-8",errors="strict")
    require(TOKEN.encode("utf-8") not in log,"NO_CURRENT_TOKEN")
    record={"schema":"p196-original-log-data07-v1","status":"PASS_DATA_ONLY_ORIGINAL_LOG",
      "spec":SPEC,"original_archive":digest(raw),"original_log":digest(log),"member":member,
      "original_metadata":{"run":rpin,"job":jpin,"artifact":apin},"current_head":os.environ["GITHUB_SHA"],
      "task":task,"base64":base64.b64encode(log).decode("ascii"),"native_runs":0,
      "provider_runs":0,"git_writes":0,"proof_admission":False}
    wire=json.dumps(record,sort_keys=True,separators=(",",":"))
    require(len(("P196_EXACT_ORIGINAL_LOG_DATA07 "+wire+"\n").encode("ascii"))<=65536 and TOKEN not in wire,"BOUNDED_PUBLIC_OUTPUT")
    print("P196_EXACT_ORIGINAL_LOG_DATA07 "+wire,flush=True)
if __name__=="__main__":
    main()
