#!/usr/bin/env python3
"""Recover the original598 failed receipt and exact complete log. No Lean, provider, subprocess or Git writes."""
import base64, hashlib, io, json, os, re, time, urllib.error, urllib.parse, urllib.request, zipfile
REPO = "taco-jpg/p196-algorithm"
SPEC = {"run_id":52777740389,"job_id":163358459011,"head":"9bab1531a0fd91df759fd0bbc6865859a3c27cec","attempt":1,"artifact_id":18251772048,"artifact_bytes":3014650,"artifact_sha256":"fb1d2c26f88412359395e52f9f7caf043c16c209b78894f91824f79d79811bdc","receipt_suffix":"LEAN_VERIFICATION.json","receipt_max_bytes":4194304,"log_suffix":"logs/01_P196.Direct196Nongrowth.Earlier000FiveNineEightFlatPredecessor_compile.log","log_bytes":972,"log_sha256":"96f1af1ef447ab721d0804aaa8d470d46f0886cb6048b683f77b016b4e15c4b1","original_task_id":"p196-root797-original598-first-entry-exact125-four-gates"}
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
      "User-Agent":"P196-original-log-DATA08"})
    with HTTP.open(req,timeout=min(30,remaining())) as response: raw=read(response,512*1024)
    return json.loads(raw.decode("utf-8")),digest(raw)
def archive():
    req=urllib.request.Request(API+"/actions/artifacts/"+str(SPEC["artifact_id"])+"/zip",
      headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
      "X-GitHub-Api-Version":"2022-11-28","User-Agent":"P196-original-log-DATA08"})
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
        req=urllib.request.Request(location,headers={"User-Agent":"P196-original-log-DATA08"})
        response=HTTP.open(req,timeout=min(40,remaining()))
    with response: raw=read(response,SPEC["artifact_bytes"])
    require(len(raw)==SPEC["artifact_bytes"] and hashlib.sha256(raw).hexdigest()==SPEC["artifact_sha256"],"ORIGINAL_ARCHIVE_DIGEST")
    return raw

def sanitize_receipt(original):
    text=original.decode("utf-8",errors="strict")
    value=json.loads(text)
    replacements,changes=[],[]
    for match in re.finditer(r'"(?:[^"\\]|\\.)*"',text):
        item=json.loads(match.group())
        if not isinstance(item,str) or not item.startswith(("http://","https://")): continue
        p=urllib.parse.urlsplit(item)
        require(p.username is None and p.password is None,"NO_URL_USERINFO")
        keys=[k.casefold() for k,_ in urllib.parse.parse_qsl(p.query,keep_blank_values=True)]
        keys += [k.casefold() for k,_ in urllib.parse.parse_qsl(p.fragment,keep_blank_values=True)]
        signed=any(k in {"sig","signature","token","access_token","jwt"} or k.startswith(("x-amz-","x-goog-")) for k in keys)
        if signed:
            public=urllib.parse.urlunsplit((p.scheme,p.netloc,p.path,"",""))
            replacements.append((match.start(),match.end(),json.dumps(public,ensure_ascii=True)))
            changes.append({"original_url_sha256":hashlib.sha256(item.encode()).hexdigest(),
              "original_url_bytes":len(item.encode()),"public_url":public,
              "original_json_character_span":[match.start(),match.end()]})
    for start,end,replacement in reversed(replacements): text=text[:start]+replacement+text[end:]
    public=text.encode("utf-8")
    secret_keys={"authorization","proxy-authorization","password","passwd","secret","token",
      "cookie","access_token","client_secret","private_key","credentials"}
    pattern=re.compile(rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+)")
    require(pattern.search(public) is None and TOKEN.encode() not in public,"NO_PUBLIC_CREDENTIAL_BYTES")
    stack=[json.loads(text)]
    while stack:
        item=stack.pop()
        if isinstance(item,dict):
            for key,child in item.items():
                if key.casefold() in secret_keys: require(child in (None,False,"","[REDACTED]"),"NO_SECRET_KEY_VALUE")
                stack.append(child)
        elif isinstance(item,list): stack.extend(item)
    return value,public,changes

def main():
    require(os.environ.get("GITHUB_REPOSITORY")==REPO and os.environ.get("GITHUB_REF_NAME")=="main" and
      os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_RUN_ATTEMPT")=="1","CURRENT_MAIN_FIRST_ATTEMPT")
    require(16<=len(TOKEN)<=4096,"MASKED_READ_TOKEN")
    require(ACTIVATION["enabled"] is True and ACTIVATION["status"]=="ROOT_APPROVED_FIXED_ORIGINAL598_FAILURE_DATA08" and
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
        def one(suffix,maximum):
            matches=[x for x in infos if x.filename==suffix or x.filename.endswith("/"+suffix)]
            require(len(matches)==1 and 0<matches[0].file_size<=maximum,"EXACT_UNIQUE_MEMBER")
            info=matches[0]
            require(not info.is_dir() and not (info.flag_bits&1),"PLAIN_SELECTED_MEMBER")
            data=z.read(info)
            require(len(data)==info.file_size,"COMPLETE_MEMBER")
            return data,info.filename
        original,receipt_member=one(SPEC["receipt_suffix"],SPEC["receipt_max_bytes"])
        log,log_member=one(SPEC["log_suffix"],SPEC["log_bytes"])
    require(len(log)==SPEC["log_bytes"] and hashlib.sha256(log).hexdigest()==SPEC["log_sha256"],"ORIGINAL_COMPLETE_LOG_DIGEST")
    log.decode("utf-8",errors="strict")
    require(TOKEN.encode("utf-8") not in log,"NO_CURRENT_TOKEN")
    receipt,public,changes=sanitize_receipt(original)
    require(receipt["github"]["GITHUB_SHA"]==SPEC["head"] and
      str(receipt["github"]["GITHUB_RUN_ID"])==str(SPEC["run_id"]) and
      str(receipt["github"]["GITHUB_RUN_ATTEMPT"])=="1","ORIGINAL_RECEIPT_GITHUB")
    require(receipt["task"]["taskId"]==SPEC["original_task_id"] and
      receipt["task"]["owner"]=="bowen" and receipt["task"]["agentNumber"]==797,"ORIGINAL_RECEIPT_TASK")
    require(receipt["accepted_modules"]==[] and receipt["p196_verification_subprocesses_started"]==1 and
      receipt["accepted_source_recompilations_started"]==0 and receipt["accepted_provider_replays_started"]==0,
      "EXACT_ORIGINAL_FAILED_FIRST_COMPILE")
    leaves=[s for s in receipt["stages"] if s["role"]=="leaf"]
    require(len(leaves)==1 and leaves[0]["kind"]=="compile" and leaves[0]["returncode"]==1 and
      leaves[0]["log"]["bytes"]==SPEC["log_bytes"] and leaves[0]["log"]["sha256"]==SPEC["log_sha256"],
      "ORIGINAL_RECEIPT_COMPLETE_LOG_BINDING")
    files=[{"path":"public/LEAN_VERIFICATION.redacted.json","role":"complete_original_failed_public_receipt","data":public},
      {"path":SPEC["log_suffix"],"role":"complete_original_failed_compile_log","data":log}]
    inventory=[{"path":x["path"],"role":x["role"],**digest(x["data"]),
      "chunks":(len(x["data"])+32767)//32768} for x in files]
    manifest={"schema":"p196-original598-failure-data08-v1","status":"PASS_DATA_ONLY_ORIGINAL_FAILURE",
      "spec":SPEC,"original_archive":digest(raw),"original_receipt":digest(original),
      "receipt_member":receipt_member,"log_member":log_member,"redaction_changes":changes,
      "files":inventory,"original_metadata":{"run":rpin,"job":jpin,"artifact":apin},
      "current_head":os.environ["GITHUB_SHA"],"task":task,"native_runs":0,"provider_runs":0,
      "git_writes":0,"proof_admission":False}
    wire_bytes=0
    def emit(record):
        nonlocal wire_bytes
        remaining()
        wire="P196_FIXED_FAILURE_DATA08 "+json.dumps(record,ensure_ascii=True,sort_keys=True,separators=(",",":"))+"\n"
        size=len(wire.encode("ascii")); wire_bytes+=size
        require(size<=65536 and wire_bytes<=8*1024*1024 and TOKEN not in wire,"BOUNDED_PUBLIC_OUTPUT")
        print(wire,end="",flush=True)
    manifest_bytes=json.dumps(manifest,ensure_ascii=True,sort_keys=True,separators=(",",":")).encode("ascii")
    manifest_sha=hashlib.sha256(manifest_bytes).hexdigest()
    emit({"event":"BEGIN","manifest":manifest,"manifest_sha256":manifest_sha})
    chunks=0
    for index,file in enumerate(files):
        data=file["data"]
        for offset in range(0,len(data),32768):
            chunk=data[offset:offset+32768]
            emit({"event":"CHUNK","file":index,"index":offset//32768,
              "raw_bytes":len(chunk),"sha256":hashlib.sha256(chunk).hexdigest(),
              "base64":base64.b64encode(chunk).decode("ascii")})
            chunks+=1
    emit({"event":"END","manifest_sha256":manifest_sha,"files":len(files),"chunks":chunks})
if __name__=="__main__":
    main()
