#!/usr/bin/env python3
"""DATA only: recover one completed source296 failure; no Lean, imports, providers or remote writes."""
import base64, email.utils, hashlib, io, json, os, re, stat, time, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import Path, PurePosixPath
REPO = "taco-jpg/p196-algorithm"
PACKET = "research/checkpoints/actual196-five-nine-eight-two-step-predecessor-original-native-failure/data-recovery01"
WORKFLOW_PATH = ".github/workflows/p196-original-source296-failure-data01.yml"
REQUEST_PATH = PACKET + "/" + "requests/18276033299-4e24caafd7756c5e8a8c63bb46d6824bfe6d9383bf9da356ebf36988b4ed262b.json"
SPEC = {"run_id":52838265803,"job_id":163565020006,"head":"2543cd9035304bf8cfabef3e3152636864f5788e","attempt":1,"artifact_id":18276033299,"artifact_bytes":2940353,"artifact_sha256":"4e24caafd7756c5e8a8c63bb46d6824bfe6d9383bf9da356ebf36988b4ed262b","artifact_file_count":22,"module":"Actual196FiveNineEightTwoStepPredecessorCore","log_suffix":"logs/01_Actual196FiveNineEightTwoStepPredecessorCore_compile.log","log_bytes":7566,"log_sha256":"ef1da9afa7e423ef0b98f54338ac4ca1417de99cbb86098a22459b34b30b3b62","log_git_blob_sha1":"dee0da86c79c19493a64325bb44b6d630e3c147c","original_runner":{"bytes":141575,"sha256":"125a801f1f83279796f425c9eb79a4a301b801a37e6aedd30e0edc2d99623ca0","git_blob_sha1":"db6f01513e1bdf8b2606dc70061fd084c59d34bf","mode":"100644"},"original_workflow":{"bytes":7237,"sha256":"d9ff21212ed325f8895c369d9e2770a77029f22d0a22f0c911fb5b57cc2bcd4f","git_blob_sha1":"8d4234ca9ab9f312753e55b5ae260eed5502870e","mode":"100644"},"source":{"bytes":13329,"sha256":"0e32feda83c468cddf43ac4d6574b5cd89bd44be1aeaa2cb9954a078f59be88c","git_blob_sha1":"6ac5f91ae8ec8332890b8020238643ffab15f597","mode":"100644"}}
TOKEN = os.environ.get("P196_DATA_TOKEN", "")
API = "https://api.github.com/repos/" + REPO
DEADLINE_NS = BOOTSTRAP_START_NS + 210 * 10**9
OUT = Path(OUTPUT_ROOT)
def require(ok, label):
    if not ok:
        raise ValueError(label)
def digest(raw):
    return {"bytes":len(raw), "sha256":hashlib.sha256(raw).hexdigest(),
        "git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode("ascii")+b"\0"+raw).hexdigest()}
def unique(pairs):
    result={}
    for key,value in pairs:
        require(key not in result,"DUPLICATE_JSON_KEY")
        result[key]=value
    return result
def parse(raw):
    return json.loads(raw.decode("utf-8",errors="strict"),object_pairs_hook=unique)
def remaining():
    left=(DEADLINE_NS-time.monotonic_ns())/10**9
    require(left>0,"DATA_DEADLINE")
    require(time.time_ns()//1000000<ACTIVATION["expires_at_ms"],"DATA_REQUEST_EXPIRED")
    return left
def save(name,raw):
    require(re.fullmatch(r"[A-Za-z0-9_.-]+",name),"LOCAL_EVIDENCE_NAME")
    with (OUT/name).open("xb") as out:
        out.write(raw)
        out.flush()
        os.fsync(out.fileno())
def encoded(value):
    return (json.dumps(value,sort_keys=True,separators=(",",":"),ensure_ascii=True)+"\n").encode("ascii")
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl):
        return None
HTTP=urllib.request.build_opener(NoRedirect())
def read(response,limit):
    require(response.status==200,"HTTP_STATUS")
    require(response.headers.get("Content-Encoding") in (None,"","identity"),"HTTP_IDENTITY")
    require(response.headers.get("Link") is None,"NO_UNREAD_PAGINATION")
    raw=bytearray()
    while True:
        remaining()
        part=response.read(min(65536,limit+1-len(raw)))
        if not part:
            break
        raw.extend(part)
        require(len(raw)<=limit,"HTTP_BOUND")
    return bytes(raw)
def api(path):
    head=os.environ["GITHUB_SHA"]
    allowed={"/commits/"+head+"?per_page=100",
      "/commits?path="+urllib.parse.quote(REQUEST_PATH,safe="")+"&sha="+head+"&per_page=2",
      "/actions/runs/"+str(SPEC["run_id"]),"/actions/jobs/"+str(SPEC["job_id"]),
      "/actions/artifacts/"+str(SPEC["artifact_id"])}
    require(path in allowed,"FIXED_READONLY_API_ENDPOINT")
    request=urllib.request.Request(API+path,headers={"Authorization":"Bearer "+TOKEN,
      "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
      "User-Agent":"P196-exact-original296-failure-DATA"})
    for attempt in range(3):
        try:
            with HTTP.open(request,timeout=min(30,remaining())) as response:
                raw=read(response,1024*1024)
            return parse(raw),digest(raw)
        except urllib.error.HTTPError as error:
            code,headers=error.code,error.headers
            detail=error.read(4096)
            error.close()
            limited=(code==429 or (code==403 and
              (headers.get("X-RateLimit-Remaining")=="0" or headers.get("Retry-After") is not None or
               b"rate limit" in detail.lower() or b"secondary rate" in detail.lower())))
            require(limited and attempt<2,"FIXED_METADATA_READ_FAILED")
            retry=headers.get("Retry-After")
            if retry is not None:
                if re.fullmatch(r"[0-9]+",retry.strip()):
                    delay=int(retry.strip())
                else:
                    parsed=email.utils.parsedate_to_datetime(retry)
                    require(parsed.tzinfo is not None,"RETRY_AFTER_TIMEZONE")
                    delay=max(0,parsed.timestamp()-time.time())
            elif headers.get("X-RateLimit-Remaining")=="0":
                reset=headers.get("X-RateLimit-Reset","")
                require(re.fullmatch(r"[0-9]+",reset) is not None,"RATE_RESET_VALUE")
                delay=max(0,int(reset)-time.time())+1
            else:
                delay=60*(attempt+1)
            require(delay+1<remaining(),"RATE_WAIT_EXCEEDS_DATA_DEADLINE")
            until=time.monotonic()+delay
            while time.monotonic()<until:
                remaining()
                time.sleep(min(1,max(0,until-time.monotonic())))
    raise ValueError("FIXED_METADATA_READ_EXHAUSTED")
def archive():
    request=urllib.request.Request(API+"/actions/artifacts/"+str(SPEC["artifact_id"])+"/zip",
      headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
      "X-GitHub-Api-Version":"2022-11-28","User-Agent":"P196-exact-original296-failure-DATA"})
    try:
        response=HTTP.open(request,timeout=min(30,remaining()))
    except urllib.error.HTTPError as error:
        code,location=error.code,error.headers.get("Location")
        error.close()
        require(code in (301,302,303,307,308),"ARCHIVE_REDIRECT_STATUS")
        require(isinstance(location,str) and len(location)<=32768 and
          not any(c in location for c in "\r\n\0"),"ARCHIVE_REDIRECT_VALUE")
        p=urllib.parse.urlsplit(location)
        require(p.scheme=="https" and p.username is None and p.password is None and
          p.port in (None,443) and isinstance(p.hostname,str) and
          p.hostname.endswith(".blob.core.windows.net") and not p.fragment,"EXACT_STORAGE_ORIGIN")
        request=urllib.request.Request(location,headers={"User-Agent":"P196-exact-original296-failure-DATA"})
        response=HTTP.open(request,timeout=min(40,remaining()))
    with response:
        raw=read(response,SPEC["artifact_bytes"])
    require(len(raw)==SPEC["artifact_bytes"] and hashlib.sha256(raw).hexdigest()==SPEC["artifact_sha256"],
      "EXACT_ORIGINAL_ARCHIVE")
    return raw
def validate_request():
    env=os.environ
    require(env.get("GITHUB_REPOSITORY")==REPO and env.get("GITHUB_REPOSITORY_ID")=="1417407400" and
      env.get("GITHUB_REF")=="refs/heads/main" and env.get("GITHUB_REF_NAME")=="main" and
      env.get("GITHUB_EVENT_NAME")=="push" and env.get("GITHUB_RUN_ATTEMPT")=="1","CURRENT_MAIN_FIRST_ATTEMPT")
    head=env.get("GITHUB_SHA","")
    require(re.fullmatch(r"[a-f0-9]{40}",head) is not None and env.get("GITHUB_WORKFLOW_SHA")==head and
      env.get("GITHUB_WORKFLOW_REF")==REPO+"/"+WORKFLOW_PATH+"@refs/heads/main" and
      env.get("GITHUB_JOB")=="preserve","EXACT_EXECUTING_WORKFLOW")
    require(env.get("GITHUB_ACTOR")=="sodium-qed" and env.get("GITHUB_TRIGGERING_ACTOR")=="sodium-qed" and
      env.get("GITHUB_ACTOR_ID")=="128518157","ACTUAL_REPOSITORY_OWNER_AUTHORIZATION")
    require(16<=len(TOKEN)<=4096,"MASKED_READ_TOKEN")
    a=ACTIVATION
    require(a["enabled"] is True and a["status"]=="OWNER_APPROVED_EXACT_ORIGINAL296_FAILURE_DATA_ONLY" and
      a["fixed_spec"]==SPEC and a["native_runs"]==0 and a["provider_runs"]==0 and a["git_writes"]==0,
      "EXACT_DATA_ONLY_SCOPE")
    require(a["authority_kind"]=="GITHUB_REPOSITORY_OWNER_DATA_ONLY" and
      a["owner"]=={"login":"sodium-qed","id":128518157} and
      a.get("task") is None and a.get("fence") is None and a.get("serotine_identity") is None,
      "NO_BORROWED_OR_INVENTED_SERVICE_AUTHORITY")
    require(a["request_path"]==REQUEST_PATH and re.fullmatch(r"[a-f0-9]{40}",a["approved_preparation_commit"]) is not None and
      re.fullmatch(r"[A-Za-z0-9-]{16,128}",a["request_id"]) is not None,"EXACT_DATA_REQUEST")
    now=time.time_ns()//1000000
    require(type(a["issued_at_ms"]) is int and type(a["expires_at_ms"]) is int and
      a["issued_at_ms"]<=now<a["expires_at_ms"] and
      0<a["expires_at_ms"]-a["issued_at_ms"]<=1800000,"FRESH_BOUNDED_DATA_REQUEST")
    require(a["approved_controller"]==digest(WORKER_SOURCE) and
      a["approved_workflow"]==digest(WORKFLOW_SOURCE) and
      a["current_data_review"]==digest(REVIEW_SOURCE),"CURRENT_EXACT_CODE_AND_GENUINE_REVIEW")
    event=EVENT
    require(event["ref"]=="refs/heads/main" and event["before"]==a["approved_preparation_commit"] and
      event["after"]==head and event.get("deleted") is False and event.get("forced") is False and
      event["sender"]["id"]==128518157 and event["sender"]["login"]=="sodium-qed" and
      event["repository"]["full_name"]==REPO and event["repository"]["id"]==1417407400 and
      len(event["commits"])==1 and event["commits"][0]["id"]==head and event["head_commit"]["id"]==head,
      "EXACT_OWNER_PUSH_EVENT")
    commit,cpin=api("/commits/"+head+"?per_page=100")
    require(commit["sha"]==head and len(commit["parents"])==1 and
      commit["parents"][0]["sha"]==a["approved_preparation_commit"] and
      len(commit["files"])==1 and commit["files"][0]["filename"]==REQUEST_PATH and
      commit["files"][0]["status"]=="added","SINGLE_NEW_DATA_REQUEST_TRANSITION")
    history,hpin=api("/commits?path="+urllib.parse.quote(REQUEST_PATH,safe="")+"&sha="+head+"&per_page=2")
    require(isinstance(history,list) and len(history)==1 and history[0]["sha"]==head,
      "DATA_REQUEST_NOT_REUSED_OR_RECREATED")
    return {"commit_metadata":cpin,"request_history":hpin,"head":head,"request_id":a["request_id"],
      "authority_kind":a["authority_kind"],"original_source_claim_reused":False}

rr, hh, jj = re, hashlib, json
from urllib.parse import parse_qsl, urlsplit, urlunsplit
def need(ok):
    require(ok,"PUBLIC_EXPORT_REJECTED")
secret_pattern = rr.compile(
    rb"(?i)(?:-----BEGIN [A-Z ]*PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{12,}|"
    rb"gh[pousr]_[A-Za-z0-9]{20,}|AKIA[0-9A-Z]{16}|"
    rb"(?:authorization|proxy-authorization)\s*[:=]\s*(?:bearer|basic)\s+\S+|"
    rb"(?:password|passwd|client_secret|access_token|private_key)"
    rb"\s*[:=]\s*[\"']?[A-Za-z0-9_+/=-]{8,})")
secret_keys = {"authorization", "proxy-authorization", "password", "passwd",
               "secret", "token", "cookie", "access_token", "client_secret",
               "private_key", "credentials"}

def is_signed(value):
    need(len(value) <= 32768)
    parsed = urlsplit(value)
    if parsed.scheme.lower() not in ("http", "https"):
        return False
    need(parsed.username is None and parsed.password is None)
    keys = [key.casefold() for key, _ in parse_qsl(parsed.query, keep_blank_values=True)]
    keys += [key.casefold() for key, _ in parse_qsl(parsed.fragment, keep_blank_values=True)]
    return any(key in {"sig", "signature", "token", "access_token", "jwt"} or
               key.startswith(("x-amz-", "x-goog-")) for key in keys)

def reject_credentials(raw):
    need(secret_pattern.search(raw) is None)
    for match in rr.finditer(rb"https?://[^\s\"'<>\\\x00-\x20]+", raw):
        need(not is_signed(match.group().decode("ascii", errors="strict")))

def sanitize_receipt(original):
    text = original.decode("utf-8", errors="strict")
    receipt = jj.loads(text, object_pairs_hook=unique)
    replacements, changes = [], []
    for token in rr.finditer(r'"(?:[^"\\]|\\.)*"', text):
        value = jj.loads(token.group())
        if value.startswith(("http://", "https://")) and is_signed(value):
            parsed = urlsplit(value)
            public = urlunsplit((parsed.scheme, parsed.netloc, parsed.path, "", ""))
            changes.append({
                "original_url_sha256": hh.sha256(value.encode("utf-8")).hexdigest(),
                "original_url_bytes": len(value.encode("utf-8")),
                "public_url": public,
                "public_url_sha256": hh.sha256(public.encode("utf-8")).hexdigest(),
                "removed_components": [key for key, present in
                                       (("query", parsed.query), ("fragment", parsed.fragment))
                                       if present],
                "original_json_character_span": [token.start(), token.end()]})
            replacements.append((token.start(), token.end(), jj.dumps(public, ensure_ascii=True)))
    public_text = text
    for start, end, replacement in reversed(replacements):
        public_text = public_text[:start] + replacement + public_text[end:]
    raw = public_text.encode("utf-8")
    stack = [jj.loads(public_text, object_pairs_hook=unique)]
    while stack:
        value = stack.pop()
        if isinstance(value, dict):
            for key, item in value.items():
                if key.casefold() in secret_keys:
                    need(item in (None, False, "", "[REDACTED]"))
                stack.append(item)
        elif isinstance(value, list):
            stack.extend(value)
        elif isinstance(value, str):
            reject_credentials(value.encode("utf-8"))
    reject_credentials(raw)
    return receipt, raw, changes


def selected_member(handle,infos,suffix,maximum,exact_size=None):
    matches=[entry for entry in infos if entry.filename==suffix or entry.filename.endswith("/"+suffix)]
    require(len(matches)==1,"EXACT_UNIQUE_EVIDENCE_MEMBER")
    entry=matches[0]
    require(not entry.is_dir() and not (entry.flag_bits & 1) and
      not stat.S_ISLNK(entry.external_attr >> 16) and
      0<=entry.file_size<=maximum,"SAFE_BOUNDED_EVIDENCE_MEMBER")
    if exact_size is not None:
        require(entry.file_size==exact_size,"EXACT_EVIDENCE_SIZE")
    with handle.open(entry,"r") as stream:
        raw=stream.read(maximum+1)
    require(len(raw)==entry.file_size<=maximum,"COMPLETE_EVIDENCE_MEMBER")
    remaining()
    return entry.filename,raw
def main():
    started=time.monotonic_ns()
    current=validate_request()
    run,rpin=api("/actions/runs/"+str(SPEC["run_id"]))
    job,jpin=api("/actions/jobs/"+str(SPEC["job_id"]))
    art,apin=api("/actions/artifacts/"+str(SPEC["artifact_id"]))
    require(run["id"]==SPEC["run_id"] and run["head_sha"]==SPEC["head"] and
      run["run_attempt"]==SPEC["attempt"] and run["status"]=="completed" and run["conclusion"]=="failure",
      "ORIGINAL_FAILED_RUN")
    require(job["id"]==SPEC["job_id"] and job["run_id"]==SPEC["run_id"] and
      job["status"]=="completed" and job["conclusion"]=="failure","ORIGINAL_FAILED_JOB")
    require(art["id"]==SPEC["artifact_id"] and art["workflow_run"]["id"]==SPEC["run_id"] and
      art["workflow_run"]["head_sha"]==SPEC["head"] and art["size_in_bytes"]==SPEC["artifact_bytes"] and
      art["digest"]=="sha256:"+SPEC["artifact_sha256"] and art["expired"] is False,"ORIGINAL_ARTIFACT")
    raw=archive()
    save("ORIGINAL_ARTIFACT.zip",raw)
    with zipfile.ZipFile(io.BytesIO(raw),"r") as handle:
        infos=handle.infolist()
        require(len(infos)<=100 and len({x.filename for x in infos})==len(infos) and
          sum(not x.is_dir() for x in infos)==SPEC["artifact_file_count"] and
          sum(x.file_size for x in infos)<=16*1024*1024,"ZIP_DECLARED_BOUNDS")
        for info in infos:
            p=PurePosixPath(info.filename)
            require(not p.is_absolute() and not any(part in (".","..") for part in p.parts) and
              "\\" not in info.filename and "\0" not in info.filename,"SAFE_ZIP_PATH")
        receipt_name,receipt_raw=selected_member(handle,infos,"LEAN_VERIFICATION.json",4*1024*1024)
        log_name,log=selected_member(handle,infos,SPEC["log_suffix"],SPEC["log_bytes"],SPEC["log_bytes"])
        failure_name,failure_raw=selected_member(handle,infos,"FAILURE.json",256*1024)
        runner_name,original_runner=selected_member(handle,infos,"control/HOSTED_RUNNER.py",200000)
        workflow_name,original_workflow=selected_member(handle,infos,"control/WORKFLOW.yml",100000)
        activation_name,original_activation=selected_member(handle,infos,"control/ACTIVATION.json",262144)
        root_prefix=receipt_name[:-len("LEAN_VERIFICATION.json")]
        require(all(name==root_prefix+suffix for name,suffix in
          ((log_name,SPEC["log_suffix"]),(failure_name,"FAILURE.json"),
           (runner_name,"control/HOSTED_RUNNER.py"),(workflow_name,"control/WORKFLOW.yml"),
           (activation_name,"control/ACTIVATION.json"))),"SAME_ORIGINAL_EVIDENCE_ROOT")
        zip_inventory=[{"name":x.filename,"bytes":x.file_size,"compressed_bytes":x.compress_size,
          "crc32":x.CRC,"flags":x.flag_bits,"external_attr":x.external_attr} for x in infos]
    require(digest(original_runner)=={k:SPEC["original_runner"][k] for k in ("bytes","sha256","git_blob_sha1")} and
      digest(original_workflow)=={k:SPEC["original_workflow"][k] for k in ("bytes","sha256","git_blob_sha1")},
      "EXACT_ORIGINAL_EXECUTED_CONTROLS")
    original_act=parse(original_activation)
    require(original_act["approved_runner_sha256"]==SPEC["original_runner"]["sha256"] and
      original_act["approved_workflow_sha256"]==SPEC["original_workflow"]["sha256"] and
      original_act["target_order"]==[SPEC["module"]],"ORIGINAL_ACTIVATION_CONTROL_JOIN")
    require(digest(log)=={"bytes":SPEC["log_bytes"],"sha256":SPEC["log_sha256"],
      "git_blob_sha1":SPEC["log_git_blob_sha1"]},"EXACT_COMPLETE_COMPILER_LOG")
    log.decode("utf-8",errors="strict")
    reject_credentials(log)
    receipt,public_receipt,receipt_changes=sanitize_receipt(receipt_raw)
    failure,public_failure,failure_changes=sanitize_receipt(failure_raw)
    gh=receipt["github"]
    require(gh["GITHUB_REPOSITORY"]==REPO and gh["GITHUB_SHA"]==SPEC["head"] and
      str(gh["GITHUB_RUN_ID"])==str(SPEC["run_id"]) and str(gh["GITHUB_RUN_ATTEMPT"])=="1" and
      receipt["target_order"]==[SPEC["module"]] and
      receipt["activation_id"]==original_act["activation_id"],"EXACT_ORIGINAL_RECEIPT_RUN")
    require(receipt["accepted_modules"]==[] and receipt["component_verified_prefix"]==[] and
      receipt["canonical_pool_admission"] is False and
      receipt["status"]=="FAILED_PARTIAL_0_ADMITTED" and receipt["failure"]==failure and
      type(receipt["terminal_observed_unix_ns"]) is int and receipt["terminal_observed_unix_ns"]>0,
      "FINALIZED_ORIGINAL_FAILURE_ZERO_ADMISSION")
    require(receipt["provider_reconstruction_attempts"]==0 and
      receipt["accepted_provider_stage_reruns_started"]==0 and
      receipt["accepted_provider_replays_started"]==0 and
      receipt["accepted_source_recompilations_started"]==0 and
      receipt["provider_verification_is_repeated"] is False,"ORIGINAL_NO_PROVIDER_EXECUTION")
    leaf=[x for x in receipt["stages"] if x["role"]=="leaf"]
    require(len(leaf)==1 and leaf[0]["kind"]=="compile" and leaf[0]["started"] is True and
      leaf[0]["status"]!="PASS" and type(leaf[0]["returncode"]) is int and leaf[0]["returncode"]!=0,
      "ORIGINAL_SINGLE_FAILED_SOURCE_STAGE")
    require(leaf[0]["log"]["path"]==SPEC["log_suffix"] and
      leaf[0]["log"]["bytes"]==SPEC["log_bytes"] and leaf[0]["log"]["sha256"]==SPEC["log_sha256"],
      "ORIGINAL_RECEIPT_FULL_LOG_JOIN")
    charge_ns=receipt["current_runner_charge_ns"]
    require(type(charge_ns) is int and charge_ns>0 and
      isinstance(receipt["current_runner_charge_seconds"],str) and
      re.fullmatch(r"[0-9]+\.[0-9]{9}",receipt["current_runner_charge_seconds"]) is not None,
      "ORIGINAL_WHOLE_WRAPPER_CHARGE_PRESENT")
    whole,frac=receipt["current_runner_charge_seconds"].split(".")
    require(int(whole)*10**9+int(frac)==charge_ns,"EXACT_ORIGINAL_CHARGE_DECIMAL")
    require(TOKEN.encode("utf-8") not in receipt_raw and TOKEN.encode("utf-8") not in log and
      TOKEN.encode("utf-8") not in failure_raw,"NO_CURRENT_CREDENTIAL")
    files=[("LEAN_VERIFICATION.redacted.json","complete_original_finalized_public_receipt",public_receipt),
      ("ORIGINAL_COMPLETE_COMPILER.log","complete_original_compile_log",log),
      ("ORIGINAL_FAILURE.redacted.json","complete_original_failure_metadata",public_failure)]
    for filename,_,body in files:
        reject_credentials(body)
        save(filename,body)
    save("ORIGINAL_RECEIPT.json",receipt_raw)
    save("ORIGINAL_FAILURE.json",failure_raw)
    report={"schema":"p196-original296-failure-data-recovery-v1","status":"PASS_DATA_ONLY_ORIGINAL_FAILURE_RECOVERED",
      "fixed_spec":SPEC,"original_archive":digest(raw),"original_metadata":{"run":rpin,"job":jpin,"artifact":apin},
      "original_receipt":{"member":receipt_name,"raw":digest(receipt_raw),"public":digest(public_receipt),
        "redactions":receipt_changes},"original_compile_log":{"member":log_name,**digest(log)},
      "original_failure":{"member":failure_name,"raw":digest(failure_raw),"public":digest(public_failure),
        "redactions":failure_changes},"original_activation":digest(original_activation),
      "original_zip_inventory":zip_inventory,"original_whole_wrapper_charge_ns":charge_ns,
      "original_whole_wrapper_charge_seconds":receipt["current_runner_charge_seconds"],
      "original_charge_scope":receipt["charge_scope"],"original_charge_adopted_here":False,
      "current_data_authorization":current,"data_elapsed_ns":time.monotonic_ns()-started,
      "native_calls":0,"provider_calls":0,"git_writes":0,"proof_admission":False,
      "original_source_claim_reused":False,"payload_scope":"Only original receipt, compiler log and failure metadata are exported."}
    report_raw=encoded(report)
    reject_credentials(report_raw)
    save("RECOVERY_REPORT.json",report_raw)
    bundle=hashlib.sha256(report_raw).hexdigest()
    records=[b"P196_ORIGINAL296_FAILURE_DATA "+encoded({"event":"MANIFEST","bundle_id":bundle,
      "report":report,"files":[{"name":name,"role":role,**digest(body),"chunks":(len(body)+32767)//32768}
        for name,role,body in files]})]
    for name,role,body in files:
        for offset in range(0,len(body),32768):
            part=body[offset:offset+32768]
            records.append(b"P196_ORIGINAL296_FAILURE_DATA "+encoded({"event":"CHUNK","bundle_id":bundle,
              "name":name,"role":role,"offset":offset,"file":digest(body),"part":digest(part),
              "base64":base64.b64encode(part).decode("ascii")}))
    stream=hashlib.sha256(b"".join(records)).hexdigest()
    records.append(b"P196_ORIGINAL296_FAILURE_DATA "+encoded({"event":"END","bundle_id":bundle,
      "files":len(files),"stream_sha256_before_end":stream,"wire_bytes_before_end":sum(map(len,records))}))
    require(all(len(line)<=65536 for line in records) and sum(map(len,records))<=4*1024*1024,
      "BOUNDED_COMPLETE_PUBLIC_EXPORT")
    for line in records:
        require(TOKEN.encode("utf-8") not in line,"NO_CREDENTIAL_ON_WIRE")
        reject_credentials(line)
    remaining()
    for line in records:
        print(line.decode("ascii"),end="",flush=True)
if __name__=="__main__":
    try:
        main()
    except BaseException as error:
        failure={"status":"FAILED_DATA_ONLY","error_type":type(error).__name__,
          "native_calls":0,"provider_calls":0,"git_writes":0,"proof_admission":False}
        try:
            save("RECOVERY_FAILURE.json",encoded(failure))
        except BaseException:
            pass
        print("P196_ORIGINAL296_DATA_FAILURE "+json.dumps(failure,sort_keys=True),flush=True)
        raise SystemExit(1)
