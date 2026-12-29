#!/usr/bin/env python3
"""Preserve one completed native artifact. No proof commands or ref writes."""
import base64, hashlib, io, json, os, re, stat, time, urllib.error, urllib.parse, urllib.request, zipfile
from pathlib import PurePosixPath
from email.utils import parsedate_to_datetime
REPO="taco-jpg/p196-algorithm"
BRANCH="p196-custody/f86-v163-recovery"
RUN=HEAD=ARTIFACT=SIZE=SHA=None
DEST="research/checkpoints/two-core-lower-return-native201"
NATIVE_WORKFLOW=".github/workflows/p196-two-lower-return-cores-accepted.yml"
EXPECTED_NATIVE_RUNNER_SHA256="c2a628f3275e90e846b526d7574a69989b75d44f5f62454c8aff113496581d6b"
TARGETS=["OneEightLow111FifteenNineRepeatLower","OneEightLow111ZeroNineFiniteRun"]
TOKEN=os.environ.get("P196_EXPORT_TOKEN","")
API="https://api.github.com/repos/"+REPO
START=time.monotonic()
MAX=32*1024*1024
def require(value,message):
    if not value: raise RuntimeError(message)
def digest(data):
    return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
      "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()}
def raw_json(value):
    return (json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode()
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
AUTH=urllib.request.build_opener(NoRedirect())
API_DIAGNOSTICS=[]
API_RETRY_USED=False
def api_failure(error,path,method,attempt):
    global API_RETRY_USED
    try:
        with error: body=error.read(4096)
    except Exception: body=b""
    try:
        payload=json.loads(body)
        message=payload.get("message","") if isinstance(payload,dict) else ""
    except (ValueError,UnicodeError): message=""
    if not isinstance(message,str): message=""
    lower=message.lower()
    phrases=(("resource not accessible by integration","Resource not accessible by integration"),
      ("resource not accessible by personal access token","Resource not accessible by personal access token"),
      ("bad credentials","Bad credentials"),("requires authentication","Requires authentication"),
      ("secondary rate limit","Secondary rate limit exceeded"),
      ("api rate limit exceeded","API rate limit exceeded"),("abuse detection","Abuse detection rate limit"),
      ("service unavailable","Service unavailable"),("bad gateway","Bad gateway"),
      ("gateway timeout","Gateway timeout"),("not found","Not found"),("forbidden","Forbidden"))
    safe_message=next((safe for needle,safe in phrases if needle in lower),"Unrecognized API message withheld")
    headers={}
    invalid=[]
    for name in ("x-ratelimit-remaining","x-ratelimit-reset","retry-after"):
        raw=(error.headers or {}).get(name)
        pattern=r"[0-9]{1,12}"
        if name=="retry-after":
            pattern+=r"|[A-Za-z]{3}, [0-9]{2} [A-Za-z]{3} [0-9]{4} [0-9]{2}:[0-9]{2}:[0-9]{2} GMT"
        headers[name]=raw if isinstance(raw,str) and re.fullmatch(pattern,raw) else None
        if raw is not None and headers[name] is None: invalid.append(name)
    remaining=None if headers["x-ratelimit-remaining"] is None else int(headers["x-ratelimit-remaining"])
    reset=None if headers["x-ratelimit-reset"] is None else int(headers["x-ratelimit-reset"])
    denied=any(word in lower for word in ("resource not accessible","bad credentials",
      "requires authentication","permission denied","access denied"))
    rate=not denied and error.code in (403,429) and (remaining==0 or error.code==429 or
      any(word in lower for word in ("secondary rate limit","api rate limit exceeded","abuse detection")))
    service=not denied and error.code in (502,503,504)
    waits=[]
    retry_after=headers["retry-after"]
    if retry_after is not None:
        try: waits.append(int(retry_after) if retry_after.isdigit() else
          max(1,int(parsedate_to_datetime(retry_after).timestamp()-time.time())+1))
        except (ValueError,TypeError,OverflowError): invalid.append("retry-after")
    if remaining==0:
        if reset is None: invalid.append("x-ratelimit-reset")
        else: waits.append(max(1,reset-int(time.time())+1))
    delay=max([1]+waits) if waits else 60 if rate else 5
    reason=("unclassified_http_failure" if not (rate or service) else
      "mutating_request_not_retried" if method!="GET" else
      "single_retry_already_used" if API_RETRY_USED or attempt!=0 else
      "invalid_wait_header" if invalid else
      "server_wait_exceeds_60_seconds" if delay>60 else
      "existing_240_second_budget" if time.monotonic()-START+delay+35>=240 else "retry_planned")
    retry=reason=="retry_planned"
    record={"event":"http_failure","method":method,"attempt":attempt+1,"status":int(error.code),
      "safe_message":safe_message,"message_policy":"fixed safe summary only",
      "body_prefix_bytes":len(body),"body_prefix_sha256":hashlib.sha256(body).hexdigest(),
      "body_limit_bytes":4096,"safe_headers":headers,"invalid_header_names":invalid,
      "classification":"rate_limit" if rate else "transient_service" if service else "unclassified",
      "retry_planned":retry,"retry_wait_seconds":delay if retry else None,"retry_decision":reason}
    API_DIAGNOSTICS.append(record)
    print("P196_EXPORT_API_DIAGNOSTIC="+json.dumps(record,sort_keys=True),flush=True)
    if retry: API_RETRY_USED=True
    return delay if retry else None
def api(path,value=None):
    require(path.startswith("/") and "?" not in path and ".." not in path,"Unsafe API path")
    method="GET" if value is None else "POST"
    for attempt in range(2):
        require(time.monotonic()-START<240,"Exporter time limit")
        req=urllib.request.Request(API+path,data=None if value is None else json.dumps(value).encode(),
          headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
          "X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json","User-Agent":"P196-fixed-artifact-export"})
        try:
            with AUTH.open(req,timeout=30) as response: data=response.read(MAX+1)
        except urllib.error.HTTPError as error:
            delay=api_failure(error,path,method,attempt)
            if delay is None: raise RuntimeError("GitHub API request failed; see sanitized diagnostic") from None
            time.sleep(delay)
            continue
        require(len(data)<=MAX,"Oversized API response")
        result=json.loads(data)
        if attempt:
            recovered={"event":"http_retry_recovered","method":method,"attempt":attempt+1}
            API_DIAGNOSTICS.append(recovered)
            print("P196_EXPORT_API_DIAGNOSTIC="+json.dumps(recovered,sort_keys=True),flush=True)
        return result
    raise RuntimeError("Bounded API retry exhausted")

def fetch_archive():
    req=urllib.request.Request(API+"/actions/artifacts/"+str(ARTIFACT)+"/zip",
      headers={"Authorization":"Bearer "+TOKEN,"Accept":"application/vnd.github+json",
               "User-Agent":"P196-fixed-artifact-export"})
    try:
        with AUTH.open(req,timeout=30) as response: data=response.read(SIZE+1)
    except urllib.error.HTTPError as error:
        require(error.code in (301,302,303,307,308),"Artifact download did not redirect")
        location=error.headers["Location"]
        parsed=urllib.parse.urlsplit(location)
        require(parsed.scheme=="https" and parsed.hostname and not parsed.username and not parsed.password,
                "Unsafe artifact redirect")
        # Authorization is intentionally omitted from the redirected request.
        with urllib.request.urlopen(urllib.request.Request(location,
             headers={"User-Agent":"P196-fixed-artifact-export"}),timeout=40) as response:
            data=response.read(SIZE+1)
    require(len(data)==SIZE and hashlib.sha256(data).hexdigest()==SHA,"Wrong original artifact bytes")
    return data
def bind_activation():
    global RUN,HEAD,ARTIFACT,SIZE,SHA
    value=globals().get("EXPORT_ACTIVATION")
    require(isinstance(value,dict) and value.get("enabled") is True and
            value.get("status")=="ROOT_APPROVED_FIXED_TWO_CORE_201_EVIDENCE_EXPORT",
            "Evidence export is disabled")
    require(isinstance(value.get("activation_id"),str) and
            re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{7,100}",value["activation_id"]),
            "Missing unique actual export activation")
    require(value.get("native_rerun_performed") is False and
            value.get("ref_mutation_authorized") is False and
            value.get("target_order")==TARGETS and value.get("destination_root")==DEST,
            "Broadened export scope")
    for key in ("native_run_id","artifact_id","artifact_bytes"):
        require(type(value.get(key)) is int and value[key]>0,"Missing actual positive "+key)
    require(value["artifact_bytes"]<=MAX,"Artifact exceeds unchanged bounded envelope")
    require(isinstance(value.get("native_head"),str) and
            re.fullmatch(r"[0-9a-f]{40}",value["native_head"]),"Missing actual native head")
    require(isinstance(value.get("artifact_sha256"),str) and
            re.fullmatch(r"[0-9a-f]{64}",value["artifact_sha256"]),"Missing actual artifact digest")
    require(value.get("native_run_attempt")==1 and
            value.get("native_workflow_path")==NATIVE_WORKFLOW and
            value.get("expected_native_runner_sha256")==EXPECTED_NATIVE_RUNNER_SHA256,
            "Wrong fixed native workflow or runner")
    require(value.get("expected_native_conclusion") in
            ("success","failure","cancelled","timed_out","action_required","neutral","skipped"),
            "Missing actual completed-run conclusion")
    require(isinstance(value.get("approved_preparation_commit"),str) and
            re.fullmatch(r"[0-9a-f]{40}",value["approved_preparation_commit"]),
            "Missing existing reviewed preparation commit")
    require(isinstance(value.get("exporter_sha256"),str) and
            value["exporter_sha256"]==globals().get("VERIFIED_EXPORTER_SHA256"),
            "Exporter source was not whole-bound by the bootstrap")
    require(bool(TOKEN),"Missing scoped export credential")
    RUN,HEAD,ARTIFACT,SIZE,SHA=(value["native_run_id"],value["native_head"],
        value["artifact_id"],value["artifact_bytes"],value["artifact_sha256"])
    return value

def main():
    activation=bind_activation()
    require(os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_REF_NAME"]==BRANCH,"Wrong repository/branch")
    require(os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1","Only the single activated export")
    actual_head=os.environ["GITHUB_SHA"]
    require(re.fullmatch("[0-9a-f]{40}",actual_head),"Missing exporter commit")
    run=api("/actions/runs/"+str(RUN))
    require(run["head_sha"]==HEAD and run["head_branch"]==BRANCH and run["status"]=="completed" and
            run["conclusion"]==activation["expected_native_conclusion"] and
            run["run_attempt"]==1 and run["path"]==NATIVE_WORKFLOW,"Wrong fixed completed native run")
    metadata=api("/actions/artifacts/"+str(ARTIFACT))
    require(metadata["workflow_run"]["id"]==RUN and metadata["workflow_run"]["head_sha"]==HEAD,"Wrong artifact binding")
    require(metadata["size_in_bytes"]==SIZE and metadata["digest"]=="sha256:"+SHA and not metadata["expired"],"Wrong artifact metadata")
    archive=fetch_archive()
    members={}
    with zipfile.ZipFile(io.BytesIO(archive)) as z:
        require(len(z.infolist())<=256,"ZIP member-count limit")
        for item in z.infolist():
            if item.is_dir():
                directory=item.filename[:-1]
                directory_path=PurePosixPath(directory)
                require(re.fullmatch(r"[A-Za-z0-9_./-]+",directory) and bool(directory_path.parts) and
                        not directory_path.is_absolute() and ".." not in directory_path.parts and
                        str(directory_path)==directory and item.file_size==0 and
                        stat.S_IFMT(item.external_attr>>16) in (0,stat.S_IFDIR),"Unsafe ZIP directory")
                continue
            path=PurePosixPath(item.filename)
            require(re.fullmatch(r"[A-Za-z0-9_./-]+",item.filename) and bool(path.parts) and
                    not path.is_absolute() and ".." not in path.parts and str(path)==item.filename and
                    item.filename not in members,"Unsafe ZIP name")
            require(stat.S_IFMT(item.external_attr>>16) in (0,stat.S_IFREG),"ZIP nonregular file")
            require(item.file_size<=MAX and sum(map(len,members.values()))+item.file_size<=MAX,"ZIP size limit")
            members[item.filename]=z.read(item)
    require(0<len(members)<=256,"Unexpected bounded native artifact inventory")
    require("control/BOOTSTRAP.json" in members,"Missing actual native bootstrap receipt")
    require("PRESERVATION_MANIFEST.json" not in members and
            "P196_Two_Core_Lower_Return_Native_Evidence_201.zip" not in members,
            "Reserved preservation output already exists in native artifact")
    report=None
    if "LEAN_VERIFICATION.json" in members:
        report=json.loads(members["LEAN_VERIFICATION.json"])
        require(report["schema"]=="p196-two-core-lower-return-hosted-native-result-v1" and
                report["target_order"]==TARGETS and report["canonical_pool_admission"] is False,
                "Wrong native receipt scope")
        require(report["github"]["GITHUB_SHA"]==HEAD and
                report["github"]["GITHUB_RUN_ID"]==str(RUN) and
                report["github"]["GITHUB_RUN_ATTEMPT"]=="1","Receipt/run mismatch")
        require(isinstance(report.get("status"),str),"Missing observed receipt status")
    else:
        require(any(name in members for name in
                    ("PREACTIVATION_FAILURE.json","FAILURE.json","control/BOOTSTRAP.json")),
                "No actual complete or interrupted receipt")
    if "control/HOSTED_RUNNER.py" in members:
        require(hashlib.sha256(members["control/HOSTED_RUNNER.py"]).hexdigest()==
                EXPECTED_NATIVE_RUNNER_SHA256,"Different native runner")
    if "control/ACTIVATION.json" in members:
        native_activation=json.loads(members["control/ACTIVATION.json"])
        require(native_activation["approved_runner_sha256"]==EXPECTED_NATIVE_RUNNER_SHA256 and
                native_activation["target_order"]==TARGETS,"Different native activation scope")
    mapped=[name+".txt" if name.endswith(".lean") else name for name in members]
    require(len(mapped)==len(set(mapped)),"Native names collide after inactive Lean suffix mapping")
    original={name:digest(data) for name,data in members.items()}
    redactions=[]
    sanitized=None
    if report is not None:
        text=members["LEAN_VERIFICATION.json"].decode("utf-8")
        for i,download in enumerate(report["downloads"]):
            value=download.get("resolved_url")
            if not isinstance(value,str): continue
            url=urllib.parse.urlsplit(value)
            if not (url.query or url.fragment): continue
            require(url.scheme=="https" and url.hostname=="release-assets.githubusercontent.com","Unexpected metadata URL")
            replacement=urllib.parse.urlunsplit((url.scheme,url.netloc,url.path,"",""))
            old_token,new_token=json.dumps(value),json.dumps(replacement)
            require(text.count(old_token)==1,"Ambiguous URL-only redaction")
            text=text.replace(old_token,new_token,1)
            redactions.append({"member":"LEAN_VERIFICATION.json","json_pointer":"/downloads/"+str(i)+"/resolved_url",
              "removed":"transient signed query and fragment only","original_url_sha256":hashlib.sha256(value.encode()).hexdigest(),
              "published_url":replacement})
        members["LEAN_VERIFICATION.json"]=text.encode()
        sanitized=json.loads(members["LEAN_VERIFICATION.json"])
        for i,download in enumerate(report["downloads"]):
            if any(r["json_pointer"]=="/downloads/"+str(i)+"/resolved_url" for r in redactions):
                download["resolved_url"]=sanitized["downloads"][i]["resolved_url"]
        require(report==sanitized,"Unexpected receipt modification")
    entries=[]
    manifest={"schema":"p196-two-core-lower-return-native-artifact-preservation-v1","native_run_id":RUN,"native_commit":HEAD,
      "native_run_conclusion":run["conclusion"],"native_workflow_path":NATIVE_WORKFLOW,
      "native_runner_sha256":EXPECTED_NATIVE_RUNNER_SHA256,"target_order":TARGETS,
      "original_artifact_id":ARTIFACT,"original_artifact":{"bytes":SIZE,"sha256":SHA},
      "original_member_count":len(members),"native_rerun_performed":False,"redactions":redactions,
      "export_api_diagnostics":API_DIAGNOSTICS,
      "receipt_present":sanitized is not None,
      "observed_receipt_status":None if sanitized is None else sanitized["status"],
      "reported_accepted_modules":[] if sanitized is None else sanitized.get("accepted_modules",[]),
      "exporter_admits_no_components":True,"canonical_pool_admission":False,
      "original70705_status_not_reinterpreted":True,"members":[]}
    for name,data in sorted(members.items()):
        relative=name+".txt" if name.endswith(".lean") else name
        destination=DEST+"/"+relative
        current=digest(data)
        manifest["members"].append({"original_path":name,"repository_path":destination,
          "original":original[name],"published":current,"unchanged":original[name]==current})
        if name.endswith(".olean"):
            created=api("/git/blobs",{"encoding":"base64","content":base64.b64encode(data).decode()})
            require(created["sha"]==current["git_blob_sha1"],"Binary blob mismatch")
            entries.append({"path":destination,"mode":"100644","type":"blob","sha":created["sha"]})
        else:
            entries.append({"path":destination,"mode":"100644","type":"blob","content":data.decode("utf-8")})
    manifest_raw=raw_json(manifest)
    buffer=io.BytesIO()
    with zipfile.ZipFile(buffer,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
        for name,data in sorted({**members,"PRESERVATION_MANIFEST.json":manifest_raw}.items()):
            info=zipfile.ZipInfo(name,date_time=(1980,1,1,0,0,0))
            info.compress_type=zipfile.ZIP_DEFLATED
            info.external_attr=0o100644<<16
            z.writestr(info,data)
    zipped=buffer.getvalue()
    zip_blob=api("/git/blobs",{"encoding":"base64","content":base64.b64encode(zipped).decode()})
    require(zip_blob["sha"]==digest(zipped)["git_blob_sha1"],"Preserved archive mismatch")
    entries.extend([
      {"path":DEST+"/P196_Two_Core_Lower_Return_Native_Evidence_201.zip","mode":"100644","type":"blob","sha":zip_blob["sha"]},
      {"path":DEST+"/PRESERVATION_MANIFEST.json","mode":"100644","type":"blob","content":manifest_raw.decode()}])
    parent=api("/git/commits/"+actual_head)
    tree=api("/git/trees",{"base_tree":parent["tree"]["sha"],"tree":entries})
    commit=api("/git/commits",{"message":"Preserve exact two lower-return core native evidence without component admission",
                             "tree":tree["sha"],"parents":[actual_head]})
    result={"status":"EXPORTED_DETACHED_CANDIDATE_NO_REF_CHANGE","candidate_commit":commit["sha"],"tree":tree["sha"],
      "parent_commit":actual_head,"native_run_id":RUN,"native_commit":HEAD,"file_count":len(entries),
      "manifest_path":DEST+"/PRESERVATION_MANIFEST.json","manifest":digest(manifest_raw),"archive":digest(zipped),
      "redaction_count":len(redactions),"native_run_conclusion":run["conclusion"],
      "receipt_status":None if sanitized is None else sanitized["status"],
      "reported_accepted_modules":[] if sanitized is None else sanitized.get("accepted_modules",[]),
      "exporter_admits_no_components":True,"canonical_pool_admission":False,"native_rerun_performed":False,
      "export_api_diagnostics":API_DIAGNOSTICS}
    print("P196_EXPORT_RESULT="+json.dumps(result,sort_keys=True),flush=True)
if __name__=="__main__": main()
