#!/usr/bin/env python3
"""Read-only immutable Git-blob input bootstrap; no original endpoints or repository writes."""
import ast, base64, hashlib, json, os, re, resource, signal, ssl, stat, sys, time
from pathlib import Path
import urllib.error, urllib.request
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"
class Refusal(Exception): pass
def need(v, code):
    if not v: raise Refusal(code)
def pairs(rows):
    out = {}
    for k,v in rows:
        need(k not in out, "DUPLICATE_JSON"); out[k] = v
    return out
def parsed(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
        parse_constant=lambda _: (_ for _ in ()).throw(Refusal("NONFINITE_JSON")))
def encoded(v):
    return (json.dumps(v,sort_keys=True,ensure_ascii=True,allow_nan=False,separators=(",",":"))+"\n").encode("ascii")
def pin(raw):
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
        "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def valid_pin(p):
    need(isinstance(p,dict) and set(p)=={"bytes","sha256","git_blob"},"PIN_FIELDS")
    need(type(p["bytes"]) is int and 0<=p["bytes"]<=16777216
        and re.fullmatch("[0-9a-f]{64}",p["sha256"])
        and re.fullmatch("[0-9a-f]{40}",p["git_blob"]),"PIN_VALUES")
def name(s):
    need(isinstance(s,str) and re.fullmatch("[A-Za-z0-9][A-Za-z0-9_.-]*",s),"FILE_NAME")
    return s
def write(path,raw):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb",buffering=0) as f:
        need(f.write(raw)==len(raw),"SHORT_WRITE"); f.flush(); os.fsync(f.fileno())
def event(plan):
    need(plan["repository"]=="taco-jpg/p196-algorithm" and plan["repository_id"]==1417407400
        and plan["actor_id"]==128518157 and plan["branch"]=="main"
        and plan.get("route_profile")=="existing-main-one-commit-v1","FIXED_SELECTION")
    before=plan.get("main_before")
    need(isinstance(before,dict) and set(before)=={"commit","tree"}
        and all(isinstance(before[k],str) and re.fullmatch("[0-9a-f]{40}",before[k])
            and before[k]!="0"*40 for k in ("commit","tree")),"MAIN_BEFORE")
    need(plan["fixed_event"]=={
        "branch":"main","allowed_events":["push"],"attempt":"1",
        "push_created":False,"push_before":before["commit"],
        "push_deleted":False,"push_forced":False,"inputs":{}},"MAIN_EVENT_SELECTION")
    for key,value in {"GITHUB_REPOSITORY":plan["repository"],"GITHUB_REPOSITORY_ID":"1417407400",
        "GITHUB_ACTOR_ID":"128518157","GITHUB_RUN_ATTEMPT":"1",
        "GITHUB_REF":"refs/heads/main"}.items():
        need(os.environ.get(key)==value,"EVENT_ENVIRONMENT")
    sha=os.environ.get("GITHUB_SHA","")
    need(re.fullmatch("[0-9a-f]{40}",sha) and sha!=before["commit"]
        and plan["workflow_path"]==".github/workflows/verify-outercatalog-hosted-diagnostic.yml"
        and os.environ.get("GITHUB_WORKFLOW_SHA")==sha
        and os.environ.get("GITHUB_WORKFLOW_REF")==plan["repository"]+"/"+plan["workflow_path"]+"@refs/heads/main","EVENT_SHA")
    fd=os.open(os.environ["GITHUB_EVENT_PATH"],os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    with os.fdopen(fd,"rb") as f:
        st=os.fstat(f.fileno())
        need(stat.S_ISREG(st.st_mode) and st.st_uid==os.getuid() and st.st_size<=8388608,"EVENT_FILE")
        raw=f.read(8388609); need(len(raw)==st.st_size,"EVENT_CHANGED")
    e=parsed(raw); kind=os.environ.get("GITHUB_EVENT_NAME")
    need(e["repository"]["full_name"]==plan["repository"] and e["repository"]["id"]==1417407400
        and e["sender"]["id"]==128518157,"EVENT_SUBJECT")
    need(kind=="push" and e.get("created") is False and e.get("deleted") is False
        and e.get("forced") is False and e.get("before")==before["commit"]
        and e.get("after")==sha and e.get("ref")=="refs/heads/main","EXACT_MAIN_PUSH")
    return {"event":kind,"controller_commit":sha,"before":before,
            "run_id":os.environ["GITHUB_RUN_ID"],"attempt":1}
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,req,fp,code,msg,headers,newurl): return None
class Reader:
    def __init__(self,token,receipt):
        self.token,self.receipt,self.deadline=token,receipt,time.monotonic()+300
        self.cache,self.response_total,self.raw_total={},0,0
        self.opener=urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
    def get(self,p):
        valid_pin(p); sha=p["git_blob"]
        if sha in self.cache:
            need(pin(self.cache[sha])==p,"REUSED_PIN"); return self.cache[sha]
        need(len(self.receipt["requests"])<40,"REQUEST_COUNT")
        remaining=self.deadline-time.monotonic(); need(remaining>0,"BOOTSTRAP_DEADLINE")
        req=urllib.request.Request(API+sha,method="GET",headers={"Authorization":"Bearer "+self.token,
            "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
            "Accept-Encoding":"identity","User-Agent":"p196-fixed-source-comparison"})
        row={"git_blob":sha,"method":"GET","attempt":1,"status":None,"response":None,"decoded":None}
        self.receipt["requests"].append(row)
        try: response=self.opener.open(req,timeout=min(30,remaining))
        except urllib.error.HTTPError as exc:
            row["status"]=exc.code; exc.close(); raise Refusal("BLOB_HTTP_STATUS")
        except Exception as exc:
            row["failure_type"]=type(exc).__name__; raise Refusal("BLOB_TRANSPORT")
        with response:
            row["status"]=response.status
            need(response.status==200 and response.geturl()==API+sha,"BLOB_RESPONSE_SUBJECT")
            need(response.headers.get("Content-Encoding","identity")=="identity"
                and response.headers.get_content_type()=="application/json","BLOB_RESPONSE_TYPE")
            length=response.headers.get("Content-Length")
            need(length is None or (length.isdigit() and int(length)<=4194304),"BLOB_RESPONSE_LENGTH")
            chunks=[]; size=0
            while True:
                need(time.monotonic()<self.deadline,"BOOTSTRAP_DEADLINE")
                block=response.read(min(65536,4194304-size+1))
                if not block: break
                chunks.append(block); size+=len(block); self.response_total+=len(block)
                need(size<=4194304 and self.response_total<=67108864,"BLOB_RESPONSE_LIMIT")
            raw=b"".join(chunks)
            need(length is None or len(raw)==int(length),"BLOB_RESPONSE_INCOMPLETE")
        row["response"]=pin(raw); obj=parsed(raw)
        need(obj.get("sha")==sha and obj.get("size")==p["bytes"] and obj.get("encoding")=="base64"
            and isinstance(obj.get("content"),str),"BLOB_METADATA")
        need(re.fullmatch("[A-Za-z0-9+/=\n]*",obj["content"]) is not None,"BLOB_BASE64_SYNTAX")
        raw=base64.b64decode(obj["content"].replace("\n",""),validate=True)
        need(pin(raw)==p,"BLOB_WHOLE_IDENTITY")
        self.raw_total+=len(raw); need(self.raw_total<=16777216,"BUNDLE_TOTAL")
        row["decoded"]=p; self.cache[sha]=raw
        return raw
def timeout(_s,_f): raise Refusal("BOOTSTRAP_DEADLINE")
def main():
    for which,cap in ((resource.RLIMIT_AS,536870912),(resource.RLIMIT_CPU,180),
        (resource.RLIMIT_FSIZE,16777216),(resource.RLIMIT_CORE,0)):
        resource.setrlimit(which,(cap,cap))
    signal.signal(signal.SIGALRM,timeout); signal.setitimer(signal.ITIMER_REAL,300)
    root=Path(os.environ["P196_BUNDLE"]); temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    need(root.is_absolute() and root.parent.resolve(strict=True)==temp
        and root.name=="p196-hosted-outercatalog-bundle","BUNDLE_ROOT")
    root.mkdir(mode=0o700,exist_ok=False)
    result={"schema":"p196.hosted.outercatalog.v1.readonly-input-bootstrap","complete":False,"requests":[],
        "files":[],"failure":None,"native_commands":0,"original_endpoint_requests":0,"repository_writes":0}
    try:
        raw=base64.b64decode(os.environ["P196_SELECTION_B64"],validate=True)
        need(len(raw)<=131072 and hashlib.sha256(raw).hexdigest()==os.environ["P196_SELECTION_SHA256"],
            "SELECTION_IDENTITY")
        plan=parsed(raw); need(plan.get("schema")=="p196.hosted.outercatalog.v1.selection","SCHEMA")
        result["event"]=event(plan); valid_pin(plan["source_review"])
        write(root/"selection.json",raw); result["selection"]=pin(raw)
        token=os.environ.pop("P196_GIT_READ_TOKEN")
        need(bool(token) and len(token)<=16384 and "\n" not in token,"READ_CREDENTIAL")
        reader=Reader(token,result)
        need(plan["enabled"] is True and plan["execution"] is None,"INERT_SELECTION")
        for role,filename in (("source_review","root-source-approval.json"),
                              ("grant","execution-grant.json"),("ownership","ownership-at-issue.json")):
            valid_pin(plan[role]);write(root/filename,reader.get(plan[role]))
        raw_inputs=reader.get(plan["input"]);selected=parsed(raw_inputs)
        need(selected["schema"]=="p196.hosted.outercatalog.v1.inputs","INPUT_SCHEMA")
        write(root/"inputs.json",raw_inputs)
        files=selected["files"]
        need(set(files)=={"hosted_outercatalog.py","fetch_runtime.py","restore_runtime.py",
             "test_hosted_outercatalog.py","outercatalog_driver.py","test_outercatalog_driver.py",
             "plan.json","05ce-source.json","policy.json","prior-fixture-evidence.json",
             "runtime-export-manifest.json"},"EXACT_INPUT_FILES")
        for filename,p in sorted(files.items()):
            body=reader.get(p)
            if filename.endswith(".py"):ast.parse(body.decode("utf-8"),filename=filename)
            write(root/name(filename),body);result["files"].append({"file":filename,"identity":p})
        result.update(complete=True,response_bytes=reader.response_total,decoded_input_bytes=reader.raw_total)
        reader.token=""; token=""
    except BaseException as exc:
        result["failure"]=str(exc) if isinstance(exc,Refusal) else type(exc).__name__
    finally: signal.setitimer(signal.ITIMER_REAL,0)
    write(root/"bootstrap.json",encoded(result))
    print("P196_SOURCE_BOOTSTRAP "+json.dumps(result,sort_keys=True,ensure_ascii=True),flush=True)
    return 0 if result["complete"] else 1
if __name__=="__main__": sys.exit(main())
