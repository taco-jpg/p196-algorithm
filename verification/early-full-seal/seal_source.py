#!/usr/bin/env python3
"""Read-only exact source sealing and bounded immutable evidence publication. No native call."""
import argparse, base64, datetime as dt, hashlib, json, os, re, resource, signal, ssl, stat, sys, time, types
from pathlib import Path
import urllib.error, urllib.parse, urllib.request
CANDIDATE = {"commit":"b283d2db20630113f53ca5f8ceff7d8212218480","tree":"4efae2793ddcbb93993fda3933a239dbdb728546"}
CONTROLS = {"final_full_gate.py":{"bytes":36182,"sha256":"5aca21746e59c373915d8005561b4a30cb79f4beb9e095e18873c8de08a26739","git_blob":"919bfe14f3592a2ce7aeb1d142090f89acf8286c"},"prepare_runtime.py":{"bytes":24753,"sha256":"0868f3219c216da01360ea8836208ead5ac986c441d016e96983e1831f7eeacb","git_blob":"1a9fead79a5647c729ce8710a8cfccee5e5c99cf"},"compiler_policy_transition.py":{"bytes":27725,"sha256":"bfe5ef7fc9139c44b3887bab819e3d87c6cba9747b8936869f233ed0d9243866","git_blob":"6691b6eacec32a64b4a939f214011333e607e469"},"test_compiler_policy_transition.py":{"bytes":81363,"sha256":"1d50235be704902d9b9f8f3d183e2865fb5a967eb22276f07bcbf25456047bb7","git_blob":"eee1dd3be92b14946f93b69e2225a88d93c18162"},"workflow.yml.in":{"bytes":39183,"sha256":"e19f23338b58d9d2c6420e944cf6a4fd8cd57b8c3ede649d8f5f006e320f0b6b","git_blob":"41a3a203450933d563b8fa817a3133101e8cabc8"},"report_validation.py":{"bytes":31541,"sha256":"d6aab9cb12b1e9bc93b9b1744b7eac5ada3c5b4cf0c91b30d3d4dda26b83c780","git_blob":"28139b66f41d5fc360aca27a712edffc7ffed720"},"run_phase.py":{"bytes":15750,"sha256":"87f90ad3fa09aa6d90e3b57fa0aa1e10e6a5b61d9e4386c0ae96eb83f1c3ce98","git_blob":"c3ee9f4e0f4baff464294998c836b10911781cc9"},"vendor/check_composed_evidence.py":{"bytes":178720,"sha256":"ff04626770086766d1b6a38e9ee80f216851fbaa3654e4f06564e3b71ba184f2","git_blob":"a7a8153479ce84fbe05ee20d6d0dd693ddb132fb"},"vendor/registry_fragments.py":{"bytes":3107,"sha256":"16f39660d35ed46cf2e6c6fa07bb6038696cf017b7e1e02ef88195987bee6790","git_blob":"cd0b524a26a276719bf060535b98af0982169029"},"literal_audit_validation.py":{"bytes":20821,"sha256":"e4df806a36be608319c2a5478768d52f0c92c899a6f227db4c1f16f17809173e","git_blob":"4a448a6560475aef82b4ceff62325c5f60ac657d"},"compilation_progress.py":{"bytes":40510,"sha256":"babc42d19a392e65e984b215a5c4026f8e74d52fd005d484b084052801886155","git_blob":"6e23945ebb4e25b147c056b42aa8ae79d0e21e02"},"cache_metadata_preflight.py":{"bytes":10313,"sha256":"b036477f52fe3fa4d1b1f55532758d055cefeba17f06a8a82ec4fe099b7cf183","git_blob":"7f00cc23ae3a31a9420a00d15ca9d72a92d36235"},"binding_codec.py":{"bytes":8873,"sha256":"5fa67ae1863f19fa9d49ac75af9bd46f58e6a520d235689d6de29da4e85fdf4e","git_blob":"9ec7a97caf91c9cd606d9f635597aba9372e5db2"},"test_current_full.py":{"bytes":26424,"sha256":"e4fee433f822477da39823dd6543913109fea27833ac543fe3ebe4f3d5626946","git_blob":"9a61a9cb3c54509900b887159402631ea176e8a0"},"native_domain.json":{"bytes":1894450,"sha256":"4aff5f0292a8dc33ea6711d51e8f307865365d1a8df73a4a47bea857e96016e4","git_blob":"7a0105b7d548bc9c1ee71398b6db7da1d1918253"}}
API = "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/"
BLOB_URL = API[:-1]
RUN_URL = ARTIFACT_URL = ZIP_URL = "DISABLED_ORIGINAL_ENDPOINT"
DOWNLOAD_SUFFIXES = ()
PHASE = "readonly-full-source-seal"
LIMITS = {"wall_seconds":180,"request_seconds":30,"metadata_gets":0,"archive_gets":0,
 "signed_delivery_gets":0,"blob_posts":40,"requests":40,"blob_request_bytes":33554432,
 "sent_bytes":67108864,"received_bytes":4194304,"error_response_bytes":65536,
 "blob_response_bytes":65536}
MAX_WIRE, MAX_LOG, MAX_RECORD, MAX_TOTAL = 16777216, 1048576, 131072, 20971520
ALLOWED = {"final-binding.json":MAX_WIRE,PHASE+".json":MAX_RECORD,PHASE+".log":MAX_LOG,
 "bootstrap.json":MAX_RECORD,"tests.json":MAX_RECORD,"context.json":65536,
 "publication.json":524288,"seal-observation.json":MAX_RECORD}
class Stop(Exception): pass
Refusal = Stop
def need(value, code):
    if not value: raise Stop(code)
def identity(raw):
    return pin(raw)
def encode(value):
    return encoded(value)
def parse(raw):
    return parsed(raw)
def delivery_url(_url):
    raise Stop("ORIGINAL_DELIVERY_DISABLED")
def safe_file(path, maximum):
    path=Path(path)
    need(not any(p.is_symlink() for p in path.parents),"SYMLINK_PARENT")
    fd=os.open(path,os.O_RDONLY|os.O_NONBLOCK|os.O_NOFOLLOW)
    with os.fdopen(fd,"rb") as f:
        a=os.fstat(f.fileno())
        need(stat.S_ISREG(a.st_mode) and a.st_nlink==1 and a.st_uid==os.getuid()
             and 0<=a.st_size<=maximum,"REGULAR_OWNED_FILE")
        raw=f.read(maximum+1); b=os.fstat(f.fileno())
        need((a.st_dev,a.st_ino,a.st_size,a.st_mtime_ns)==
             (b.st_dev,b.st_ino,b.st_size,b.st_mtime_ns) and len(raw)==a.st_size,
             "WHOLE_FILE_CHANGED")
    return raw
def private_output(raw,token):
    need(not token or (token.encode("ascii") not in raw and base64.b64encode(token.encode("ascii")) not in raw),
         "PRIVATE_OUTPUT_REJECTED")
def alarm(_signum,_frame):
    raise Stop("PHASE_DEADLINE")
def limits(seconds, memory=1073741824):
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_AS,(memory,memory))
    resource.setrlimit(resource.RLIMIT_CPU,(300,300))
    resource.setrlimit(resource.RLIMIT_FSIZE,(MAX_TOTAL,MAX_TOTAL))
    resource.setrlimit(resource.RLIMIT_NOFILE,(128,128))
    for sig in (signal.SIGALRM,signal.SIGTERM,signal.SIGINT,signal.SIGXCPU):
        signal.signal(sig,alarm)
    signal.setitimer(signal.ITIMER_REAL,seconds)
def context_file(path):
    raw=safe_file(path,65536)
    need(hashlib.sha256(raw).hexdigest()==os.environ.get("P196_CONTEXT_SHA256"),"CONTEXT_HASH")
    value=parse(raw)
    need(value.get("schema")=="p196.full-readonly-source-seal.context.v1"
         and value.get("status")=="ROOT_AUTHORIZED_SINGLE_READONLY_SEAL"
         and value.get("executor")=="879" and value.get("candidate")==CANDIDATE,
         "GENUINE_CONTEXT")
    need(value.get("native_execution") is False and value.get("original_actions_requests")==0
         and value.get("ref_tree_commit_tag_writes") is False and value.get("single_attempt") is True
         and value.get("publication")=="NEW_IMMUTABLE_GIT_BLOBS_ONLY","EXACT_READONLY_SCOPE")
    for key in ("root_source_review","ownership_receipt"):
        valid_pin(value[key])
    need(set(value.get("ownership",{}))=={"assembly","transport","organization"},"OWNERSHIP_DOMAIN")
    for row in value["ownership"].values():
        need(set(row)=={"task_id","owner","fence"} and row["owner"]=="879"
             and isinstance(row["task_id"],str) and re.fullmatch("[A-Za-z0-9][A-Za-z0-9_-]{0,199}",row["task_id"])
             and type(row["fence"]) is int and row["fence"]>0,"CURRENT_OWNERSHIP")
    need(set(value.get("programs",{}))=={"seal_source.py","test_seal_source.py"},"PROGRAM_DOMAIN")
    for name,expected in value["programs"].items():
        valid_pin(expected)
        need(identity(safe_file(Path(__file__).parent/name,expected["bytes"]))==expected,"PROGRAM_IDENTITY")
    return value,raw
def event_context(value,event,env,now):
    before=value["main_before"]; provider=value["provider"]
    need(set(before)=={"commit","tree"} and all(isinstance(x,str) and re.fullmatch("[0-9a-f]{40}",x)
         and x!="0"*40 for x in before.values()),"MAIN_BEFORE")
    need(set(provider)=={"actor","actor_id","repository_id","owner_id"} and
         re.fullmatch("[A-Za-z0-9][A-Za-z0-9_-]{0,99}",provider["actor"]) and
         all(re.fullmatch("[1-9][0-9]{0,19}",provider[k]) for k in ("actor_id","repository_id","owner_id")),"PROVIDER")
    wanted={"GITHUB_REPOSITORY":"taco-jpg/p196-algorithm","GITHUB_REF":"refs/heads/main",
      "GITHUB_EVENT_NAME":"push","GITHUB_RUN_ATTEMPT":"1","GITHUB_ACTOR":provider["actor"],
      "GITHUB_ACTOR_ID":provider["actor_id"],"GITHUB_REPOSITORY_ID":provider["repository_id"],
      "GITHUB_REPOSITORY_OWNER_ID":provider["owner_id"]}
    need(all(env.get(k)==v for k,v in wanted.items()),"EVENT_ENVIRONMENT")
    sha=env.get("GITHUB_SHA","")
    need(re.fullmatch("[0-9a-f]{40}",sha) and sha not in (before["commit"],CANDIDATE["commit"]),"EVENT_SHA")
    need(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False
         and event.get("before")==before["commit"] and event.get("after")==sha
         and event.get("ref")=="refs/heads/main" and event.get("repository",{}).get("full_name")=="taco-jpg/p196-algorithm"
         and str(event.get("repository",{}).get("id"))==provider["repository_id"]
         and str(event.get("sender",{}).get("id"))==provider["actor_id"],"EXACT_PUSH")
    lower=dt.datetime.fromisoformat(value["not_before_utc"].replace("Z","+00:00"))
    upper=dt.datetime.fromisoformat(value["expires_at_utc"].replace("Z","+00:00"))
    need(lower.tzinfo is not None and upper.tzinfo is not None and
         0<(upper-lower).total_seconds()<=7200 and lower<=now<upper,"CURRENT_WINDOW")
    return {"event_head":sha,"main_before":before,"candidate":CANDIDATE,
            "run_id":env["GITHUB_RUN_ID"],"attempt":1}
def admission(path):
    value,raw=context_file(path)
    event=parse(safe_file(os.environ["GITHUB_EVENT_PATH"],8388608))
    observed=event_context(value,event,os.environ,dt.datetime.now(dt.timezone.utc))
    return value,raw,observed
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

def write(path,raw):
    fd=os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb",buffering=0) as f:
        need(f.write(raw)==len(raw),"SHORT_WRITE"); f.flush(); os.fsync(f.fileno())

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None

def safe_error(exc):
    if isinstance(exc, Stop) and re.fullmatch(r"[A-Z0-9_]{1,96}", str(exc)):
        return str(exc)
    if isinstance(exc, (TimeoutError, urllib.error.URLError)):
        return "TRANSPORT_FAILURE"
    if isinstance(exc, MemoryError):
        return "MEMORY_FAILURE"
    if isinstance(exc, (OSError, ValueError, TypeError, KeyError)):
        return "LOCAL_OR_RESPONSE_FAILURE"
    return "UNEXPECTED_FAILURE"

def response_headers(response):
    result = {}
    for name in ("X-RateLimit-Limit", "X-RateLimit-Remaining", "X-RateLimit-Used",
                 "X-RateLimit-Reset", "Retry-After"):
        value = response.headers.get(name)
        if value is not None and re.fullmatch(r"[0-9]{1,20}", value):
            result[name.lower()] = int(value)
    request_id = response.headers.get("X-GitHub-Request-Id")
    if request_id is not None and re.fullmatch(r"[A-Za-z0-9:._-]{1,128}", request_id):
        result["request_id"] = request_id
    return result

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


def owned_directory(path, name, fresh=False):
    path=Path(path); temp=Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
    need(path.is_absolute() and path.name==name and path.parent.resolve(strict=True)==temp
         and not path.is_symlink(),"OWNED_DIRECTORY")
    if fresh: path.mkdir(mode=0o700,exist_ok=False)
    st=path.lstat()
    need(stat.S_ISDIR(st.st_mode) and st.st_uid==os.getuid(),"OWNED_DIRECTORY_TYPE")
    return path
def expected_tests(value):
    need(value.get("schema")=="p196.full-source-seal.owned-tests.v1" and
         value.get("tests_run")==12 and value.get("passed")==12 and value.get("errors")==[]
         and value.get("failures")==[] and value.get("skipped")==[] and value.get("complete") is True
         and value.get("native_commands")==0,"CURRENT_TWELVE_OWNED_TESTS")
def bootstrap(args):
    value,raw,observed=admission(args.context)
    need((dt.datetime.fromisoformat(value["expires_at_utc"].replace("Z","+00:00"))-dt.datetime.now(dt.timezone.utc)).total_seconds()>=2700,"INITIAL_WINDOW_FIT")
    controls=owned_directory(args.controls,"p196-full-seal-controls",True)
    evidence=owned_directory(args.evidence,"p196-full-seal-evidence",True)
    result={"schema":"p196.full-source-seal.bootstrap.v1","complete":False,"requests":[],
            "controls":[],"context":observed,"failure":None,"original_requests":0,"native_commands":0}
    token=""
    try:
        tests_raw=safe_file(Path(args.context).parent/"tests.json",MAX_RECORD)
        expected_tests(parse(tests_raw))
        write(evidence/"context.json",raw); write(evidence/"tests.json",tests_raw)
        limits(300)
        token=os.environ.pop("P196_GIT_TOKEN","")
        need(bool(token) and len(token)<=16384 and token.isascii() and not any(c.isspace() for c in token),"JOB_CREDENTIAL")
        reader=Reader(token,result)
        review=reader.get(value["root_source_review"])
        write(controls/"root-source-review.json",review)
        for name,p in sorted(CONTROLS.items()):
            need(p["bytes"]<=2097152,"CONTROL_BYTES")
            body=reader.get(p); path=controls/name
            if path.parent!=controls: path.parent.mkdir(mode=0o700,exist_ok=True)
            write(path,body); os.chmod(path,0o644)
            need(identity(safe_file(path,p["bytes"]))==p,"CONTROL_READBACK")
            if name.endswith(".py"): compile(body,str(path),"exec",dont_inherit=True)
            result["controls"].append({"path":name,"identity":p})
        need(len(result["requests"])==16 and len(result["controls"])==15,"EXACT_BOOTSTRAP_COUNT")
        result.update(complete=True,response_bytes=reader.response_total,decoded_bytes=reader.raw_total)
    except BaseException as exc:
        result["failure"]=safe_error(exc)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
    body=encode(result); need(len(body)<=MAX_RECORD,"BOOTSTRAP_RECORD_BOUND"); private_output(body,token)
    write(evidence/"bootstrap.json",body)
    print("P196_FULL_SOURCE_BOOTSTRAP "+body.decode("ascii").strip(),flush=True)
    return 0 if result["complete"] else 1

class Publisher:
    def __init__(self,token,opener=None,clock=time.monotonic):
        need(isinstance(token,str) and 20<=len(token)<=4096 and token.isascii()
             and not any(ord(c)<33 or ord(c)==127 for c in token),"JOB_TOKEN")
        self.token,self.clock=token,clock
        self.deadline=clock()+LIMITS["wall_seconds"]
        self.opener=opener or urllib.request.build_opener(urllib.request.ProxyHandler({}),NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.counts=dict(metadata_gets=0,archive_gets=0,signed_delivery_gets=0,
                        blob_posts=0,requests=0,received_bytes=0,sent_bytes=0)
        self.http=[]
    def remaining(self):
        value = self.deadline - self.clock()
        need(value > 0, "WALL_DEADLINE")
        return value

    def once(self, method, url, category, data=None):
        self.remaining()
        authenticated = category != "signed_delivery_gets"
        expected = {
            "metadata_gets": method == "GET" and url in (RUN_URL, ARTIFACT_URL) and data is None,
            "archive_gets": method == "GET" and url == ZIP_URL and data is None,
            "signed_delivery_gets": method == "GET" and data is None,
            "blob_posts": method == "POST" and url == BLOB_URL and isinstance(data, bytes),
        }
        need(category in expected and expected[category], "REQUEST_SCOPE")
        if not authenticated:
            delivery_url(url)
        need(self.counts[category] < LIMITS[category]
             and self.counts["requests"] < LIMITS["requests"], "REQUEST_COUNT")
        if data is not None:
            need(len(data) <= LIMITS["blob_request_bytes"]
                 and self.counts["sent_bytes"] + len(data) <= LIMITS["sent_bytes"], "REQUEST_BYTES")
        headers = {"User-Agent": "p196-fixed-python-evidence-transfer-v1", "Accept-Encoding": "identity"}
        if authenticated:
            headers.update({"Authorization": "Bearer " + self.token,
                            "Accept": "application/vnd.github+json",
                            "X-GitHub-Api-Version": "2026-03-10"})
        if data is not None:
            headers["Content-Type"] = "application/json"
        self.counts[category] += 1
        self.counts["requests"] += 1
        self.counts["sent_bytes"] += len(data) if data is not None else 0
        record = {"sequence": self.counts["requests"], "category": category,
                  "method": method, "authenticated": authenticated,
                  "status": None, "outcome": "REQUEST_SENT_RESPONSE_UNKNOWN"}
        self.http.append(record)
        request = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            response = self.opener.open(request, timeout=min(LIMITS["request_seconds"], self.remaining()))
        except urllib.error.HTTPError as error:
            response = error
        record.update(status=int(response.code), headers=response_headers(response),
                      outcome="HTTP_RESPONSE_RECEIVED")
        return response, record

    def body(self, response, record, maximum):
        need(response.headers.get("Content-Encoding", "identity").lower() in ("", "identity"),
             "RESPONSE_ENCODING")
        content_length = response.headers.get("Content-Length")
        if content_length is not None:
            need(re.fullmatch(r"[0-9]{1,20}", content_length) is not None, "CONTENT_LENGTH_SHAPE")
            need(int(content_length) <= maximum, "DECLARED_RESPONSE_LIMIT")
        pieces, length = [], 0
        while True:
            self.remaining()
            part = response.read(min(65536, maximum + 1 - length))
            if not part:
                break
            length += len(part)
            self.counts["received_bytes"] += len(part)
            need(self.counts["received_bytes"] <= LIMITS["received_bytes"], "AGGREGATE_RESPONSE_LIMIT")
            need(length <= maximum, "RESPONSE_LIMIT")
            pieces.append(part)
        raw = b"".join(pieces)
        need(content_length is None or int(content_length) == len(raw), "RESPONSE_LENGTH")
        record["body_identity"] = identity(raw)
        return raw

    def expect(self, response, record, status, maximum):
        if response.code != status:
            try:
                raw = self.body(response, record, LIMITS["error_response_bytes"])
                record["rejected_body_identity"] = identity(raw)
            except Stop:
                record["rejected_body_complete"] = False
            raise Stop("HTTP_STATUS_REJECTED")
        return self.body(response, record, maximum)


    def post(self,body,expected):
        private_output(body,self.token)
        request=encode({"content":body.decode("ascii"),"encoding":"utf-8"})
        response,record=self.once("POST",BLOB_URL,"blob_posts",request)
        try:
            reply=parse(self.expect(response,record,201,LIMITS["blob_response_bytes"]))
            need(reply.get("sha")==expected["git_blob"],"PUBLISHED_GIT_IDENTITY")
            return reply["sha"]
        finally: response.close()

def collect_files(evidence):
    need(not evidence.is_symlink() and evidence.is_dir(),"EVIDENCE_DIRECTORY")
    files={}
    for path in evidence.iterdir():
        need(path.name in ALLOWED and path.parent==evidence,"UNDECLARED_OUTPUT")
        files[path.name]=safe_file(path,ALLOWED[path.name])
    need(len(files)<=len(ALLOWED) and sum(len(v) for v in files.values())<=MAX_TOTAL,"COMPLETE_OUTPUT_FIT")
    return files

def observe_seal(files,controls,context,python,root):
    need({"bootstrap.json","tests.json","context.json",PHASE+".json",PHASE+".log"}<=set(files),"COMPLETE_PHASE_FILES")
    boot=parse(files["bootstrap.json"]); expected_tests(parse(files["tests.json"]))
    need(boot.get("complete") is True and len(boot.get("controls",[]))==15,"BOOTSTRAP_COMPLETED")
    expected_argv=[python,"-B",str(controls/"final_full_gate.py"),"seal","--root",str(root),
       "--commit",CANDIDATE["commit"],"--tree",CANDIDATE["tree"],"--output",str(Path(context["evidence_path"])/"final-binding.json")]
    phase=parse(files[PHASE+".json"]); log=files[PHASE+".log"]
    need(phase.get("schema_version")==1 and phase.get("phase")==PHASE and
         phase.get("argv")==expected_argv and phase.get("argv_exact") is True and
         phase.get("cwd")==str(root) and phase.get("timeout_seconds")==900,"EXACT_PHASE_INVOCATION")
    lp=phase.get("log",{})
    need(lp.get("path")==PHASE+".log" and lp.get("bytes")==len(log)
         and lp.get("sha256")==hashlib.sha256(log).hexdigest()
         and lp.get("stream_bytes")==len(log) and lp.get("stream_sha256")==hashlib.sha256(log).hexdigest()
         and lp.get("finalization")=="completed" and lp.get("file_fsync_succeeded") is True,"WHOLE_PHASE_LOG_JOIN")
    for key,val in {"P196_CANDIDATE_COMMIT":CANDIDATE["commit"],"P196_CANDIDATE_TREE":CANDIDATE["tree"],
                    "GITHUB_SHA":context["observed"]["event_head"],"GITHUB_RUN_ID":context["observed"]["run_id"],
                    "GITHUB_RUN_ATTEMPT":"1"}.items():
        need(phase.get("run",{}).get(key)==val,"PHASE_CONTEXT")
    passed=phase.get("status")=="passed" and type(phase.get("returncode")) is int and phase.get("returncode")==0 \
       and type(phase.get("runner_exit_code")) is int and phase.get("runner_exit_code")==0 \
       and phase.get("interruption_signal") is None and not phase.get("evidence_finalization_errors") \
       and not phase.get("terminated_remaining_descendants")
    result={"schema":"p196.full-source-seal.observation.v1","seal_succeeded":passed,
       "candidate":CANDIDATE,"phase":identity(files[PHASE+".json"]),"log":identity(log),
       "binding":None,"source_counts":None,"native_commands":0,"native_acceptance":None,
       "Root_INPUT":None,"authority_for_FULL":None}
    if passed:
        need("final-binding.json" in files,"COMPLETE_BINDING_MISSING")
        need(phase.get("source",{}).get("status")=="git-head-identity" and
             phase["source"].get("commit")==CANDIDATE["commit"] and phase["source"].get("tree")==CANDIDATE["tree"],"PHASE_SOURCE_IDENTITY")
        for name,p in CONTROLS.items(): need(identity(safe_file(controls/name,p["bytes"]))==p,"CONTROL_RECHECK")
        module=types.ModuleType("_p196_readonly_binding_codec")
        codec=safe_file(controls/"binding_codec.py",CONTROLS["binding_codec.py"]["bytes"])
        exec(compile(codec,str(controls/"binding_codec.py"),"exec"),module.__dict__)
        value=module.decode(files["final-binding.json"])
        need(value.get("candidate_commit")==CANDIDATE["commit"] and value.get("candidate_tree")==CANDIDATE["tree"]
             and value.get("main_updated") is False,"SEALED_CANDIDATE")
        need(value.get("control_files")=={n:{"bytes":p["bytes"],"sha256":p["sha256"]} for n,p in CONTROLS.items()},"SEALED_CONTROLS")
        counts=value["source"]["counts"]
        need({k:counts[k] for k in ("native_inputs","mathematical_inputs","registry_fragments","active_modules","registered_projects","registered_endpoints")}==
             {"native_inputs":8185,"mathematical_inputs":8181,"registry_fragments":685,"active_modules":7492,"registered_projects":685,"registered_endpoints":13362}
             and 0<counts["tracked_files"]<=131072,"SEALED_COMPLETE_COUNTS")
        need(parse(log)=={"binding":{"bytes":len(files["final-binding.json"]),"sha256":hashlib.sha256(files["final-binding.json"]).hexdigest()},
                          "source":counts,"native_verification":"not-run"},"EXACT_SEAL_STDOUT")
        result.update(binding=identity(files["final-binding.json"]),source_counts=counts,
                      complete_source_state_sha256=hashlib.sha256(json.dumps(value["source"],sort_keys=True,separators=(",",":")).encode()).hexdigest(),
                      registry_sha256=value["source"]["registry_sha256"])
    return result

def carrier_plan(files):
    need(sum(len(v) for v in files.values())<=MAX_TOTAL,"PUBLICATION_INPUT_FIT")
    result=[]
    for name,raw in sorted(files.items()):
        count=max(1,(len(raw)+524287)//524288)
        for index in range(count):
            part=raw[index*524288:(index+1)*524288]
            text=base64.b64encode(part)
            result.append({"path":name,"index":index,"count":count,"offset":index*524288,
                "file_identity":identity(raw),"raw_identity":identity(part),"text_identity":identity(text)})
    need(len(result)<=39,"PUBLICATION_CARRIER_COUNT")
    return result
def carrier_bytes(files,row):
    raw=files[row["path"]]; body=base64.b64encode(raw[row["offset"]:row["offset"]+row["raw_identity"]["bytes"]])
    need(identity(raw)==row["file_identity"] and identity(body)==row["text_identity"],"PLANNED_CARRIER_CHANGED")
    return body
def publish(args):
    value,context_raw,observed=admission(args.context)
    evidence=owned_directory(args.evidence,"p196-full-seal-evidence")
    controls=owned_directory(args.controls,"p196-full-seal-controls")
    root=Path(args.root).resolve(strict=True)
    need(root==Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)/"sealed-source","EXACT_CHECKOUT_PATH")
    result={"schema":"p196.full-source-seal.publication.v1","complete":False,"candidate":CANDIDATE,
      "context":observed,"files":{},"carriers":[],"publication":[],"whole_binding":None,
      "failure":None,"stage":"before_output_guard","counts":None,"http":[],
      "native_commands":0,"original_requests":0,"ref_tree_commit_tag_writes":False}
    token=""; client=None
    try:
        limits(180)
        files=collect_files(evidence)
        need(files.get("context.json")==context_raw,"EXACT_CONTEXT_COPY")
        observation=observe_seal(files,controls,{"observed":observed,"evidence_path":str(evidence)},
                                 str(Path(sys.executable).resolve()),root)
        observation_raw=encode(observation)
        need(len(observation_raw)<=MAX_RECORD,"OBSERVATION_BOUND")
        write(evidence/"seal-observation.json",observation_raw); files["seal-observation.json"]=observation_raw
        rows=carrier_plan(files); result["carriers"]=rows
        result["files"]={name:identity(raw) for name,raw in sorted(files.items())}
        token=os.environ.pop("P196_GIT_TOKEN","")
        client=Publisher(token)
        for body in files.values(): private_output(body,token)
        measured=sum(len(encode({"content":carrier_bytes(files,row).decode("ascii"),"encoding":"utf-8"})) for row in rows)
        if observation["seal_succeeded"]:
            measured+=len(encode({"content":files["final-binding.json"].decode("ascii"),"encoding":"utf-8"}))
        need(measured<=LIMITS["sent_bytes"] and len(rows)+(1 if observation["seal_succeeded"] else 0)<=40,"MEASURED_PUBLICATION_FIT")
        result["planned_wire_bytes"]=measured
        result["seal_succeeded"]=observation["seal_succeeded"]
        result["stage"]="immutable_carriers"
        for row in rows:
            attempt={**row,"outcome":"REQUEST_OUTCOME_UNKNOWN","acknowledged":False}
            result["publication"].append(attempt)
            returned=client.post(carrier_bytes(files,row),row["text_identity"])
            attempt.update(acknowledged=True,returned_git_blob=returned,outcome="IMMUTABLE_BLOB_ACKNOWLEDGED")
        if observation["seal_succeeded"]:
            result["stage"]="whole_binding_object"
            raw=files["final-binding.json"]; expected=identity(raw)
            result["whole_binding"]={"identity":expected,"acknowledged":False,"outcome":"REQUEST_OUTCOME_UNKNOWN"}
            returned=client.post(raw,expected)
            result["whole_binding"].update(acknowledged=True,returned_git_blob=returned,
                                           outcome="IMMUTABLE_BLOB_ACKNOWLEDGED")
        result.update(complete=True,stage="complete")
    except BaseException as exc:
        result["failure"]=safe_error(exc)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
    if client is not None: result.update(counts=client.counts,http=client.http)
    body=encode(result); need(len(body)<=524288,"PUBLICATION_RECEIPT_BOUND"); private_output(body,token)
    write(evidence/"publication.json",body)
    print("P196_FULL_SOURCE_SEAL_PUBLICATION "+body.decode("ascii").strip(),flush=True)
    return 0 if result["complete"] else 1
def copy_snapshot(files,destination):
    need(not destination.exists() and not destination.is_symlink(),"FRESH_SNAPSHOT")
    need(len(files)<=8 and set(files)<=set(ALLOWED),"SNAPSHOT_DOMAIN")
    total=sum(len(v) for v in files.values())
    need(total+MAX_RECORD<=MAX_TOTAL,"SNAPSHOT_TOTAL")
    destination.mkdir(mode=0o700)
    rows=[]
    for name,raw in sorted(files.items()):
        need(name in ALLOWED and len(raw)<=ALLOWED[name],"SNAPSHOT_FILE_BOUND")
        write(destination/name,raw); os.chmod(destination/name,0o400)
        need(identity(safe_file(destination/name,ALLOWED[name]))==identity(raw),"SNAPSHOT_COPY_IDENTITY")
        rows.append({"path":name,"identity":identity(raw)})
    seal={"schema":"p196.full-source-seal.upload-snapshot.v1","complete":True,
          "files":rows,"payload_bytes":total,"native_acceptance":None}
    body=encode(seal); need(len(body)<=MAX_RECORD and total+len(body)<=MAX_TOTAL,"SNAPSHOT_SEAL_BOUND")
    write(destination/"snapshot-seal.json",body); os.chmod(destination/"snapshot-seal.json",0o400)
    return seal
def guard(args):
    complete=False; diagnostic=None; failure=None
    try:
        limits(120)
        value,context_raw=context_file(args.context)
        evidence=owned_directory(args.evidence,"p196-full-seal-evidence")
        controls=owned_directory(args.controls,"p196-full-seal-controls")
        files=collect_files(evidence)
        need(files.get("context.json")==context_raw,"GUARD_CONTEXT_COPY")
        boot=parse(files["bootstrap.json"]); observed=boot["context"]
        need(observed["event_head"]==os.environ["GITHUB_SHA"] and observed["run_id"]==os.environ["GITHUB_RUN_ID"]
             and observed["candidate"]==CANDIDATE,"GUARD_JOB_CONTEXT")
        root=Path(args.root).resolve(strict=True)
        need(root==Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)/"sealed-source","GUARD_CHECKOUT")
        observation=observe_seal(files,controls,{"observed":observed,"evidence_path":str(evidence)},
                                 str(Path(sys.executable).resolve()),root)
        need(files.get("seal-observation.json")==encode(observation),"GUARD_OBSERVATION_JOIN")
        publication=parse(files["publication.json"])
        need(publication.get("schema")=="p196.full-source-seal.publication.v1"
             and publication.get("candidate")==CANDIDATE and publication.get("context")==observed
             and publication.get("native_commands")==0 and publication.get("original_requests")==0
             and publication.get("ref_tree_commit_tag_writes") is False,"GUARD_PUBLICATION_SCOPE")
        destination=Path(os.environ["RUNNER_TEMP"])/"p196-full-seal-upload"
        copy_snapshot(files,destination); complete=True
        with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as stream:
            stream.write("complete=true\ncomplete_path="+str(destination)+"\n")
        print("P196_FULL_SOURCE_SEAL_UPLOAD "+json.dumps({"complete":True,
              "seal_succeeded":observation["seal_succeeded"],"native_acceptance":None},sort_keys=True),flush=True)
    except BaseException as exc:
        failure=safe_error(exc)
    finally: signal.setitimer(signal.ITIMER_REAL,0)
    if not complete:
        diagnostic=Path(os.environ["RUNNER_TEMP"])/"p196-full-seal-guard-failure.json"
        body=encode({"schema":"p196.full-source-seal.upload-refusal.v1","complete":False,
                     "failure":failure,"candidate":CANDIDATE,"native_acceptance":None})
        need(len(body)<=16384,"DIAGNOSTIC_BOUND"); write(diagnostic,body)
        with open(os.environ["GITHUB_OUTPUT"],"a",encoding="utf-8") as stream:
            stream.write("complete=false\ndiagnostic_path="+str(diagnostic)+"\n")
    return 0 if complete else 1
def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("mode",choices=("bootstrap","publish","guard"))
    ap.add_argument("--context",required=True); ap.add_argument("--controls",required=True)
    ap.add_argument("--evidence",required=True); ap.add_argument("--root")
    args=ap.parse_args()
    return {"bootstrap":bootstrap,"publish":publish,"guard":guard}[args.mode](args)
if __name__=="__main__": raise SystemExit(main())
