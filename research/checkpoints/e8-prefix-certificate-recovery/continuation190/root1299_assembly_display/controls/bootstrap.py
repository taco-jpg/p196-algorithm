#!/usr/bin/env python3
"""Fixed-control bootstrap with bounded infrastructure-only primary-quota waits."""
from pathlib import Path
import base64,hashlib,json,math,os,re,threading,time as _real_time,urllib.request,urllib.error

REPO="taco-jpg/p196-algorithm"
API="https://api.github.com/repos/"+REPO
CONTROL_NAMES=("plan.json","controller.py","gate.py","assembly_display.py")
CONTROL_PINS_JSON=r'''{"plan.json":{"git_blob_sha":"54cf721d242e6bb848d3ce6ff837f971d009388a","bytes":7179,"sha256":"c162da5fce7fe447c6863dbab08d67318f6dad3f65a1124210b5d958c8e3c737"},"controller.py":{"git_blob_sha":"6e916ea9f2aeae9d6df65df52296305e19824257","bytes":30173,"sha256":"dac835eea0671e3175847eb2be9495b6f44b27861373911794cdad6c3554e9d9"},"gate.py":{"git_blob_sha":"3bdff07b64b33662da2bb5067215b6c1129c69ce","bytes":8772,"sha256":"56844ec578f64476e6f5b92a9bd61f8b5a1581b7dde06f610d614df577722d8b"},"assembly_display.py":{"git_blob_sha":"feb5ad5f81bf950d7f9c44dd3ef6715e646f1612","bytes":10437,"sha256":"28a2c22218ff8b0c36db2cb5e4b0b3eb37d5ba30f9cbf3cdd7f98c7a4a8349cb"}}'''
API_RESPONSE_CAP=1048576
MAX_BLOB=API_RESPONSE_CAP//2
STARTUP_MAX_WAIT=3600
PRIMARY_QUOTA_MAX_WAIT=3600
PRIMARY_QUOTA_MAX_RETRIES=2
PRIMARY_QUOTA_SLEEP_CHUNK=60
PRIMARY_QUOTA_ERROR_CAP=4096
PRIMARY_QUOTA_RECORD_LOCK=threading.Lock()
IMMUTABLE_METADATA={}
ROOT=None
TOKEN=""
time=None

def digest(b): return hashlib.sha256(b).hexdigest()

def quota_record(event):
    raw=(json.dumps({"schema":"p196.root190.primary-quota-wait.v1",**event},sort_keys=True,separators=(",",":"))+"\n").encode()
    with PRIMARY_QUOTA_RECORD_LOCK:
        with (ROOT/"API_QUOTA_WAIT.jsonl").open("ab") as out:
            out.write(raw);out.flush();os.fsync(out.fileno())

def api(path,data=None,method=None):
    assert path.startswith("/") and not path.startswith("//") and "\n" not in path
    assert method in (None,"PATCH")
    request_method=method or ("GET" if data is None else "POST")
    if method=="PATCH": assert data is not None and re.fullmatch(r"/issues/comments/[1-9][0-9]*",path)
    cacheable=request_method=="GET" and re.fullmatch(r"/git/(?:trees|commits)/[0-9a-f]{40}",path)
    if cacheable and path in IMMUTABLE_METADATA:
        return json.loads(IMMUTABLE_METADATA[path])
    headers={"Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28","User-Agent":"p196-root190-pinned-native"}
    if TOKEN: headers["Authorization"]="Bearer "+TOKEN
    body=None if data is None else json.dumps(data,separators=(",",":")).encode()
    if body is not None: headers["Content-Type"]="application/json"
    retries=0;waited=0.0
    request_identity={"method":request_method,"path_sha256":digest(path.encode()),"pid":os.getpid(),"thread":threading.get_ident(),"request_started_monotonic":time.monotonic()}
    while True:
        req=urllib.request.Request(API+path,data=body,headers=headers,method=request_method)
        try:
            with urllib.request.urlopen(req,timeout=120) as response: raw=response.read(2*MAX_BLOB+1)
        except urllib.error.HTTPError as exc:
            response_headers=exc.headers or {}
            def numeric_header(name):
                value=response_headers.get(name)
                return value.strip() if isinstance(value,str) and re.fullmatch(r"[0-9]{1,12}",value.strip()) else None
            remaining=numeric_header("X-RateLimit-Remaining")
            reset=numeric_header("X-RateLimit-Reset")
            retry_after=numeric_header("Retry-After")
            detail={"http_status":exc.code,"rate_limit_remaining":remaining,"rate_limit_reset":reset,"retry_after":retry_after}
            primary=False
            try:
                if exc.code==403 and remaining=="0" and reset is not None:
                    error_raw=exc.read(PRIMARY_QUOTA_ERROR_CAP+1)
                    if len(error_raw)<=PRIMARY_QUOTA_ERROR_CAP:
                        error_json=json.loads(error_raw)
                        message=error_json.get("message") if isinstance(error_json,dict) else None
                        primary=isinstance(message,str) and (message=="API rate limit exceeded" or message.startswith("API rate limit exceeded for "))
            except Exception:
                primary=False
            finally:
                exc.close()
            if not primary:
                raise RuntimeError("GitHub request failed: "+json.dumps(detail,sort_keys=True)) from None
            now=time.time();reset_epoch=int(reset)
            reset_delay=reset_epoch+1-now;delay=reset_delay
            malformed_retry_after=response_headers.get("Retry-After") is not None and retry_after is None
            if retry_after is not None: delay=max(delay,int(retry_after))
            event={**request_identity,"http_status":403,"rate_limit_remaining":0,"reset_epoch":reset_epoch,
                "retry_after_seconds":None if retry_after is None else int(retry_after),"retry_number":retries+1,
                "observed_epoch":now,"maximum_total_wait_seconds":PRIMARY_QUOTA_MAX_WAIT,
                "maximum_retry_count":PRIMARY_QUOTA_MAX_RETRIES,"prior_requested_wait_seconds":waited}
            reason=None
            if malformed_retry_after: reason="MALFORMED_RETRY_AFTER"
            elif retries>=PRIMARY_QUOTA_MAX_RETRIES: reason="RETRY_COUNT_BOUND"
            elif not (0<reset_delay and 0<delay<=PRIMARY_QUOTA_MAX_WAIT-waited): reason="RESET_OR_TOTAL_WAIT_BOUND"
            if reason is not None:
                quota_record({**event,"state":"DECLINED","reason":reason})
                detail["quota_retry_status"]=reason
                raise RuntimeError("GitHub request failed: "+json.dumps(detail,sort_keys=True)) from None
            event["requested_wait_seconds"]=delay
            quota_record({**event,"state":"WAIT_PLANNED"})
            left=delay;chunk=0
            while left>0:
                seconds=min(PRIMARY_QUOTA_SLEEP_CHUNK,left);chunk+=1
                before=time.monotonic()
                quota_record({**event,"state":"SLEEP_REQUESTED","chunk":chunk,"seconds":seconds,"started_monotonic":before})
                time.sleep(seconds)
                quota_record({**event,"state":"SLEEP_COMPLETED","chunk":chunk,"seconds":seconds,"started_monotonic":before,"finished_monotonic":time.monotonic()})
                left-=seconds
            waited+=delay;retries+=1
            quota_record({**event,"state":"RETRYING","requested_total_wait_seconds":waited,"resumed_epoch":time.time()})
            continue
        break
    if len(raw)>2*MAX_BLOB: raise ValueError("API response exceeded fixed cap")
    result=json.loads(raw)
    if cacheable: IMMUTABLE_METADATA[path]=json.dumps(result,separators=(",",":"))
    return result


class StartupTime:
    """Private clock adapter; never monkey-patches the process-wide time module."""
    def __init__(self,clock):
        self.clock=clock
        self.requested=0.0
    def time(self):
        return self.clock.time()
    def monotonic(self):
        return self.clock.monotonic()
    def sleep(self,seconds):
        if isinstance(seconds,bool) or not isinstance(seconds,(int,float)) or not math.isfinite(seconds):
            raise RuntimeError("INVALID_STARTUP_SLEEP")
        if not (0<seconds<=PRIMARY_QUOTA_SLEEP_CHUNK):
            raise RuntimeError("STARTUP_SLEEP_CHUNK_BOUND")
        total=self.requested+seconds
        if total>STARTUP_MAX_WAIT:
            raise RuntimeError("STARTUP_AGGREGATE_WAIT_BOUND")
        self.requested=total
        self.clock.sleep(seconds)
    def remaining(self):
        return STARTUP_MAX_WAIT-self.requested

def durable_json(path,value):
    raw=(json.dumps(value,sort_keys=True,indent=2)+"\n").encode()
    with path.open("xb") as out:
        out.write(raw);out.flush();os.fsync(out.fileno())

def safe_context():
    run=os.environ.get("GITHUB_RUN_ID","")
    commit=os.environ.get("GITHUB_SHA","")
    return {
        "repository":REPO,
        "run_id":run if re.fullmatch(r"[0-9]{1,20}",run) else None,
        "run_attempt":1 if os.environ.get("GITHUB_RUN_ATTEMPT")=="1" else None,
        "workflow_commit":commit if re.fullmatch(r"[0-9a-f]{40}",commit) else None
    }

def safe_http_details(exc):
    """Whitelist only fields emitted by the unchanged api; never retain exception text."""
    if type(exc) is not RuntimeError or len(exc.args)!=1 or not isinstance(exc.args[0],str):
        return None
    message=exc.args[0]
    prefix="GitHub request failed: "
    if not message.startswith(prefix) or len(message)>2048:
        return None
    try:
        source=json.loads(message[len(prefix):])
    except Exception:
        return None
    if not isinstance(source,dict):
        return None
    status=source.get("http_status")
    if isinstance(status,bool) or not isinstance(status,int) or not 400<=status<=599:
        return None
    result={"http_status":status}
    for name in ("rate_limit_remaining","rate_limit_reset","retry_after"):
        value=source.get(name)
        result[name]=value if isinstance(value,str) and re.fullmatch(r"[0-9]{1,12}",value) else None
    reason=source.get("quota_retry_status")
    if reason in ("MALFORMED_RETRY_AFTER","RETRY_COUNT_BOUND","RESET_OR_TOTAL_WAIT_BOUND"):
        result["quota_retry_status"]=reason
    return result

def validate_pins(pins):
    assert isinstance(pins,dict) and set(pins)==set(CONTROL_NAMES)
    for name in CONTROL_NAMES:
        p=pins[name]
        assert isinstance(p,dict) and set(p)=={"git_blob_sha","bytes","sha256"}
        assert isinstance(p["git_blob_sha"],str) and re.fullmatch(r"[0-9a-f]{40}",p["git_blob_sha"])
        assert isinstance(p["sha256"],str) and re.fullmatch(r"[0-9a-f]{64}",p["sha256"])
        assert type(p["bytes"]) is int and 0<p["bytes"]<=API_RESPONSE_CAP
    assert len({pins[name]["git_blob_sha"] for name in CONTROL_NAMES})==4

def bootstrap():
    global ROOT,TOKEN,time,PRIMARY_QUOTA_MAX_WAIT
    owned_root=False
    completed=[]
    current=None
    phase="ROOT_SETUP"
    try:
        ROOT=Path(os.environ["P196_ROOT"])
        assert not ROOT.exists()
        ROOT.mkdir(parents=True,mode=0o700)
        owned_root=True
        (ROOT/"controls").mkdir(mode=0o700)
        phase="ENVIRONMENT_AND_PINS"
        assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
        assert os.environ["GITHUB_REPOSITORY"]==REPO
        context=safe_context()
        assert context["run_id"] is not None and context["workflow_commit"] is not None
        pins=json.loads(CONTROL_PINS_JSON)
        validate_pins(pins)
        assert os.environ["P196_PLAN_SHA256"]==pins["plan.json"]["sha256"]
        TOKEN=os.environ.pop("GH_TOKEN","")
        time=StartupTime(_real_time)
        phase="START_RECORD"
        durable_json(ROOT/"BOOTSTRAP_START.json",{
            "schema":"p196.root190.pinned-bootstrap-start.v1",
            "status":"STARTED_NO_CONTROL_GET_YET",
            **context,"controls":pins,
            "maximum_total_requested_wait_seconds":STARTUP_MAX_WAIT,
            "maximum_sleep_chunk_seconds":PRIMARY_QUOTA_SLEEP_CHUNK,
            "maximum_retries_per_control":PRIMARY_QUOTA_MAX_RETRIES,
            "maximum_success_response_bytes":API_RESPONSE_CAP
        })
        allowed_paths={"/git/blobs/"+pins[name]["git_blob_sha"] for name in CONTROL_NAMES}
        for name in CONTROL_NAMES:
            current=name
            p=pins[name]
            path="/git/blobs/"+p["git_blob_sha"]
            assert path in allowed_paths
            PRIMARY_QUOTA_MAX_WAIT=time.remaining()
            phase="CONTROL_GET"
            d=api(path)
            phase="CONTROL_DECODE_AND_IDENTITY"
            assert isinstance(d,dict) and d["sha"]==p["git_blob_sha"] and d["encoding"]=="base64"
            assert isinstance(d["content"],str)
            b=base64.b64decode(d["content"])
            assert len(b)==p["bytes"] and hashlib.sha256(b).hexdigest()==p["sha256"]
            assert hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()==p["git_blob_sha"]
            phase="CONTROL_WRITE"
            with (ROOT/"controls"/name).open("xb") as out:
                out.write(b);out.flush();os.fsync(out.fileno())
            completed.append(name)
        current=None
        phase="COMPLETE_RECORD"
        durable_json(ROOT/"BOOTSTRAP.json",{
            "controls":pins,"run_id":os.environ["GITHUB_RUN_ID"],
            "run_attempt":1,"workflow_commit":os.environ["GITHUB_SHA"]
        })
        return {"controls":list(completed),"requested_wait_seconds":time.requested}
    except BaseException as exc:
        failure_recorded=False
        if owned_root:
            try:
                exception_type=type(exc).__name__
                if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]{0,79}",exception_type):
                    exception_type="UnclassifiedException"
                durable_json(ROOT/"BOOTSTRAP_FAILURE.json",{
                    "schema":"p196.root190.pinned-bootstrap-failure.v1",
                    "status":"CONTROL_LOADING_FAILED_NO_LEAN",
                    **safe_context(),"phase":phase,"attempted_control":current,
                    "verified_controls":list(completed),"exception_type":exception_type,
                    "safe_http":safe_http_details(exc),
                    "requested_wait_seconds":0 if time is None else time.requested,
                    "raw_exception_text_retained":False
                })
                failure_recorded=True
            except BaseException:
                pass
        if failure_recorded:
            raise RuntimeError("Pinned bootstrap failed; safe startup/failure evidence retained.") from None
        raise RuntimeError("Pinned bootstrap failed; safe failure record could not be written.") from None

if __name__=="__main__":
    bootstrap()
