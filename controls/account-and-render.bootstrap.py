#!/usr/bin/env python3
"""Materialize exact reviewed accounting inputs, run separate tests, and retain original custody."""
from pathlib import Path, PurePosixPath
import argparse, base64, copy, hashlib, json, os, re, signal, stat
import subprocess, sys, time, types, urllib.error, urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
AUTHOR = "/root/union_lean_inputs"
CANDIDATE = {"commit":"a886cb099292dc689e0be391034f7849097bd061","tree":"1f55a392b1bd3039f04e93c9aa67a096960621c9"}
ASSEMBLY_FENCE = 25
TRANSPORT_FENCE = 27
BASE = "517b895d18591aaa1fb7730d1e016de89cc23153"
SOURCE_CUT = "0103aef8bfa7f5d153a4650076caad8e4dd0421c"
SOURCE_TREE = "1f39516095db96fee495babb636c531a8635f6f2"
DATA_PIN = {"bytes":190903,"sha256":"3a4422abe82ce0f0305f8629ce0468924c065bd53cbcd02f5a6e78f5fb94f612","git_blob":"7909f91c9bc80753743d0baa1297df4b03de2728"}
SIDECAR_CONTEXT_PIN = {"bytes":68335,"sha256":"576076cf3891d4696b072ae20c96c3f45f5e61baa9e1b8d3c7492c041c644aa5","git_blob":"89c53fec444c63fcbd08ad6499ba8fcda4202bfa"}
WORKER_PACKET = {"bytes":468386,"sha256":"fc9fe1a86dbf870a8c705160c364b4da96c5e3177164c06a8c4f539f388ad0f9","git_blob":"bdb2acb164dd269fa962aad9c3835da025e78bc7"}
WORKER_MANIFEST = {"bytes":20699,"sha256":"1a4bd531dcd76404fe3336b25fd8744af1c5ac29f5a77eb8954d70c148f1fcb9","git_blob":"4e203ba9c199a9556e58b555a7932ab155cfc985"}
WORKER_REVIEW = {"bytes":4293,"sha256":"a6ef17365d992c15eb08c93976e33a1fbc8417380e69bf3c742d0e7f3f2f6bb5","git_blob":"ef16986b8d8ca84ab0ce0de88651f99104101921"}
RUNTIME_POLICY = "OBSERVE_AND_RECHECK_IN_THIS_REVIEWED_PROCESS"
MAX_INPUT = 32 * 1024**2
MAX_INPUT_TOTAL = 320 * 1024**2
MAX_GIT_JSON = 48 * 1024**2
MAX_CUSTODY_FILES = 32768
# Existing admitted materialization maxima, not a new input or resource allowance.
MAX_MATERIALIZE_COMMANDS = 2 + 6 + 32 + (2 + 512 + 8) + 1 + 2*512 + 2*(127+55) + 1 + 256 + 2
MAX_MATERIALIZE_ENTRIES = 5*MAX_MATERIALIZE_COMMANDS + 11 + 1 + 256
CRITICAL_CAPTURE_LIMIT = 128*1024**2
CRITICAL_MANIFEST_LIMIT = 64*1024
CRITICAL_BODY_LIMIT = CRITICAL_CAPTURE_LIMIT - 4*CRITICAL_MANIFEST_LIMIT
CRITICAL_PATHS = (
    "request.json", "bootstrap-evidence/materialization-complete.json",
    "bootstrap-run/command-000/command.json", "bootstrap-run/command-000/stdout",
    "bootstrap-run/command-000/stderr", "bootstrap-run/command-000/outcome.json",
    "bootstrap-run/run-completion.json", "bootstrap-run/failure.json",
    "bootstrap-run/tooling-row-framing.json", "bootstrap-run/tooling-row-framing-failure.json",
    "outer/command.json", "outer/stdout", "outer/stderr", "outer/outcome.json",
    "output/failure-receipt.json", "output/terminal-receipt.json", "bootstrap-retain/failure.json")
CAPTURE_ROOT = None
EVIDENCE_USED = {"entries":0,"bytes":0}
START = time.monotonic()
MODE = None
SIGNAL = None
LOG = None
COMMANDS = []


def need(ok, message):
    if not ok:
        raise ValueError(message)


def stop(signum, frame):
    global SIGNAL
    if SIGNAL is None:
        SIGNAL = signum


def clock(reserve=0):
    need(time.monotonic()-START+reserve < {"prepare":1800,"run":7620,"retain":1800}[MODE],
         "Bootstrap phase deadline")
    need(SIGNAL is None,"Bootstrap cancellation requested")


def encoded(value):
    return (json.dumps(value,ensure_ascii=False,indent=2,allow_nan=False)+"\n").encode()


def parse(raw):
    def unique(items):
        result={}
        for key,value in items:
            need(key not in result,"Duplicate JSON key")
            result[key]=value
        return result
    def nonfinite(value):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw,object_pairs_hook=unique,parse_constant=nonfinite)


def pin(raw):
    gh=hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"); gh.update(raw)
    return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":gh.hexdigest()}


def triple(value):
    return {key:value[key] for key in ("bytes","sha256","git_blob")}


def descriptor(value):
    need(isinstance(value,dict) and type(value.get("bytes")) is int
         and 0<=value["bytes"]<=MAX_INPUT
         and re.fullmatch("[0-9a-f]{64}",value.get("sha256",""))
         and re.fullmatch("[0-9a-f]{40}",value.get("git_blob","")),"Invalid immutable descriptor")
    return triple(value)


def stamp(s):
    return (s.st_dev,s.st_ino,s.st_mode,s.st_uid,s.st_gid,s.st_nlink,s.st_size,s.st_mtime_ns,s.st_ctime_ns)


def real(path,directory=False):
    path=Path(path).absolute()
    for p in (path,*path.parents):
        need(not stat.S_ISLNK(p.lstat().st_mode),"Redirected ancestry")
    need(path.resolve()==path,"Noncanonical absolute path")
    if directory:
        s=path.lstat()
        need(stat.S_ISDIR(s.st_mode) and (s.st_uid==os.getuid() or
             (path==Path("/tmp") and s.st_uid==0 and bool(s.st_mode & stat.S_ISVTX))),
             "Real owned directory or exact sticky temporary parent required")
    return path


def relative(name):
    p=PurePosixPath(name)
    need(name and str(p)==name and not p.is_absolute() and "\\" not in name and "\0" not in name
         and all(x not in ("",".","..") for x in name.split("/")),"Unsafe relative path")
    return name


def read(path,limit=MAX_INPUT):
    path=real(path); before=path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid==os.getuid() and before.st_size<=limit,
         "Owned bounded regular file required")
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as f:
        need(stamp(os.fstat(f.fileno()))==stamp(before),"Opened input changed")
        raw=f.read(limit+1)
        need(len(raw)<=limit and stamp(os.fstat(f.fileno()))==stamp(before),"Input changed or exceeded limit")
    need(stamp(path.lstat())==stamp(before),"Input changed after read")
    return raw


def bound(path,expected):
    raw=read(path)
    need(pin(raw)==triple(expected),"Bound input bytes differ")
    return raw


def fresh_dir(path):
    path=Path(path).absolute(); real(path.parent,True)
    need(not path.exists() and not path.is_symlink(),"Fresh directory required")
    path.mkdir(mode=0o700)
    return real(path,True)


def write(path,raw,mode=0o600):
    path=Path(path).absolute(); real(path.parent,True)
    with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,mode),"wb") as f:
        os.fchmod(f.fileno(),mode)
        f.write(raw); f.flush(); os.fsync(f.fileno())
    need(read(path,max(len(raw),1))==raw,"Literal file readback differs")
    return {"path":str(path),**pin(raw),"filesystem_mode":mode}


def document(path,value):
    return write(path,encoded(value))


def record(name,value):
    need(LOG is not None,"Evidence root unbound")
    return document(LOG/relative(name),value)


def safe_environment():
    env={k:os.environ[k] for k in ("PATH","HOME","LANG","LC_ALL","TMPDIR","TZ") if k in os.environ}
    env.update(PYTHONDONTWRITEBYTECODE="1",PYTHONNOUSERSITE="1",GIT_OPTIONAL_LOCKS="0",
        GIT_TERMINAL_PROMPT="0",GIT_NO_LAZY_FETCH="1",GIT_CONFIG_NOSYSTEM="1",
        GIT_CONFIG_GLOBAL="/dev/null",GIT_PROTOCOL_FROM_USER="0",GIT_ALLOW_PROTOCOL="https",
        GIT_LFS_SKIP_SMUDGE="1")
    return env


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,*args,**kwargs):
        raise RuntimeError("Provider redirect rejected")


def api(method,suffix,payload=None):
    clock()
    need(suffix.startswith("/git/"),"Only Git DATA routes are allowed")
    token=os.environ.get("GH_TOKEN","")
    need(token and "\r" not in token and "\n" not in token,"Runtime credential unavailable")
    request=urllib.request.Request("https://api.github.com/repos/"+REPOSITORY+suffix,
        data=None if payload is None else encoded(payload),method=method,
        headers={"Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
                 "Content-Type":"application/json","X-GitHub-Api-Version":"2022-11-28"})
    try:
        with urllib.request.build_opener(NoRedirect()).open(request,timeout=60) as response:
            raw=response.read(MAX_GIT_JSON+1)
            need(len(raw)<=MAX_GIT_JSON,"Git response bound")
            return parse(raw)
    except urllib.error.HTTPError as error:
        raise RuntimeError("Git API status "+str(error.code)) from None


def fetch(expected):
    expected=descriptor(expected)
    value=api("GET","/git/blobs/"+expected["git_blob"])
    need(value.get("sha")==expected["git_blob"] and value.get("encoding")=="base64","Blob response differs")
    raw=base64.b64decode(value["content"].replace("\n",""),validate=True)
    need(pin(raw)==expected,"Complete immutable blob differs")
    return raw


def upload(raw,label):
    need(len(raw)<=4*1024**2,"Bounded immutable output")
    expected=pin(raw)
    made=api("POST","/git/blobs",{"encoding":"base64","content":base64.b64encode(raw).decode("ascii")})
    need(made.get("sha")==expected["git_blob"] and fetch(expected)==raw,"Full immutable output readback")
    return {"label":label,**expected,"full_remote_readback":True}


def review(raw,purpose,binding):
    value=parse(raw)
    need(value.get("status")=="PASS" and value.get("purpose")==purpose
         and value.get("reviewer_task") in ("/root","/root/prior_migration_review","/root/union_lean_inputs")
         and value["reviewer_task"]!=AUTHOR and value.get("binding")==binding,
         "Genuine independent review subject differs")
    return value


def run_process(label,argv,cwd,timeout,grace=20,environment=None,allow_failure=False,stdin_path=None):
    need(MODE!="prepare" or len(COMMANDS)<MAX_MATERIALIZE_COMMANDS,
         "Derived materialization command bound")
    clock(timeout+grace+10)
    folder=fresh_dir(LOG/("command-"+str(len(COMMANDS)).zfill(3)))
    command={"label":label,"argv":argv,"cwd":str(cwd),"timeout_seconds":timeout,
             "term_grace_seconds":grace,"kill_reap_seconds":10,
             "environment_keys_only":sorted(environment or safe_environment()),"shell":False}
    document(folder/"command.json",command)
    process=None; started=time.monotonic(); term=None; cause=None; code=None; error=None
    input_stream=None; kill_reap_attempted=False
    try:
        if stdin_path is not None:
            before=real(stdin_path).lstat()
            need(stat.S_ISREG(before.st_mode) and before.st_uid==os.getuid(),"Regular command input")
            input_stream=os.fdopen(os.open(stdin_path,os.O_RDONLY|os.O_NOFOLLOW),"rb")
            need(stamp(os.fstat(input_stream.fileno()))==stamp(before),"Command input changed")
        with (folder/"stdout").open("xb") as out,(folder/"stderr").open("xb") as err:
            process=subprocess.Popen(argv,cwd=cwd,env=environment or safe_environment(),
                stdin=input_stream if input_stream is not None else subprocess.DEVNULL,
                stdout=out,stderr=err,shell=False,start_new_session=True)
            while process.poll() is None:
                now=time.monotonic()
                if term is None and (SIGNAL is not None or now-started>=timeout):
                    cause="SIGNAL" if SIGNAL is not None else "TIMEOUT"
                    try:
                        os.killpg(process.pid,signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    term=now
                if term is not None and now-term>=grace:
                    kill_reap_attempted=True
                    try:
                        os.killpg(process.pid,signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=10)
                    break
                try:
                    process.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
            code=process.returncode
            out.flush(); err.flush(); os.fsync(out.fileno()); os.fsync(err.fileno())
    except BaseException as exception:
        error={"type":type(exception).__name__,"message":str(exception)}
    finally:
        if process is not None and process.poll() is None and not kill_reap_attempted:
            kill_reap_attempted=True
            try:
                os.killpg(process.pid,signal.SIGKILL)
                process.wait(timeout=10)
            except BaseException as exception:
                error={"type":type(exception).__name__,"message":str(exception),"earlier":error}
        if input_stream is not None:
            input_stream.close()
        if process is not None:
            code=process.returncode
        outcome={**command,"actual_returncode":code,"process_started":process is not None,
            "direct_child_reaped":process is not None and process.poll() is not None,
            "elapsed_seconds":time.monotonic()-started,"interruption":cause,"error":error,
            "pid":process.pid if process is not None else None,"kill_reap_attempted":kill_reap_attempted}
        document(folder/"outcome.json",outcome)
        COMMANDS.append(outcome)
    need(process is None or process.poll() is not None,"Direct child not reaped")
    if not allow_failure:
        need(code==0 and cause is None and error is None,"Command failed: "+label)
    return code,folder,outcome


def git(root,*args,timeout=60,allow_failure=False,network=False):
    env=safe_environment()
    if network:
        token=os.environ.get("GH_TOKEN","")
        need(token and "\n" not in token and "\r" not in token,"Git read credential unavailable")
        header="AUTHORIZATION: basic "+base64.b64encode(("x-access-token:"+token).encode()).decode()
        env.update(GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                   GIT_CONFIG_VALUE_0=header)
    argv=["git","-c","core.fsmonitor=false","-c","core.hooksPath=/dev/null",
          "-c","gc.auto=0","-c","maintenance.auto=false","-C",str(root),*args]
    code,folder,outcome=run_process("isolated-git-"+args[0],argv,root,timeout,
                                  environment=env,allow_failure=allow_failure)
    return code,read(folder/"stdout",32*1024**2)


def make_parents(path,root):
    need(path.is_relative_to(root),"Output escaped owned root")
    current=root
    for part in path.relative_to(root).parts:
        current=current/part
        if current.exists():
            real(current,True)
        else:
            fresh_dir(current)


def input_binding(request):
    return {"source_manifest":triple(request["source_manifest"]),"plan":triple(request["plan"]),
        "candidate":request["candidate"],"action":request["action"],"owner":request["owner"],
        "execution_authority":triple(request["execution_authority"]),"repository":request["repository"],
        "output":request["output"],"input_root":request["input_root"],"runtime_binding_mode":RUNTIME_POLICY,
        "required_free_bytes":request["required_free_bytes"],"output_transport":request["output_transport"]}


def activation(args):
    need(isinstance(CANDIDATE,dict) and set(CANDIDATE)=={"commit","tree"}
         and all(isinstance(CANDIDATE[k],str) and re.fullmatch("[0-9a-f]{40}",CANDIDATE[k])
                 for k in ("commit","tree")) and isinstance(DATA_PIN,dict),
         "Final exact candidate and DATA literals remain unbound")
    descriptor(DATA_PIN)
    descriptor(WORKER_REVIEW)
    need(type(ASSEMBLY_FENCE) is int and ASSEMBLY_FENCE>0
         and type(TRANSPORT_FENCE) is int and TRANSPORT_FENCE>0,
         "Fresh genuine authority fence literals remain unbound")
    raw=read(args.activation)
    need(hashlib.sha256(raw).hexdigest()==args.activation_sha256,"Activation bytes differ")
    value=parse(raw)
    need(value.get("schema")=="p196.union-accounting.hosted-activation.v1"
         and value.get("candidate")==CANDIDATE and value.get("data_manifest")==DATA_PIN,
         "Bootstrap candidate/DATA differs")
    slot=value.get("slot","")
    need(re.fullmatch("[0-9a-f]{32}",slot),"Explicit fresh runtime slot required")
    need(value.get("action")=="prepare-unapplied-map"
         and value.get("custody_ref")=="refs/heads/p196-custody/union-accounting-"+slot,
         "Explicit isolated accounting action and bounded new custody ref required")
    owner=value.get("owner")
    need(isinstance(owner,dict) and owner.get("executor")=="301" and type(owner.get("fence")) is int
         and owner["fence"]==ASSEMBLY_FENCE and type(owner.get("transport_fence")) is int
         and owner["transport_fence"]==TRANSPORT_FENCE and isinstance(owner.get("publication_owner"),str)
         and owner["publication_owner"],"Current genuine owner/fences unbound")
    for key in ("execution_authority","input_review","bootstrap_source_review"):
        descriptor(value[key])
    return raw,value,Path("/tmp/p196-union-accounting-"+slot)


def source_binding():
    return {"bootstrap_source":pin(read(__file__,128*1024)),"data_manifest":DATA_PIN,
            "worker_source_manifest":WORKER_MANIFEST,"candidate":CANDIDATE,"action":"prepare-unapplied-map"}


def public_authority(raw):
    value=parse(raw)
    bad={"session","session_token","access_token","refresh_token","authorization",
         "password","private_key","credentials","signed_url"}
    def visit(item):
        if isinstance(item,dict):
            need(not any(str(k).lower() in bad for k in item),"Credential field in public authority")
            for v in item.values():
                visit(v)
        elif isinstance(item,list):
            for v in item:
                visit(v)
    visit(value)



def focused_tests_preflight(root,manifest):
    """Run the exact twenty isolated regression methods before input execution."""
    for name in ("account_union.py","test_union_accounting.py","preserve_outputs.py",
                 "union_map_append_adapter.py","donor/maintenance_preservation_edits.py"):
        bound(root/"source"/name,manifest["files"][name])
    argv=[sys.executable,"-B",str(root/"source/test_union_accounting.py")]
    code,folder,outcome=run_process("exact-twenty-focused-regressions",argv,root/"source",
                                  60,grace=10,allow_failure=True)
    stdout=read(folder/"stdout")
    stderr=read(folder/"stderr")
    exact_footer=re.search(rb"\nRan 20 tests in [0-9]+(?:\.[0-9]+)?s\n\nOK\n\Z",stderr) is not None
    passed=(code==0 and outcome["interruption"] is None and outcome["error"] is None
            and outcome["direct_child_reaped"] is True and stdout==b"" and exact_footer)
    result={"schema":"p196.union-accounting.actual-focused-regression-tests.v1",
        "status":"PASSED_EXACT_TWENTY_FOCUSED_TESTS" if passed else "FAILED_FOCUSED_TEST_GATE",
        "candidate":CANDIDATE,"source_manifest":WORKER_MANIFEST,
        "test_source":manifest["files"]["test_union_accounting.py"],
        "required_test_methods":20,"observed_successful_methods":20 if passed else None,
        "actual_returncode":code,"command_observation":str(folder/"outcome.json"),
        "stdout":pin(stdout),"stderr":pin(stderr),"direct_child_reaped":outcome["direct_child_reaped"],
        "interruption":outcome["interruption"],"error":outcome["error"],
        "worker_invocations":0,"native_runs":0,"candidate_writes":0}
    record("focused-tests.json",result)
    need(passed,"Exact twenty focused tests did not pass")
    return result


def checkpoint_export_tests_preflight(root,manifest):
    """Run the separate sixteen synthetic checkpoint/export regressions."""
    for name in ("account_union.py","test_union_accounting.py",
                 "test_checkpoint_output_accounting.py","checkpoint_output_accounting.py",
                 "export_successful_outputs.py","union_map_append_adapter.py",
                 "donor/maintenance_preservation_edits.py","donor/maintenance_preservation_map.py"):
        bound(root/"source"/name,manifest["files"][name])
    argv=[sys.executable,"-B",str(root/"source/test_checkpoint_output_accounting.py")]
    code,folder,outcome=run_process("exact-sixteen-checkpoint-export-regressions",argv,root/"source",
                                  60,grace=10,allow_failure=True)
    stdout=read(folder/"stdout"); stderr=read(folder/"stderr")
    exact_footer=re.search(rb"\nRan 16 tests in [0-9]+(?:\.[0-9]+)?s\n\nOK\n\Z",stderr) is not None
    passed=(code==0 and outcome["interruption"] is None and outcome["error"] is None
            and outcome["direct_child_reaped"] is True and stdout==b"" and exact_footer)
    record("checkpoint-export-tests.json",{
        "schema":"p196.union-accounting.actual-checkpoint-export-tests.v1",
        "status":"PASSED_EXACT_SIXTEEN_SYNTHETIC_TESTS" if passed else "FAILED_SYNTHETIC_TEST_GATE",
        "candidate":CANDIDATE,"source_manifest":WORKER_MANIFEST,
        "test_source":manifest["files"]["test_checkpoint_output_accounting.py"],
        "required_test_methods":16,"observed_successful_methods":16 if passed else None,
        "actual_returncode":code,"command_observation":str(folder/"outcome.json"),
        "stdout":pin(stdout),"stderr":pin(stderr),"direct_child_reaped":outcome["direct_child_reaped"],
        "interruption":outcome["interruption"],"error":outcome["error"],
        "canonical_audit_invocations":0,"worker_invocations":0,"native_runs":0,"candidate_writes":0})
    need(passed,"Separate sixteen checkpoint/export tests did not pass")
    return passed


def materialize(args):
    global LOG
    actual_raw,actual,root=activation(args)
    need(not root.exists() and not root.is_symlink(),"Fresh complete runtime root required")
    approval=fetch(actual["bootstrap_source_review"])
    review(approval,"UNION_ACCOUNTING_BOOTSTRAP_SOURCE",source_binding())
    data_raw=fetch(DATA_PIN); data=parse(data_raw)
    need(data.get("schema")=="p196.union-accounting.hosted-input-data.v1"
         and data.get("candidate")==CANDIDATE,"Bound input DATA schema differs")
    authority=fetch(actual["execution_authority"]); public_authority(authority)
    input_review=fetch(actual["input_review"])
    request=copy.deepcopy(data["request_template"])
    request.update(source_manifest={"path":str(root/"source/source-manifest.json"),**WORKER_MANIFEST},
        source_review={"path":str(root/"proofs/worker-source-review.json"),**WORKER_REVIEW},
        input_review={"path":str(root/"proofs/input-review.json"),**triple(actual["input_review"])},
        execution_authority={"path":str(root/"proofs/execution-authority.json"),
                             **triple(actual["execution_authority"])},
        owner=actual["owner"],repository=str(root/"candidate"),output=str(root/"output"),
        input_root=str(root/"inputs"),interpreter=None,repository_identity=None,
        output_parent_identity=None,runtime_binding_mode=RUNTIME_POLICY,
        output_transport={"repository_full_name":REPOSITORY,"new_ref":actual["custody_ref"],
                          "outer_observation_directory":str(root/"outer"),
                          "transport_output":str(root/"transport")})
    need(request["candidate"]==CANDIDATE and request["action"]=="prepare-unapplied-map"
         and request["required_free_bytes"]>=1024**3,"Final isolated accounting request boundary")
    review(input_review,"UNION_ACCOUNTING_INPUTS",input_binding(request))
    free=os.statvfs("/tmp")
    need(free.f_bavail*free.f_frsize>=5*1024**3,"Five GiB isolated materialization capacity required")
    fresh_dir(root); LOG=fresh_dir(root/"bootstrap-evidence")
    for name in ("source","proofs","inputs","candidate"):
        fresh_dir(root/name)
    fresh_dir(root/"inputs/objects")
    write(LOG/"activation.original.json",actual_raw)
    write(LOG/"bootstrap-source.py",read(__file__,128*1024))
    write(LOG/"data-manifest.original.json",data_raw)
    write(root/"proofs/bootstrap-source-review.json",approval)
    write(root/"proofs/input-review.json",input_review)
    write(root/"proofs/execution-authority.json",authority)
    packet=parse(fetch(WORKER_PACKET))
    table={r["path"]:r for r in packet["records"]}
    need(len(table)==len(packet["records"]),"Duplicate source custody paths")
    manifest_raw=table["source-manifest.json"]["complete_utf8"].encode()
    need(pin(manifest_raw)==WORKER_MANIFEST,"Complete approved worker manifest differs")
    manifest=parse(manifest_raw)
    need(len(manifest["files"])==14,"Exact reviewed worker universe differs")
    for name,expected in manifest["files"].items():
        path=root/"source"/relative(name)
        make_parents(path.parent,root/"source")
        raw=table[name]["complete_utf8"].encode()
        need(pin(raw)==triple(expected),"Source member differs")
        write(path,raw,expected["filesystem_mode"])
    write(root/"source/source-manifest.json",manifest_raw,0o644)
    worker_review=fetch(WORKER_REVIEW)
    review(worker_review,"UNION_ACCOUNTING_SOURCE",{"source_manifest":WORKER_MANIFEST})
    write(root/"proofs/worker-source-review.json",worker_review)
    focused_tests_preflight(root,manifest)
    checkpoint_export_tests_preflight(root,manifest)
    need(1<=len(request["inputs"])<=128,"Finite input table")
    need(sum(descriptor(item["identity"])["bytes"] for item in request["inputs"].values())
         <= MAX_INPUT_TOTAL,"Finite aggregate input byte bound")
    for oid,item in request["inputs"].items():
        clock(); expected=descriptor(item["identity"])
        need(oid==expected["git_blob"] and item["file"]=="objects/"+oid+".json","Immutable input routing")
        write(root/"inputs"/item["file"],fetch(expected))
    plan=parse(bound(root/"inputs"/request["inputs"][request["plan"]["git_blob"]]["file"],request["plan"]))
    need(plan["candidate"]==CANDIDATE,"Plan candidate differs")
    request_descriptor=write(root/"request.json",encoded(request))
    record("request-binding.json",{"schema":"p196.union-accounting.deterministic-request-binding.v1",
        "status":"ACTUAL_INPUT_MATERIALIZATION_NOT_WORKER_ACCEPTANCE","activation":pin(actual_raw),
        "source":source_binding(),"request":request_descriptor,"runtime_identity_approval_invented":False,
        "runtime_policy":RUNTIME_POLICY,"input_review":triple(actual["input_review"]),"owner":actual["owner"]})

    git(root/"candidate","init","--quiet")
    git(root/"candidate","config","core.fileMode","true")
    git(root/"candidate","config","gc.auto","0")
    git(root/"candidate","config","maintenance.auto","false")
    git(root/"candidate","config","core.hooksPath","/dev/null")
    git(root/"candidate","remote","add","origin","https://github.com/"+REPOSITORY+".git")
    fetched=[]
    def fetch_commit(commit,expected_tree=None):
        need(re.fullmatch("[0-9a-f]{40}",commit),"Exact context commit required")
        if commit not in fetched:
            need(len(fetched)<32,"Finite original context count")
            git(root/"candidate","fetch","--no-tags","--no-write-fetch-head","--depth=1",
                "--no-recurse-submodules","https://github.com/"+REPOSITORY+".git",commit,
                timeout=600,network=True)
            fetched.append(commit)
        if expected_tree:
            _,got=git(root/"candidate","rev-parse",commit+"^{tree}")
            need(got.decode().strip()==expected_tree,"Actual context tree differs")
    fetch_commit(CANDIDATE["commit"],CANDIDATE["tree"])
    fetch_commit(BASE)
    fetch_commit(SOURCE_CUT,SOURCE_TREE)
    git(root/"candidate","-c","filter.lfs.required=false","-c","filter.lfs.smudge=",
        "checkout","--detach","--force",CANDIDATE["commit"],timeout=180)
    needed={}
    for part_pin in plan["parts"]:
        part=parse(bound(root/"inputs"/request["inputs"][part_pin["git_blob"]]["file"],part_pin))
        for component in part["components"]:
            for entry in component["entries"]:
                origin=entry.get("origin")
                if origin and origin["identity"]["git_blob"]!=entry["after"]["git_blob"] \
                   and entry.get("source_to_current") is None:
                    key=(origin["commit"],origin["path"],origin["identity"]["git_blob"])
                    need(key not in needed or needed[key]==origin,"Conflicting exact original tuple")
                    needed[key]=origin
    need(len(needed)<=512,"Finite selected original tuple count")
    for origin in needed.values():
        oid=origin["identity"]["git_blob"]
        code,_=git(root/"candidate","cat-file","-e",oid+"^{blob}",allow_failure=True)
        if code!=0:
            fetch_commit(origin["commit"],origin.get("tree"))
        _,body=git(root/"candidate","cat-file","blob",oid)
        need(pin(body)=={k:origin["identity"][k] for k in ("bytes","sha256","git_blob")},
             "Complete original body identity differs")
    documentation_context_observation=materialize_documentation_contexts(root,plan,request,fetch_commit)
    map_object_observation=materialize_map_preimages(root,plan,manifest)
    _,head=git(root/"candidate","rev-parse","HEAD")
    _,tree=git(root/"candidate","rev-parse","HEAD^{tree}")
    need(head.decode().strip()==CANDIDATE["commit"] and tree.decode().strip()==CANDIDATE["tree"],
         "Detached candidate changed during materialization")
    need(not (root/"candidate/.git/FETCH_HEAD").exists()
         and not (root/"candidate/.git/objects/info/alternates").exists(),"Unexpected fetch metadata/alternates")
    record("materialization-complete.json",{"status":"MATERIALIZED_REVIEWED_INPUTS_WORKER_UNEXECUTED",
        "candidate":CANDIDATE,"request":request_descriptor,"fetched_context_commits":fetched,
        "original_tuple_count":len(needed),"original_map_object_observation":map_object_observation,
        "documentation_context_observation":documentation_context_observation,
        "source_manifest":WORKER_MANIFEST,
        "input_count":len(request["inputs"]),"native_runs":0,"candidate_publication":False})
    print(json.dumps({"runtime_root":str(root),"request":request_descriptor},sort_keys=True))
    return 0



def materialize_documentation_contexts(root,plan,request,fetch_commit):
    """Make the exact strict-sidecar source objects available in this isolated checkout."""
    expected=plan["required_runtime_source_contexts"]["sidecar_prerequisites"]
    need(triple(expected)==SIDECAR_CONTEXT_PIN,"Exact sidecar context DATA differs")
    input_path=root/"inputs"/request["inputs"][expected["git_blob"]]["file"]
    data=parse(bound(input_path,expected))
    need(data.get("schema")=="p196.documentation-schema2.exact-runtime-context-prerequisites.v1"
         and data.get("context_count")==8 and data.get("selected_post_baseline_origin_count")==127
         and data.get("original_document_count")==99 and data.get("original_manifest_count")==55,
         "Fixed sidecar source selection differs")
    candidate=root/"candidate"
    sidecar_path=candidate/"docs/audit/documentation_translation_provenance.json"
    consumer_path=candidate/"tools/audit_checkpoints.py"
    archive_path=candidate/relative(data["archive"]["path"])
    bound(sidecar_path,data["sidecar"])
    bound(consumer_path,data["strict_consumer"])
    archive=bound(archive_path,data["archive"])
    contexts=data["contexts"]
    need(len(contexts)==8 and len({c["commit"] for c in contexts})==8,
         "Exact eight unique sidecar contexts required")
    context_trees={}
    for context in contexts:
        clock(90)
        commit,tree=context["commit"],context["tree"]
        need(re.fullmatch("[0-9a-f]{40}",commit)
             and re.fullmatch("[0-9a-f]{40}",tree),"Exact sidecar context identity required")
        fetch_commit(commit,tree)
        context_trees[commit]=tree

    def original(context,name,oid,declared_mode=None,declared_bytes=None,declared_sha256=None):
        clock()
        name=relative(name)
        need(context in context_trees and re.fullmatch("[0-9a-f]{40}",oid),
             "Unselected original source tuple")
        _,raw=git(candidate,"ls-tree","-z",context,"--",name)
        rows=raw.split(b"\0")
        need(len(rows)==2 and rows[1]==b"","Expected one exact source-tree leaf")
        metadata,actual_name=rows[0].split(b"\t",1)
        mode,kind,actual_oid=metadata.decode("ascii").split(" ")
        need(actual_name.decode("utf-8")==name and kind=="blob" and actual_oid==oid
             and mode in ("100644","100755"),"Exact source-tree tuple differs")
        if declared_mode is not None:
            need(mode==declared_mode,"Declared original mode differs")
        _,body=git(candidate,"cat-file","blob",oid)
        actual=pin(body)
        need(actual["git_blob"]==oid,"Complete original Git identity differs")
        if declared_bytes is not None:
            need(type(declared_bytes) is int and declared_bytes==actual["bytes"],
                 "Declared original byte length differs")
        if declared_sha256 is not None:
            need(declared_sha256==actual["sha256"],"Declared original SHA256 differs")
        return {"commit":context,"tree":context_trees[context],"path":name,
                "identity":{**actual,"mode":mode}}

    origins=[]; unique=set()
    for context in contexts:
        for row in context["selected_original_tuples"]:
            key=(context["commit"],row["source_path"],row["source_blob"])
            need(key not in unique,"Duplicate selected sidecar origin")
            unique.add(key)
            origins.append(original(context["commit"],row["source_path"],row["source_blob"],
                row["source_mode"],row.get("source_bytes"),row.get("source_sha256")))
    need(len(origins)==127,"Selected original origin count differs")
    document_context=data["original_document_context"]
    need(context_trees.get(document_context["commit"])==document_context["tree"],
         "Original document/manifest context was not materialized")
    manifests=[]; manifest_paths=set()
    for row in data["original_manifests"]:
        name=relative(row["path"])
        need(name not in manifest_paths,"Duplicate original manifest selection")
        manifest_paths.add(name)
        manifests.append(original(document_context["commit"],name,
            row["original"]["git_blob_sha1"],declared_sha256=row["original"]["sha256"]))
    need(len(manifests)==55,"Original manifest count differs")
    bound(input_path,expected)
    bound(sidecar_path,data["sidecar"])
    bound(consumer_path,data["strict_consumer"])
    need(bound(archive_path,data["archive"])==archive,"Original document archive changed")
    return record("documentation-context-materialization.json",{
        "schema":"p196.documentation-schema2.actual-isolated-source-materialization.v1",
        "status":"EXACT_SOURCE_OBJECTS_PRESENT_STRICT_CONSUMER_PENDING",
        "candidate":CANDIDATE,"prerequisites":SIDECAR_CONTEXT_PIN,
        "contexts":[{"commit":c,"tree":context_trees[c]} for c in sorted(context_trees)],
        "selected_originals":origins,"original_manifests":manifests,
        "original_document_archive":{"path":data["archive"]["path"],**pin(archive)},
        "sidecar":triple(data["sidecar"]),"strict_consumer":triple(data["strict_consumer"]),
        "actual_strict_consumer_result":None,"map_installation":None,
        "broader_checkpoint_availability":None,"canonical_R_modified":False,"native_runs":0})


def materialize_map_preimages(root,plan,manifest):
    """Supply only exact immutable original-map blobs in this isolated object store."""
    helper_path=root/"source/donor/maintenance_preservation_map.py"
    helper_raw=bound(helper_path,manifest["files"]["donor/maintenance_preservation_map.py"])
    helper=types.ModuleType("exact_original_map_scanner")
    helper.__file__=str(helper_path)
    exec(compile(helper_raw,str(helper_path),"exec"),helper.__dict__)
    map_pin=plan["source_cut"]["map"]
    raw=read(root/"candidate"/map_pin["path"],64*1024**2)
    need(pin(raw)==triple(map_pin),"Exact original map changed before object census")
    oids=set()
    for event in helper.events(raw):
        clock()
        if event[0]!="row":
            continue
        row=event[3]
        for key in ("old_blob","new_blob","blob"):
            oid=row.get(key)
            if oid is not None:
                need(isinstance(oid,str) and re.fullmatch("[0-9a-f]{40}",oid),"Invalid map object identity")
                oids.add(oid)
    need(len(oids)<=100000,"Finite original map object census")
    stdin_path=LOG/"map-object-ids.txt"
    write(stdin_path,("\n".join(sorted(oids))+"\n").encode("ascii"))
    argv=["git","-c","core.fsmonitor=false","-c","gc.auto=0","-C",str(root/"candidate"),
          "cat-file","--batch-check=%(objectname) %(objecttype) %(objectsize)"]
    code,folder,_=run_process("original-map-object-presence",argv,root/"candidate",120,
                              stdin_path=stdin_path)
    lines=read(folder/"stdout",16*1024**2).decode("ascii").splitlines()
    need(len(lines)==len(oids),"Complete original map object response required")
    missing=[]
    for oid,line in zip(sorted(oids),lines):
        values=line.split()
        need(values[0]==oid,"Original map object response ordering")
        if values==[oid,"missing"]:
            missing.append(oid)
        else:
            need(len(values)==3 and values[1]=="blob" and values[2].isdigit(),"Map object is not a blob")
    need(len(missing)<=256,"Missing-original immutable retrieval bound")
    destination=fresh_dir(LOG/"retained-map-originals")
    observations=[]; total=0
    for oid in missing:
        clock(90)
        value=api("GET","/git/blobs/"+oid)
        need(value.get("sha")==oid and value.get("encoding")=="base64","Original map blob response")
        body=base64.b64decode(value["content"].replace("\n",""),validate=True)
        actual=pin(body); total+=len(body)
        need(actual["git_blob"]==oid and len(body)<=16*1024**2 and total<=128*1024**2,
             "Original map blob identity/size bound")
        path=destination/(oid+".body")
        write(path,body)
        argv=["git","-c","gc.auto=0","-C",str(root/"candidate"),"hash-object","-w","--stdin"]
        _,written,_=run_process("install-exact-isolated-original-blob",argv,root/"candidate",60,
                                stdin_path=path)
        need(read(written/"stdout",1024).decode().strip()==oid,"Isolated original object differs")
        observations.append({"identity":actual,"retained_body":str(path),
            "source":"Authenticated original4d6 map object identity; full Git provider blob read",
            "sha256_observed_from_actual_body":True})
    return record("original-map-object-custody.json",{"schema":"p196.union-accounting.original-map-object-custody.v1",
        "map":triple(map_pin),"selected_objects":len(oids),"initial_missing_objects":len(missing),
        "new_object_bytes":total,"retained_originals":observations,"canonical_object_store_mutated":False,
        "isolated_blob_objects_only":True,"runtime_acceptance_inferred":False})


def loaded(args,mode):
    global LOG
    actual_raw,actual,root=activation(args)
    real(root,True); real(root/"bootstrap-evidence",True)
    LOG=fresh_dir(root/("bootstrap-"+mode))
    source=read(__file__,128*1024)
    need(source==bound(root/"bootstrap-evidence/bootstrap-source.py",pin(source)),"Bootstrap source changed")
    review(bound(root/"proofs/bootstrap-source-review.json",actual["bootstrap_source_review"]),
           "UNION_ACCOUNTING_BOOTSTRAP_SOURCE",source_binding())
    raw=read(root/"request.json"); request=parse(raw)
    review(bound(root/"proofs/input-review.json",actual["input_review"]),
           "UNION_ACCOUNTING_INPUTS",input_binding(request))
    need(request["candidate"]==CANDIDATE and request["owner"]==actual["owner"]
         and request["execution_authority"]["path"]==str(root/"proofs/execution-authority.json"),
         "Prepared request differs")
    bound(request["execution_authority"]["path"],request["execution_authority"])
    need(request["repository"]==str(root/"candidate") and request["output"]==str(root/"output")
         and request["input_root"]==str(root/"inputs")
         and request["output_transport"]=={"repository_full_name":REPOSITORY,
             "new_ref":actual["custody_ref"],"outer_observation_directory":str(root/"outer"),
             "transport_output":str(root/"transport")},"Actual request routes differ")
    need(parse(read(root/"bootstrap-evidence/materialization-complete.json")).get("status")
         =="MATERIALIZED_REVIEWED_INPUTS_WORKER_UNEXECUTED","Materialization did not complete")
    return actual,root,raw,request



def tooling_row_framing_preflight(root,request):
    """Authenticate every fixed tooling row before invoking the worker."""
    cache={}
    records=[]
    active=None
    def packet(expected):
        oid=expected["git_blob"]
        item=request["inputs"].get(oid)
        need(item is not None and triple(item["identity"])==triple(expected)
             and item["file"]=="objects/"+oid+".json","Tooling input descriptor differs")
        if oid not in cache:
            cache[oid]=parse(bound(root/"inputs"/relative(item["file"]),expected))
        return cache[oid]
    def row_body(selected):
        carrier=packet(selected["carrier"])
        match=re.fullmatch(r"/records/(0|[1-9][0-9]*)/complete_utf8",selected["selector"])
        need(match is not None,"Exact tooling record selector required")
        text=carrier["records"][int(match.group(1))]["complete_utf8"]
        need(isinstance(text,str),"Complete tooling UTF-8 body required")
        raw=text.encode()
        need(pin(raw)==triple(selected["identity"]),"Complete tooling raw body differs")
        value=parse(raw[:-2] if raw.endswith(b",\n") else raw)
        need(isinstance(value,dict),"One complete map owner object required")
        return raw,value
    try:
        plan=packet(request["plan"])
        tooling=packet(plan["tooling"])
        replacements=tooling["preservation"]["replacements"]
        appends=tooling["preservation"]["appends"]
        need(len(replacements)==12 and len(appends)==14,"Exact tooling framing universe differs")
        for kind,operations in (("replacement",replacements),("append",appends)):
            for index,operation in enumerate(operations):
                sides=("current_before_body","proposed_after_body") if kind=="replacement" else ("proposed_after_body",)
                for side in sides:
                    clock()
                    selected=operation[side]
                    active={"kind":kind,"operation_index":index,"path":operation["path"],
                            "side":side,"body":selected}
                    raw,value=row_body(selected)
                    field="new_path" if operation.get("collection")=="moves" else "path"
                    need(value.get(field)==operation["path"],"Tooling row selected path differs")
                    records.append({**active,"raw_identity":pin(raw),
                        "terminal_array_separator":raw.endswith(b",\n"),
                        "owner_object":True,"strict_duplicate_and_nonfinite_parser":True})
                    active=None
        need(len(records)==38
             and sum(r["side"]=="proposed_after_body" for r in records)==26,
             "Complete tooling framing census differs")
        result={"schema":"p196.union-accounting.actual-tooling-row-framing.v1",
            "status":"PASSED_READ_ONLY_RAW_ROW_FRAMING_WORKER_UNEXECUTED",
            "candidate":CANDIDATE,"plan":request["plan"],"tooling":plan["tooling"],
            "records":records,"original_before_rows":12,"proposed_after_rows":26,
            "raw_row_bytes_changed":False,"candidate_writes":0,"worker_invocations":0}
        record("tooling-row-framing.json",result)
        return result
    except BaseException as error:
        record("tooling-row-framing-failure.json",{
            "schema":"p196.union-accounting.actual-tooling-row-framing.v1",
            "status":"FAILED_READ_ONLY_RAW_ROW_FRAMING_WORKER_UNEXECUTED",
            "candidate":CANDIDATE,"plan":request["plan"],"completed_records":records,
            "active_record":active,"error_type":type(error).__name__,"error":str(error),
            "raw_row_bytes_changed":False,"candidate_writes":0,"worker_invocations":0})
        raise


def run_worker(args):
    global CAPTURE_ROOT
    actual,root,raw,request=loaded(args,"run")
    CAPTURE_ROOT=root
    tooling_row_framing_preflight(root,request)
    worker=root/"source/run_accounting.py"
    bound(worker,parse(bound(root/"source/source-manifest.json",WORKER_MANIFEST))["files"]["run_accounting.py"])
    argv=[sys.executable,"-B",str(worker),"--request",str(root/"request.json"),
          "--request-sha256",pin(raw)["sha256"]]
    code,folder,outcome=run_process("unchanged-approved-outer",argv,root/"candidate",
                                  7500,grace=80,allow_failure=True)
    record("run-completion.json",{"schema":"p196.union-accounting.bootstrap-actual-outer-command.v1",
        "status":"ACTUAL_OUTER_PROCESS_OBSERVED_NOT_ACCEPTANCE","request":pin(raw),
        "candidate":CANDIDATE,"original_outer":str(root/"outer"),"actual_outer_returncode":code,
        "command_observation":str(folder/"outcome.json"),"direct_child_reaped":outcome["direct_child_reaped"],
        "native_runs":0,"acceptance_inferred":False})
    if outcome["interruption"]=="TIMEOUT":
        return 124
    if outcome["interruption"]=="SIGNAL":
        return 128+SIGNAL
    return 1 if code is None or outcome["error"] is not None else code if code>=0 else 128-code


def all_files(root,limit=MAX_CUSTODY_FILES,total_limit=1024**3):
    root=real(root,True); queue=[root]; result=[]; count=0; total=0
    while queue:
        clock()
        directory=queue.pop(); before=stamp(directory.lstat())
        with os.scandir(directory) as entries:
            for item in entries:
                clock(); count+=1
                need(count<=limit,"Bounded entry inventory")
                path=directory/item.name; value=path.lstat()
                need(value.st_uid==os.getuid() and not stat.S_ISLNK(value.st_mode),"Unowned/redirected evidence")
                if stat.S_ISDIR(value.st_mode):
                    queue.append(path)
                else:
                    need(stat.S_ISREG(value.st_mode) and value.st_nlink==1,"Independent regular evidence")
                    total+=value.st_size
                    need(total<=total_limit,"Evidence byte bound")
                    result.append((path,stamp(value)))
        need(stamp(directory.lstat())==before,"Evidence directory changed")
    return sorted(result,key=lambda x:str(x[0])),count,total


def upload_evidence(roots):
    rows=[]; count=EVIDENCE_USED["entries"]; total=EVIDENCE_USED["bytes"]; missing=[]
    for label,root in roots:
        if not root.exists():
            missing.append(label)
            continue
        files,n,size=all_files(root)
        count+=n; total+=size
        need(count<=MAX_CUSTODY_FILES and total<=1024**3,"Combined fallback evidence bound")
        EVIDENCE_USED.update(entries=count,bytes=total)
        for path,expected in files:
            clock(); name=label+"/"+relative(path.relative_to(root).as_posix())
            need(stamp(path.lstat())==expected,"Evidence changed before upload")
            pieces=[]; sha=hashlib.sha256()
            gh=hashlib.sha1(b"blob "+str(expected[6]).encode()+b"\0"); size=0
            with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as f:
                need(stamp(os.fstat(f.fileno()))==expected,"Opened evidence changed")
                while True:
                    block=f.read(4*1024**2)
                    if not block:
                        break
                    sha.update(block); gh.update(block); size+=len(block)
                    pieces.append(upload(block,name+"#"+str(len(pieces))))
                need(stamp(os.fstat(f.fileno()))==expected,"Evidence changed while uploading")
            need(stamp(path.lstat())==expected and size==expected[6],"Evidence changed after upload")
            rows.append({"path":name,"source_path":str(path),"bytes":size,"sha256":sha.hexdigest(),
                "git_blob":gh.hexdigest(),"filesystem_mode":stat.S_IMODE(expected[2]),
                "uid":expected[3],"gid":expected[4],"mtime_ns":expected[7],
                "source_device":expected[0],"source_inode":expected[1],"pieces":pieces})
    return rows,missing


def critical_capture_directory():
    run=os.environ.get("GITHUB_RUN_ID","")
    attempt=os.environ.get("GITHUB_RUN_ATTEMPT","")
    need(re.fullmatch("[1-9][0-9]*",run) is not None and attempt=="1",
         "Exact capture run/attempt required")
    temporary=real(os.environ["RUNNER_TEMP"],True)
    expected=temporary/("p196-accounting-streams-"+run+"-"+attempt)
    selected=Path(os.environ["P196_PHASE_STREAMS"]).absolute()
    need(selected==expected,"Critical capture escaped fixed phase stream root")
    real(selected,True)
    destination=selected/"inner-command-capture"
    if not destination.exists():
        fresh_dir(destination)
    else:
        real(destination,True)
    files=destination/"files"
    if not files.exists():
        fresh_dir(files)
    else:
        real(files,True)
    return destination,files


def critical_source(root,name):
    root=real(root,True); path=root/relative(name); parent=root
    for component in PurePosixPath(name).parts[:-1]:
        parent=parent/component
        try:
            value=parent.lstat()
        except FileNotFoundError:
            return None
        need(stat.S_ISDIR(value.st_mode) and value.st_uid==os.getuid()
             and not stat.S_ISLNK(value.st_mode),"Critical source ancestry differs")
    try:
        before=path.lstat()
    except FileNotFoundError:
        return None
    need(stat.S_ISREG(before.st_mode) and before.st_uid==os.getuid()
         and before.st_nlink==1 and before.st_size<=MAX_INPUT,
         "Critical source must be bounded independent owned regular file")
    raw=read(path,MAX_INPUT)
    need(stamp(path.lstat())==stamp(before),"Critical source changed after complete read")
    return raw,stamp(before)


def capture_critical(root,stage):
    need(stage in ("run-exit","retain-entry","retain-exit"),"Exact critical capture stage")
    destination,files=critical_capture_directory()
    rows=[]; total=0; complete=True
    need(len(CRITICAL_PATHS)==17 and len(set(CRITICAL_PATHS))==17,"Fixed critical path universe")
    for index,name in enumerate(CRITICAL_PATHS):
        clock(); target=files/(str(index).zfill(2)+".body")
        try:
            observed=critical_source(root,name)
            if observed is None:
                need(not target.exists() and not target.is_symlink(),"Captured source disappeared")
                rows.append({"source":name,"status":"ABSENT","identity":None})
                continue
            raw,original_stamp=observed
            total+=len(raw)
            need(total<=CRITICAL_BODY_LIMIT,"Critical capture aggregate byte bound")
            if target.exists() or target.is_symlink():
                current=target.lstat()
                need(current.st_nlink==1 and read(target,MAX_INPUT)==raw,
                     "Earlier exact critical capture differs")
            else:
                write(target,raw)
            need(stamp((root/name).lstat())==original_stamp,
                 "Critical source changed during local custody")
            rows.append({"source":name,"status":"COMPLETE_LOCAL_READBACK",
                "identity":pin(raw),"capture_path":"files/"+target.name,
                "source_stamp":list(original_stamp)})
        except Exception as error:
            complete=False
            rows.append({"source":name,"status":"CAPTURE_ERROR","identity":None,
                         "error_type":type(error).__name__,"error":str(error)})
    manifest={"schema":"p196.union-accounting.fixed-inner-capture.v1",
        "stage":stage,"candidate":CANDIDATE,"worker_manifest":WORKER_MANIFEST,
        "source_root":str(root),"selected_paths":list(CRITICAL_PATHS),"entries":rows,
        "complete_present_files":complete,"captured_body_bytes":sum(
            row["identity"]["bytes"] for row in rows if row["identity"] is not None),
        "body_bytes_limit":CRITICAL_BODY_LIMIT,"file_bytes_limit":MAX_INPUT,
        "whole_capture_bytes_limit":CRITICAL_CAPTURE_LIMIT,
        "absent_is_not_worker_outcome":True,"worker_acceptance":False,
        "native_runs":0,"original_requests":0}
    raw=encoded(manifest)
    need(len(raw)<=CRITICAL_MANIFEST_LIMIT,"Critical capture manifest bound")
    saved=write(destination/(stage+".json"),raw)
    all_files(destination,limit=2048,total_limit=CRITICAL_CAPTURE_LIMIT)
    return {"directory":destination,"manifest":manifest,"saved":saved}


def publish_critical(capture):
    directory=capture["directory"]
    all_files(directory,limit=2048,total_limit=CRITICAL_CAPTURE_LIMIT)
    rows,missing=upload_evidence([("fixed-inner-capture",directory)])
    need(missing==[],"Fixed local capture disappeared")
    envelope={"schema":"p196.union-accounting.fixed-inner-capture-custody.v1",
        "status":"COMPLETE_REMOTE_READBACK_OF_FIXED_CAPTURE",
        "candidate":CANDIDATE,"worker_manifest":WORKER_MANIFEST,
        "local_manifest":triple(capture["saved"]),"entries":rows,
        "complete_present_files":capture["manifest"]["complete_present_files"],
        "worker_acceptance":False,"native_runs":0,"original_requests":0,
        "bulk_retention_not_required_for_this_capture":True}
    raw=encoded(envelope)
    need(len(raw)<=CRITICAL_MANIFEST_LIMIT,"Critical remote manifest bound")
    remote=upload(raw,"fixed-inner-capture-custody.json")
    receipt=encoded({"custody":remote,"local_manifest":triple(capture["saved"]),
                     "worker_acceptance":False})
    need(len(receipt)<=CRITICAL_MANIFEST_LIMIT,"Critical remote receipt bound")
    write(directory/"custody.remote.json",receipt)
    print(json.dumps({"critical_capture":remote,"worker_acceptance":False},sort_keys=True),flush=True)
    return remote


def direct_owners(root):
    manifest=root/"output/owner-selection-proposed/manifest.json"
    if not manifest.exists():
        return {"status":"OWNER_EXPORT_ABSENT","acceptance_inferred":False}
    raw=read(manifest); data=parse(raw)
    need(data.get("schema")=="p196.union-accounting.actual-owner-selection.v1"
         and data.get("map_state")=="PROPOSED_UNAPPLIED" and data.get("selected_count")==251,
         "Actual owner export envelope differs")
    records=[{"path":"owner-selection-proposed/manifest.json","identity":pin(raw),"complete_utf8":raw.decode()}]
    seen=set()
    for entry in data["entries"]:
        for owner in entry["owners"]:
            desc=owner["complete_row"]; name=relative(desc["file"])
            need(name.startswith("owner-selection-proposed/rows/") and name not in seen,
                 "Owner row escaped or duplicated")
            seen.add(name)
            body=bound(root/"output"/name,desc["identity"])
            records.append({"path":name,"identity":pin(body),"complete_utf8":body.decode()})
    need(len(records)<=3*251+1,"Finite owner row count")
    parts=[]; group=[]
    for item in records:
        if group and len(encoded({"records":group+[item]}))>1024**2:
            parts.append(upload(encoded({"schema":"p196.union-accounting.actual-owner-export-part.v1",
                                         "records":group}),"owner-export/part-"+str(len(parts))))
            group=[]
        group.append(item)
    if group:
        parts.append(upload(encoded({"schema":"p196.union-accounting.actual-owner-export-part.v1",
                                     "records":group}),"owner-export/part-"+str(len(parts))))
    envelope={"schema":"p196.union-accounting.actual-owner-export-custody.v1","candidate":CANDIDATE,
        "request":pin(read(root/"request.json")),"original_manifest":pin(raw),
        "map_state":"PROPOSED_UNAPPLIED","records":len(records),"parts":parts,
        "status":data["status"],"sidecar_acceptance":False,"publication_performed":False}
    return upload(encoded(envelope),"owner-export/manifest.json")


def retain(args):
    global LOG,CAPTURE_ROOT
    actual_raw,actual,root=activation(args)
    real(root,True); LOG=fresh_dir(root/"bootstrap-retain")
    review(bound(root/"proofs/bootstrap-source-review.json",actual["bootstrap_source_review"]),
           "UNION_ACCOUNTING_BOOTSTRAP_SOURCE",source_binding())
    CAPTURE_ROOT=root
    capture=capture_critical(root,"retain-entry")
    critical_remote=publish_critical(capture)
    need(capture["manifest"]["complete_present_files"],"Incomplete fixed inner capture")
    request_path=root/"request.json"; code=None; transport_error=None; direct=None
    verified_custody=None
    if request_path.exists() and (root/"outer/outcome.json").exists():
        raw=read(request_path); request=parse(raw)
        review(bound(root/"proofs/input-review.json",actual["input_review"]),
               "UNION_ACCOUNTING_INPUTS",input_binding(request))
        joined=fresh_dir(root/"outer/bootstrap-originals")
        for name in ("bootstrap-evidence","bootstrap-run","proofs"):
            source=root/name
            if not source.exists():
                continue
            destination=fresh_dir(joined/name)
            entry_limit=MAX_MATERIALIZE_ENTRIES if name=="bootstrap-evidence" else 2048
            files,_,_=all_files(source,limit=entry_limit,total_limit=128*1024**2)
            for path,original_stamp in files:
                target=destination/path.relative_to(source)
                make_parents(target.parent,destination)
                body=read(path,32*1024**2)
                need(stamp(path.lstat())==original_stamp,"Original changed before custody copy")
                write(target,body,stat.S_IMODE(original_stamp[2]))
        transport=root/"source/preserve_outputs.py"
        bound(transport,parse(bound(root/"source/source-manifest.json",WORKER_MANIFEST))["files"]["preserve_outputs.py"])
        env=safe_environment(); env["GH_TOKEN"]=os.environ.get("GH_TOKEN","")
        argv=[sys.executable,"-B",str(transport),"--request",str(request_path),
              "--request-sha256",pin(raw)["sha256"]]
        code,_,outcome=run_process("unchanged-output-transport",argv,root,1220,grace=20,
                                  environment=env,allow_failure=True)
        transport_error=outcome["error"]
        if code==0:
            direct=direct_owners(root)
        terminal_path=root/"transport/terminal-receipt.json"
        if terminal_path.exists():
            terminal_raw=read(terminal_path)
            observed=parse(terminal_raw)
            capsule=observed.get("capsule",{})
            if (observed.get("status")=="EXACT_OUTPUT_CUSTODY_PRESERVED"
                and observed.get("reference")==actual["custody_ref"]
                and re.fullmatch("[0-9a-f]{40}",observed.get("data_commit",""))
                and re.fullmatch("[0-9a-f]{40}",observed.get("tree",""))
                and observed.get("original_files_deleted")==0 and observed.get("candidate_mutations")==0
                and capsule.get("candidate")==CANDIDATE and capsule.get("original_request")==pin(raw)
                and capsule.get("full_expanded_crc_readback") is True
                and capsule.get("full_remote_chunk_readback") is True):
                verified_custody={"terminal":pin(terminal_raw),"data_commit":observed["data_commit"],
                    "tree":observed["tree"],"reference":observed["reference"],
                    "successful_output_export_status":observed.get("successful_output_export_status"),
                    "worker_or_candidate_acceptance_inferred":False}

    if code==0 or verified_custody is not None:
        # The verified ZIP is already retained through the unchanged chunked transport.
        # Publish only small original transport receipts, never duplicate the ZIP bytes.
        receipts=fresh_dir(LOG/"transport-receipts")
        for path in sorted((root/"transport").iterdir()):
            if path.name.endswith(".json"):
                write(receipts/path.name,read(path))
        rows,missing=upload_evidence([("transport-receipts",receipts)])
    else:
        # An early failure never receives an invented worker or outer receipt.
        rows,missing=upload_evidence([
            ("bootstrap",root/"bootstrap-evidence"),("bootstrap-run",root/"bootstrap-run"),
            ("proofs",root/"proofs"),("worker",root/"output"),("outer",root/"outer")])
    envelope={"schema":"p196.union-accounting.bootstrap-original-custody.v1","candidate":CANDIDATE,
        "activation":pin(actual_raw),"transport_returncode":code,"transport_error":transport_error,
        "owner_export":direct,"entries":rows,"missing_roots":missing,"originals_deleted":0,
        "independent_fixed_inner_capture":critical_remote,
        "verified_original_capsule":verified_custody,
        "source_acceptance_inferred":False,"old_R_or_stage_outcomes_recreated":False}
    record("output-custody.json",envelope)
    remote=upload(encoded(envelope),"bootstrap-custody.json")
    record("output-custody.remote.json",remote)
    print(json.dumps({"custody":remote,"owner_export":direct,"transport_returncode":code},sort_keys=True))
    return 0 if code==0 else 1


def main():
    global MODE,LOG
    signal.signal(signal.SIGTERM,stop); signal.signal(signal.SIGINT,stop)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--mode",choices=("prepare","run","retain"),required=True)
    p.add_argument("--activation",required=True)
    p.add_argument("--activation-sha256",required=True)
    a=p.parse_args(); MODE=a.mode
    try:
        result={"prepare":materialize,"run":run_worker,"retain":retain}[a.mode](a)
    except BaseException as error:
        if LOG is not None:
            try:
                record("failure.json",{"schema":"p196.union-accounting.bootstrap-failure.v1",
                    "mode":MODE,"error_type":type(error).__name__,"error":str(error),"signal":SIGNAL,
                    "commands":COMMANDS,"worker_acceptance":False,"old_R_acceptance":False,
                    "originals_deleted":0})
            except BaseException:
                pass
        print("Accounting bootstrap failed: "+type(error).__name__+": "+str(error),file=sys.stderr)
        result=128+SIGNAL if SIGNAL is not None else 1
    if CAPTURE_ROOT is not None:
        try:
            captured=capture_critical(CAPTURE_ROOT,a.mode+"-exit")
            need(captured["manifest"]["complete_present_files"],"Incomplete fixed exit capture")
        except BaseException as error:
            print("Fixed inner capture failed: "+type(error).__name__+": "+str(error),file=sys.stderr)
            if result==0:
                result=1
    return result


if __name__=="__main__":
    raise SystemExit(main())
