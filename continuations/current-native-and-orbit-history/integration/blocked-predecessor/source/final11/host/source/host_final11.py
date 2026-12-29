#!/usr/bin/env python3
"""Hosted fixed-input final11 materialization, invocation and separate output custody."""
from pathlib import Path, PurePosixPath
import argparse, ast, base64, copy, datetime as dt, hashlib, io, json, os, re, shutil, tarfile
import signal, stat, subprocess, sys, time, types, urllib.error, urllib.request, zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
AUTHOR = "/root/portable_final_gate_context"
START = time.monotonic()
MODE = None
SIGNAL = None
LOG = None
COMMANDS = []
ACTIVE = ACTIVE_ORIGIN = None
OBSERVED_CHILDREN = {}
CORE = {"bytes":194131,"sha256":"717a9e051d32efa694624d53230c1ad8dcc8b9f4f6ddebf4084a0a1c05868ef0","git_blob":"e5550b6ee097fa25d31349ba7688a085bcc5fd85"}
PLAN = {"bytes":216585,"sha256":"da5fd1e7daab668a666fec1d574d4dd69c7734f52f773f0cee6dc4cabff34343","git_blob":"5ddc1eb2c6fdee433211346ddf267fc8be9deffe"}
PHASE_RUNNER = {"bytes":15646,"sha256":"f15a65ac32846a44d4f92473b71b5e45df252990376da00ab9462e08ffebe429","git_blob":"97178672b32b88ac5ccc8b5c1aa600fdd5b7b4a4"}
NATIVE_EXTERNAL_ROLES = ["packaging_request","packaging_execution","packaging_original_inputs","packaging_outer_original","packaging_phase_original","packaging_phase_log","packaging_process_custody","baseline_projection_result","input_review"]
MAINTENANCE_HELPER = {"bytes":7144,"sha256":"48906091fd57381e8d158e76641cfaa7d3c2c4806176dc9cef55fc2181d3bcd9","git_blob":"d5b3d27c4252e803bd459aa8c4debef2a9d80cb7"}
MAP_SCANNER = {"bytes":8467,"sha256":"eee502c4cb51ce88b97e87c781d936eab0509e9acd3e02f0a195603589678c09","git_blob":"734b84c71a6531985d06bf8f00809f8f05648754"}
ASSEMBLY_TASK = "p196-final-physical-migration-union-assembly-20261225"
TRANSPORT_TASK = "p196-final-immutable-base-transport-closure-20261225"
MEASURED = ["python","git","timeout","expected_git_index","expected_logical_refs"]

def need(ok, message):
    if not ok:
        raise ValueError(message)


def stop(signum, frame):
    global SIGNAL
    if SIGNAL is None:
        SIGNAL = signum


def clock(reserve=0):
    need(time.monotonic()-START+reserve < {"prepare":1800,"checkpoint":3600,"run":9000,"retain":1800}[MODE],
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
         and 0<=value["bytes"]<=16*1024**2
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


def read(path,limit=16*1024**2):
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
            raw=response.read(24*1024**2+1)
            need(len(raw)<=24*1024**2,"Git response bound")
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
    global ACTIVE, ACTIVE_ORIGIN, OBSERVED_CHILDREN
    need(ACTIVE is None, "Concurrent child rejected")
    OBSERVED_CHILDREN = {}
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
            ACTIVE = process
            ACTIVE_ORIGIN = proc_state(process.pid)
            while process.poll() is None:
                observe_descendants()
                need((folder/"stdout").stat().st_size <= 64*1024**2
                     and (folder/"stderr").stat().st_size <= 64*1024**2, "Outer stream cap")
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
        try:
            observe_descendants()
            if ACTIVE is not None and (ACTIVE.poll() is None or living_owned()):
                cleaned = terminate_owned()
                error = {"type":"IncompleteOwnedDescendants", "cleanup":cleaned, "earlier":error}
        except BaseException as cleanup_error:
            error = {"type":type(cleanup_error).__name__, "message":str(cleanup_error), "earlier":error}
        ACTIVE = ACTIVE_ORIGIN = None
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


def proc_state(pid):
    try:
        fields = (Path("/proc") / str(pid) / "stat").read_text().rsplit(") ", 1)[1].split()
        return {"pid": pid, "state": fields[0], "ppid": int(fields[1]),
                "session": int(fields[3]), "start_ticks": int(fields[19])}
    except (OSError, ValueError, IndexError):
        return None

def observe_descendants():
    if ACTIVE is None:
        return
    entries = []
    with os.scandir("/proc") as iterator:
        for entry in iterator:
            if entry.name.isdigit():
                need(len(entries) < 32768, "Process observation bound exceeded")
                row = proc_state(int(entry.name))
                if row:
                    entries.append(row)
    current_root = proc_state(ACTIVE.pid)
    known = set()
    if ACTIVE_ORIGIN and current_root and current_root["start_ticks"] == ACTIVE_ORIGIN["start_ticks"]:
        known.add(ACTIVE.pid)
    for pid, row in OBSERVED_CHILDREN.items():
        current = proc_state(pid)
        if current and current["start_ticks"] == row["start_ticks"]:
            known.add(pid)
    changed = True
    while changed:
        changed = False
        for row in entries:
            if row["ppid"] in known and row["pid"] not in known:
                need(len(known) < 1024, "Owned descendant bound exceeded")
                known.add(row["pid"])
                OBSERVED_CHILDREN[row["pid"]] = row
                changed = True

def living_owned():
    result = []
    for pid, row in OBSERVED_CHILDREN.items():
        current = proc_state(pid)
        if current and current["start_ticks"] == row["start_ticks"] and current["state"] != "Z":
            result.append(pid)
    return result

def terminate_owned():
    actions = []
    for signum in (signal.SIGTERM, signal.SIGKILL):
        try:
            observe_descendants()
        except Exception as error:
            actions.append({"observation_error": type(error).__name__})
        for pid in living_owned():
            row = OBSERVED_CHILDREN[pid]
            current = proc_state(pid)
            if current and current["start_ticks"] == row["start_ticks"]:
                try:
                    os.kill(pid, signum)
                    actions.append({"pid": pid, "start_ticks": row["start_ticks"],
                                    "signal": int(signum)})
                except ProcessLookupError:
                    pass
        if ACTIVE is not None and ACTIVE.poll() is None:
            try:
                os.killpg(ACTIVE.pid, signum)
            except ProcessLookupError:
                pass
        deadline = time.monotonic() + 10
        while time.monotonic() < deadline:
            if (ACTIVE is None or ACTIVE.poll() is not None) and not living_owned():
                break
            time.sleep(0.05)
    need((ACTIVE is None or ACTIVE.poll() is not None) and not living_owned(),
         "Owned process remains after bounded TERM/KILL cleanup")
    return actions


def utc_now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def timestamp(value):
    need(isinstance(value,str),"Timestamp must be explicit")
    result=dt.datetime.fromisoformat(value.replace("Z","+00:00"))
    need(result.tzinfo is not None,"Timezone-qualified timestamp required")
    return result


def complete(value,label="input"):
    if isinstance(value,dict):
        for key,child in value.items():
            complete(child,label+"."+str(key))
    elif isinstance(value,list):
        for index,child in enumerate(value):
            complete(child,label+"."+str(index))
    else:
        need(value is not None and value!="","Unbound selector: "+label)
        if isinstance(value,str):
            need(("$"+"{") not in value and "__ACTUAL" not in value,"Unbound placeholder: "+label)


def large_descriptor(value):
    need(isinstance(value,dict) and type(value.get("bytes")) is int
         and 0<=value["bytes"]<=512*1024**2
         and re.fullmatch("[0-9a-f]{64}",value.get("sha256",""))
         and re.fullmatch("[0-9a-f]{40}",value.get("git_blob","")),"Invalid full-body descriptor")
    return triple(value)


def file_identity(path,limit=512*1024**2,system_executable=False):
    path=real(path); initial=path.lstat()
    need(stat.S_ISREG(initial.st_mode) and (initial.st_nlink==1 or system_executable) and initial.st_size<=limit
         and (initial.st_uid==os.getuid() or (system_executable and initial.st_uid==0)),
         "Unredirected bounded owned file required")
    sha=hashlib.sha256(); gh=hashlib.sha1(b"blob "+str(initial.st_size).encode()+b"\0"); count=0
    with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as source:
        need(stamp(os.fstat(source.fileno()))==stamp(initial),"Opened file changed")
        while True:
            clock()
            block=source.read(1024**2)
            if not block:
                break
            count+=len(block); sha.update(block); gh.update(block)
            need(count<=limit,"Read byte bound")
        need(stamp(os.fstat(source.fileno()))==stamp(initial),"Input changed during read")
    need(stamp(path.lstat())==stamp(initial) and count==initial.st_size,"Input changed after read")
    return {"bytes":count,"sha256":sha.hexdigest(),"git_blob":gh.hexdigest()}


def exact_local(item,limit=512*1024**2):
    need(isinstance(item,dict) and set(item)=={"path","bytes","sha256","git_blob"},
         "Exact external descriptor required")
    need(file_identity(item["path"],limit)==large_descriptor(item),"External full body differs")
    return Path(item["path"])


def get_absent_ref(ref):
    need(re.fullmatch(r"refs/heads/p196-custody/final11-[0-9a-f]{32}",ref),"Only the fixed DATA ref is permitted")
    try:
        api("GET","/git/ref/"+ref[5:])
    except RuntimeError as error:
        if str(error)=="Git API status 404":
            return True
        raise
    raise ValueError("Custody ref already exists; overwrite is forbidden")


def receive_body(path,item):
    expected=large_descriptor(item)
    parts=item.get("parts")
    if parts is None:
        need(expected["bytes"]<=16*1024**2,"Large immutable bodies require exact ordered Git parts")
        return write(path,fetch(expected))
    need(isinstance(parts,list) and 1<=len(parts)<=128,"Ordered immutable part bound")
    offset=0
    for part in parts:
        need(set(part)=={"offset","bytes","sha256","git_blob"} and part["offset"]==offset,
             "Part offsets are not contiguous")
        descriptor(part); need(part["bytes"]<=4*1024**2,"Immutable part size bound")
        offset+=part["bytes"]
    need(offset==expected["bytes"],"Complete part length differs")
    real(path.parent,True)
    with os.fdopen(os.open(path,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600),"wb") as output:
        for part in parts:
            clock(65)
            output.write(fetch(part))
        output.flush(); os.fsync(output.fileno())
    need(file_identity(path)==expected,"Reassembled full immutable body differs")
    return {"path":str(path),**expected,"filesystem_mode":0o600}


def path_table(manifest,root):
    rows=manifest["files"]
    need(isinstance(rows,list) and 1<=len(rows)<=192,"Finite exact input table required")
    by_path={}; logical=0
    forbidden={"source/final_eleven.py","source/plan.json","source/run_phase.py",
               "source/maintenance_preservation_map.py","source/host_final11.py","source/run_maintenance.py",
               "proofs/root-seed.json","proofs/materialization.json","proofs/controller-observation.json",
               "proofs/hosted-source-review.json"}
    for row in rows:
        need(set(row) in ({"path","bytes","sha256","git_blob"},
                         {"path","bytes","sha256","git_blob","parts"}),"Unexpected materialization fields")
        name=relative(row["path"])
        need(name.split("/")[0] in ("proofs","inputs") and len(name.split("/"))>=2
             and name not in forbidden and str(root/name) not in by_path,"Input aliases overlap fixed controls")
        large_descriptor(row); logical+=row["bytes"]
        need(logical<=768*1024**2,"Complete original-input materialization bound")
        by_path[str(root/name)]=row
    return by_path


def fixed_context(args,network):
    seed_path=real(args.seed)
    seed_raw=read(seed_path)
    need(pin(seed_raw)["sha256"]==args.seed_sha256,"Actual Root seed bytes differ")
    seed=parse(seed_raw)
    complete(seed)
    need(seed.get("schema")=="p196.final11.root-seed-authorization.v1"
         and seed.get("status")=="AUTHORIZED_FIXED_SEED_AND_RUNTIME_MEASUREMENT"
         and seed.get("purpose")=="FINAL11_BIND_AND_EXECUTE"
         and seed.get("reviewer_task")=="/root","Genuine Root seed required")
    authority=seed["authority"]; binding=seed["binding"]; hosted=seed["hosted"]
    need(type(authority["executor"]) is int and authority["executor"]>0
         and authority["assembly_task"]["id"]==ASSEMBLY_TASK
         and authority["transport_task"]["id"]==TRANSPORT_TASK
         and all(type(authority[key]["fence"]) is int and authority[key]["fence"]>0
                 for key in ("assembly_task","transport_task")),"Actual current Root authority is incomplete")
    need(all(seed[key] is False for key in ("native_execution_authorized",
         "original_endpoint_acquisition_authorized","canonical_mutation_authorized")),
         "Seed scope cannot authorize native/original/canonical work")
    self_raw=read(__file__,192*1024); self_pin=pin(self_raw)
    need(binding["controller"]==CORE and binding["plan"]==PLAN
         and binding["runtime_binder"]==self_pin and binding["measured_request_fields"]==MEASURED
         and binding["invocation_timeout_seconds"]==8600,"Fixed reviewed core/binder boundary differs")
    need(set(hosted)=={"slot","branch","custody_ref","workflow","materialization",
         "companion_source_review","runtime_parent"},"Unexpected hosted authority fields")
    slot=hosted["slot"]
    need(re.fullmatch("[0-9a-f]{32}",slot)
         and hosted["branch"]=="p196-maintenance/final11-"+slot
         and hosted["custody_ref"]=="refs/heads/p196-custody/final11-"+slot
         and hosted["runtime_parent"]=="/tmp","Exact isolated branch/runtime/DATA routes required")
    root=Path("/tmp")/("p196-final11-"+slot)
    request=binding["static_request"]
    need(request["owner"]==authority["executor"]
         and request["fence"]==authority["assembly_task"]["fence"]
         and request["execution_task"]==ASSEMBLY_TASK
         and request["schema"]=="p196.final11.current-root-request.v2"
         and request["action"]=="CHECK_UNCHANGED_CANDIDATE_ELEVEN_GATES"
         and request["repository"]==str(root/"candidate")
         and request["evidence_directory"]==str(root/"gate-evidence"/request["operation_id"])
         and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,95}",request["operation_id"])
         and request["minimum_caller_remaining_seconds"]>=8600
         and request["phase_runner"]=={"path":str(root/"source/run_phase.py"),**PHASE_RUNNER}
         and request["maintenance_helper"]=={"path":str(root/"source/run_maintenance.py"),**MAINTENANCE_HELPER}
         and not (set(request)&set(MEASURED)),"Root static request path/authority boundary differs")
    current=dt.datetime.now(dt.timezone.utc)
    need(timestamp(seed["issued_at"])<=current and timestamp(seed["issued_at"])<timestamp(seed["not_after"]),
         "Root seed authorization window is malformed")
    if MODE!="retain":
        need(current<=timestamp(seed["not_after"]), "Root execution authorization has expired")
    if MODE=="prepare":
        need((timestamp(seed["not_after"])-current).total_seconds()>=14600,
             "Authorization window cannot cover materialization, checkpoint setup and unchanged8600 execution")
    if MODE=="run":
        need((timestamp(seed["not_after"])-current).total_seconds()>=8600,
             "Authorization window cannot cover unchanged execution")
    observation_path=seed_path.parent/"controller-observation.json"
    observation_raw=read(observation_path); observation=parse(observation_raw)
    need(observation["schema"]=="p196.final11.actual-isolated-controller-observation.v1"
         and observation["repository"]==REPOSITORY
         and observation["ref"]=="refs/heads/"+hosted["branch"]
         and observation["event"]=="push" and observation["run_attempt"]==1
         and observation["source"]==self_pin and observation["seed"]==pin(seed_raw)
         and observation["workflow"]==hosted["workflow"]
         and observation["materialization"]==hosted["materialization"],
         "Actual isolated controller observation does not bind the genuine seed")
    need(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY
         and os.environ.get("GITHUB_REF")==observation["ref"]
         and os.environ.get("GITHUB_SHA")==observation["commit"]
         and os.environ.get("GITHUB_RUN_ID")==str(observation["run_id"])
         and os.environ.get("GITHUB_RUN_ATTEMPT")=="1"
         and os.environ.get("GITHUB_EVENT_NAME")=="push","Actual workflow provider identity differs")
    material_raw=bound(seed_path.parent/"materialization.json",hosted["materialization"])
    manifest=parse(material_raw); complete(manifest)
    need(manifest["schema"]=="p196.final11.hosted-materialization-inputs.v1"
         and manifest["candidate"]==request["candidate"]
         and manifest["source_review"]==binding["source_review"]
         and manifest["authority_evidence"]==seed["authority_evidence"]
         and set(manifest)=={"schema","candidate","source_review","authority_evidence",
             "context_roots","migration_map","checkpoint_setup","files","required_free_bytes","source_review_path"},
         "Materialization manifest and Root static request differ")
    need(type(manifest["required_free_bytes"]) is int
         and manifest["required_free_bytes"]>=6*1024**3,"Unchanged isolated materialization floor required")
    if network:
        approval_raw=bound(seed_path.parent/"hosted-source-review.json",hosted["companion_source_review"])
    else:
        approval_raw=bound(root/"proofs/hosted-source-review.json",hosted["companion_source_review"])
    approval=parse(approval_raw)
    subject={"companion":self_pin,"controller":CORE,"plan":PLAN,"phase_runner":PHASE_RUNNER,
             "map_scanner":MAP_SCANNER,"workflow":hosted["workflow"],
             "checkpoint_contract":CHECKPOINT_CONTRACT,"checkpoint_sources":CHECKPOINT_SOURCES,
             "maintenance_helper":MAINTENANCE_HELPER}
    need(approval.get("schema")=="p196.final11.hosted-companion-source-review.v1"
         and approval.get("status")=="PASS" and approval.get("purpose")=="SOURCE_CONTROL"
         and approval.get("reviewer_task")=="/root" and approval.get("binding")==subject
         and approval.get("actual_complete_source_read") is True
         and approval.get("actual_execution_accepted") is False,
         "Exact independent Root hosted-source review required")
    need(isinstance(approval.get("evidence"),list) and 0<len(approval["evidence"])<=32,
         "Hosted source review evidence is incomplete")
    table=path_table(manifest,root)
    need(manifest["source_review_path"]==str(root/"proofs/core-source-review.json")
         and table[manifest["source_review_path"]] and
         triple(table[manifest["source_review_path"]])==binding["source_review"],
         "Genuine core source review is not an exact materialization input")
    return {"seed":seed,"seed_raw":seed_raw,"seed_pin":pin(seed_raw),"root":root,
            "manifest":manifest,"manifest_raw":material_raw,"input_paths":table,
            "companion_review_raw":approval_raw,"companion_review":approval,
            "self_raw":self_raw,"self_pin":self_pin,
            "observation_raw":observation_raw,"observation":observation}

def require_fresh_native_scope(expected):
    need(isinstance(expected, dict)
         and expected.get("route") == "FRESH_CURRENT_CANONICAL_FULL_WITH_RETAINED_R3_LITERAL_AUDITS"
         and expected.get("required_mode") == "full-evidence",
         "Exact current fresh FULL admission route required")
    for key in ("baseline_commit", "baseline_tree"):
        need(isinstance(expected.get(key), str)
             and re.fullmatch(r"[0-9a-f]{40}", expected[key]),
             "Final FULL source remains unbound: " + key)
    limits = {"tracked_files": 65536, "native_inputs": 16384,
              "mathematical_inputs": 16384, "registry_fragments": 2048,
              "active_modules": 8192, "registered_projects": 2048,
              "registered_endpoints": 65536}
    counts = expected.get("source_counts")
    need(isinstance(counts, dict) and set(counts) == set(limits)
         and all(type(counts[key]) is int and 0 < counts[key] <= limit
                 for key, limit in limits.items()),
         "Seven exact final census counts remain unbound or exceed the reviewed FULL limits")
    for key in ("source_binding", "full_producer_manifest", "full_producer_contract",
                "packager_source_reference", "packager_source_manifest_reference",
                "packager_runtime_contract"):
        item = expected.get(key)
        need(isinstance(item, dict) and set(item) == {"bytes", "sha256", "git_blob"}
             and type(item.get("bytes")) is int and item["bytes"] > 0
             and isinstance(item.get("sha256"), str)
             and re.fullmatch(r"[0-9a-f]{64}", item["sha256"])
             and isinstance(item.get("git_blob"), str)
             and re.fullmatch(r"[0-9a-f]{40}", item["git_blob"]),
             "Exact reviewed final source identity remains unbound: " + key)
    need(expected.get("baseline_path") == "docs/audit/history/full_current_canonical.tar"
         and expected.get("full_optional_original_roles") == ["progress-restored-kernel-replay-ok.json"]
         and len(expected["full_original_roles"]) == len(set(expected["full_original_roles"])) == 68
         and expected.get("original_copy_alias_count") == 95
         and expected.get("original_copy_alias_maximum") == 96
         and expected.get("full_execution_mode") == "same-policy-build-progress"
         and expected.get("inherited_replay_credit") == 0
         and expected.get("historical_0103_or_delta_acceptance_transferred") is False,
         "Fresh FULL role, cache-credit or historical-acceptance boundary differs")
    retained = expected["retained_literal_audits"]
    need(retained.get("mode") == "RETAINED_EXACT_R3_LITERAL_AUDITS_WITH_ZERO_NEW_REPLAY_CREDIT"
         and len(retained["records"]) == 17 and len(retained["files"]) == 14
         and len(retained["dependency_imports"]) == 5
         and retained["argument_counts"] == [60, 74, 79]
         and retained["new_native_executions"] == retained["inherited_replay_credit"] == 0,
         "Separate exact retained R3 literal scope differs")
    need(expected["fresh_literal_phases"] == [
         "fresh-incoming-full-type-audit", "fresh-twelve-full-type-audit",
         "fresh-fourteen-full-type-audit", "one-low-full-type-audit",
         "full22-full-type-audit"], "All five current fresh literal audits are mandatory")
    return counts

def native_role_bindings(packaging_request, expected):
    require_fresh_native_scope(expected)
    need(packaging_request.get("schema") == "p196.native-evidence-packaging.request.v1"
         and set(packaging_request) == {"schema", "binding", "source_review", "input_review"},
         "Complete reviewed packaging request required")
    b = packaging_request["binding"]
    need(b.get("action") == "PACKAGE_ADMITTED_FRESH_CANONICAL_FULL"
         and b.get("scope") == "FRESH_ISOLATED_CANDIDATE_ONLY"
         and triple(b["helper_source"]) == expected["packager_source_reference"]
         and b.get("extension") is None
         and b.get("candidate_commit") == expected["baseline_commit"]
         and b.get("candidate_tree") == expected["baseline_tree"],
         "Exact current all-module packager source/candidate differs")
    full = b["full"]
    need(full["source_commit"] == expected["baseline_commit"]
         and full["source_tree"] == expected["baseline_tree"]
         and full["producer_manifest"] == expected["full_producer_manifest"]
         and full["producer_contract"] == expected["full_producer_contract"]
         and triple(full["source_binding"]) == expected["source_binding"],
         "Final fresh FULL source/control/census selectors differ")
    ci = full["ci"]
    need(type(full["run_id"]) is int and full["run_id"] > 0
         and type(full["attempt"]) is int and full["attempt"] == ci["attempt"] == 1
         and ci["run_id"] == full["run_id"] and ci["mode"] == "full"
         and ci["conclusion"] == ci["job_conclusion"] == "success",
         "Genuine successful first-attempt FULL provider selectors required")
    optional_role = expected["full_optional_original_roles"][0]
    has_optional = optional_role in full["original_evidence"]
    need(set(full["original_evidence"]) == set(expected["full_original_roles"]) |
         ({optional_role} if has_optional else set()),
         "All 68 required originals and only the census-conditioned ledger role are allowed")
    retained = b.get("retained_literal_audits")
    selected = expected["retained_literal_audits"]
    need(isinstance(retained, dict) and set(retained) == {"mode", "records"}
         and retained["mode"] == selected["mode"]
         and set(retained["records"]) == set(selected["records"])
         and all(triple(retained["records"][name]) == pin
                 for name, pin in selected["records"].items()),
         "Exact seventeen retained literal-audit original identities required")
    need(b["consumers"] == expected["consumers"],
         "Exact canonical packaging consumer identities required")
    result = {
        "source-review.json": triple(packaging_request["source_review"]),
        "input-review.json": triple(packaging_request["input_review"]),
        "authority.json": triple(b["authority"]["evidence"]),
        "helper.py": triple(b["helper_source"]),
        "full-original-report.json": triple(full["report"]),
        "full-original-source-binding.json": triple(full["source_binding"]),
        "full-independent-acceptance.json": triple(full["independent_acceptance"]),
    }
    for path, desc in b["consumers"].items():
        name = path.rsplit("/", 1)[-1]
        need(name not in result, "Duplicate original consumer role")
        result[name] = triple(desc)
    for index, role in enumerate(sorted(full["original_evidence"])):
        result["full-original-" + str(index).zfill(2) + ".bin"] = triple(full["original_evidence"][role])
    for name, pin in selected["records"].items():
        result["retained-r3-" + name] = pin
    need(len(result) == expected["original_copy_alias_count"] + int(has_optional)
         and len(result) <= expected["original_copy_alias_maximum"],
         "Complete current original-copy alias census differs")
    return result

def validate_materialized(context):
    root=context["root"]; seed=context["seed"]; spec=seed["binding"]["static_request"]
    table=context["input_paths"]
    for path,item in table.items():
        need(file_identity(path)==triple(item),"Materialized original changed")
    plan=parse(bound(root/"source/plan.json",PLAN))
    source_review=parse(bound(root/"proofs/core-source-review.json",seed["binding"]["source_review"]))
    subject={"controller":CORE,"plan":PLAN,"phase_runner":PHASE_RUNNER,
             "canonical_gate_sources":plan["canonical_gate_sources"],"maintenance_helper":MAINTENANCE_HELPER}
    need(source_review.get("schema")=="p196.final11.source-control-review.v1"
         and source_review.get("status")=="PASS" and source_review.get("purpose")=="SOURCE_CONTROL"
         and source_review.get("reviewer_task")=="/root" and source_review.get("binding")==subject
         and source_review.get("actual_complete_source_read") is True
         and source_review.get("actual_execution_accepted") is False,
         "Genuine independent core review is not the exact reviewed source")
    native=spec["native"]
    for role in NATIVE_EXTERNAL_ROLES:
        item=native[role]
        need(set(item)=={"path","bytes","sha256","git_blob"} and item["path"] in table
             and triple(item)==triple(table[item["path"]]),"Native external path is not in the Root input table")
    original_manifest=parse(bound(native["packaging_original_inputs"]["path"],native["packaging_original_inputs"]))
    packaging_request=parse(bound(native["packaging_request"]["path"],native["packaging_request"]))
    roles=native_role_bindings(packaging_request,plan["native_evidence"])
    need(set(original_manifest)==set(roles) and set(original_manifest)==set(native["original_copies"]),
         "Complete native original-copy roles differ")
    native_review=parse(bound(native["input_review"]["path"],native["input_review"]))
    native_subject={"candidate":spec["candidate"],"canonical_records":spec["canonical_records"],
                    "native":{k:v for k,v in native.items() if k!="input_review"}}
    need(native_review.get("schema")=="p196.final11.actual-native-input-review.v1"
         and native_review.get("status")=="PASS" and native_review.get("purpose")=="FINAL11_NATIVE_INPUTS"
         and native_review.get("reviewer_task")=="/root" and native_review.get("binding")==native_subject
         and native_review.get("full_run_id")==native["full"]["run_id"]
         and native_review.get("actual_packager_outer_exit_code")==0
         and native_review.get("actual_packager_phase_exit_code")==0
         and native_review.get("original_full_accepted") is True
         and native_review.get("retained_literal_audits_accepted") is True
         and native_review.get("all_current_modules_freshly_replayed") is True
         and native_review.get("inherited_replay_credit")==0
         and native_review.get("actual_server_output_export_accepted") is True,
         "Genuine Root native INPUT acceptance is required before target invocation")
    required=[]
    for approval in (source_review,native_review,context["companion_review"]):
        need(isinstance(approval.get("evidence"),list) and 0<len(approval["evidence"])<=32,
             "Genuine approval evidence is incomplete")
        required.extend(approval["evidence"])
    required.extend(seed["authority_evidence"])
    need(2<=len(seed["authority_evidence"])<=16,"Both genuine task authority records are required")
    for key in NATIVE_EXTERNAL_ROLES:
        required.append(native[key])
    total=0
    for role,row in original_manifest.items():
        relative(role); need("/" not in role and set(row)=={"original","retained"},"Unexpected original-role row")
        item=native["original_copies"][role]
        need(triple(item)==triple(row["original"])==triple(row["retained"])==roles[role],
             "Fresh alias does not preserve exact native original bytes")
        total+=item["bytes"]; required.append(item)
    need(total<=512*1024**2,"Complete original native evidence exceeds fixed core bound")
    for item in required:
        need(set(item)=={"path","bytes","sha256","git_blob"} and item["path"] in table
             and triple(item)==triple(table[item["path"]]),"External approval/input alias is not Root-bound")
        exact_local(item)
    for name,expected in (("final_eleven.py",CORE),("plan.json",PLAN),("run_phase.py",PHASE_RUNNER),
                          ("maintenance_preservation_map.py",MAP_SCANNER),("host_final11.py",context["self_pin"]),
                          ("run_maintenance.py",MAINTENANCE_HELPER),
                          ("checkpoint-setup-contract.json",CHECKPOINT_CONTRACT)):
        bound(root/"source"/name,expected)
    need(bound(root/"proofs/root-seed.json",context["seed_pin"])==context["seed_raw"]
         and bound(root/"proofs/materialization.json",seed["hosted"]["materialization"])==context["manifest_raw"]
         and read(root/"proofs/controller-observation.json")==context["observation_raw"],
         "Unchanged genuine seed/materialization/controller originals required")
    return {"source_review":source_review,"native_input_review":native_review,
            "verified_external_descriptors":len(required),"original_role_count":len(original_manifest)}


def read_typed_tree(raw):
    result={}
    for item in raw.split(b"\0"):
        if not item:
            continue
        prefix,name=item.split(b"\t",1)
        mode,kind,oid=prefix.decode("ascii").split()
        path=name.decode("utf-8")
        relative(path)
        need(".git" not in path.split("/") and mode in ("100644","100755") and kind=="blob"
             and re.fullmatch("[0-9a-f]{40}",oid) and path not in result,"Unsafe or duplicate candidate leaf")
        need(len(result)<60000,"Bounded candidate leaf universe")
        result[path]={"mode":mode,"git_blob":oid}
    return result


def hydrate_original_map_objects(context):
    root=context["root"]; repo=root/"candidate"; map_spec=context["manifest"]["migration_map"]
    need(set(map_spec)=={"path","bytes","sha256","git_blob"}
         and map_spec["path"]=="docs/history/physical_migration.json","Exact canonical map selector required")
    raw=read(repo/map_spec["path"],160*1024**2)
    need(pin(raw)==triple(map_spec),"Candidate migration map differs from Root input")
    helper_raw=bound(root/"source/maintenance_preservation_map.py",MAP_SCANNER)
    ast.parse(helper_raw,filename="maintenance_preservation_map.py")
    helper=types.ModuleType("p196_final11_fixed_map_scanner")
    helper.__file__=str(root/"source/maintenance_preservation_map.py")
    exec(compile(helper_raw,helper.__file__,"exec"),helper.__dict__)
    oids=set()
    for event in helper.events(raw):
        clock()
        if event[0]!="row":
            continue
        row=event[3]
        for key in ("old_blob","new_blob","blob"):
            oid=row.get(key)
            if oid is not None:
                need(isinstance(oid,str) and re.fullmatch("[0-9a-f]{40}",oid),"Invalid exact map blob identity")
                oids.add(oid)
    need(0<len(oids)<=100000,"Finite map original-body selector count")
    selector=write(LOG/"map-object-ids.txt",("\n".join(sorted(oids))+"\n").encode("ascii"))
    argv=["git","-c","core.fsmonitor=false","-c","gc.auto=0","-C",str(repo),
          "cat-file","--batch-check=%(objectname) %(objecttype) %(objectsize)"]
    _,folder,_=run_process("map-original-object-presence",argv,repo,120,stdin_path=selector["path"])
    lines=read(folder/"stdout",16*1024**2).decode("ascii").splitlines()
    need(len(lines)==len(oids),"Complete exact map object census required")
    missing=[]
    for oid,line in zip(sorted(oids),lines):
        fields=line.split()
        need(fields and fields[0]==oid,"Object census ordering differs")
        if fields==[oid,"missing"]:
            missing.append(oid)
        else:
            need(len(fields)==3 and fields[1]=="blob" and fields[2].isdigit(),"Map object is not a blob")
    need(len(missing)<=256,"Missing original object retrieval bound")
    retained=fresh_dir(LOG/"map-original-bodies"); rows=[]; total=0
    for oid in missing:
        clock(90)
        value=api("GET","/git/blobs/"+oid)
        need(value.get("sha")==oid and value.get("encoding")=="base64","Original Git blob response differs")
        body=base64.b64decode(value["content"].replace("\n",""),validate=True)
        identity=pin(body); total+=len(body)
        need(identity["git_blob"]==oid and len(body)<=16*1024**2 and total<=128*1024**2,
             "Full original body identity/finite retrieval bound differs")
        saved=write(retained/(oid+".body"),body)
        argv=["git","-c","gc.auto=0","-C",str(repo),"hash-object","-w","--stdin"]
        _,out,_=run_process("isolated-original-object-install",argv,repo,60,stdin_path=saved["path"])
        need(read(out/"stdout",1024).decode("ascii").strip()==oid,"Isolated original blob install differs")
        rows.append({"map_selected_git_blob":oid,"complete_original":saved,
                     "sha256_observed_from_actual_bytes":True,"provider_route":"ordinary-git-blob"})
    return record("map-original-object-custody.json",{"schema":"p196.final11.exact-map-object-custody.v1",
        "map":map_spec,"selected_count":len(oids),"initial_missing_count":len(missing),
        "retained_originals":rows,"new_blob_bytes":total,"canonical_or_external_git_store_written":False,
        "original_actions_endpoint_calls":0,"native_acceptance_inferred":False})


def materialize(args):
    global LOG
    context=fixed_context(args,True)
    root=context["root"]; manifest=context["manifest"]; spec=context["seed"]["binding"]["static_request"]
    need(not root.exists() and not root.is_symlink(),"Fresh complete isolated runtime root required")
    free=os.statvfs(root.parent); free_bytes=free.f_bavail*free.f_frsize
    need(free_bytes>=manifest["required_free_bytes"],"Isolated materialization capacity floor")
    contexts=manifest["context_roots"]
    need(isinstance(contexts,list) and 1<=len(contexts)<=64,"Finite exact Git context roots required")
    commits=[]
    for row in contexts:
        need(set(row)=={"commit","tree"} and all(re.fullmatch("[0-9a-f]{40}",row[key])
             for key in ("commit","tree")) and row["commit"] not in commits,
             "Exact unique original Git context tuple required")
        commits.append(row["commit"])
    need({"commit":spec["candidate"]["commit"],"tree":spec["candidate"]["tree"]} in contexts,
         "Actual candidate context is missing")
    fresh_dir(root); LOG=fresh_dir(root/"preparation")
    for name in ("source","proofs","inputs","candidate","gate-evidence"):
        fresh_dir(root/name)
    write(root/"proofs/root-seed.json",context["seed_raw"])
    write(root/"proofs/materialization.json",context["manifest_raw"])
    write(root/"proofs/controller-observation.json",context["observation_raw"])
    write(root/"proofs/hosted-source-review.json",context["companion_review_raw"])
    write(root/"source/host_final11.py",context["self_raw"],0o644)
    record("capacity-and-scope.json",{"free_bytes_observed":free_bytes,
         "required_free_bytes":manifest["required_free_bytes"],"runtime_root":str(root),
         "candidate":spec["candidate"],"read_only_canonical_scope":True,
         "new_isolated_git_writes_only":True,"actual_runtime_values_independently_reviewed":False})
    for name,identity in (("final_eleven.py",CORE),("plan.json",PLAN),("run_phase.py",PHASE_RUNNER),
                           ("maintenance_preservation_map.py",MAP_SCANNER),("checkpoint-setup-contract.json",CHECKPOINT_CONTRACT),
                           ("run_maintenance.py",MAINTENANCE_HELPER)):
        raw=fetch(identity)
        if name.endswith(".py"):
            ast.parse(raw,filename=name)
        write(root/"source"/name,raw,0o644)
    retained=[]
    for path,row in context["input_paths"].items():
        clock(65)
        path=Path(path); make_parents(path.parent,root)
        retained.append(receive_body(path,row))
    validation=validate_materialized(context)
    record("complete-input-materialization.json",{"schema":"p196.final11.complete-fixed-input-materialization.v1",
        "files":retained,"root_seed":context["seed_pin"],"source":context["self_pin"],
        "actual_approval_bodies_preserved":True,"derived_approval_tokens":0,
        "validation":{k:v for k,v in validation.items() if k not in ("source_review","native_input_review")}})
    repo=root/"candidate"
    git(repo,"init","--quiet")
    for key,value in (("core.fileMode","true"),("core.logAllRefUpdates","false"),
                      ("gc.auto","0"),("maintenance.auto","false"),("core.hooksPath","/dev/null")):
        git(repo,"config",key,value)
    git(repo,"remote","add","origin","https://github.com/"+REPOSITORY+".git")
    git(repo,"fetch","--no-tags","--no-write-fetch-head","--depth=1","--no-recurse-submodules",
        "https://github.com/"+REPOSITORY+".git",*commits,timeout=900,network=True)
    observed=[]
    for row in contexts:
        _,raw=git(repo,"cat-file","commit",row["commit"])
        need(hashlib.sha1(b"commit "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==row["commit"],
             "Raw original commit identity differs")
        first=raw.split(b"\n",1)[0].decode("ascii")
        need(first=="tree "+row["tree"],"Original commit/tree relation differs")
        observed.append({**row,"raw_commit":pin(raw)})
    git(repo,"-c","filter.lfs.required=false","-c","filter.lfs.smudge=",
        "checkout","--detach","--force",spec["candidate"]["commit"],timeout=180)
    _,tree_raw=git(repo,"ls-tree","-r","--full-tree","-z",spec["candidate"]["tree"],timeout=120)
    tree=read_typed_tree(tree_raw)
    need(len(tree)==spec["candidate"]["tracked_count"],"Complete candidate leaf count differs")
    map_custody=hydrate_original_map_objects(context)
    _,head=git(repo,"rev-parse","HEAD")
    _,head_tree=git(repo,"rev-parse","HEAD^{tree}")
    need(head.decode().strip()==spec["candidate"]["commit"]
         and head_tree.decode().strip()==spec["candidate"]["tree"],"Detached candidate changed")
    need(not (repo/".git/FETCH_HEAD").exists() and not (repo/".git/objects/info/alternates").exists(),
         "Unexpected FETCH_HEAD or alternate object store")
    validation=validate_materialized(context)
    result=record("materialization-complete.json",{
        "schema":"p196.final11.hosted-materialization-receipt.v1",
        "status":"EXACT_INPUTS_MATERIALIZED_CORE_UNEXECUTED","candidate":spec["candidate"],
        "root_seed":context["seed_pin"],"source":context["self_pin"],"contexts":observed,
        "candidate_leaf_count":len(tree),"map_original_custody":map_custody,
        "materialized_file_count":len(retained),"native_invocations":0,"original_endpoint_calls":0,
        "canonical_repository_mutations":0,"runtime_execution_acceptance":None})
    print(json.dumps({"status":"EXACT_INPUTS_MATERIALIZED_CORE_UNEXECUTED","receipt":result},sort_keys=True))
    return 0

def resolve_runtime(name):
    candidate=shutil.which(name)
    need(candidate is not None,"Required runtime executable unavailable")
    path=Path(candidate).resolve(strict=True)
    real(path)
    need(os.access(path,os.X_OK),"Measured runtime is not executable")
    return {"path":str(path),**file_identity(path,128*1024**2,system_executable=True)}


def original_control_guard(context):
    root=context["root"]; rows={}
    for name,expected in (("source/final_eleven.py",CORE),("source/plan.json",PLAN),
        ("source/run_phase.py",PHASE_RUNNER),("source/maintenance_preservation_map.py",MAP_SCANNER),
        ("source/run_maintenance.py",MAINTENANCE_HELPER),
        ("source/host_final11.py",context["self_pin"]),("source/checkpoint-setup-contract.json",CHECKPOINT_CONTRACT),
        ("proofs/root-seed.json",context["seed_pin"]),
        ("proofs/materialization.json",context["seed"]["hosted"]["materialization"]),
        ("proofs/hosted-source-review.json",context["seed"]["hosted"]["companion_source_review"])):
        actual=file_identity(root/name)
        need(actual==expected,"Fixed source/original changed")
        rows[name]=actual
    for path,expected in context["input_paths"].items():
        actual=file_identity(path)
        need(actual==triple(expected),"Original input changed")
        rows[Path(path).relative_to(root).as_posix()]=actual
    return rows


def require_maintenance_scope(plan, identity):
    maintenance = plan["maintenance"]
    count, ids = maintenance.get("test_count"), maintenance.get("ordered_test_ids")
    need(type(count) is int and count > 0
         and isinstance(ids, list) and len(ids) == count
         and all(isinstance(value, str) and value for value in ids)
         and len(set(ids)) == count, "Complete bound actual discovery count and unique ordered IDs required")
    observed = identity((json.dumps(ids, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())
    original = identity((json.dumps(ids, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode())
    need(maintenance.get("ordered_test_ids_identity") == observed,
         "Complete ordered discovery IDs differ from their bound identity")
    binding = maintenance.get("actual_discovery")
    need(isinstance(binding, dict) and set(binding) == {
        "schema", "source_cut", "tools_tree", "complete_tools_inventory", "producer_manifest",
        "records", "ordered_ids", "original_ordered_ids", "observed_count", "tests_executed_by_probe", "historical_outcome"},
        "Complete Root-adopted actual discovery binding required")
    required = maintenance["discovery_binding_requirements"]
    need(binding["schema"] == "p196.final11.bound-actual-discovery.v1"
         and binding["tools_tree"] == plan["python_tool_universe"]["tree"]
         and binding["tools_tree"] == required["tools_tree"]
         and binding["complete_tools_inventory"] == required["complete_tools_inventory"]
         and binding["producer_manifest"] == required["producer_manifest"]
         and binding["ordered_ids"] == observed and binding["original_ordered_ids"] == original
         and type(binding["observed_count"]) is int and binding["observed_count"] == count
         and type(binding["tests_executed_by_probe"]) is int and binding["tests_executed_by_probe"] == 0,
         "Actual discovery provenance or measured scope differs")
    source = binding["source_cut"]
    need(isinstance(source, dict) and set(source) == {"commit", "tree", "tools_tree"}
         and all(isinstance(source[key], str) and re.fullmatch(r"[0-9a-f]{40}", source[key])
                 for key in source)
         and source["tools_tree"] == binding["tools_tree"],
         "Immutable actual discovery source selection required")
    records = binding["records"]
    need(isinstance(records, dict) and set(records) == set(required["complete_DATA_records"]),
         "Every original discovery DATA body and Root adoption must be pinned")
    for value in records.values():
        need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}
             and type(value["bytes"]) is int and value["bytes"] >= 0
             and isinstance(value["sha256"], str) and re.fullmatch(r"[0-9a-f]{64}", value["sha256"])
             and isinstance(value["git_blob"], str) and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]),
             "Complete exact discovery DATA identity required")
    prior_matches = count == maintenance["historical_discovery_test_count"]
    historical = binding["historical_outcome"]
    need(isinstance(historical, dict) and type(historical.get("returncode")) is int
         and type(historical.get("unchanged_prior_predicate_passed")) is bool,
         "Exact historical discovery exit and predicate types required")
    need(historical == {
        "status": "passed" if prior_matches else "failed",
        "returncode": 0 if prior_matches else 1,
        "unchanged_prior_predicate_passed": prior_matches},
        "Historical discovery predicate and true original exit must be preserved")
    return {"count": count, "ids": ids, "identity": observed, "binding": binding}


def invoke(args):
    global LOG
    need(not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),
         "Target invocation step must not receive a Git provider credential")
    context=fixed_context(args,False)
    root=real(context["root"],True); LOG=fresh_dir(root/"invocation")
    maintenance_scope=require_maintenance_scope(parse(bound(root/"source/plan.json",PLAN)),pin)
    for name in ("source","proofs","inputs","preparation","gate-evidence"):
        real(root/name,True)
    material=parse(read(root/"preparation/materialization-complete.json"))
    need(material.get("schema")=="p196.final11.hosted-materialization-receipt.v1"
         and material.get("status")=="EXACT_INPUTS_MATERIALIZED_CORE_UNEXECUTED"
         and material["candidate"]==context["seed"]["binding"]["static_request"]["candidate"]
         and material["root_seed"]==context["seed_pin"]
         and material["source"]==context["self_pin"],"No genuine complete materialization")
    checkpoint=parse(read(root/"checkpoint/checkpoint-complete.json"))
    need(checkpoint.get("schema")=="p196.final11.pre-guard-checkpoint-setup-receipt.v1"
         and checkpoint.get("status")=="COMPLETE_CANONICAL_CONTEXTS_PRESENT"
         and checkpoint["source"]==context["self_pin"]
         and checkpoint["root_seed"]==context["seed_pin"]
         and checkpoint["candidate"]==context["manifest"]["candidate"]
         and checkpoint["setup"]==context["manifest"]["checkpoint_setup"]
         and checkpoint["core_invocations"]==checkpoint["native_invocations"]==0,
         "Actual complete final-map checkpoint setup is required before final11 binding")
    validate_materialized(context)
    originals_before=original_control_guard(context)
    record("unchanged-inputs.before.json",originals_before)
    binding_dir=fresh_dir(root/"binding")
    spec=copy.deepcopy(context["seed"]["binding"]["static_request"])
    repo=real(spec["repository"],True)
    need(not Path(spec["evidence_directory"]).exists() and not Path(spec["evidence_directory"]).is_symlink(),
         "Core output is already occupied; automatic retry is forbidden")
    measured={name:resolve_runtime(name) for name in ("python3","git","timeout")}
    measured["python"]=measured.pop("python3")
    need(Path(sys.executable).resolve(strict=True)==Path(measured["python"]["path"]),
         "Same-process Python executable measurement differs")
    argv=[measured["git"]["path"],"-c","core.fsmonitor=false","-c","gc.auto=0","-C",str(repo),
          "for-each-ref","--format=%(refname)%00%(objectname)%00%(symref)"]
    _,refs_folder,_=run_process("same-process-logical-ref-measurement",argv,repo,60)
    refs_raw=read(refs_folder/"stdout",16*1024**2)
    measured["expected_logical_refs"]=pin(refs_raw)
    index_path=repo/".git/index"
    measured["expected_git_index"]=file_identity(index_path,16*1024**2)
    request={**spec,**measured}
    need({k:v for k,v in request.items() if k not in MEASURED}==spec
         and set(measured)==set(MEASURED),"Only the exact five machine fields may be derived")
    request_file=write(binding_dir/"request.json",encoded(request))
    request_pin=triple(request_file)
    seed_file={"path":str(root/"proofs/root-seed.json"),**context["seed_pin"]}
    runtime_binder={"path":str(root/"source/host_final11.py"),**context["self_pin"]}
    measured_at=utc_now()
    machine={"schema":"p196.final11.machine-runtime-binding.v1",
        "status":"MEASURED_NOT_INDEPENDENTLY_REVIEWED","root_seed_authorization":seed_file,
        "runtime_binder":runtime_binder,"request":request_pin,
        "measured_request_fields":measured,"measured_at":measured_at,
        "independent_runtime_review_claimed":False}
    machine_file=write(binding_dir/"machine-runtime-binding.json",encoded(machine))
    record("machine-measurement-observation.json",{
        "schema":"p196.final11.same-process-runtime-observation.v1",
        "actual_pid":os.getpid(),"uid":os.getuid(),"gid":os.getgid(),"measured_at":measured_at,
        "root":str(root),"repository_device":repo.stat().st_dev,"repository_inode":repo.stat().st_ino,
        "request":request_file,"machine_binding":machine_file,"derived_fields":MEASURED,
        "genuine_root_source_review":context["seed"]["binding"]["source_review"],
        "actual_runtime_measurements_independently_reviewed":False,
        "source_input_review_tokens_created":0,"native_execution_authorized":False})
    for name in ("python","git","timeout"):
        need(file_identity(measured[name]["path"],128*1024**2,system_executable=True)==triple(measured[name]),
             "Measured executable changed before invocation")
    need(file_identity(index_path,16*1024**2)==measured["expected_git_index"],
         "Measured raw index changed before invocation")
    _,refs_again,_=run_process("same-process-logical-ref-recheck",argv,repo,60)
    need(read(refs_again/"stdout",16*1024**2)==refs_raw,"Logical refs changed before invocation")
    need(original_control_guard(context)==originals_before,"Original controls changed before invocation")
    command=[measured["timeout"]["path"],"--signal=TERM","--kill-after=10s","8600s",
        measured["python"]["path"],"-I","-B",str(root/"source/final_eleven.py"),
        "--plan",str(root/"source/plan.json"),"--request",request_file["path"],
        "--controller-sha256",CORE["sha256"],"--request-sha256",request_pin["sha256"],
        "--source-review",str(root/"proofs/core-source-review.json"),
        "--source-review-sha256",context["seed"]["binding"]["source_review"]["sha256"],
        "--activation",machine_file["path"],"--activation-sha256",machine_file["sha256"],
        "--seed-authorization-sha256",context["seed_pin"]["sha256"]]
    code,folder,outcome=run_process("actual-fixed-eleven-gate-controller",command,repo,
                                  timeout=8630,grace=20,allow_failure=True)
    terminal_path=Path(spec["evidence_directory"])/"execution-receipt.json"
    terminal=None; terminal_pin=None; validation_error=None
    try:
        if terminal_path.exists():
            terminal_raw=read(terminal_path,128*1024**2); terminal=parse(terminal_raw); terminal_pin=pin(terminal_raw)
        originals_after=original_control_guard(context)
        record("unchanged-inputs.after.json",originals_after)
        need(originals_after==originals_before,"Original inputs/controls changed")
        if code==0:
            need(outcome["error"] is None and outcome["interruption"] is None
                 and outcome["direct_child_reaped"] is True and terminal is not None,
                 "Outer zero without complete original child evidence")
            need(terminal.get("schema")=="p196.final11.current-root-execution-receipt.v2"
                 and terminal.get("status")=="PASSED_ELEVEN_CANONICAL_GATES_CURRENT_FULL_EVIDENCE_ONLY"
                 and terminal["candidate"]==spec["candidate"] and terminal["controller"]==CORE
                 and terminal["plan"]==PLAN and terminal["request"]==request_pin
                 and terminal["source_review"]==context["seed"]["binding"]["source_review"]
                 and terminal["activation"]==triple(machine_file)
                 and terminal["executor"]==spec["owner"] and terminal["fence"]==spec["fence"],
                 "Actual core terminal binding differs")
            need(terminal["guards"]["complete_equal"] is True
                 and len(terminal["phases"])==11 and terminal["maintenance_collected_count"]==maintenance_scope["count"]
                 and terminal["maintenance_run_count"]==maintenance_scope["count"]
                 and terminal["maintenance_ordered_ids"]==maintenance_scope["identity"]
                 and terminal["outer_returncode"] is None
                 and terminal["single_full_current_run_claimed"] is True
                 and terminal["native_invocations_by_executor"]==terminal["original_endpoint_calls"]
                     ==terminal["canonical_writes_by_executor"]==terminal["ref_updates"]==0,
                 "Successful terminal is incomplete or broadened")
    except BaseException as error:
        validation_error={"type":type(error).__name__,"message":str(error)}
    wrapper_code=0 if code==0 and validation_error is None else 1
    result=record("actual-outer-outcome.json",{
        "schema":"p196.final11.hosted-actual-outer-outcome.v1",
        "status":"ORIGINAL_ZERO_EXIT_AND_COMPLETE_CHILD_EVIDENCE" if wrapper_code==0 else "FAILED_OR_INCOMPLETE",
        "actual_child_returncode":code,"wrapper_returncode":wrapper_code,"child_outcome":outcome,
        "child_stdout":{"path":str(folder/"stdout"),**file_identity(folder/"stdout",64*1024**2)},
        "child_stderr":{"path":str(folder/"stderr"),**file_identity(folder/"stderr",64*1024**2)},
        "candidate":spec["candidate"],"request":request_file,"machine_binding":machine_file,
        "root_seed":context["seed_pin"],"terminal_present":terminal is not None,
        "terminal_identity":terminal_pin,"terminal_status":terminal.get("status") if terminal else None,
        "validation_error":validation_error,"independent_result_acceptance":None,
        "native_run_performed":False,"retention_status":"NOT_YET_ATTEMPTED",
        "actual_child_status_is_not_retention_status":True,"automatic_retry":False})
    print(json.dumps({"status":"ORIGINAL_OUTER_OBSERVATION_RETAINED","outcome":result,
                      "actual_child_returncode":code,"wrapper_returncode":wrapper_code},sort_keys=True))
    return wrapper_code

def privacy_bytes(raw,state):
    token=os.environ.get("GH_TOKEN","").encode()
    secrets=[token,base64.b64encode(b"x-access-token:"+token)] if token else []
    need(all(value not in raw for value in secrets if value),"Private runtime credential found; publication forbidden")
    patterns=(rb"(?:gh[pousr]_[A-Za-z0-9]{30,}|github_pat_[A-Za-z0-9_]{30,})",
              rb"(?i)(?:X-Amz-Signature|X-Goog-Signature|[?&]sig)=[A-Za-z0-9%+/]{24,}",
              rb"(?i)Authorization:\s*(?:Bearer|Basic)\s+[A-Za-z0-9+/_.=-]{24,}")
    need(not any(re.search(pattern,raw) for pattern in patterns),
         "Potential credential or private signed URL; publication forbidden")
    state["scanned_bytes"]+=len(raw)
    need(state["scanned_bytes"]<=3*1024**3,"Complete privacy-scan byte bound")


def privacy_stream(source,state,limit=512*1024**2):
    count=0; tail=b""
    while True:
        clock()
        block=source.read(1024**2)
        if not block:
            break
        count+=len(block); need(count<=limit,"Private scan member size bound")
        privacy_bytes(tail+block,state); tail=block[-512:]
    return count


def privacy_archive(source,state,depth=0):
    need(depth<=2,"Nested archive privacy depth exceeded")
    source.seek(0)
    prefix=source.read(512); source.seek(0)
    if zipfile.is_zipfile(source):
        source.seek(0); state["archives"]+=1
        need(state["archives"]<=256,"Nested archive count bound")
        with zipfile.ZipFile(source) as archive:
            members=archive.infolist()
            need(len(members)<=4096,"Privacy archive member count bound")
            names=set(); expanded=0
            for member in members:
                clock()
                name=member.filename.rstrip("/") if member.is_dir() else member.filename
                relative(name)
                need(name not in names and not member.flag_bits&1,"Duplicate/encrypted archive member")
                names.add(name)
                mode=member.external_attr>>16
                need(not stat.S_ISLNK(mode),"Archive symlink cannot be published")
                if member.is_dir():
                    continue
                need((stat.S_IFMT(mode) in (0,stat.S_IFREG)) and member.file_size<=128*1024**2,
                     "Archive special or oversized member")
                expanded+=member.file_size
                need(expanded<=512*1024**2,"Privacy expanded-archive bound")
                with archive.open(member) as stream:
                    raw=stream.read(128*1024**2+1)
                need(len(raw)==member.file_size,"Complete archived member/CRC required")
                privacy_bytes(raw,state)
                nested=io.BytesIO(raw)
                if zipfile.is_zipfile(nested) or raw[:2]==b"\x1f\x8b" or raw[257:262]==b"ustar":
                    privacy_archive(nested,state,depth+1)
                need(not raw.startswith((b"\xfd7zXZ\x00",b"BZh",b"\x28\xb5\x2f\xfd")),
                     "Unsupported compressed member cannot receive privacy approval")
    elif prefix[:2]==b"\x1f\x8b" or prefix[257:262]==b"ustar":
        source.seek(0); state["archives"]+=1
        need(state["archives"]<=256,"Nested archive count bound")
        names=set(); count=0; expanded=0
        with tarfile.open(fileobj=source,mode="r:*") as archive:
            for member in archive:
                clock(); count+=1; need(count<=4096,"Privacy TAR member count")
                name=member.name.rstrip("/") if member.isdir() else member.name
                relative(name); need(name not in names,"Duplicate TAR member")
                names.add(name)
                if member.isdir():
                    continue
                need(member.isfile() and member.size<=128*1024**2,"TAR link/special/oversized member")
                expanded+=member.size; need(expanded<=512*1024**2,"Privacy TAR expanded bound")
                stream=archive.extractfile(member); need(stream is not None,"Missing original TAR member")
                with stream:
                    raw=stream.read(128*1024**2+1)
                need(len(raw)==member.size,"Incomplete original TAR member")
                privacy_bytes(raw,state)
                nested=io.BytesIO(raw)
                if zipfile.is_zipfile(nested) or raw[:2]==b"\x1f\x8b" or raw[257:262]==b"ustar":
                    privacy_archive(nested,state,depth+1)
                need(not raw.startswith((b"\xfd7zXZ\x00",b"BZh",b"\x28\xb5\x2f\xfd")),
                     "Unsupported compressed member cannot receive privacy approval")
    else:
        need(not prefix.startswith((b"\xfd7zXZ\x00",b"BZh",b"\x28\xb5\x2f\xfd")),
             "Unsupported compressed original cannot receive privacy approval")


def xattrs(path,privacy):
    names=sorted(os.listxattr(path,follow_symlinks=False))
    need(len(names)<=32,"Bounded extended attributes required")
    result={}; total=0
    for name in names:
        value=os.getxattr(path,name,follow_symlinks=False); total+=len(value)
        need(total<=64*1024,"Extended attribute byte bound")
        privacy_bytes(name.encode(),privacy); privacy_bytes(value,privacy)
        result[name]=base64.b64encode(value).decode("ascii")
    return result


def output_inventory(roots,seed):
    state={"count":0,"bytes":0,"roots":[],"files":[],"directories":[]}
    excluded={"retain.stdout","retain.stderr","retain.returncode","retain-wrapper-outcome.json"}
    try:
        for label,root in roots:
            clock()
            if not root.exists():
                need(not root.is_symlink(),"Redirected absent root")
                state["roots"].append({"label":label,"path":str(root),"status":"ABSENT"})
                continue
            real(root,True); state["count"]+=1
            state["roots"].append({"label":label,"path":str(root),"status":"PRESENT"})
            queue=[root]
            while queue:
                clock()
                directory=queue.pop(); before=directory.lstat()
                with os.scandir(directory) as iterator:
                    for item in iterator:
                        clock()
                        if root==seed and directory==root and item.name in excluded:
                            continue
                        state["count"]+=1; need(state["count"]<=32768,"Inclusive fixed-scope entry bound")
                        path=directory/item.name; st=path.lstat()
                        need(st.st_uid==os.getuid() and not stat.S_ISLNK(st.st_mode),
                             "Output is unowned or redirected")
                        name=label+"/"+relative(path.relative_to(root).as_posix())
                        if stat.S_ISDIR(st.st_mode):
                            queue.append(path)
                            state["directories"].append({"member":name,"path":str(path),"stamp":stamp(st)})
                        else:
                            need(stat.S_ISREG(st.st_mode) and st.st_nlink==1 and st.st_size<=512*1024**2,
                                 "Output is not an independent bounded regular file")
                            state["bytes"]+=st.st_size
                            need(state["bytes"]<=2*1024**3,"Complete observed-output byte bound")
                            state["files"].append({"member":name,"path":str(path),"stamp":stamp(st)})
                need(stamp(directory.lstat())==stamp(before),"Directory changed during bounded enumeration")
        state["files"].sort(key=lambda row:row["member"])
        state["directories"].sort(key=lambda row:row["member"])
        need(len({row["member"] for row in state["files"]})==len(state["files"]),"Duplicate output member")
        return state
    except BaseException as error:
        record("partial-scope-observation.json",{"status":"FAILED_PARTIAL_INVENTORY",
            "observed":state,"unobserved_roots_possible":True,
            "failure":{"type":type(error).__name__,"message":str(error)},"public_export_approved":False})
        raise

def publish_backup_ready(path):
    output=os.environ.get("GITHUB_OUTPUT")
    need(output is not None and "\n" not in str(path),"Workflow output route missing")
    with open(output,"a",encoding="utf-8") as stream:
        stream.write("backup_safe=true\nbackup_path="+str(path)+"\n")
        stream.flush(); os.fsync(stream.fileno())


def retain(args):
    global LOG
    context=fixed_context(args,True)
    root=context["root"]; seed=real(Path(args.seed).parent,True)
    if not root.exists():
        fresh_dir(root)
    else:
        real(root,True)
    LOG=fresh_dir(root/"retention")
    backup=fresh_dir(LOG/"validated-backup")
    known=[("seed",seed)]+[(name,root/name) for name in (
        "source","proofs","inputs","preparation","checkpoint","binding","invocation","gate-evidence")]
    need(all(not path.is_relative_to(root/"candidate") and not (root/"candidate").is_relative_to(path)
             for _,path in known),"Retained scope overlaps candidate")
    completed_uploads=[]; privacy={"scanned_bytes":0,"archives":0}; privacy_passed=False
    archive=backup/"P196_Final11_Original_Outputs.zip"
    try:
        scope=output_inventory(known,seed)
        record("capture-scope.json",{"schema":"p196.final11.output-capture-scope.v1",
            "scope":scope,"candidate_and_git_excluded":True,"private_session_trees_traversed":False,
            "retention_self_outputs_outside_capsule":True,
            "seed_transport_streams_excluded":["retain.stdout","retain.stderr","retain.returncode",
                                               "retain-wrapper-outcome.json"]})
        outer_path=root/"invocation/actual-outer-outcome.json"
        outer_raw=read(outer_path,16*1024**2) if outer_path.exists() else None
        outer=parse(outer_raw) if outer_raw else None
        if outer is not None:
            need(outer["schema"]=="p196.final11.hosted-actual-outer-outcome.v1"
                 and outer["root_seed"]==context["seed_pin"]
                 and (outer["actual_child_returncode"] is None
                      or type(outer["actual_child_returncode"]) is int),
                 "Observed child outcome does not belong to this fixed invocation")
        entries=[]; directories=[]
        with zipfile.ZipFile(archive,"x",compression=zipfile.ZIP_DEFLATED,
                             compresslevel=6,allowZip64=True) as target:
            for row in scope["directories"]:
                path=Path(row["path"]); current=path.lstat()
                need(tuple(row["stamp"])==stamp(current),"Original directory metadata changed")
                directories.append({"member":row["member"],"source_path":str(path),
                    "filesystem_mode":stat.S_IMODE(current.st_mode),"uid":current.st_uid,"gid":current.st_gid,
                    "mtime_ns":current.st_mtime_ns,"atime_ns":current.st_atime_ns,
                    "historical_device":current.st_dev,"historical_inode":current.st_ino,
                    "xattrs_base64":xattrs(path,privacy)})
            for row in scope["files"]:
                clock()
                path=Path(row["path"]); current=path.lstat()
                need(tuple(row["stamp"])==stamp(current),"Original output changed before custody")
                privacy_bytes(row["member"].encode(),privacy)
                with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as source:
                    need(stamp(os.fstat(source.fileno()))==stamp(current),"Opened privacy input changed")
                    privacy_stream(source,privacy)
                    privacy_archive(source,privacy)
                    need(stamp(os.fstat(source.fileno()))==stamp(current),"Privacy input changed")
                attrs=xattrs(path,privacy)
                sha=hashlib.sha256(); gh=hashlib.sha1(b"blob "+str(current.st_size).encode()+b"\0"); count=0
                zi=zipfile.ZipInfo(row["member"],time.gmtime(max(current.st_mtime,315532800))[:6])
                zi.create_system=3; zi.external_attr=(current.st_mode&0xffff)<<16
                zi.compress_type=zipfile.ZIP_DEFLATED
                with os.fdopen(os.open(path,os.O_RDONLY|os.O_NOFOLLOW),"rb") as source:
                    need(stamp(os.fstat(source.fileno()))==stamp(current),"ZIP opened input changed")
                    with target.open(zi,"w",force_zip64=True) as output:
                        while True:
                            clock()
                            block=source.read(1024**2)
                            if not block:
                                break
                            sha.update(block); gh.update(block); count+=len(block); output.write(block)
                            need(archive.stat().st_size<=512*1024**2,"ZIP retention bound")
                    need(stamp(os.fstat(source.fileno()))==stamp(current),"ZIP source changed")
                need(stamp(path.lstat())==stamp(current) and count==current.st_size,
                     "ZIP source changed after complete read")
                entries.append({"member":row["member"],"source_path":str(path),
                    "bytes":count,"sha256":sha.hexdigest(),"git_blob":gh.hexdigest(),
                    "filesystem_mode":stat.S_IMODE(current.st_mode),"uid":current.st_uid,"gid":current.st_gid,
                    "mtime_ns":current.st_mtime_ns,"atime_ns":current.st_atime_ns,
                    "historical_device":current.st_dev,"historical_inode":current.st_ino,
                    "xattrs_base64":attrs})
            restore={"schema":"p196.final11.original-output-restore-manifest.v1",
                "root_seed":context["seed_pin"],"candidate":context["manifest"]["candidate"],
                "companion":context["self_pin"],"core":CORE,"plan":PLAN,
                "root_observations":scope["roots"],"files":entries,"directories":directories,
                "actual_child_returncode":outer["actual_child_returncode"] if outer else None,
                "outer_outcome_present":outer is not None,"outer_outcome_identity":pin(outer_raw) if outer_raw else None,
                "source_inode_device_are_historical_observations_only":True,
                "native_execution_or_independent_acceptance_claimed":False,
                "retention_status_is_not_child_status":True}
            restore_raw=encoded(restore); privacy_bytes(restore_raw,privacy)
            target.writestr("RESTORE_MANIFEST.json",restore_raw)
        need(archive.stat().st_size<=512*1024**2,"Complete ZIP size exceeds fixed retention bound")
        with zipfile.ZipFile(archive) as checked:
            infos=checked.infolist()
            need(len(infos)==len(entries)+1 and len({i.filename for i in infos})==len(infos),
                 "Complete unique ZIP inventory required")
            for item in entries:
                sha=hashlib.sha256(); gh=hashlib.sha1(b"blob "+str(item["bytes"]).encode()+b"\0"); count=0
                with checked.open(item["member"]) as source:
                    while True:
                        clock()
                        block=source.read(1024**2)
                        if not block:
                            break
                        count+=len(block); sha.update(block); gh.update(block)
                need({"bytes":count,"sha256":sha.hexdigest(),"git_blob":gh.hexdigest()}==triple(item),
                     "Full expanded ZIP bytes/CRC differ")
            need(checked.read("RESTORE_MANIFEST.json")==restore_raw,"Restoration metadata readback differs")
        need(output_inventory(known,seed)==scope,"Original scope changed after complete ZIP readback")
        for item in entries:
            need(file_identity(item["source_path"])==triple(item),"Original changed after ZIP readback")
        privacy_passed=True
        archive_identity=file_identity(archive,512*1024**2)
        validation={"schema":"p196.final11.output-custody-validation.v1",
            "archive":archive_identity,"full_member_crc_sha_git_readback":True,
            "literal_and_nested_archive_privacy_scan_complete":True,"privacy_observation":privacy,
            "captured_file_count":len(entries),"absent_roots":[r for r in scope["roots"] if r["status"]=="ABSENT"],
            "actual_child_returncode":outer["actual_child_returncode"] if outer else None,
            "outer_wrapper_returncode":outer["wrapper_returncode"] if outer else None,
            "child_status_unknown_if_outer_absent":outer is None,"independent_actual_acceptance":None}
        validation_raw=encoded(validation); privacy_bytes(validation_raw,privacy)
        write(backup/"custody-validation.json",validation_raw)
        publish_backup_ready(backup)
        get_absent_ref(context["seed"]["hosted"]["custody_ref"])
        parts=[]; offset=0; sha=hashlib.sha256(); gh=hashlib.sha1(b"blob "+str(archive_identity["bytes"]).encode()+b"\0")
        with archive.open("rb") as source:
            while True:
                clock(65)
                raw=source.read(4*1024**2)
                if not raw:
                    break
                item=upload(raw,"capsule/part-"+str(len(parts)).zfill(3)+".bin")
                item["offset"]=offset; offset+=len(raw); sha.update(raw); gh.update(raw)
                parts.append(item); completed_uploads.append(item)
                record("upload-"+str(len(parts)).zfill(3)+".json",item)
        need(offset==archive_identity["bytes"] and sha.hexdigest()==archive_identity["sha256"]
             and gh.hexdigest()==archive_identity["git_blob"],"Full ZIP changed during immutable transport")
        capsule={"schema":"p196.final11.complete-original-output-capsule.v1","archive":archive_identity,
            "parts":parts,"root_seed":context["seed_pin"],"source":context["self_pin"],"core":CORE,"plan":PLAN,
            "candidate":context["manifest"]["candidate"],"provider_controller":context["observation"],
            "full_remote_part_readback":True,"full_expanded_crc_identity_readback":True,
            "privacy_scan_completed_before_any_publication":True,
            "outer_outcome_present":outer is not None,
            "actual_child_returncode":outer["actual_child_returncode"] if outer else None,
            "outer_wrapper_returncode":outer["wrapper_returncode"] if outer else None,
            "original_execution_status_is_independent_of_transport":True,
            "independent_actual_result_acceptance":None}
        capsule_raw=encoded(capsule); privacy_bytes(capsule_raw,privacy)
        cap_pin=upload(capsule_raw,"CAPSULE.json"); completed_uploads.append(cap_pin)
        rows=[{"path":p["label"],"mode":"100644","type":"blob","sha":p["git_blob"]} for p in parts]
        rows.append({"path":"CAPSULE.json","mode":"100644","type":"blob","sha":cap_pin["git_blob"]})
        made_tree=api("POST","/git/trees",{"tree":rows})
        need(re.fullmatch("[0-9a-f]{40}",made_tree.get("sha","")),"DATA tree identity missing")
        actual_tree=api("GET","/git/trees/"+made_tree["sha"]+"?recursive=1")
        leaves=[{key:r[key] for key in ("path","mode","type","sha")}
                for r in actual_tree["tree"] if r["type"]=="blob"]
        need(not actual_tree.get("truncated")
             and sorted(leaves,key=lambda r:r["path"])==sorted(rows,key=lambda r:r["path"]),
             "Full DATA-only tree differs")
        made_commit=api("POST","/git/commits",{
            "message":"Preserve original final11 outputs; independent acceptance is separate",
            "tree":made_tree["sha"],"parents":[]})
        commit=made_commit.get("sha")
        need(re.fullmatch("[0-9a-f]{40}",commit or ""),"DATA commit identity missing")
        checked_commit=api("GET","/git/commits/"+commit)
        need(checked_commit["tree"]["sha"]==made_tree["sha"] and checked_commit["parents"]==[],
             "DATA commit structure differs")
        ref=context["seed"]["hosted"]["custody_ref"]
        get_absent_ref(ref)
        api("POST","/git/refs",{"ref":ref,"sha":commit})
        checked_ref=api("GET","/git/ref/"+ref[5:])
        need(checked_ref["ref"]==ref and checked_ref["object"]["sha"]==commit,"Absent-ref creation readback differs")
        terminal={"schema":"p196.final11.output-transport-receipt.v1","status":"EXACT_ORIGINAL_OUTPUT_CUSTODY_PRESERVED",
            "capsule":cap_pin,"archive":archive_identity,"data_tree":made_tree["sha"],"data_commit":commit,
            "new_data_ref":ref,"original_source_ref_changed":False,"candidate_ref_changed":False,
            "original_endpoint_calls":0,"native_invocations":0,"privacy_passed":True,
            "actual_child_returncode":outer["actual_child_returncode"] if outer else None,
            "outer_wrapper_returncode":outer["wrapper_returncode"] if outer else None,
            "independent_acceptance":None,"automatic_retry":False}
        terminal_raw=encoded(terminal); privacy_bytes(terminal_raw,privacy)
        terminal_pin=upload(terminal_raw,"output-transport-receipt.json")
        write(backup/"output-transport-receipt.json",terminal_raw)
        record("terminal.json",terminal)
        print(json.dumps({"status":terminal["status"],"data_commit":commit,"capsule":cap_pin,
                          "terminal":terminal_pin,"actual_child_returncode":terminal["actual_child_returncode"]},
                         sort_keys=True))
        summary=os.environ.get("GITHUB_STEP_SUMMARY")
        if summary:
            with open(summary,"a",encoding="utf-8") as stream:
                stream.write("Final11 original-output DATA commit: "+commit+"\n\n")
                stream.write("Transport succeeded; independent gate/native acceptance remains separate.\n")
        return 0
    except BaseException as error:
        record("retention-failure.json",{"schema":"p196.final11.output-transport-failure.v1",
            "status":"RETENTION_FAILED_OR_INCOMPLETE","failure":{"type":type(error).__name__,"message":str(error)},
            "privacy_scan_completed":privacy_passed,"archive_present":archive.exists(),
            "completed_immutable_uploads":completed_uploads,"private_originals_left_in_place":True,
            "no_unvalidated_archive_or_prefix_published":not privacy_passed,
            "automatic_retry":False,"independent_actual_acceptance":None})
        raise


CHECKPOINT_CONTRACT = {"bytes":8114,"sha256":"d1a926e5d7bdfd60b4ce8b3e9151575a5a737d72baf945a437b8200f5f279572","git_blob":"9809b52677e5d51467ee8ec12c8e32dcb04b34d6"}
CHECKPOINT_SOURCES = {
    "tools/checkpoint_history.py":{"bytes":13369,"sha256":"8d72aa59ffc3d48bdd1ecc688fe6de426acb18cfcd510d2e8db48ec04632ba9b","git_blob":"260dcfbd331ba5693d1df60c74f3f1531bf6b39a"},
    "tools/audit_checkpoints.py":{"bytes":242151,"sha256":"1a02ac8be7854aca6891b1139de5e132df1670aea94d03cba3b082881d83841e","git_blob":"c912ff1761cd05732c4d8972d517333cebd867f0"},
    "tools/physical_migration.py":{"bytes":18001,"sha256":"a154415cb5a9f024c39d5958f7a5fc900eabafb36416daa16e8874cb49a68ece","git_blob":"a4087535605e2566318d0efec5c68f14705d8e4e"}}


def isolated_git_snapshot(repo,label):
    destination=fresh_dir(LOG/label); files={}
    for name in ("HEAD","index","config","packed-refs","shallow","FETCH_HEAD",
                 "info/grafts","objects/info/alternates","objects/info/http-alternates"):
        path=repo/".git"/name
        if not path.exists():
            need(not path.is_symlink(),"Redirected Git control absence")
            files[name]={"present":False}
        else:
            raw=read(path,16*1024**2)
            saved=write(destination/(name.replace("/","__")+".body"),raw)
            files[name]={"present":True,"identity":pin(raw),
                         "filesystem_mode":stat.S_IMODE(path.stat().st_mode),"original":saved}
    for name in ("index.lock","HEAD.lock","config.lock","packed-refs.lock","shallow.lock"):
        path=repo/".git"/name
        need(not path.exists() and not path.is_symlink(),"Existing Git lock prevents checkpoint setup")
        files[name]={"present":False}
    _,refs=git(repo,"for-each-ref","--format=%(refname)%00%(objectname)%00%(symref)")
    _,head=git(repo,"rev-parse","HEAD")
    _,tree=git(repo,"rev-parse","HEAD^{tree}")
    write(destination/"logical-refs.body",refs)
    return {"head":head.decode().strip(),"tree":tree.decode().strip(),"logical_refs":pin(refs),"files":files}


def checkpoint_contexts(args):
    global LOG
    context=fixed_context(args,False); root=real(context["root"],True)
    LOG=fresh_dir(root/"checkpoint")
    material=parse(read(root/"preparation/materialization-complete.json"))
    need(material.get("status")=="EXACT_INPUTS_MATERIALIZED_CORE_UNEXECUTED"
         and material.get("root_seed")==context["seed_pin"]
         and material.get("source")==context["self_pin"],"Checkpoint setup requires actual prepared originals")
    validation=validate_materialized(context)
    setup=context["manifest"]["checkpoint_setup"]
    need(set(setup)=={"contract","accounted_map","accepted_accounting_receipt","strict_sidecar_receipt"}
         and setup["contract"]==CHECKPOINT_CONTRACT
         and setup["accounted_map"]==context["manifest"]["migration_map"],
         "Exact final accounted-map checkpoint contract required")
    need(validation["native_input_review"].get("pre_guard_setup")=={
        "status":"ROOT_ACCEPTED_ACCOUNTED_MAP_AND_STRICT_SIDECAR",
        "candidate":context["manifest"]["candidate"],"setup":setup,
        "ordinary_checkpoint_setup_still_required":True},
        "Genuine Root INPUT review must bind the actual accounting and strict-sidecar originals")
    for role in ("accepted_accounting_receipt","strict_sidecar_receipt"):
        item=setup[role]
        need(item["path"] in context["input_paths"]
             and triple(item)==triple(context["input_paths"][item["path"]]),
             "Checkpoint prerequisite receipt is not a fixed original input")
        exact_local(item)
    write(LOG/"setup-contract.original.json",bound(root/"source/checkpoint-setup-contract.json",CHECKPOINT_CONTRACT))
    repo=root/"candidate"; map_path=repo/setup["accounted_map"]["path"]
    before_map=file_identity(map_path,160*1024**2)
    need(before_map==triple(setup["accounted_map"]),"Actual final map does not equal accepted accounted map")
    map_mode=stat.S_IMODE(map_path.stat().st_mode)
    sources={}
    for name,expected in CHECKPOINT_SOURCES.items():
        raw=read(repo/name,512*1024)
        need(pin(raw)==expected,"Unchanged canonical checkpoint source differs")
        saved=write(LOG/(Path(name).name+".original"),raw)
        sources[name]={"identity":pin(raw),"mode":stat.S_IMODE((repo/name).stat().st_mode),"original":saved}
    _,origin=git(repo,"remote","get-url","origin")
    need(origin.decode().strip()=="https://github.com/"+REPOSITORY+".git",
         "Exact credential-free isolated origin required")
    before=isolated_git_snapshot(repo,"before")
    need(before["head"]==context["manifest"]["candidate"]["commit"]
         and before["tree"]==context["manifest"]["candidate"]["tree"],"Checkpoint candidate differs")
    python=resolve_runtime("python3")
    list_path=LOG/"checkpoint-history.list.json"; material_path=LOG/"checkpoint-history.materialized.json"
    completed=False; caught=None; guard_failure=None; after=None; after_map=None; commits=[]
    try:
        list_argv=[python["path"],"-B","tools/checkpoint_history.py","--receipt",str(list_path),"--list-only"]
        _,listed_folder,listed_outcome=run_process("canonical-checkpoint-history-list",list_argv,repo,300)
        listed=parse(read(list_path,1024**2))
        need(listed.get("schema_version")==1 and listed.get("status")=="listed"
             and listed.get("native_verification")=="not-run" and listed.get("main_updated") is False
             and listed.get("fetched")==[],"Actual list-only receipt is incomplete")
        commits=listed.get("commits")
        need(isinstance(commits,list) and 1<=len(commits)<=256 and commits==sorted(set(commits))
             and all(isinstance(x,str) and re.fullmatch("[0-9a-f]{40}",x) for x in commits),
             "Complete finite sorted original checkpoint set required")
        ids=write(LOG/"selected-commit-ids.txt",("\n".join(commits)+"\n").encode("ascii"))
        batch_argv=["git","-c","core.fsmonitor=false","-c","gc.auto=0","-C",str(repo),
                    "cat-file","--batch-check=%(objectname) %(objecttype) %(objectsize)"]
        _,presence_folder,_=run_process("selected-history-before-types",batch_argv,repo,120,stdin_path=ids["path"])
        rows=read(presence_folder/"stdout",1024**2).decode("ascii").splitlines()
        need(len(rows)==len(commits),"Complete pre-setup object type observation required")
        presence=[]
        for commit,row in zip(commits,rows):
            fields=row.split()
            need(fields==[commit,"missing"] or (len(fields)==3 and fields[0]==commit
                 and fields[1]=="commit" and fields[2].isdigit()),"Selected original is not a commit or proved absence")
            presence.append({"commit":commit,"before_type_or_absence":"ABSENT" if fields[1]=="missing" else "commit",
                             "original_batch_stdout":str(presence_folder/"stdout")})
        record("required-commit-original-observation.json",{"commits":commits,"before":presence,
            "actual_list_receipt":{"path":str(list_path),**file_identity(list_path,1024**2)},
            "no_inferred_commit_set":True,"network_count":None})
        network=safe_environment()
        token=os.environ.get("GH_TOKEN","")
        need(token and "\r" not in token and "\n" not in token,"Historical object credential is unavailable")
        network.update(GIT_CONFIG_COUNT="1",GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                       GIT_CONFIG_VALUE_0="AUTHORIZATION: basic "+
                           base64.b64encode(("x-access-token:"+token).encode()).decode())
        material_argv=[python["path"],"-B","tools/checkpoint_history.py","--receipt",str(material_path)]
        _,material_folder,material_outcome=run_process("canonical-checkpoint-history-materialize",
            material_argv,repo,1800,environment=network)
        result=parse(read(material_path,1024**2))
        need(result.get("schema_version")==1 and result.get("status")=="history-inputs-present"
             and result.get("native_verification")=="not-run" and result.get("main_updated") is False
             and result.get("commits")==commits and result.get("fetched")==commits,
             "Both complete actual canonical commit sets and visited entries must agree")
        after_argv=["git","-c","core.fsmonitor=false","-c","gc.auto=0","-C",str(repo),"cat-file","--batch"]
        _,objects_folder,_=run_process("selected-history-after-raw-commits",after_argv,repo,180,stdin_path=ids["path"])
        raw=read(objects_folder/"stdout",32*1024**2); offset=0; after_commits=[]
        for index,commit in enumerate(commits):
            end=raw.index(b"\n",offset); fields=raw[offset:end].decode("ascii").split(); offset=end+1
            need(len(fields)==3 and fields[0]==commit and fields[1]=="commit" and fields[2].isdigit(),
                 "Post-setup selected object is not its exact commit")
            size=int(fields[2]); need(0<size<=1024**2 and offset+size<len(raw),"Bounded complete raw commit required")
            body=raw[offset:offset+size]; offset+=size
            need(raw[offset:offset+1]==b"\n","Malformed raw commit delimiter"); offset+=1
            need(hashlib.sha1(b"commit "+str(size).encode()+b"\0"+body).hexdigest()==commit,
                 "Original raw commit identity differs")
            first=body.split(b"\n",1)[0].decode("ascii")
            need(re.fullmatch(r"tree [0-9a-f]{40}",first),"Actual selected commit tree is missing")
            after_commits.append({**presence[index],"after_type":"commit","after_tree":first[5:],
                "complete_raw_commit":pin(body),"original_batch_stdout":str(objects_folder/"stdout")})
        need(offset==len(raw),"Unconsumed raw original commit bytes")
        fsck_argv=["git","-c","core.fsmonitor=false","-c","gc.auto=0","-c","maintenance.auto=false",
            "-C",str(repo),"fsck","--connectivity-only","--no-dangling","--no-reflogs",*commits]
        _,fsck_folder,fsck_outcome=run_process("complete-selected-history-connectivity",fsck_argv,repo,300)
        record("selected-commit-after-observations.json",{"commits":after_commits,
            "actual_connectivity_outcome":fsck_outcome,"original_stdout":str(fsck_folder/"stdout"),
            "qualification":"Actual selected Git commit/tree/blob connectivity under the genuine shallow boundary.",
            "network_fetch_count":None,"canonical_fetched_field_means_visited_commits":True,
            "native_acceptance_claimed":False})
        completed=True

    except BaseException as error:
        caught={"type":type(error).__name__,"message":str(error)}
    finally:
        try:
            after_map=file_identity(map_path,160*1024**2)
            need(after_map==before_map and stat.S_IMODE(map_path.stat().st_mode)==map_mode,
                 "Final accounted map bytes/mode changed during setup")
            for name,expected in CHECKPOINT_SOURCES.items():
                need(file_identity(repo/name)==expected
                     and stat.S_IMODE((repo/name).stat().st_mode)==sources[name]["mode"],
                     "Canonical checkpoint source changed during setup")
            after=isolated_git_snapshot(repo,"after")
            need(after["head"]==before["head"] and after["tree"]==before["tree"]
                 and after["logical_refs"]==before["logical_refs"],"Setup changed HEAD/tree/refs")
            for name,old in before["files"].items():
                if name in ("shallow","FETCH_HEAD"):
                    continue
                current=after["files"][name]
                need({k:v for k,v in old.items() if k!="original"}
                     =={k:v for k,v in current.items() if k!="original"},
                     "Setup changed an unauthorized original Git control: "+name)
            validate_materialized(context)
        except BaseException as error:
            guard_failure={"type":type(error).__name__,"message":str(error)}
        receipt={"schema":"p196.final11.pre-guard-checkpoint-setup-receipt.v1",
            "status":"COMPLETE_CANONICAL_CONTEXTS_PRESENT" if completed and caught is None
                       and guard_failure is None else "FAILED_OR_INCOMPLETE",
            "candidate":context["manifest"]["candidate"],"setup":setup,"source":context["self_pin"],
            "root_seed":context["seed_pin"],"map_before":before_map,
            "map_after":after_map,"source_originals":sources,"git_before":before,"git_after":after,
            "actual_canonical_list":commits,"selected_contexts_completed":completed,
            "failure":caught,"after_guard_failure":guard_failure,
            "network_fetch_count":None,"canonical_fetched_means_visited_not_network":True,
            "canonical_helper_unchanged":True,"ordinary_original4d6_preliminary_pass_performed":False,
            "native_invocations":0,"original_endpoint_calls":0,"core_invocations":0,
            "final11_guard_measurements_must_follow":True,"independent_runtime_acceptance":None}
        saved=record("checkpoint-setup-receipt.json",receipt)
        if receipt["status"]=="COMPLETE_CANONICAL_CONTEXTS_PRESENT":
            record("checkpoint-complete.json",receipt)
    print(json.dumps({"status":receipt["status"],"receipt":saved},sort_keys=True))
    return 0 if receipt["status"]=="COMPLETE_CANONICAL_CONTEXTS_PRESENT" else 1

def main():
    global MODE
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("prepare","checkpoint","run","retain"))
    parser.add_argument("--seed",required=True)
    parser.add_argument("--seed-sha256",required=True)
    args=parser.parse_args(); MODE=args.mode
    need(re.fullmatch("[0-9a-f]{64}",args.seed_sha256),"Explicit genuine Root seed hash required")
    os.umask(0o077)
    for signum in (signal.SIGTERM,signal.SIGINT,signal.SIGHUP):
        signal.signal(signum,stop)
    started=utc_now(); code=1; failure=None
    try:
        seed_dir=real(Path(args.seed).parent,True)
        need(re.fullmatch(r"p196-final11-seed-[0-9]+-1",seed_dir.name)
             and seed_dir.parent==Path("/tmp"),"Exact fresh workflow seed directory required")
        code={"prepare":materialize,"checkpoint":checkpoint_contexts,"run":invoke,"retain":retain}[MODE](args)
        return code
    except BaseException as error:
        failure={"type":type(error).__name__,"message":str(error)}
        print(json.dumps({"status":"FAILED_OR_INCOMPLETE","mode":MODE,
                          "failure_type":type(error).__name__,"automatic_retry":False},sort_keys=True),
              file=sys.stderr)
        return 1
    finally:
        observation={"schema":"p196.final11.hosted-wrapper-mode-outcome.v1",
            "mode":MODE,"started_at":started,"finished_at":utc_now(),"elapsed_seconds":time.monotonic()-START,
            "wrapper_returncode":code if failure is None else 1,"failure":failure,
            "actual_command_count":len(COMMANDS),"root_seed_sha256":args.seed_sha256,
            "native_invocations":0,"original_endpoint_calls":0,"independent_actual_acceptance":None}
        try:
            write(Path(args.seed).parent/(MODE+"-wrapper-outcome.json"),encoded(observation))
        except BaseException:
            print(json.dumps({"status":"WRAPPER_OUTCOME_WRITE_FAILED","mode":MODE,
                              "runtime_acceptance":False},sort_keys=True),file=sys.stderr)
            raise SystemExit(1) from None


if __name__=="__main__":
    raise SystemExit(main())
