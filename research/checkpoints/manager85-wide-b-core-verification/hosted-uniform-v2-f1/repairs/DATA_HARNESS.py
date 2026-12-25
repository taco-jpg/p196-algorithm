#!/usr/bin/env python3
"""Fixed DATA-only acquisition and bounded metadata exercise. No native authority."""
import argparse, ast, base64, copy, hashlib, io, json, os, pathlib, re, resource
import runpy, selectors, signal, ssl, stat, subprocess, sys, sysconfig, time, traceback, types
import urllib.error, urllib.request
INPUTS = json.loads(r'''[{"argument":"program","filename":"program.py","git_blob":"b9b5486c39bb5a103fedbb14849715e2aa6c62cc","bytes":30743,"sha256":"0e0ca1667dc25bb38fba85fcb1bf56959e38b1b354c9637d7230851cbe56bd73"},{"argument":"sources","filename":"sources.json","git_blob":"8bc2d7738e129fb117caef77984b6e5178d29efc","bytes":241348,"sha256":"3d24db2c6fa89f50deb56ce3e2caf127581e40221005adb932f6d1ef2d69ed67"},{"argument":"readiness","filename":"readiness.json","git_blob":"4f3661bb3a8ba0d85610610dda277c2e61d5e04c","bytes":4936259,"sha256":"11ff810e06616a1417a78f6ffdcfe7af36e9c989bb87280d4093340d4e190f81"},{"argument":"delivery","filename":"delivery.json","git_blob":"9f8f4d70f3d640e1a412671b13af3196b990a2d3","bytes":33611,"sha256":"9cf565cf00c2d8f0559bbe45bdc35494599d4967c3e3ec56a1c6ff13f295b262"},{"argument":"diagnostic-capsule","filename":"diagnostic-capsule.json","git_blob":"a103c3d1326fb66e589c74698a5de93acc4d04e1","bytes":353499,"sha256":"753d7487d151b46aeb773e8d807416417126f631c9a5e02233f815ce1fc6b2f2"}]''')
REPOSITORY = "taco-jpg/p196-algorithm"
MEMORY_BYTES = 2147483648
WALL_SECONDS = 180
CLEANUP_SECONDS = 5
STREAM_LIMIT = 16777216
RESULT_LIMIT = 8388608
PROGRAM_STATUS = "PASS_DATA_DOWNSTREAM_METADATA_ONLY_HISTORICAL_AUTHORITY_EXPIRED"
def need(ok, message):
    if not ok:
        raise ValueError(message)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def canonical(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result
def decode(raw):
    def reject(value):
        raise ValueError("Nonfinite JSON")
    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=reject)
def read(path, limit, expected=None):
    need(path.is_absolute() and path.resolve(strict=True) == path, "Exact regular path required")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_NONBLOCK | os.O_CLOEXEC)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_size <= limit, "Regular bounded input required")
        raw = stream.read(limit + 1)
        after = os.fstat(stream.fileno())
    fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
    need(len(raw) == before.st_size and all(getattr(before,k) == getattr(after,k) for k in fields),
         "Original bytes changed during read")
    need(expected is None or sha(raw) == expected, "Pinned bytes differ")
    return raw
def write(path, raw):
    need(path.is_absolute() and path.parent.resolve(strict=True) == path.parent,
         "Exclusive owned output parent required")
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW | os.O_CLOEXEC, 0o600)
    try:
        view = memoryview(raw)
        while view:
            count = os.write(fd, view)
            need(count > 0, "Incomplete output")
            view = view[count:]
        os.fsync(fd)
    finally:
        os.close(fd)
    return {"path":str(path),"bytes":len(raw),"sha256":sha(raw)}
def identity():
    return {key:os.environ.get(key) for key in ("GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT",
            "GITHUB_SHA","GITHUB_REF","GITHUB_JOB","RUNNER_NAME")}
def limits():
    allowed = sorted(os.sched_getaffinity(0))
    need(bool(allowed), "No available CPU")
    os.sched_setaffinity(0, {allowed[0]})
    resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES, MEMORY_BYTES))
    resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS, WALL_SECONDS + CLEANUP_SECONDS))
    resource.setrlimit(resource.RLIMIT_CORE, (0,0))
    return {"cpu_affinity":sorted(os.sched_getaffinity(0)), "address_space_bytes_per_process":MEMORY_BYTES,
            "wall_seconds":WALL_SECONDS,"owned_group_cleanup_seconds":CLEANUP_SECONDS}
def root_path(value):
    run, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    need(re.fullmatch(r"[1-9][0-9]*",run) and re.fullmatch(r"[1-9][0-9]*",attempt), "Actual run identity required")
    expected = pathlib.Path(os.environ["RUNNER_TEMP"]) / ("manager181-uniform-downstream-data-" + run + "-" + attempt)
    root = pathlib.Path(value)
    need(root == expected and root.resolve(strict=True) == root and root.is_dir(), "Exact owned DATA root required")
    return root
def verified_inputs(root):
    records = {}
    for item in INPUTS:
        path = root / "inputs" / item["filename"]
        raw = read(path,item["bytes"],item["sha256"])
        need(len(raw)==item["bytes"], "Input byte count differs")
        records[item["argument"]] = {"path":str(path),"bytes":len(raw),"sha256":sha(raw)}
    return records

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, newurl):
        return None
def acquire(root, envelope):
    report = {"schema":"manager181-uniform-data-input-acquisition-v1",
              "status":"STARTED","actual_hosted_run":identity(),"files":[],
              "resource_limits":envelope,"archive_acquisitions":0,"native_calls":0,
              "started_unix_seconds":time.time(),"errors":[]}
    code = 1
    def expired(number, frame):
        raise TimeoutError("Fixed180-second DATA acquisition deadline")
    previous = signal.getsignal(signal.SIGALRM)
    signal.signal(signal.SIGALRM, expired)
    signal.setitimer(signal.ITIMER_REAL,WALL_SECONDS)
    try:
        (root/"inputs").mkdir(mode=0o700)
        token = os.environ.get("GITHUB_TOKEN")
        need(isinstance(token,str) and len(token)>0,"Read-only acquisition credential missing")
        opener = urllib.request.build_opener(NoRedirect(),urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        for item in INPUTS:
            url = "https://api.github.com/repos/" + REPOSITORY + "/git/blobs/" + item["git_blob"]
            request = urllib.request.Request(url,headers={"Authorization":"Bearer "+token,
                "Accept":"application/vnd.github+json","X-GitHub-Api-Version":"2022-11-28",
                "User-Agent":"manager181-fixed-data-exercise"})
            maximum = item["bytes"]*2+65536
            with opener.open(request,timeout=20) as response:
                need(response.status==200 and response.geturl()==url,"Unexpected fixed Git API response")
                raw = response.read(maximum+1)
            need(len(raw)<=maximum,"Git API body exceeds fixed bound")
            value = decode(raw)
            need(value["encoding"]=="base64" and value["sha"]==item["git_blob"]
                 and value["size"]==item["bytes"],"Git blob metadata differs")
            decoded = base64.b64decode(value["content"].replace("\n","").encode("ascii"),validate=True)
            need(len(decoded)==item["bytes"] and sha(decoded)==item["sha256"]
                 and hashlib.sha1(b"blob "+str(len(decoded)).encode()+b"\0"+decoded).hexdigest()==item["git_blob"],
                 "Complete immutable input differs")
            decoded.decode("utf-8")
            api_pin = write(root/"inputs"/(item["filename"]+".api.json"),raw)
            pin = write(root/"inputs"/item["filename"],decoded)
            if item["filename"]=="program.py":
                ast.parse(decoded.decode("utf-8"),filename=item["filename"],mode="exec")
            report["files"].append({**item,"status":"EXACT_FULL_BODY_VERIFIED",
                                    "local":pin,"original_api_response":api_pin})
        del token,request,opener
        need(len(report["files"])==5,"Exact five immutable input bodies required")
        report["status"]="PASS_EXACT_FIVE_DATA_INPUTS_NO_NATIVE"
        code=0
    except BaseException as error:
        report["status"]="FAILED_DATA_ACQUISITION_NO_NATIVE"
        report["errors"].append({"error_type":type(error).__name__,"message":str(error)[:2048]})
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,previous)
        report["finished_unix_seconds"]=time.time()
        report["actual_exit_code"]=code
        pin=write(root/"acquisition-result.json",canonical(report))
    print(json.dumps({"status":report["status"],"receipt":pin,"native_calls":0},sort_keys=True))
    return code

def child(root, expected_self):
    need(not any(os.environ.get(k) for k in ("GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN",
         "ACTIONS_ID_TOKEN_REQUEST_TOKEN")),"Credential present in DATA reader")
    records = verified_inputs(root)
    program=root/"inputs"/"program.py"
    result=root/"evidence"/"result.json"
    expected_sources=next(x["sha256"] for x in INPUTS if x["argument"]=="sources")
    argv=[str(program),"--sources",records["sources"]["path"],"--expected-sources",expected_sources,
          "--readiness",records["readiness"]["path"],"--delivery",records["delivery"]["path"],
          "--diagnostic-capsule",records["diagnostic-capsule"]["path"],"--output",str(result)]
    allowed_reads={str(root/"inputs"/x["filename"]) for x in INPUTS}
    allowed_reads.add(str(root/"data_harness.py"))
    stdlib=pathlib.Path(sysconfig.get_path("stdlib")).resolve()
    violations=[]
    def audit_hook(event,args):
        denied=False
        if event.startswith(("socket.","subprocess.","os.exec","os.spawn","os.posix_spawn","pty.","ctypes.")):
            denied=True
        if event in ("os.system","os.fork","os.forkpty","os.remove","os.rename","os.rmdir","os.mkdir",
                     "os.chmod","os.chown","os.link","os.symlink","os.truncate","os.utime"):
            denied=True
        if event=="open":
            name,mode,flags=args
            if isinstance(name,(str,bytes,os.PathLike)):
                path=pathlib.Path(os.fsdecode(name))
                writable=isinstance(flags,int) and bool(flags&(os.O_WRONLY|os.O_RDWR|os.O_CREAT|os.O_TRUNC|os.O_APPEND))
                if writable:
                    denied=denied or path!=result or not (flags&os.O_EXCL and flags&os.O_NOFOLLOW)
                else:
                    absolute=path.absolute()
                    denied=denied or not (str(absolute) in allowed_reads or absolute==stdlib or stdlib in absolute.parents)
        if denied:
            violations.append(event)
            raise RuntimeError("Forbidden DATA-only action: "+event)
    sys.addaudithook(audit_hook)
    sys.argv=argv
    code=1
    try:
        runpy.run_path(str(program),run_name="__main__")
        code=0
    except SystemExit as error:
        code=error.code if isinstance(error.code,int) else 1
    except BaseException:
        traceback.print_exc()
        code=1
    if violations:
        print(json.dumps({"blocked_data_only_events":violations},sort_keys=True),file=sys.stderr)
        code=1
    return code

def execute(root,envelope,expected_self):
    record={"schema":"manager181-uniform-data-only-execution-outer-v1","status":"STARTED_DATA_ONLY",
            "actual_hosted_run":identity(),"started_unix_seconds":time.time(),"resource_limits":envelope,
            "python_data_processes":0,"native_calls":0,"controller_calls":0,"archive_acquisitions":0,
            "authorization_generated":False,"timed_out":False,"errors":[]}
    proc=None;selector=None;streams={};code=1;cleanup_error=None;original_handlers={}
    def interrupted(number,frame):
        raise InterruptedError("DATA outer received signal "+str(number))
    def group_kill():
        if proc is not None:
            try:os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError:pass
    try:
        need(not any(os.environ.get(k) for k in ("GITHUB_TOKEN","GH_TOKEN","ACTIONS_RUNTIME_TOKEN",
             "ACTIONS_ID_TOKEN_REQUEST_TOKEN")),"Credential present in execution step")
        acq=decode(read(root/"acquisition-result.json",1048576))
        need(acq["status"]=="PASS_EXACT_FIVE_DATA_INPUTS_NO_NATIVE"
             and acq["actual_hosted_run"]==identity(),"Actual acquisition binding missing")
        record["inputs_before"]=verified_inputs(root)
        evidence=root/"evidence";evidence.mkdir(mode=0o700)
        for name in ("stdout","stderr"):
            fd=os.open(evidence/(name+".log"),os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_CLOEXEC,0o600)
            streams[name]={"file":os.fdopen(fd,"wb",buffering=0),"digest":hashlib.sha256(),"bytes":0,"complete":False}
        env={k:os.environ[k] for k in ("RUNNER_TEMP","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT")}
        env.update(PATH="/usr/bin:/bin",LANG="C.UTF-8",LC_ALL="C.UTF-8",
                   PYTHONDONTWRITEBYTECODE="1",PYTHONNOUSERSITE="1")
        argv=[sys.executable,"-I","-B",str(root/"data_harness.py"),"child",
              "--root",str(root),"--expected-self",expected_self]
        record.update(actual_data_child_argv=argv,credential_variables_passed=[],child_environment_names=sorted(env))
        for number in (signal.SIGTERM,signal.SIGINT):
            original_handlers[number]=signal.getsignal(number);signal.signal(number,interrupted)
        proc=subprocess.Popen(argv,cwd=str(root),env=env,stdin=subprocess.DEVNULL,
                              stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
        record.update(python_data_processes=1,pid=proc.pid)
        selector=selectors.DefaultSelector()
        selector.register(proc.stdout,selectors.EVENT_READ,"stdout");selector.register(proc.stderr,selectors.EVENT_READ,"stderr")
        start=time.monotonic();deadline=start+WALL_SECONDS;ended=None
        while selector.get_map():
            if time.monotonic()>=deadline and proc.poll() is None:
                record["timed_out"]=True;group_kill()
            for key,unused in selector.select(timeout=0.25):
                block=os.read(key.fileobj.fileno(),65536);stream=streams[key.data]
                if not block:
                    selector.unregister(key.fileobj);stream["complete"]=True;continue
                need(stream["bytes"]+len(block)<=STREAM_LIMIT,"Bounded DATA stream exceeded")
                stream["file"].write(block);stream["digest"].update(block);stream["bytes"]+=len(block)
            if proc.poll() is not None:
                ended=ended or time.monotonic()
                if selector.get_map() and time.monotonic()-ended>CLEANUP_SECONDS:
                    raise RuntimeError("DATA child ended without complete pipe closure")
        record["program_returncode"]=proc.wait(timeout=CLEANUP_SECONDS)
        record["program_wall_seconds"]=time.monotonic()-start
    except BaseException as error:
        record["errors"].append({"error_type":type(error).__name__,"message":str(error)[:2048]})

    finally:
        for number in original_handlers:signal.signal(number,signal.SIG_IGN)
        if proc is not None:
            began=time.monotonic()
            try:
                group_kill();proc.wait(timeout=CLEANUP_SECONDS)
            except BaseException as error:
                cleanup_error={"error_type":type(error).__name__,"message":str(error)[:2048]}
            record["program_returncode"]=proc.poll()
            record["cleanup_seconds"]=time.monotonic()-began
            record["cleanup_status"]="OWNED_DATA_GROUP_KILLED_AND_CHILD_REAPED" if proc.poll() is not None and cleanup_error is None else "CLEANUP_INCOMPLETE"
            for pipe in (proc.stdout,proc.stderr):
                if pipe is not None:pipe.close()
        if selector is not None:selector.close()
        record["cleanup_error"]=cleanup_error;record["streams"]={}
        for name,stream in streams.items():
            stream["file"].flush();os.fsync(stream["file"].fileno());stream["file"].close()
            record["streams"][name]={"path":str(root/"evidence"/(name+".log")),
                "bytes":stream["bytes"],"sha256":stream["digest"].hexdigest(),"complete":stream["complete"]}
        for number,handler in original_handlers.items():signal.signal(number,handler)
    try:
        after=verified_inputs(root);record["inputs_after"]=after
        need(record.get("inputs_before")==after,"Pinned DATA inputs changed")
        result_path=root/"evidence"/"result.json"
        if result_path.exists():
            raw=read(result_path,RESULT_LIMIT);result=decode(raw)
            record["original_program_result"]={"path":str(result_path),"bytes":len(raw),"sha256":sha(raw),"status":result.get("status")}
            need(result["schema"]=="manager181-uniform-downstream-data-integration-review-v1","Unexpected DATA result schema")
            need(all(result[k]==0 for k in ("native_calls","controller_calls","authorize_calls",
                 "runtime_scans","network_calls","grant_generation","authorization_files_generated",
                 "original_receipts_reconstructed")),"Program exceeded passive DATA scope")
            need(result["new_mathematical_acceptance"] is False
                 and result["original_readiness_relabelled_as_current"] is False,"Historical authority relabeled")
            if result.get("status")==PROGRAM_STATUS:
                template=result["derived_argv_template_not_original_command"]
                need(result["failed_checks"]==0 and result["errors"]==[]
                     and result["derived_argv_is_executable"] is False
                     and len(template)==24 and template[0] is None and template[23] is None,
                     "No executable authorization or native argv may be exported")
            need(record["streams"]["stdout"]["bytes"]==len(raw)
                 and record["streams"]["stdout"]["sha256"]==sha(raw),
                 "Complete stdout does not exactly reproduce original result")
        else:
            record["original_program_result"]=None
            raise ValueError("Program result absent; original failure streams retained")
        need(record.get("program_returncode")==0 and not record["timed_out"]
             and record.get("cleanup_status")=="OWNED_DATA_GROUP_KILLED_AND_CHILD_REAPED"
             and all(s["complete"] for s in record["streams"].values())
             and record["errors"]==[] and result["status"]==PROGRAM_STATUS,
             "DATA program did not complete successfully")
        record["status"]="PASS_DATA_ONLY_INTEGRATION_NO_NATIVE_NO_AUTHORITY";code=0
    except BaseException as error:
        record["status"]="FAILED_DATA_EXECUTION_PREFIX_PRESERVED"
        record["errors"].append({"error_type":type(error).__name__,"message":str(error)[:2048]})
    record["wrapper_exit_code"]=code;record["finished_unix_seconds"]=time.time()
    pin=write(root/"execution-outer.json",canonical(record))
    print(json.dumps({"status":record["status"],"outer":pin,"program_result":record.get("original_program_result"),
                      "native_calls":0,"authorization_generated":False},sort_keys=True))
    return code

def export(root):
    names=("acquisition-result.json","execution-outer.json","evidence/result.json",
           "evidence/stdout.log","evidence/stderr.log")
    report={"schema":"manager181-uniform-data-exercise-export-v1","files":[],
            "native_calls":0,"new_authority":False,"source_only_history_relabelled":False}
    stop=os.urandom(16).hex();print("::stop-commands::"+stop)
    try:
        for name in names:
            path=root/name
            if not path.exists():
                report["files"].append({"path":name,"status":"NOT_PRESENT_OBSERVED"})
                continue
            raw=read(path,STREAM_LIMIT)
            try:
                body=raw.decode("utf-8");encoding="utf-8"
            except UnicodeDecodeError:
                body=canonical({"encoding":"base64","original_bytes":len(raw),
                    "original_sha256":sha(raw),"content":base64.b64encode(raw).decode("ascii")}).decode()
                encoding="original-base64-envelope"
            encoded=body.encode("utf-8")
            meta={"label":name,"bytes":len(encoded),"sha256":sha(encoded),"encoding":encoding}
            print("@@BEGIN_MANAGER181_UNIFORM_DATA_TEXT "+json.dumps(meta,sort_keys=True))
            sys.stdout.write(body)
            if not body.endswith("\n"):sys.stdout.write("\n")
            print("@@END_MANAGER181_UNIFORM_DATA_TEXT "+json.dumps({"label":name,"sha256":meta["sha256"]},sort_keys=True))
            report["files"].append({"path":name,"status":"COMPLETE_ORIGINAL_BYTES_EXPORTED",
                "bytes":len(raw),"sha256":sha(raw),"frame":meta})
    finally:
        print("::"+stop+"::")
    pin=write(root/"export-result.json",canonical(report))
    print(json.dumps({"export":pin,"native_calls":0},sort_keys=True))
    return 0

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=("acquire","run","child","export"))
    parser.add_argument("--root",required=True)
    parser.add_argument("--expected-self",required=True)
    args=parser.parse_args()
    root=root_path(args.root)
    need(pathlib.Path(__file__).resolve()==root/"data_harness.py","Exact isolated harness location required")
    raw=read(root/"data_harness.py",131072,args.expected_self)
    need(len(raw)>0,"Missing exact harness")
    envelope=limits()
    if args.mode=="acquire":return acquire(root,envelope)
    if args.mode=="run":return execute(root,envelope,args.expected_self)
    if args.mode=="child":return child(root,args.expected_self)
    return export(root)

if __name__=="__main__":
    raise SystemExit(main())
