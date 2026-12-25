#!/usr/bin/env python3
"""Bounded current LOCAL prefix83 outer launcher; no proof acceptance is inferred."""
import hashlib, json, os, pathlib, re, selectors, signal, subprocess, sys, time
import argparse, stat
sys.dont_write_bytecode = True

root=pathlib.Path("/dev/shm/manager181_prefix83_local_7862")
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument("--config",required=True)
parser.add_argument("--expected-config",required=True)
args=parser.parse_args()
evidence,packet=None,root/"execution"/"packet"
def canonical(value):
    return (json.dumps(value,sort_keys=True,indent=2,ensure_ascii=False)+"\n").encode()
record = {"schema": "manager181-prefix83-local-original-outer-v1",
          "status": "PRELAUNCH_NO_NATIVE_PROCESS", "started_unix_time": time.time(),
          "controller_invocations": 0, "returncode": None, "pid": None,
          "timeout_seconds": 3000, "termination_grace_seconds": 60,
          "timeout_occurred": False, "forced_kill": False,
          "native_stage_cleanup_claimed_by_wrapper": False,
          "mathematical_acceptance": False}
proc, output, selector = None, None, None
stream_digest, stream_bytes = hashlib.sha256(), 0
exit_code = 1
def need(ok, message):
    if not ok:
        raise ValueError(message)
def write(path, value):
    with open(path, "x") as stream:
        json.dump(value, stream, sort_keys=True, indent=2)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
def body(path, limit):
    fd=os.open(path,os.O_RDONLY|os.O_NOFOLLOW|os.O_NONBLOCK)
    with os.fdopen(fd,"rb") as stream:
        info=os.fstat(stream.fileno())
        need(stat.S_ISREG(info.st_mode) and not(stat.S_IMODE(info.st_mode)&0o022)
             and info.st_size<=limit,"Unsafe or oversized control body")
        raw=stream.read(limit+1)
    need(len(raw)==info.st_size and len(raw)<=limit,"Incomplete bounded control body")
    return raw,hashlib.sha256(raw).hexdigest()
def send(sig):
    try:
        os.killpg(proc.pid, sig)
    except ProcessLookupError:
        pass
interrupted = False
def interrupted_handler(number, frame):
    global interrupted
    if interrupted:
        return
    interrupted = True
    raise InterruptedError("Outer received signal " + str(number))
signal.signal(signal.SIGTERM, interrupted_handler)
signal.signal(signal.SIGINT, interrupted_handler)
try:
    config_path=pathlib.Path(args.config)
    need(config_path==root/"authority"/"outer-launch-config.json","Wrong exact local configuration path")
    for directory in (root,root/"authority",root/"execution"):
        info=directory.lstat()
        need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode)
             and info.st_uid==info.st_gid==1000 and not(stat.S_IMODE(info.st_mode)&0o022),
             "Unsafe actual local directory")
    raw,identity=body(config_path,1048576)
    need(identity==args.expected_config,"Actual outer configuration changed")
    config=json.loads(raw)
    need(config["schema"]=="manager181-prefix83-local-outer-launch-config-v1"
         and config["execution_mode"]=="LOCAL_OWNED_RUNTIME"
         and config["native_allocation_event"]==7862 and config["native_fence"]==1
         and config["native_task_id"]=="p196-c3-prefix-three-terminals-native-2-9-r181"
         and config["owner_agent_number"]==181
         and config["native_scope_sha256"]=="6f90918c16710d2d2dac1d62f7fa99ff597ccfabcf47c808aa5ed3de1f9dc3d0",
         "Wrong corrected local source/task")
    need(body(pathlib.Path(__file__),1048576)[1]==config["outer_source_sha256"],"Outer source changed")
    need(sys.executable=="/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12"
         and body(pathlib.Path(sys.executable),67108864)[1]=="ffa91f4fb142089dcfe1b2b874ce8641ef1a6f55c2505b8a81ca687ed7b8e796",
         "Actual Python executable changed")
    need(type(config["latest_launch_unix_seconds"]) in (int,float)
         and time.time()<=config["latest_launch_unix_seconds"],"Fresh launch evidence expired")
    label=config["attempt_id"]
    need(isinstance(label,str) and re.fullmatch(r"prefix83local_[A-Za-z0-9][A-Za-z0-9_-]{0,56}",label),
         "Invalid actual local attempt label")
    attempt=root/"execution"/"attempts"/label
    need(not attempt.exists(),"Fresh original local attempt required")
    auth_path=root/"authority"/"authorization.json"
    auth_raw,auth_sha=body(auth_path,1048576);auth=json.loads(auth_raw)
    need(auth_sha==config["authorization_sha256"] and auth["attempt_id"]==label
         and auth["schema"]=="manager181-c3-prefix83-local-native-authorization-v1"
         and auth["activation_enabled"] is True and auth["native_allocation_event"]==7862
         and auth["native_scope_sha256"]==config["native_scope_sha256"]
         and auth["native_fence"]==1 and auth["executor_agent_number"]==181
         and auth["historical_grant_reused"] is False,"Wrong actual current local authorization")
    need(type(auth["current_scope_event"]) is int and auth["current_scope_event"]>7862
         and config["current_scope_event"]==auth["current_scope_event"]==auth["priority_order_event"]
         and type(auth["final_grant_event"]) is int and auth["final_grant_event"]>auth["current_scope_event"]
         and config["final_grant_event"]==auth["final_grant_event"],
         "Actual local scope/grant event identities differ")
    admission_raw,admission_sha=body(root/"local_admission"/"host-admission.json",1048576)
    admission=json.loads(admission_raw)
    need(admission_sha==config["host_admission_sha256"]==auth["host_admission_sha256"]
         and hashlib.sha256(canonical(admission["actual_local_execution"])).hexdigest()==config["actual_local_execution_sha256"]
         and admission.get("actual_hosted_run") is None and admission.get("workflow_run") is None,
         "Actual local admission identity changed")
    review_raw,review_sha=body(pathlib.Path(auth["independent_review_path"]),1048576);review=json.loads(review_raw)
    need(review_sha==auth["independent_review_sha256"]==config["independent_review_sha256"]
         and review["status"]=="PASS_EXACT_LOCAL_CONTROL_AND_DATA_GUARDS_NO_NATIVE"
         and review["controller_sha256"]==config["controller_sha256"]
         and review["outer_source_sha256"]==config["outer_source_sha256"]
         and review["manifest_sha256"]==config["inactive_manifest_sha256"]
         and review["host_admission_sha256"]==admission_sha
         and review["actual_local_execution_sha256"]==config["actual_local_execution_sha256"]
         and review["blockers"]==[] and review["native_calls"]==0,
         "Exact independent local review mismatch")
    runtime=pathlib.Path("/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime")
    pairs=[
      ("packet",str(packet)),("inputs",str(attempt/"inputs")),
      ("toolchain",str(runtime/"toolchain")),("checker",str(runtime/"checker/.lake/build/bin/lean4checker")),
      ("runtime-receipt",str(packet/"evidence/runtime_fresh_intake.json")),("output",str(attempt/"evidence")),
      ("authorization",str(auth_path)),("expected-manifest",config["active_manifest_sha256"]),
      ("expected-runtime-receipt","0412d1f1c6cd840a44ffbef95d466d5385baea48f5b59197b7451b32ecb83d1f"),
      ("expected-authorization",auth_sha)]
    expected=[sys.executable,"-I","-B",str(packet/"gate.py")]
    for key,value in pairs:expected.extend(["--"+key,value])
    need(config["controller_argv"]==expected and config["cwd"]==str(root/"execution"),
         "Entire validated local argv or CWD differs")
    need(config["timeout_seconds"]==3000 and config["termination_grace_seconds"]==60,"Outer bounds changed")
    need(body(packet/"gate.py",1048576)[1]==config["controller_sha256"]==auth["controller_sha256"]
         and body(packet/"input-manifest.json",1048576)[1]==config["active_manifest_sha256"]==auth["manifest_sha256"],
         "Actual local control bytes changed")
    need(re.fullmatch(r"[a-f0-9]{40}",config["source_commit"]) is not None,"Actual source commit required")
    outer_parent=root/"outer"
    if not outer_parent.exists():outer_parent.mkdir(mode=0o700)
    info=outer_parent.lstat()
    need(stat.S_ISDIR(info.st_mode) and not stat.S_ISLNK(info.st_mode)
         and info.st_uid==info.st_gid==1000 and not(stat.S_IMODE(info.st_mode)&0o022),"Unsafe outer parent")
    evidence=outer_parent/label;evidence.mkdir(mode=0o700)
    record.update(controller_argv=expected,attempt_id=label,attempt_directory=str(attempt),
                  launch_config_sha256=identity,authorization_sha256=auth_sha,
                  cwd=str(root/"execution"),host_admission_sha256=admission_sha,
                  actual_local_execution_sha256=config["actual_local_execution_sha256"],
                  source_commit=config["source_commit"],controller_sha256=config["controller_sha256"],
                  active_manifest_sha256=config["active_manifest_sha256"],
                  native_allocation_event=7862,current_scope_event=config["current_scope_event"],
                  final_grant_event=config["final_grant_event"],outer_source_sha256=config["outer_source_sha256"],
                  execution_mode="LOCAL_OWNED_RUNTIME",native_fence=1,
                  native_scope_sha256=config["native_scope_sha256"],
                  source_provenance_kind="GIT_CHECKPOINT_OF_MATERIALIZED_LOCAL_PACKET",
                  credential_material_created=False,hosted_run=None,workflow_run=None,
                  child_environment={"PATH":"/usr/local/bin:/usr/bin:/bin","LC_ALL":"C.UTF-8","TZ":"UTC",
                                     "PYTHONNOUSERSITE":"1","PYTHONDONTWRITEBYTECODE":"1"})
    write(evidence / "native_outer_prelaunch.json", record)
    output = open(evidence / "native.full.log", "xb", buffering=0)
    env = dict(record["child_environment"])
    proc = subprocess.Popen(expected, cwd=str(root / "execution"), env=env,
                            stdin=subprocess.DEVNULL, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, start_new_session=True)
    record.update(status="LOCAL_CONTROLLER_RUNNING", controller_invocations=1, pid=proc.pid)
    write(evidence / "native_outer_started.json", record)
    selector = selectors.DefaultSelector()
    selector.register(proc.stdout, selectors.EVENT_READ)
    started = time.monotonic()
    deadline, term_at, ended_at = started + 3000, None, None
    pipe_complete = False
    while True:
        now = time.monotonic()
        if now >= deadline and proc.poll() is None and term_at is None:
            record["timeout_occurred"] = True
            term_at = now
            send(signal.SIGTERM)
        if term_at is not None and now - term_at >= 60 and proc.poll() is None:
            record["forced_kill"] = True
            send(signal.SIGKILL)
        for key, unused in selector.select(timeout=0.5):
            block = os.read(key.fileobj.fileno(), 65536)
            if block:
                output.write(block)
                stream_digest.update(block)
                stream_bytes += len(block)
                sys.stdout.buffer.write(block)
                sys.stdout.buffer.flush()
            else:
                selector.unregister(key.fileobj)
                pipe_complete = True
        if proc.poll() is not None:
            ended_at = ended_at or time.monotonic()
            if pipe_complete:
                break
            if time.monotonic() - ended_at > 15:
                raise RuntimeError("Controller exited but output pipe did not close")
    record["returncode"] = proc.wait(timeout=1)
    record["output_pipe_complete"] = pipe_complete
    record["status"] = "LOCAL_CONTROLLER_TERMINATED_TIMEOUT" if record["timeout_occurred"] else "LOCAL_CONTROLLER_COMPLETED"
    exit_code = 0 if record["returncode"] == 0 and not record["timeout_occurred"] else 1
except BaseException as error:
    record.update(status="OUTER_FAILED_OR_INTERRUPTED",
                  error_type=type(error).__name__, error=str(error)[:2048])
    exit_code = 1
finally:
    signal.signal(signal.SIGTERM, signal.SIG_IGN)
    signal.signal(signal.SIGINT, signal.SIG_IGN)
    if proc is not None:
        if proc.poll() is None:
            send(signal.SIGTERM)
            try:
                proc.wait(timeout=60)
            except subprocess.TimeoutExpired:
                record["forced_kill"] = True
                send(signal.SIGKILL)
                try:
                    proc.wait(timeout=10)
                except subprocess.TimeoutExpired:
                    record["outer_process_reap_failed"] = True
        record["returncode"] = proc.poll()
        record["outer_process_reaped"] = proc.poll() is not None
        if proc.stdout is not None:
            proc.stdout.close()
    if selector is not None:
        selector.close()
    if output is not None:
        output.flush()
        os.fsync(output.fileno())
        output.close()
    record["stream"] = {
        "path": str(evidence / "native.full.log") if output is not None else None,
        "bytes": stream_bytes, "sha256": stream_digest.hexdigest(),
        "complete_pipe_observed": record.get("output_pipe_complete", False)}
    record["finished_unix_time"] = time.time()
    record["wrapper_exit_code"] = exit_code
    if evidence is not None:
        write(evidence / "native_outer_terminal.json", record)
print(json.dumps(record, sort_keys=True))
raise SystemExit(exit_code)
