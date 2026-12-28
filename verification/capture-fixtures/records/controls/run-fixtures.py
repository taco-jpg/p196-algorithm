#!/usr/bin/env python3
"""Run only the exact twenty owned preparation-capture SOURCE fixtures once."""
from pathlib import Path, PurePosixPath
from datetime import datetime, timezone
import argparse, ast, hashlib, json, os, re, resource, signal, stat, subprocess, sys, time

REPOSITORY = "taco-jpg/p196-algorithm"
AUTHOR = "/root/union_lean_inputs"
CONTROL_PARENT = "4c57e2cf5095ef56772ddf34d953a9a94ad3d2f2"
ASSEMBLY_FENCE = 24
TRANSPORT_FENCE = 26
MAX_INPUT = 32*1024**2
START = time.monotonic()
MODE = "fixtures"
SIGNAL = None
LOG = None
COMMANDS = []
INPUTS = {"fixtures/test_preparation_mode.py":{"bytes":26508,"sha256":"8139bc075b09897f6d9dcefbe93f8754312c592a9b09a8665089787cb89cc890","git_blob":"4a3f0deedfcea2525278e1089727c7aeb81ba598"},"fixtures/accounting.bootstrap.py":{"bytes":62695,"sha256":"1531bdf2d043a2aee8ed2d5451254886059a008a35e8953d32edaa6447433da0","git_blob":"de70407b4c93143f295955de7a8eb20b7e80c448"},"fixtures/prior-accounting.bootstrap.py":{"bytes":54543,"sha256":"1d0256475cd0fbbbacf3bd35b4a49dc01ff24a3e71606b11a2c4f2d75291ec66","git_blob":"d4ea0fe466285678b20e855c57a1a322f3f0d4c4"},"fixtures/accounting-workflow.template.yml":{"bytes":16228,"sha256":"0ee3f227aa2366615748be9087023aa98c88928cafae994747b92cab1745e853","git_blob":"ac9fbfd7d95a0721eb1e198be757b8b50b6f3b23"}}
EXPECTED_METHODS = ["test_01_exact_current_and_retained_prior_actions","test_02_candidate_data_slot_and_fences_stay_bound","test_03_exact_actual_source_binding","test_04_actual_workflow_action_guard","test_05_actual_materialize_request_guard","test_06_complete_proposed_251_export","test_07_wrong_state_and_count_rejected","test_08_escaped_duplicate_and_corrupt_rows_rejected","test_09_absence_is_not_acceptance","test_10_real_inventory_derived_boundary_and_old_limit","test_11_actual_materialization_command_bound","test_12_exact_fixed_capture_and_remote_complete_readbacks","test_13_actual_retain_publishes_before_forced_bulk_failure","test_14_absence_is_explicit_without_invented_outcome","test_15_redirected_and_shared_files_are_rejected","test_16_file_aggregate_and_changed_copy_boundaries","test_17_exact_phase_root_and_attempt_are_required","test_18_remote_failure_keeps_complete_local_originals","test_19_cumulative_custody_limits_do_not_expand","test_20_main_preserves_failure_and_captures_retain_exception"]
LIMITS = {"parent_cpu_seconds":180,"child_cpu_soft_seconds":120,"child_cpu_hard_seconds":121,"address_space_bytes":1073741824,"stack_bytes":67108864,"file_bytes":33554433,"open_files":256,"core_bytes":0,"parent_wall_seconds":240,"child_wall_seconds":180,"term_grace_seconds":10,"kill_reap_seconds":10,"accepted_stream_bytes":1048576,"hard_complete_stream_bytes":33554433,"result_bytes":262144,"control_file_bytes":131072,"control_entries":16,"job_minutes":15,"test_invocations":1,"required_test_methods":20}
WORKFLOW_TEMPLATE = {"bytes":3252,"sha256":"37d2cfcaff0f3e4d5bb2234a5ddab0cc54b29f82a0bd8a9b51f54fa42cae9f05","git_blob":"66f4f41c8236a626d54e679bf920e159e4636adc"}
CAPTURE_SOURCE = {"bytes":2992272,"sha256":"570f8eb3790d99fda5b89cc50a01d4b2c16c206f50397c8f258e58db2edcbe4e","git_blob":"c042ce58a9c5a2510c3822ccd9f0c28310f048a4"}

def need(ok, message):
    if not ok:
        raise ValueError(message)


def stop(signum, frame):
    global SIGNAL
    if SIGNAL is None:
        SIGNAL = signum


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


def safe_environment():
    env={k:os.environ[k] for k in ("PATH","HOME","LANG","LC_ALL","TMPDIR","TZ") if k in os.environ}
    env.update(PYTHONDONTWRITEBYTECODE="1",PYTHONNOUSERSITE="1",GIT_OPTIONAL_LOCKS="0",
        GIT_TERMINAL_PROMPT="0",GIT_NO_LAZY_FETCH="1",GIT_CONFIG_NOSYSTEM="1",
        GIT_CONFIG_GLOBAL="/dev/null",GIT_PROTOCOL_FROM_USER="0",GIT_ALLOW_PROTOCOL="https",
        GIT_LFS_SKIP_SMUDGE="1")
    return env


def clock(reserve=0):
    need(time.monotonic()-START+reserve < LIMITS["parent_wall_seconds"],
         "Fixture supervisor deadline")
    need(SIGNAL is None,"Fixture supervisor cancellation")


def fixture_limits():
    resource.setrlimit(resource.RLIMIT_CPU,(LIMITS["child_cpu_soft_seconds"],LIMITS["child_cpu_hard_seconds"]))
    resource.setrlimit(resource.RLIMIT_AS,(LIMITS["address_space_bytes"],LIMITS["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_STACK,(LIMITS["stack_bytes"],LIMITS["stack_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE,(LIMITS["file_bytes"],LIMITS["file_bytes"]))
    resource.setrlimit(resource.RLIMIT_NOFILE,(LIMITS["open_files"],LIMITS["open_files"]))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))


def run_process(label,argv,cwd,timeout,grace=20,environment=None,allow_failure=False,stdin_path=None):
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
                stdout=out,stderr=err,shell=False,start_new_session=True,preexec_fn=fixture_limits)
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


def instant(value):
    need(isinstance(value,str) and len(value)<=40 and value.endswith("Z"),"Strict UTC timestamp")
    return datetime.fromisoformat(value[:-1]+"+00:00")


def source_binding(control):
    return {"runner":pin(read(control/"controls/run-fixtures.py",LIMITS["control_file_bytes"])),
            "workflow_template":WORKFLOW_TEMPLATE,"fixture_inputs":INPUTS,
            "capture_source":CAPTURE_SOURCE,"limits":LIMITS}


def control_inventory(control):
    control=real(control,True); queue=[control]; count=0; rows={}
    expected=set(INPUTS)|{".github/workflows/preparation-capture-fixtures.yml",
        "controls/run-fixtures.py","controls/source-review.json","controls/authority.json"}
    while queue:
        directory=queue.pop(); before=stamp(directory.lstat())
        with os.scandir(directory) as entries:
            for item in entries:
                path=directory/item.name; value=path.lstat()
                if directory==control and item.name==".git":
                    need(stat.S_ISDIR(value.st_mode) and not stat.S_ISLNK(value.st_mode),"Real control Git directory")
                    continue
                count+=1
                need(count<=LIMITS["control_entries"] and value.st_uid==os.getuid()
                     and not stat.S_ISLNK(value.st_mode),"Bounded owned control tree")
                if stat.S_ISDIR(value.st_mode):
                    queue.append(path)
                else:
                    need(stat.S_ISREG(value.st_mode) and value.st_nlink==1
                         and not value.st_mode & 0o111,"Independent nonexecutable control")
                    name=path.relative_to(control).as_posix()
                    need(name in expected,"Unexpected control leaf")
                    raw=read(path,LIMITS["control_file_bytes"])
                    rows[name]={"identity":pin(raw),"stamp":list(stamp(path.lstat()))}
        need(stamp(directory.lstat())==before,"Control directory changed")
    need(set(rows)==expected and len(rows)==8,"Exact eight control leaves")
    for name,identity in INPUTS.items():
        need(rows[name]["identity"]==identity,"Exact fixture input differs: "+name)
    return rows


def authenticate(control):
    need(os.environ.get("GITHUB_REPOSITORY")==REPOSITORY
         and os.environ.get("GITHUB_EVENT_NAME")=="push"
         and os.environ.get("GITHUB_RUN_ATTEMPT")=="1","Exact first-push fixture context")
    branch=os.environ["P196_FIXTURE_BRANCH"]
    need(re.fullmatch("maintenance/preparation-capture-fixtures-[0-9a-f]{32}",branch)
         and os.environ.get("GITHUB_REF")=="refs/heads/"+branch,"Fixture control branch differs")
    event=parse(read(os.environ["GITHUB_EVENT_PATH"],8*1024**2))
    head=os.environ.get("GITHUB_SHA","")
    need(re.fullmatch("[0-9a-f]{40}",head) and event.get("created") is True
         and event.get("deleted") is False and event.get("forced") is False
         and event.get("before")=="0"*40 and event.get("after")==head
         and event.get("ref")=="refs/heads/"+branch,"One new-branch original attempt only")
    rows=control_inventory(control)
    expected_env={"P196_FIXTURE_RUNNER_SHA256":"controls/run-fixtures.py",
        "P196_FIXTURE_SOURCE_SHA256":"controls/source-review.json",
        "P196_FIXTURE_AUTHORITY_SHA256":"controls/authority.json"}
    for key,name in expected_env.items():
        wanted=os.environ.get(key,"")
        need(re.fullmatch("[0-9a-f]{64}",wanted) and rows[name]["identity"]["sha256"]==wanted,
             "Exact genuine control hash remains unbound or differs")
    workflow=read(control/".github/workflows/preparation-capture-fixtures.yml",LIMITS["control_file_bytes"]).decode("utf-8")
    for key in ("P196_FIXTURE_BRANCH",*expected_env):
        literal="      "+key+": '"+os.environ[key]+"'"
        need(workflow.count(literal)==1,"Exact whole workflow render selector")
        workflow=workflow.replace(literal,"      "+key+": 'UNBOUND'",1)
    need(pin(workflow.encode())==WORKFLOW_TEMPLATE,"Whole workflow template inverse differs")
    review_raw=read(control/"controls/source-review.json",LIMITS["control_file_bytes"])
    authority_raw=read(control/"controls/authority.json",LIMITS["control_file_bytes"])
    public_authority(review_raw); public_authority(authority_raw)
    review=parse(review_raw); authority=parse(authority_raw); binding=source_binding(control)
    need(review.get("status")=="PASS" and review.get("purpose")=="PREPARATION_CAPTURE_FIXTURE_SOURCE"
         and review.get("reviewer_task") in ("/root","/root/prior_migration_review","/root/portable_final_gate_context")
         and review.get("reviewer_task")!=AUTHOR and review.get("binding")==binding,
         "Genuine independent exact fixture SOURCE review required")
    need(authority.get("schema")=="p196.preparation-capture-fixture-authority.v1"
         and authority.get("issuer_task")=="/root" and authority.get("enabled") is True
         and authority.get("source_review")==pin(review_raw)
         and authority.get("subject")==binding and authority.get("control_branch")==branch
         and authority.get("expected_parent")==CONTROL_PARENT,"Fresh exact Root fixture authority required")
    need(authority.get("owner")=={"executor":"301","assembly_fence":ASSEMBLY_FENCE,"transport_fence":TRANSPORT_FENCE},
         "Current Root ownership differs")
    scope={"test_invocations":1,"run_attempt":1,"worker_invocations":0,"native_invocations":0,
           "original_requests":0,"ref_mutations":0,"canonical_writes":0}
    need(authority.get("scope")==scope,"Finite fixture-only authority scope")
    issued=instant(authority.get("issued_at")); expires=instant(authority.get("expires_at"))
    now=datetime.now(timezone.utc)
    need(issued<=now<expires and 0<(expires-issued).total_seconds()<=1800
         and (expires-now).total_seconds()>=LIMITS["parent_wall_seconds"],"Finite current grant window")
    source_ast=ast.parse(read(control/"fixtures/test_preparation_mode.py",LIMITS["control_file_bytes"]))
    classes=[n for n in source_ast.body if isinstance(n,ast.ClassDef) and n.name=="PreparationModeTests"]
    need(len(classes)==1,"Exact test class")
    methods=[n.name for n in classes[0].body if isinstance(n,ast.FunctionDef) and n.name.startswith("test_")]
    need(methods==EXPECTED_METHODS and len(methods)==20,"Exact twenty SOURCE methods")
    document(LOG/"authentication.json",{"status":"AUTHENTICATED_FIXTURE_ONLY_NOT_TEST_RESULT",
        "source_review":pin(review_raw),"authority":pin(authority_raw),"binding":binding,
        "control_commit":head,"control_parent_requires_external_actual_review":CONTROL_PARENT,
        "control_branch":branch,"run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":1,"files":rows})
    write(LOG/"source-review.original.json",review_raw)
    write(LOG/"authority.original.json",authority_raw)
    return rows


def execute(control,case):
    before=authenticate(control)
    argv=[sys.executable,"-B",str(control/"fixtures/test_preparation_mode.py"),
          "--bootstrap",str(control/"fixtures/accounting.bootstrap.py"),
          "--prior-bootstrap",str(control/"fixtures/prior-accounting.bootstrap.py"),
          "--workflow",str(control/"fixtures/accounting-workflow.template.yml")]
    env=safe_environment(); env["TMPDIR"]=str(case/"temporary")
    code,folder,outcome=run_process("exact-twenty-preparation-capture-SOURCE-fixtures",argv,
        control,LIMITS["child_wall_seconds"],grace=LIMITS["term_grace_seconds"],
        environment=env,allow_failure=True)
    stdout=read(folder/"stdout",LIMITS["hard_complete_stream_bytes"])
    stderr=read(folder/"stderr",LIMITS["hard_complete_stream_bytes"])
    after=control_inventory(control)
    need(after==before,"Fixture control/input poststate changed")
    exact_footer=re.search(rb"\nRan 20 tests in [0-9]+(?:\.[0-9]+)?s\n\nOK\n\Z",stderr) is not None
    within=(len(stdout)<=LIMITS["accepted_stream_bytes"] and len(stderr)<=LIMITS["accepted_stream_bytes"])
    boundary=(len(stdout)>=LIMITS["hard_complete_stream_bytes"] or
              len(stderr)>=LIMITS["hard_complete_stream_bytes"] or code==-signal.SIGXFSZ)
    passed=(code==0 and outcome["interruption"] is None and outcome["error"] is None
            and outcome["direct_child_reaped"] is True and stdout==b"" and exact_footer and within)
    return {"schema":"p196.preparation-capture-fixture-result.v1",
        "status":"PASSED_EXACT_TWENTY_SOURCE_FIXTURES" if passed else "FAILED_SOURCE_FIXTURE_GATE",
        "passed":passed,"required_test_methods":20,"observed_successful_methods":20 if passed else None,
        "actual_child_returncode":code,"direct_child_reaped":outcome["direct_child_reaped"],
        "interruption":outcome["interruption"],"error":outcome["error"],
        "complete_stdout":pin(stdout),"complete_stderr":pin(stderr),
        "accepted_stream_bounds_satisfied":within,"hard_capture_boundary_observed":boundary,
         "output_truncated":None if boundary else False,"complete_command_streams_claimed":not boundary,
        "source_poststate_equal":True,"argv":argv,"command_observation":str(folder/"outcome.json"),
        "elapsed_seconds":outcome["elapsed_seconds"],"limits":LIMITS,"fixture_inputs":INPUTS,
        "worker_invocations":0,"native_invocations":0,"original_requests":0,
        "canonical_writes":0,"ref_mutations":0,"capture_retention_runtime_acceptance":False}


def main():
    global LOG
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--control-root",required=True); parser.add_argument("--evidence-root",required=True)
    args=parser.parse_args()
    signal.signal(signal.SIGTERM,stop); signal.signal(signal.SIGINT,stop)
    result=None; code=1
    try:
        run=os.environ.get("GITHUB_RUN_ID",""); attempt=os.environ.get("GITHUB_RUN_ATTEMPT","")
        need(re.fullmatch("[1-9][0-9]*",run) and attempt=="1","Bounded evidence run/attempt")
        temporary=real(os.environ["RUNNER_TEMP"],True)
        case=real(temporary/("p196-capture-fixtures-"+run+"-"+attempt),True)
        need(Path(os.environ["P196_FIXTURE_CASE"]).absolute()==case,"Exact owned fixture case")
        evidence=real(args.evidence_root,True)
        need(evidence==case/"evidence","Fixed evidence path")
        LOG=evidence
        real(case/"temporary",True)
        control=real(args.control_root,True)
        need(control==Path(os.environ["GITHUB_WORKSPACE"]).absolute()/"control","Exact isolated control checkout")
        resource.setrlimit(resource.RLIMIT_CPU,(LIMITS["parent_cpu_seconds"],LIMITS["parent_cpu_seconds"]))
        resource.setrlimit(resource.RLIMIT_AS,(LIMITS["address_space_bytes"],LIMITS["address_space_bytes"]))
        resource.setrlimit(resource.RLIMIT_FSIZE,(LIMITS["file_bytes"],LIMITS["file_bytes"]))
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        result=execute(control,case)
        code=0 if result["passed"] else 1
    except BaseException as error:
        result={"schema":"p196.preparation-capture-fixture-result.v1","status":"FAILED_FIXTURE_SUPERVISOR",
            "passed":False,"error_type":type(error).__name__,"error":str(error),
            "required_test_methods":20,"observed_successful_methods":None,"signal":SIGNAL,
            "command_observations":COMMANDS,"worker_invocations":0,"native_invocations":0,
            "original_requests":0,"canonical_writes":0,"ref_mutations":0,
            "complete_command_streams_claimed":False}
        print("Fixture supervisor failed: "+type(error).__name__+": "+str(error),file=sys.stderr)
        code=128+SIGNAL if SIGNAL is not None else 1
    if LOG is not None:
        raw=encoded(result)
        need(len(raw)<=LIMITS["result_bytes"],"Bounded complete fixture result")
        write(LOG/"result.json",raw)
    return code


if __name__=="__main__":
    raise SystemExit(main())
