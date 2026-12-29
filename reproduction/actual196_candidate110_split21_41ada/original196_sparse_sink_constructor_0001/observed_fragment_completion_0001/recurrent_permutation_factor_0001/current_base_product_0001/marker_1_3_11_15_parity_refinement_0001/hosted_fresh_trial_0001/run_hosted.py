#!/usr/bin/env python3
"""One distinct hosted scope. No result JSON parser; startup and trial have separate counters."""
import hashlib
import json
import os
from pathlib import Path
import resource
import shutil
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.request
HERE=Path(__file__).absolute().parent
CONTROLS_SHA="279e4de77f3ecf0710548ae6fafb5769434c8138784703d5e767f0f7a5fdbea9"
if hashlib.sha256((HERE/"hosted_controls.py").read_bytes()).hexdigest()!=CONTROLS_SHA:
    raise RuntimeError("CURRENT_CONTROLS_SOURCE_IDENTITY")
from hosted_controls import (load_controls,exact,three,PACKAGE,WORKSPACE,OUTPUT,SCOPE,INPUT_SCOPE,
    BRANCH,WORKFLOW,EXECUTION_POLICY,EXPECTED_INPUTS)
from cohort_common import (need,parse,encode,pin,file_pin,compare,read,save,write_new,copy_new,
    regular,inventory,HEX40,relative)
MiB=1048576
METADATA_ATTEMPTED=False
ACTUAL=None
ACTIVE_PID=None
STATE={"phase":"NOT_ENTERED","startup_attempts":0,"startup_processes":0,
       "trial_attempts":0,"trial_processes":0,"input_copy_completed":False}
BEFORE=None
OUTPUT_OWNED=False
PHASE_NUMBER=0
require=need
pin_bytes=pin

def write_once(name,value):
    need(type(name) is str and "/" not in name and "\\" not in name,"OWNED_BASENAME")
    raw=encode(value);need(len(raw)<=MiB,"SMALL_METADATA_CAP")
    return write_new(OUTPUT/name,raw)

def hex_string(value,n):
    return type(value) is str and len(value)==n and all(c in "0123456789abcdef" for c in value)

def phase(name):
    global PHASE_NUMBER
    STATE["phase"]=name;PHASE_NUMBER+=1
    write_once("phase_%03d.json"%PHASE_NUMBER,
      {"phase":name,"counts":dict(STATE),"epoch_ms":int(time.time()*1000),"actual":ACTUAL})

def runtime():
    actual={"candidate_sha":os.environ.get("GITHUB_SHA"),"run_id":os.environ.get("GITHUB_RUN_ID"),
            "attempt":os.environ.get("GITHUB_RUN_ATTEMPT"),"event":os.environ.get("GITHUB_EVENT_NAME"),
            "branch":os.environ.get("GITHUB_REF_NAME"),"repository":os.environ.get("GITHUB_REPOSITORY"),
            "logical_job":os.environ.get("GITHUB_JOB")}
    require(Path(os.environ.get("GITHUB_WORKSPACE",""))==WORKSPACE and
            Path(__file__).absolute()==PACKAGE/"run_hosted.py","exact hosted paths")
    require(actual["repository"]=="taco-jpg/p196-algorithm" and actual["branch"]==BRANCH and
            actual["attempt"]=="1" and actual["event"]=="push" and
            actual["logical_job"]=="run-marker-1-3-11-15-parity" and
            hex_string(actual["candidate_sha"],40) and
            isinstance(actual["run_id"],str) and actual["run_id"].isdigit() and
            not actual["run_id"].startswith("0") and int(actual["run_id"])<=9007199254740991,"exact current hosted tuple")
    require(os.environ.get("GITHUB_WORKFLOW_REF")==
            "taco-jpg/p196-algorithm/"+WORKFLOW+"@refs/heads/"+BRANCH,"exact workflow ref")
    head=subprocess.run(["git","rev-parse","HEAD","HEAD^@"],cwd=WORKSPACE,
                        capture_output=True,text=True,timeout=10,check=True).stdout.splitlines()
    require(len(head)==2 and head[0]==actual["candidate_sha"] and hex_string(head[1],40),
            "actual candidate and sole prepared parent")
    return actual,head[1]


def current_job(actual, parent, auth):
    global METADATA_ATTEMPTED
    require(not METADATA_ATTEMPTED, "current job metadata already entered")
    require(auth.get("runtime_projection_authorized") is True, "explicit Root current tuple projection")
    endpoint="/repos/taco-jpg/p196-algorithm/actions/runs/"+actual["run_id"]+"/attempts/1/jobs?per_page=100"
    write_once("current_job_metadata_claim.json", {"status":"ATTEMPTED_CLOSED_NO_RETRY","endpoint":endpoint,
        "maximum_GETs":1,"retry_budget":0,"Root_reservation_commit":auth["Root_reservation_commit"]})
    METADATA_ATTEMPTED=True
    token=os.environ.get("GITHUB_TOKEN")
    require(isinstance(token,str) and token and "\n" not in token and "\r" not in token,"metadata credential")
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    opener=urllib.request.build_opener(NoRedirect())
    request=urllib.request.Request("https://api.github.com"+endpoint,headers={
        "Authorization":"Bearer "+token,"Accept":"application/vnd.github+json",
        "X-GitHub-Api-Version":"2022-11-28"})
    try:
        with opener.open(request,timeout=30) as response:
            raw=response.read(MiB+1)
            code=response.status
            link=response.headers.get("Link","")
    except urllib.error.HTTPError as error:
        try:
            raw=error.read(MiB+1);code=error.code;link=error.headers.get("Link","")
        finally:error.close()
    except BaseException as error:
        write_once("current_job_metadata_failure.json",{"status":"UNKNOWN_CLOSED_NO_RETRY",
            "error_class":type(error).__name__,"exception_text_retained":False,
            "GETs":1,"Node_entered":False,"endpoint":endpoint})
        raise
    fd=os.open(OUTPUT/"current_job_metadata.raw.json",os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as stream:
        stream.write(raw);stream.flush();os.fsync(stream.fileno())
    require(code==200 and len(raw)<=MiB and 'rel="next"' not in link,"complete current job metadata")
    data=parse(raw)
    jobs=data.get("jobs")
    require(isinstance(jobs,list) and data.get("total_count")==len(jobs) and len(jobs)<=100,
        "complete single-page current job metadata")
    matches=[x for x in jobs if x.get("name")=="run-marker-1-3-11-15-parity" and
        x.get("status")=="in_progress" and x.get("run_id")==int(actual["run_id"]) and
        x.get("run_attempt")==1 and x.get("head_sha")==actual["candidate_sha"]]
    require(len(matches)==1 and type(matches[0].get("id")) is int and
        0<matches[0]["id"]<=9007199254740991,"unique exact numeric current job")
    bound={"candidate_sha":actual["candidate_sha"],"source_parent":parent,
        "run_id":int(actual["run_id"]),"job_id":matches[0]["id"],"attempt":1,"event":"push",
        "branch":BRANCH,"workflow_path":WORKFLOW,"job_name":"run-marker-1-3-11-15-parity"}
    write_once("current_job_metadata_receipt.json",{"status":"CURRENT_PROVIDER_JOB_BOUND",
        "actual":bound,"raw":pin_bytes(raw),"GETs":1,"retry_budget":0})
    return bound


def limits(cpu,child_wall):
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_STACK,(268435456,268435456))
    resource.setrlimit(resource.RLIMIT_FSIZE,(67108864,67108864))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_CPU,(cpu,cpu))
    signal.signal(signal.SIGALRM,signal.SIG_DFL)
    signal.setitimer(signal.ITIMER_REAL,child_wall)

def run_process(kind,command,environment,wall,cpu,absolute_deadline=None):
    global ACTIVE_PID
    need(kind in ("startup","trial") and STATE[kind+"_attempts"]==0,"ONE_DISTINCT_PROCESS_SCOPE")
    STATE[kind+"_attempts"]=1
    write_once(kind+"_process_claim.json",{
      "status":"ATTEMPTED_CLOSED_NO_RETRY","kind":kind,"command":command,
      "environment_keys":sorted(environment),"wall_seconds":wall,"CPU_seconds":cpu,
      "address_space_bytes":8589934592,"stack_bytes":268435456,"file_size_bytes":67108864,
      "core_bytes":0,"automatic_retry":False,"actual":ACTUAL,
      "absolute_deadline_epoch_ms":absolute_deadline,"parent_real_timer":True,"child_real_timer":True})
    started=time.monotonic();epoch=int(time.time()*1000);deadline=started+wall
    if absolute_deadline is not None:
        remaining=(absolute_deadline-epoch)/1000
        need(0<remaining<=wall,"PREARMED_TRIAL_DEADLINE")
        deadline=min(deadline,started+remaining)
    out=OUTPUT/(kind+"_stdout.log");err=OUTPUT/(kind+"_stderr.log")
    child=None;collected=False;usage=None;rc=None;raw_status=None;error=None
    kill_reason=None;kill_sent=False;kill_started=None;deadline_fired=False
    observed_completion=None;within_deadline=False
    previous_handler=signal.getsignal(signal.SIGALRM)
    previous_timer=signal.getitimer(signal.ITIMER_REAL)
    def terminate(reason):
        nonlocal kill_reason,kill_sent,kill_started,deadline_fired
        if reason=="EXTERNAL_WALL_LIMIT":deadline_fired=True
        if kill_reason is None:kill_reason=reason
        if child is not None and not collected and not kill_sent:
            kill_sent=True;kill_started=time.monotonic()
            try:os.killpg(child.pid,signal.SIGKILL)
            except ProcessLookupError:pass
    def deadline_alarm(_signal,_frame):
        terminate("EXTERNAL_WALL_LIMIT")
    signal.signal(signal.SIGALRM,deadline_alarm)
    signal.setitimer(signal.ITIMER_REAL,max(0.001,deadline-time.monotonic()))
    try:
        with out.open("xb") as stdout,err.open("xb") as stderr:
            need(time.monotonic()<deadline and not deadline_fired,"DEADLINE_BEFORE_PROCESS_ENTRY")
            child=subprocess.Popen(command,cwd=PACKAGE,stdout=stdout,stderr=stderr,
                stdin=subprocess.DEVNULL,env=environment,start_new_session=True,
                preexec_fn=lambda:limits(cpu,max(0.001,deadline-time.monotonic())))
            STATE[kind+"_processes"]=1;ACTIVE_PID=child.pid
            if deadline_fired or time.monotonic()>=deadline:terminate("EXTERNAL_WALL_LIMIT")
            while True:
                now=time.monotonic()
                if now>=deadline:terminate("EXTERNAL_WALL_LIMIT")
                pid,status,rusage=os.wait4(child.pid,os.WNOHANG)
                if pid:
                    observed_completion=time.monotonic()
                    within_deadline=(observed_completion<deadline and not deadline_fired and kill_reason is None)
                    collected=True;usage=rusage;raw_status=status
                    rc=os.waitstatus_to_exitcode(status);child.returncode=rc
                    signal.setitimer(signal.ITIMER_REAL,0)
                    break
                if out.stat().st_size>MiB or err.stat().st_size>MiB:
                    terminate("STDOUT_OR_STDERR_SOFT_BOUND")
                if kill_started is not None and time.monotonic()>=kill_started+5:
                    raise RuntimeError("KILLED_PROCESS_REAP_UNKNOWN")
                time.sleep(0.01)
            stdout.flush();stderr.flush();os.fsync(stdout.fileno());os.fsync(stderr.fileno())
    except BaseException as caught:
        error={"error_class":type(caught).__name__,"message_retained":False}
        terminate("SUPERVISOR_EXCEPTION")
        if child is not None and not collected:
            stop=time.monotonic()+5
            while time.monotonic()<stop and not collected:
                pid,status,rusage=os.wait4(child.pid,os.WNOHANG)
                if pid:
                    observed_completion=time.monotonic();collected=True;usage=rusage;raw_status=status
                    rc=os.waitstatus_to_exitcode(status);child.returncode=rc;break
                time.sleep(0.01)
    finally:
        signal.setitimer(signal.ITIMER_REAL,0)
        signal.signal(signal.SIGALRM,previous_handler)
        if previous_timer[0]>0:
            signal.setitimer(signal.ITIMER_REAL,
                max(0.001,previous_timer[0]-(time.monotonic()-started)),previous_timer[1])
        ACTIVE_PID=None
    if kill_reason is not None:
        write_once(kind+"_kill_receipt.json",{
          "reason":kill_reason,"pid":None if child is None else child.pid,
          "signal":"SIGKILL","signal_attempted":kill_sent,
          "termination_preceded_metadata_IO":True,"deadline_timer_fired":deadline_fired,
          "retry_authorized":False})
    receipt={"schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.process_receipt.v1",
      "kind":kind,"actual":ACTUAL,"command":command,"attempts":1,
      "child_process_started":child is not None,"child_reaped":collected,
      "returncode":rc,"wait_status":raw_status,"signal":-rc if type(rc) is int and rc<0 else None,
      "hard_timeout":deadline_fired,"kill_reason":kill_reason,
      "completion_within_deadline":within_deadline,
      "completion_observed_elapsed":None if observed_completion is None else observed_completion-started,
      "external_wall_seconds":wall,"elapsed_seconds":time.monotonic()-started,
      "parent_real_timer_armed":True,"child_real_timer_armed":child is not None,
      "peak_RSS_KiB":None if usage is None else usage.ru_maxrss,
      "user_CPU_seconds":None if usage is None else usage.ru_utime,
      "system_CPU_seconds":None if usage is None else usage.ru_stime,
      "resource_limits":{"address_space_bytes":8589934592,"stack_bytes":268435456,
        "file_size_bytes":67108864,"core_bytes":0,"CPU_seconds":cpu},
      "stdout":file_pin(out) if out.exists() else None,
      "stderr":file_pin(err) if err.exists() else None,
      "stdout_stderr_bounds_pass":out.exists() and err.exists() and
        out.stat().st_size<=MiB and err.stat().st_size<=MiB,
      "error":error,"automatic_retry":False,"old_scope_reentered":False}
    rp=write_once(kind+"_process_receipt.json",receipt)
    return receipt,rp

def after_protection(before,extra):
    rows={};ok=True
    for name,wanted in before.items():
        try:
            got=file_pin(PACKAGE/name);rows[name]={"expected":wanted,"actual":got,"pass":exact(got,wanted)}
            ok=ok and rows[name]["pass"]
        except Exception as error:
            rows[name]={"expected":wanted,"actual":None,"pass":False,"error_class":type(error).__name__};ok=False
    for label,p,wanted in extra:
        try:
            got=file_pin(p);rows[label]={"expected":wanted,"actual":got,"pass":exact(got,wanted)}
            ok=ok and rows[label]["pass"]
        except Exception as error:
            rows[label]={"expected":wanted,"actual":None,"pass":False,"error_class":type(error).__name__};ok=False
    rp=write_once("protection_after.json",{"status":"PASS" if ok else "FAIL","records":rows,"all_unchanged":ok})
    return ok,rp

def restore_predecessor(plan):
    descriptor=plan["predecessor"]["locator"]
    raw=read(PACKAGE/relative(descriptor["path"]),descriptor,MiB)
    locator=parse(raw)
    wanted=plan["predecessor"]["identity"]
    d=locator["descriptor"]
    need(exact(d,plan["predecessor"]["descriptor"]) and
         exact(locator["publication"],plan["predecessor"]["source_publication"]) and
         d["representation"]=="ORDERED_GIT_PARTS" and d["git_blob"] is None and
         len(d["parts"])==65 and 0<wanted["bytes"]<=32*MiB and
         exact({k:d[k] for k in ("bytes","sha256","computed_git_blob")},wanted),
         "EXACT_COMPLETE_PREDECESSOR_DESCRIPTOR")
    destination=OUTPUT/"inputs"/"current_candidate.json"
    destination.parent.mkdir(mode=0o700,parents=False,exist_ok=False)
    for p in [destination.parent,*destination.parent.parents]:
        need(not p.is_symlink(),"PREDECESSOR_PATH_SYMLINK")
    write_once("predecessor_restore_claim.json",{
      "status":"ATTEMPTED_CLOSED_NO_RETRY","descriptor":descriptor,"whole":wanted,
      "parts":65,"network_GETs":0,"payload_parses":0,
      "whole_git_blob_uploaded":False,"Root_DATA_authority":plan["predecessor"]["Root_DATA_authority"]})
    h=hashlib.sha256()
    g=hashlib.sha1(("blob "+str(wanted["bytes"])+"\0").encode("ascii"))
    seen=0;rows=[];temporary=destination.with_name(destination.name+".partial")
    fd=os.open(temporary,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    with os.fdopen(fd,"wb") as target:
        for index,item in enumerate(d["parts"],1):
            need(type(item["ordinal"]) is int and item["ordinal"]==index and
                 type(item["offset"]) is int and item["offset"]==seen and
                 type(item["bytes"]) is int and 0<item["bytes"]<=262144 and
                 type(item["git_blob"]) is str and HEX40.fullmatch(item["git_blob"]) and
                 item["path"]=="parts/"+item["git_blob"]+".raw",
                 "STRICT_CURRENT_PART_ORDER")
            local_name="inputs/predecessor_parts/"+item["git_blob"]+".raw"
            part=read(PACKAGE/relative(local_name),item,262144)
            target.write(part);h.update(part);g.update(part);seen+=len(part)
            need(seen<=wanted["bytes"],"WHOLE_PREDECESSOR_SIZE_BOUND")
            rows.append({"ordinal":index,"offset":item["offset"],"bytes":len(part),
              "sha256":item["sha256"],"git_blob":item["git_blob"],"local_path":local_name})
        target.flush();os.fsync(target.fileno())
    got={"bytes":seen,"sha256":h.hexdigest(),"computed_git_blob":g.hexdigest()}
    need(exact(got,wanted),"COMPLETE_PREDECESSOR_ORDERED_WHOLE_IDENTITY")
    need(not destination.exists(),"PREDECESSOR_DESTINATION_APPEARED")
    os.link(temporary,destination,follow_symlinks=False);temporary.unlink()
    fd=os.open(destination.parent,os.O_RDONLY|os.O_DIRECTORY)
    try:os.fsync(fd)
    finally:os.close(fd)
    compare(file_pin(destination),wanted)
    rp=write_once("predecessor_restore_receipt.json",{
      "status":"COMPLETE_PREDECESSOR_BYTES_RESTORED","whole":got,"parts":rows,
      "descriptor":descriptor,"result_JSON_parsed":False,"network_GETs":0,
      "candidate_rebuilt":False,"completed_actions_replayed":0,
      "whole_git_blob_uploaded":False,"mathematical_acceptance":False})
    return got,rp

def copy_inputs(plan,auth):
    phase("ASSEMBLE_AND_VERIFY_BOTH_SAVED_INPUTS_WITHOUT_PARSE")
    write_once("input_copy_claim.json",{"status":"ATTEMPTED_CLOSED_NO_RETRY",
      "scope":INPUT_SCOPE,"files":EXPECTED_INPUTS,"local_assemblies":1,"local_copies":1,
      "network_input_reads":0,"payload_parses":0,
      "Root_input_reservation_commit":auth["Root_input_reservation_commit"]})
    predecessor,assembly_receipt=restore_predecessor(plan)
    rows=[{"path":"current_candidate.json","identity":{"bytes":predecessor["bytes"],
       "sha256":predecessor["sha256"],"git_blob":predecessor["computed_git_blob"]}}]
    d=EXPECTED_INPUTS[1]
    need(d["path"]=="physical.json","FIXED_PHYSICAL_INPUT_SECOND")
    destination=OUTPUT/"inputs"/d["path"]
    copied=copy_new(PACKAGE/d["relative_path"],destination,d,MiB)
    rows.append({"path":d["path"],"identity":{"bytes":copied["bytes"],
      "sha256":copied["sha256"],"git_blob":copied["git_blob"]}})
    need(sum(d["identity"]["bytes"] for d in rows)==16872165,"EXACT_COMPLETE_INPUT_BYTES")
    STATE["input_copy_completed"]=True
    rp=write_once("input_custody.json",{
      "schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.input_custody.v1",
      "status":"COMPLETE_LOCAL_INPUT_BYTES_VERIFIED_BEFORE_PARSE","scope":INPUT_SCOPE,
      "files":rows,"aggregate_bytes":16872165,"payload_parses":0,"network_input_reads":0,
      "Root_input_reservation_commit":auth["Root_input_reservation_commit"],
      "Root_DATA_authority":plan["predecessor"]["Root_DATA_authority"],
      "predecessor_assembly_receipt":assembly_receipt,
      "old_parsed_objects_restored":False,"fresh_saturation_required":True,
       "old_relations_restored":False,"old_counters_restored":False,
      "semantic_acceptance":False})
    return rp,[("local_input/"+d["path"],OUTPUT/"inputs"/d["path"],
                file_pin(OUTPUT/"inputs"/d["path"])) for d in EXPECTED_INPUTS]

def bounded_metadata(name):
    p=OUTPUT/name
    if not p.exists():return None,None
    q=file_pin(p);need(q["bytes"]<=MiB,"SMALL_RECEIPT_ONLY")
    return parse(read(p,q,MiB)),q

def main():
    global ACTUAL,BEFORE,OUTPUT_OWNED
    need(not OUTPUT.exists() and not OUTPUT.is_symlink(),"CURRENT_OUTPUT_ALREADY_EXISTS_NO_REENTRY")
    OUTPUT.mkdir(mode=0o700,parents=False,exist_ok=False);OUTPUT_OWNED=True
    phase("CURRENT_CONTROLS_AND_CANDIDATE")
    env,parent=runtime()
    plan,auth,pp,ap,BEFORE=load_controls(parent)
    ACTUAL=current_job(env,parent,auth)
    runtime_pin=write_once("runtime_identity.json",{
      "schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.runtime_identity.v1",
      "actual":ACTUAL,"candidate_parent":parent,"plan":pp,"Root_reservation":ap,
      "provider_job_GETs":1,"runtime_projection_authorized":True})
    extras=[("runtime/hosted_plan.json",PACKAGE/"hosted_plan.json",pp),
            ("runtime/Root_execution_reservation.json",PACKAGE/"Root_execution_reservation.json",ap),
            ("runtime/workflow.yml",WORKSPACE/WORKFLOW,file_pin(WORKSPACE/WORKFLOW))]
    for d in auth["review_pins"].values():
        extras.append(("runtime/"+d["path"],PACKAGE/d["path"],three(d)))
    node_name=shutil.which("node")
    need(type(node_name) is str,"NODE_EXECUTABLE_REQUIRED")
    node=Path(node_name).resolve(strict=True);regular(node);node_pin=file_pin(node)
    need(node_pin["bytes"]<=256*MiB,"NODE_EXECUTABLE_BYTE_BOUND")
    extras.append(("runtime/node_executable",node,node_pin))
    clean={"PATH":os.environ["PATH"],"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TZ":"UTC"}
    flags=["--max-old-space-size=4096","--stack_size=262144"]
    write_once("protection_before.json",{
      "frozen":BEFORE,"runtime":{label:pin for label,_,pin in extras},
      "node_executable":str(node),"Node_expected_version":"v20.19.0",
      "python_version":sys.version,"current_actual":ACTUAL})
    phase("INERT_STARTUP_BEFORE_ANY_INPUT_PARSE")
    write_once("startup_authorization.json",{
      "scope":SCOPE,"startup_Node_limit":1,"input_parses":0,"trial_calls":0,
      "Root_startup_reservation_commit":auth["Root_startup_reservation_commit"],
      "node_executable":node_pin,"source":BEFORE["source/startup_preflight.mjs"],
      "engine_argv":flags,"failure_closes_before_input_admission":True})
    sp,sp_pin=run_process("startup",[str(node),*flags,str(PACKAGE/"source/startup_preflight.mjs")],
                         clean,5,5)
    success=(sp["returncode"]==0 and sp["completion_within_deadline"] is True and not sp["hard_timeout"] and
             sp["kill_reason"] is None and sp["error"] is None and sp["stdout_stderr_bounds_pass"])
    startup_value=None
    if success:
        sr=read(OUTPUT/"startup_stdout.log",sp["stdout"],MiB)
        startup_value=parse(sr)
        success=(startup_value.get("schema")=="p196.original196.marker_1_3_11_15_parity_hosted0001.startup.v1" and
          startup_value.get("status")=="NODE_STARTED_WITH_EXACT_VERSION_AND_FLAGS" and
          startup_value.get("version")=="v20.19.0" and startup_value.get("platform")=="linux" and
          startup_value.get("arch")=="x64" and startup_value.get("executable")==str(node) and
          exact(startup_value.get("execArgv"),flags) and
          all(type(startup_value.get(k)) is int and startup_value[k]==0 for k in
              ("input_reads","input_parses","factory_calls","trial_calls")))
    startup_pin=write_once("startup_receipt.json",{
      "schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.startup_receipt.v1",
      "status":"PASS_INERT_NODE_STARTUP" if success else "FAILED_STARTUP_NO_INPUT_PARSE_OR_TRIAL",
      "actual":ACTUAL,"returncode":sp["returncode"],"hard_timeout":sp["hard_timeout"],
      "completion_within_deadline":sp["completion_within_deadline"],
      "process_receipt":sp_pin,"node_executable":node_pin,"node_version":None if not success else "v20.19.0",
      "engine_argv":flags,"input_parses":0,"trial_calls":0,"startup_Node_invocations":STATE["startup_processes"],
      "startup_record":startup_value,"same_memory_flags_and_limits_as_trial":True,
      "automatic_limit_widening":False,"startup_success_does_not_guarantee_trial_success":True})
    need(success,"STARTUP_FAILURE_CLOSED_BEFORE_INPUT_PARSE")
    input_pin,local_protections=copy_inputs(plan,auth);extras.extend(local_protections)
    phase("PREPARE_CURRENT_CALL_WITH_REAL_DEADLINE")
    by_path={d["path"]:three(d) for d in plan["frozen_files"]}
    outer={"schema":"p196.original196.marker_1_3_11_15_parity.hosted_outer_control.v1",
      "status":"ROOT_RESERVED_MARKER_1_3_11_15_PARITY_HOSTED_WITH_ARMED_TERMINATION",
      "scope":SCOPE,"reservation_commit":auth["Root_trial_reservation_commit"],"attempt":1,
      "controller_source":by_path["run_hosted.py"],
      "trial_adapter_source":by_path["source/marker_1_3_11_15_parity_product.mjs"],
      "absolute_deadline_epoch_ms":int(time.time()*1000)+20000,"cooperative_wall_limit_ms":15000,
      "outer_termination_armed":True,"unknown_outcome_closes_scope":True,
      "automatic_retry":False,"claims_hosted_address_space_limit":True}
    outer_pin=write_once("outer_control.json",outer)
    context_pin=write_once("call_context.json",{
      "schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.call_context.v1",
      "scope":SCOPE,"actual":ACTUAL,"plan":pp,"Root_reservation":ap,
      "Root_input_reservation_commit":auth["Root_input_reservation_commit"],
      "Root_trial_reservation_commit":auth["Root_trial_reservation_commit"],
      "startup_receipt":startup_pin,"input_custody":input_pin,"outer_control":outer_pin,
      "driver_source":by_path["source/run_fresh_trial_once.mjs"],
      "coordinator_source":by_path["run_hosted.py"],"runtime_identity":runtime_pin})
    clean["P196_HOSTED_PLAN_SHA256"]=pp["sha256"]
    clean["P196_CALL_CONTEXT_SHA256"]=context_pin["sha256"]
    tp,tp_pin=run_process("trial",[str(node),*flags,str(PACKAGE/"source/run_fresh_trial_once.mjs"),
                      str(PACKAGE/"hosted_plan.json"),str(OUTPUT)],clean,20,20,
                      outer["absolute_deadline_epoch_ms"])
    phase("CAPTURE_COMPLETE_OUTPUT_IDENTITIES_WITHOUT_RESULT_PARSE")
    protection_ok,protection_pin=after_protection(BEFORE,extras)
    files=inventory(OUTPUT);total=sum(x["bytes"] for x in files)
    within=len(files)<=128 and total<=128*MiB
    driver,driver_pin=bounded_metadata("node_receipt.json")
    result_path=OUTPUT/"trial_result.json"
    result=file_pin(result_path) if result_path.exists() else None
    summary,summary_pin=bounded_metadata("trial_summary.json")
    admission,admission_pin=bounded_metadata("local_input_admission.json")
    expected_parses={d["path"]:1 for d in EXPECTED_INPUTS}
    pins_match=bool(driver and result and summary_pin and admission_pin and
      exact(driver.get("result"),result) and exact(driver.get("trial_summary"),summary_pin) and
      exact(driver.get("local_input_admission"),admission_pin))
    complete=bool(tp["returncode"]==0 and tp["completion_within_deadline"] is True and
      not tp["hard_timeout"] and tp["kill_reason"] is None and
      tp["error"] is None and tp["stdout_stderr_bounds_pass"] and protection_ok and within and pins_match and
      result["bytes"]<=67108864 and
      driver.get("schema")=="p196.original196.marker_1_3_11_15_parity_hosted0001.driver_receipt.v1" and
      driver.get("status")=="COMPLETE_UNVERIFIED_TRIAL_RESULT_WRITTEN" and
      exact(driver.get("current_actual"),ACTUAL) and exact(driver.get("input_parse_counts"),expected_parses) and
      driver.get("new_input_parses")==2 and driver.get("factory_calls")==1 and
      driver.get("trial_calls")==1 and driver.get("node_invocations")==1 and
      exact(driver.get("predecessor_identity"),plan["predecessor"]["identity"]) and
      exact(driver.get("Root_DATA_authority"),plan["predecessor"]["Root_DATA_authority"]) and
      driver.get("fresh_product_construction_requested") is True and
      driver.get("old_relations_restored") is False and driver.get("old_counters_restored") is False and
      driver.get("completed_actions_replayed")==0 and driver.get("expected_product_states")==34992 and
      type(driver.get("fresh_saturation_entered")) is bool and
      summary.get("schema")=="p196.original196.marker_1_3_11_15_parity_hosted0001.summary.v1" and
      summary.get("expectedProductStates")==34992 and
      summary.get("freshSaturationEntered") is driver["fresh_saturation_entered"] and
      ((driver["fresh_saturation_entered"] is True and type(driver.get("actions")) is int and
        0<=driver["actions"]<=1000000 and type(summary.get("counts")) is dict and
        summary["counts"].get("actions")==driver["actions"]) or
       (driver["fresh_saturation_entered"] is False and driver.get("actions") is None and
        summary.get("counts") is None)) and
      driver.get("factory_returned") is True and driver.get("trial_returned") is True and
      driver.get("canonical_result_reserialized") is False and driver.get("result_JSON_parsed") is False and
      driver.get("proof_acceptance") is False and driver.get("original196_resolved") is False and
      driver.get("result_status") in ("FINITE_COMPLETION_PARTIAL_UNVERIFIED","FINITE_COMPLETION_LABEL_CONFLICT_UNVERIFIED",
       "FINITE_COMPLETION_CLOSED_UNVERIFIED"))
    receipt={"schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.execution_receipt.v1",
      "status":"COMPLETE_UNVERIFIED_TRIAL_OUTPUT" if complete else "DIAGNOSTICS_ONLY_NO_RESULT_ACCEPTANCE",
      "actual":ACTUAL,"plan":pp,"Root_reservation":ap,
      "predecessor_identity":plan["predecessor"]["identity"],
      "Root_DATA_authority":plan["predecessor"]["Root_DATA_authority"],
      "fresh_product_construction_requested":True,"old_relations_restored":False,"old_counters_restored":False,
      "actions":None if not complete else driver["actions"],
      "fresh_saturation_entered":None if not complete else driver["fresh_saturation_entered"],
      "expected_product_states":34992,"completed_actions_replayed":0,
      "Root_input_reservation_commit":auth["Root_input_reservation_commit"],
      "Root_trial_reservation_commit":auth["Root_trial_reservation_commit"],
      "startup_receipt":startup_pin,"trial_process_receipt":tp_pin,"returncode":tp["returncode"],
      "hard_timeout":tp["hard_timeout"],"kill_reason":tp["kill_reason"],
      "completion_within_deadline":tp["completion_within_deadline"],
      "wall_seconds":tp["elapsed_seconds"],"peak_RSS_KiB":tp["peak_RSS_KiB"],
      "node_subprocess_invocations":STATE["trial_processes"],"startup_Node_invocations":STATE["startup_processes"],
      "input_parses_reported":None if driver is None else driver.get("new_input_parses"),
      "protected_inputs_unchanged":protection_ok,"protection_receipt":protection_pin,
      "stdout_stderr_soft_bounds_pass":tp["stdout_stderr_bounds_pass"],
      "output_bundle_bounds_pass":within,"whole_pins_match_driver":pins_match,
      "complete_result_file":result if complete else None,
      "complete_input_admission":admission_pin if complete else None,
      "complete_trial_summary":summary_pin if complete else None,"driver_receipt":driver_pin,
      "result_status_reported":driver.get("result_status") if complete else None,
      "result_JSON_parsed":False,"proof_acceptance":False,"original196_resolved":False,
      "numeric_supplier_calls":0,"old_scope_reentered":False,"automatic_retry":False,
      "all_existing_files_retained_for_always_snapshot_and_rescue":True}
    write_once("execution_receipt.json",receipt)
    phase("SUPERVISOR_COMPLETE")
    print(json.dumps(receipt,separators=(",",":"),sort_keys=True),flush=True)
    return 0 if complete else 1

def coordinator_alarm(_signal,_frame):
    if ACTIVE_PID is not None:
        try:os.killpg(ACTIVE_PID,signal.SIGKILL)
        except ProcessLookupError:pass
    raise RuntimeError("COORDINATOR_WALL_LIMIT_CLOSED")

if __name__=="__main__":
    signal.signal(signal.SIGALRM,coordinator_alarm);signal.alarm(120)
    try:
        raise SystemExit(main())
    except Exception as error:
        failure={"schema":"p196.original196.marker_1_3_11_15_parity_hosted0001.coordinator_failure.v1",
          "status":"FAILED_OR_UNKNOWN_CLOSED_NO_RETRY","error_class":type(error).__name__,
          "message":str(error)[:1024] if isinstance(error,RuntimeError) else None,
          "phase":STATE["phase"],"state":dict(STATE),"actual":ACTUAL,
          "input_parse_counts_not_inferred_from_absence":True,
          "existing_logs_and_files_retained":True,"result_JSON_parsed":False,
          "proof_acceptance":False,"original196_resolved":False,"automatic_retry":False}
        if OUTPUT_OWNED:
            try:write_once("coordinator_failure.json",failure)
            except Exception:pass
        print(json.dumps(failure,separators=(",",":"),sort_keys=True),flush=True)
        raise SystemExit(1)
    finally:signal.alarm(0)
