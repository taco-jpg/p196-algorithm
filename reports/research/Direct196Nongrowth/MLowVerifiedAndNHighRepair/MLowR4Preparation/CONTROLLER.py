#!/usr/bin/env python3
"""Prepared MLow continuation. prepare is filesystem-only; run needs explicit external authority."""
import ast, datetime, decimal, hashlib, json, math, os, pathlib, re, resource, signal, subprocess, sys, time
ROOT=pathlib.Path(__file__).resolve().parent
D=decimal.Decimal
NS=1000000000
STOP_REQUESTED=None
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def pin(p):
    p=pathlib.Path(p);size=p.stat().st_size;sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0");total=0
    with p.open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""):sha.update(b);git.update(b);total+=len(b)
    if total!=size or p.stat().st_size!=size:raise RuntimeError("file changed during hash: "+str(p))
    return {"path":str(p),"bytes":size,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def verify(p,expected):
    got=pin(p)
    for k in ["bytes","sha256","git_blob"]:
        if got[k]!=expected[k]:raise RuntimeError("identity mismatch "+str(p)+" "+k)
    return got
def fsync_dir(p):
    fd=os.open(str(p),os.O_RDONLY)
    try:os.fsync(fd)
    finally:os.close(fd)
def durable(p,obj,exclusive=False):
    p=pathlib.Path(p);raw=json.dumps(obj,indent=2,ensure_ascii=False)+"\n"
    if exclusive:
        with p.open("x",encoding="utf-8",newline="\n") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    else:
        tmp=p.with_name(p.name+".next")
        with tmp.open("w",encoding="utf-8",newline="\n") as f:f.write(raw);f.flush();os.fsync(f.fileno())
        os.replace(tmp,p)
    fsync_dir(p.parent)
def text_exclusive(p,raw):
    with pathlib.Path(p).open("x",encoding="utf-8",newline="\n") as f:f.write(raw);f.flush();os.fsync(f.fileno())
    fsync_dir(pathlib.Path(p).parent)
def sec(ns):return str(D(ns)/D(NS))
def exit_violations(code,timed_out,active_ns,cap_ns,total_ns,additional_ns,error):
    v=[]
    if error is not None:v.append("EXECUTION_EXCEPTION")
    if timed_out:v.append("TIMEOUT")
    if code!=0:v.append("NONZERO_EXIT")
    if active_ns>cap_ns:v.append("POST_EXIT_STAGE_LIMIT")
    if total_ns>additional_ns:v.append("POST_EXIT_ADDITIONAL_CUMULATIVE_LIMIT")
    return v
def prepare():
    d=json.loads((ROOT/"INPUT.json").read_text())
    if pathlib.Path(d["root"])!=ROOT:raise RuntimeError("root mismatch")
    if any((ROOT/n).exists() for n in ["PLAN.json","RESULT.json","NATIVE_ATTEMPT_STARTED.json"]):raise RuntimeError("existing plan/result; no repeated preparation or native replay")
    if d["oldNativeResult"]["stages"][0]["name"]!="compile" or d["oldNativeResult"]["stages"][0]["status"]!="PASS":raise RuntimeError("no successful original compile receipt")
    if d["compileExecutionAllowed"] or d["acceptedProviderExecutionAllowed"] or d["executionEnabled"]:raise RuntimeError("preparation must remain disabled")
    history=ROOT/"history";history.mkdir()
    history_records={}
    for n,r in d["historyFiles"].items():
        p=history/n;text_exclusive(p,r["text"])
        got=pin(p)
        if got["git_blob"]!=r["git"]:raise RuntimeError("history identity "+n)
        history_records[n]=got
    fixture_records=[]
    for f in d["fixtures"]:
        before=verify(f["origin"],f["expected"]);dest=ROOT/f["relative"];dest.parent.mkdir(parents=True,exist_ok=True)
        if dest.exists():raise RuntimeError("refuse existing fixture "+str(dest))
        os.link(f["origin"],dest)
        got=verify(dest,f["expected"])
        fixture_records.append({"role":f["role"],"origin":before,"local":got,"hardlink_same_inode":os.path.samefile(dest,f["origin"])})
    src=next(x["local"] for x in fixture_records if x["role"]=="selected-source")
    aud=next(x["local"] for x in fixture_records if x["role"]=="selected-audit")
    obj=next(x["local"] for x in fixture_records if x["role"]=="selected-olean")
    if pathlib.Path(src["path"]).read_text()!=d["selectedSourceLiteral"]:raise RuntimeError("source literal mismatch")
    if pathlib.Path(aud["path"]).read_text()!=d["selectedAuditLiteral"]:raise RuntimeError("audit literal mismatch")
    if src["git_blob"]!=d["expectedSource"] or aud["git_blob"]!=d["expectedAudit"] or obj["git_blob"]!=d["expectedObject"]:raise RuntimeError("selected triple mismatch")
    runtime={}
    for k in ["compiler","checker"]:runtime[k]=verify(d["oldRuntime"][k]["path"],d["oldRuntime"][k])
    runtime["sysroot"]=d["oldRuntime"]["sysroot"]
    cpus=sorted(os.sched_getaffinity(0))
    if not cpus:raise RuntimeError("no allowed CPU")
    ledger=d["ledger"]
    if D(ledger["oldActiveSeconds"])+D(ledger["oldRemainingSeconds"])!=D("300"):raise RuntimeError("old remaining mismatch")
    if D(ledger["oldActiveSeconds"])+D(ledger["requestedAdditionalActiveSeconds"])!=D(ledger["totalPossibleActiveSeconds"]):raise RuntimeError("total possible mismatch")
    if ledger["requestedCheckerMaxSeconds"]+ledger["requestedAuditMaxSeconds"]!=360:raise RuntimeError("stage request mismatch")
    flags=["-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false"]
    stages=[
      {"index":1,"name":"same_object_default_kernel_checker","cwd":str(ROOT/"sources"),"argv":[runtime["checker"]["path"],d["module"]],"max_seconds":240},
      {"index":2,"name":"literal_full5_full12_imported_audit","cwd":str(ROOT/"audit"),"argv":[runtime["compiler"]["path"],*flags,"ImportedAudit.lean"],"max_seconds":120}
    ]
    plan={"schema":"direct386-mlow-disabled-continuation-plan-v1","status":"DISABLED_PENDING_365_ALLOCATION_AND_ROOT_ACTIVATION","created":utc(),
      "execution_enabled":False,"module":d["module"],"holder":370,"operator":370,"admission_owner":365,
      "input":pin(ROOT/"INPUT.json"),"controller":pin(__file__),"history":history_records,
      "historical_claim":d["oldNativeResult"]["claim"],"required_claim_taskId":d["taskId"],
      "ledger":ledger,"fixtures":fixture_records,"selected":{"source":src,"audit":aud,"object":obj},
      "runtime":runtime,"environment":{"LEAN_SYSROOT":runtime["sysroot"],"LEAN_PATH":str(ROOT/"objects"),"LEAN_NUM_THREADS":"1"},
      "resources":{"address_space_limit_bytes":8589934592,"cpu_count":1,"selected_cpu":cpus[0],"observed_allowed_cpus":cpus,"cpu_enforcement":"sched_setaffinity on the child before exec","memory_enforcement":"RLIMIT_AS=8GiB on each native child; no cgroup/RSS claim"},
      "stages":stages,"endpoints":d["endpoints"],"additional_budget_ns":360*NS,
      "maximum_cleanup_seconds_per_failure":5,"stop_on_first_failure":True,
      "source_compile_allowed":False,"provider_compile_or_replay_allowed":False,"same_object_checker_mode":"default; no weakened-trust flags",
      "pid_receipt_policy":"launch intent durable before Popen; child PID/start/resource selection fsynced in RESULT.json before wait",
      "activation_policy":"No run without an external genuine365 allocation, Root370 activation and current same-scope claim. This offline controller checks supplied identities and expiry; Root/365 verify receipt authenticity."
    }
    (ROOT/"logs").mkdir()
    durable(ROOT/"PLAN.json",plan,True)
    durable(ROOT/"PREPARATION.json",{"status":plan["status"],"plan":pin(ROOT/"PLAN.json"),"controller":pin(__file__),"native_processes_created":0,"fixture_hardlinks":len(fixture_records),"old_result":history_records["RESULT.json"],"ledger":ledger},True)
    print(json.dumps({"status":plan["status"],"plan":pin(ROOT/"PLAN.json"),"preparation":pin(ROOT/"PREPARATION.json"),"native_processes_created":0}))
def require_activation(path,plan):
    a=json.loads(pathlib.Path(path).read_text())
    if a.get("schema")!="root365-mlow-continuation-activation-v1":raise RuntimeError("activation schema")
    if a.get("plan_git_blob")!=pin(ROOT/"PLAN.json")["git_blob"]:raise RuntimeError("activation plan pin")
    if a.get("controller_git_blob")!=pin(__file__)["git_blob"]:raise RuntimeError("activation controller pin")
    for k,ref in [("source",plan["selected"]["source"]),("audit",plan["selected"]["audit"]),("object",plan["selected"]["object"])]:
        if a.get(k+"_git_blob")!=ref["git_blob"]:raise RuntimeError("activation selected "+k)
    if a.get("historical_result_git_blob")!=plan["history"]["RESULT.json"]["git_blob"]:raise RuntimeError("activation history")
    al=a.get("allocation",{});ra=a.get("root_activation",{});cl=a.get("claim",{})
    if al.get("authority_agent")!=365 or al.get("status")!="ALLOCATED" or not al.get("receipt"):raise RuntimeError("365 allocation absent")
    if al.get("additional_active_seconds")!=360 or al.get("checker_seconds")!=240 or al.get("audit_seconds")!=120:raise RuntimeError("allocation limits differ")
    if al.get("memory_bytes")!=8589934592 or al.get("cpu_count")!=1:raise RuntimeError("allocation resources differ")
    if ra.get("holder")!=370 or ra.get("approved") is not True or not ra.get("receipt"):raise RuntimeError("Root activation absent")
    if cl.get("taskId")!=plan["required_claim_taskId"] or cl.get("agentNumber")!=370 or cl.get("status")!="active":raise RuntimeError("claim scope/holder")
    if type(cl.get("fence")) is not int or cl["fence"]<=0:raise RuntimeError("claim fence")
    if type(cl.get("expiresAt")) is not int or cl["expiresAt"]<=time.time_ns()//1000000:raise RuntimeError("claim expired")
    return a
def restrict_child(cpu,memory):
    os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(memory,memory))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def managed_interrupt(signum,frame):
    # Record only: never inject an exception into launch, cleanup, or accounting.
    global STOP_REQUESTED
    if STOP_REQUESTED is None:STOP_REQUESTED=signum
def supervised_wait(proc,start,cap_ns):
    # Every native wait is at most50ms; stop requests do not wait for240s expiry.
    while True:
        if STOP_REQUESTED is not None:
            return None,False,"CONTROLLER_INTERRUPTED_SIGNAL_"+str(STOP_REQUESTED)
        remaining=cap_ns-(time.monotonic_ns()-start)
        if remaining<=0:return None,True,None
        try:
            code=proc.wait(timeout=min(0.05,remaining/NS))
            if STOP_REQUESTED is not None:
                return code,False,"CONTROLLER_INTERRUPTED_SIGNAL_"+str(STOP_REQUESTED)
            return code,False,None
        except subprocess.TimeoutExpired:pass
def cleanup(proc):
    # Retain the PGID and attempt final KILL even if entry bookkeeping fails.
    pgid=proc.pid;start=None;deadline=None;code=None;errors=[]
    try:
        start=time.monotonic_ns();deadline=start+5*NS
        try:os.killpg(pgid,signal.SIGTERM)
        except ProcessLookupError:pass
        except BaseException as exc:errors.append("TERM: "+repr(exc))
        try:code=proc.wait(timeout=min(0.5,max(0.0,(deadline-time.monotonic_ns())/NS)))
        except subprocess.TimeoutExpired:pass
        except BaseException as exc:errors.append("TERM wait: "+repr(exc))
    except BaseException as exc:
        errors.append("CLEANUP ENTRY: "+repr(exc))
    finally:
        # A reaped leader is not evidence that its process group is empty.
        try:os.killpg(pgid,signal.SIGKILL)
        except ProcessLookupError:pass
        except BaseException as exc:errors.append("GROUP KILL: "+repr(exc))
        if code is None and deadline is not None:
            try:code=proc.wait(timeout=max(0.0,(deadline-time.monotonic_ns())/NS))
            except subprocess.TimeoutExpired:errors.append("CLEANUP_DEADLINE_EXHAUSTED_PROCESS_UNRECONCILED")
            except BaseException as exc:errors.append("KILL wait: "+repr(exc))
        if code is None:errors.append("LEADER_TERMINATION_NOT_OBSERVED")
    if start is None:raise RuntimeError("CLEANUP_TIME_UNOBSERVED; "+"; ".join(errors))
    return code,time.monotonic_ns()-start,("; ".join(errors) or None)
def audit_gate(text,endpoints):
    if "sorryAx" in text:return False,{"reason":"sorryAx"}
    allowed={"propext","Classical.choice","Quot.sound"};found={}
    for name in endpoints:
        pattern=re.compile(r"'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        hits=list(pattern.finditer(text))
        if len(hits)!=1:return False,{"reason":"missing-or-duplicate-axiom-query","endpoint":name,"count":len(hits)}
        axioms=set(x.strip() for x in (hits[0].group(1) or "").split(",") if x.strip())
        if not axioms<=allowed:return False,{"reason":"unexpected-axioms","endpoint":name,"axioms":sorted(axioms)}
        found[name]=sorted(axioms)
    return True,found
def run(activation_path):
    global STOP_REQUESTED
    STOP_REQUESTED=None
    plan=json.loads((ROOT/"PLAN.json").read_text())
    if any((ROOT/n).exists() for n in ["RESULT.json","NATIVE_ATTEMPT_STARTED.json"]):raise RuntimeError("existing attempt; no implicit rerun")
    a=require_activation(activation_path,plan)
    refs=[plan["input"],plan["controller"],*plan["history"].values(),*plan["runtime"].values()]
    refs=[r for r in refs if isinstance(r,dict)]
    refs.extend(x["local"] for x in plan["fixtures"])
    for r in refs:verify(r["path"],r)
    cpu=plan["resources"]["selected_cpu"]
    if cpu not in os.sched_getaffinity(0):raise RuntimeError("prepared CPU unavailable; explicit preparation amendment required")
    activation_pin=pin(activation_path)
    durable(ROOT/"NATIVE_ATTEMPT_STARTED.json",{"started":utc(),"controller_pid":os.getpid(),"plan":pin(ROOT/"PLAN.json"),"activation":activation_pin,"claim":a["claim"],"historical_active_seconds":plan["ledger"]["oldActiveSeconds"]},True)
    result={"schema":"root370-mlow-existing-object-continuation-result-v1","status":"RUNNING","started":utc(),"plan":pin(ROOT/"PLAN.json"),"activation":activation_pin,
      "claim":a["claim"],"module":plan["module"],"selected":plan["selected"],"historical_result":plan["history"]["RESULT.json"],
      "ledger":plan["ledger"],"stages":[],"native_processes_created":0,"source_compiles":0,"provider_compiles_or_replays":0,"active_ns":0,"cleanup_ns":0}
    durable(ROOT/"RESULT.json",result,True)
    used=0;clean_total=0;env=os.environ.copy();env.update(plan["environment"])
    handlers={sig:signal.getsignal(sig) for sig in (signal.SIGINT,signal.SIGTERM)}
    try:
        for sig in handlers:signal.signal(sig,managed_interrupt)
        for stage in plan["stages"]:
            if STOP_REQUESTED is not None:
                result["status"]="INTERRUPTED_BEFORE_NEXT_STAGE";break
            cap=min(stage["max_seconds"]*NS,plan["additional_budget_ns"]-used)
            if cap<=0:result["status"]="FAILED_ADDITIONAL_BUDGET";break
            try:
                verify(activation_path,activation_pin)
                a=require_activation(activation_path,plan)
                if a["claim"]["expiresAt"]<time.time_ns()//1000000+math.ceil(cap/1000000)+5000:
                    result["status"]="BLOCKED_CLAIM_ROOM_BEFORE_NEXT_STAGE";break
                for r in refs:verify(r["path"],r)
            except BaseException as exc:
                result["status"]="BLOCKED_PRE_STAGE_VALIDATION"
                result["pre_stage_error"]=repr(exc)
                durable(ROOT/"RESULT.json",result)
                break
            event={**stage,"status":"LAUNCH_INTENT","start":utc(),"allowed_active_ns":cap,"resources":plan["resources"],"pid":None}
            result["stages"].append(event);durable(ROOT/"RESULT.json",result)
            out=ROOT/"logs"/(str(stage["index"])+"-"+stage["name"]+".stdout")
            err=ROOT/"logs"/(str(stage["index"])+"-"+stage["name"]+".stderr")
            proc=None;code=None;error=None;timed=False;active=0;clean=0;start=time.monotonic_ns()
            try:
                with out.open("xb") as so,err.open("xb") as se:
                    verify(activation_path,activation_pin)
                    a=require_activation(activation_path,plan)
                    if a["claim"]["expiresAt"]<time.time_ns()//1000000+math.ceil(cap/1000000)+5000:
                        raise RuntimeError("CLAIM_ROOM_CHANGED_IMMEDIATELY_BEFORE_POPEN")
                    if STOP_REQUESTED is not None:
                        raise RuntimeError("STOP_REQUESTED_BEFORE_POPEN_"+str(STOP_REQUESTED))
                    proc=subprocess.Popen(stage["argv"],cwd=stage["cwd"],env=env,stdout=so,stderr=se,
                      start_new_session=True,preexec_fn=lambda:restrict_child(cpu,plan["resources"]["address_space_limit_bytes"]))
                    event.update({"pid":proc.pid,"pgid":proc.pid,"pgid_binding":"Popen(start_new_session=True)","status":"RUNNING","pid_recorded_at":utc(),"monotonic_start_ns":start})
                    result["native_processes_created"]+=1
                    durable(ROOT/"RESULT.json",result)
                    # The PID/PGID/start receipt above is fsynced before bounded waits.
                    code,timed,stop_error=supervised_wait(proc,start,cap)
                    if stop_error:error=stop_error
            except BaseException as exc:
                error=repr(exc)
            finally:
                active=time.monotonic_ns()-start
                if proc is not None:
                    cleanup_start=time.monotonic_ns()
                    try:
                        code,clean,clean_error=cleanup(proc)
                        if clean_error:error=(error+"; " if error else "")+clean_error
                    except BaseException as exc:
                        error=(error+"; " if error else "")+"CLEANUP_EXCEPTION: "+repr(exc)
                        try:os.killpg(proc.pid,signal.SIGKILL)
                        except ProcessLookupError:pass
                        except BaseException as kill_error:error+="; GROUP_KILL: "+repr(kill_error)
                        clean=time.monotonic_ns()-cleanup_start
                        event["cleanup_completion_unreconciled"]=True
                event["stop_request_signal"]=STOP_REQUESTED
                if STOP_REQUESTED is not None:
                    error=(error+"; " if error else "")+"CONTROLLER_INTERRUPTED_SIGNAL_"+str(STOP_REQUESTED)
            used+=active;clean_total+=clean
            for log in [out,err]:
                if log.exists():
                    with log.open("rb") as f:os.fsync(f.fileno())
            violations=exit_violations(code,timed,active,cap,used,plan["additional_budget_ns"],error)
            if clean>5*NS:violations.append("POST_EXIT_CLEANUP_LIMIT")
            after=[]
            try:
                for r in refs:after.append(verify(r["path"],r))
            except BaseException as exc:violations.append("FROZEN_IDENTITY_CHANGED_OR_UNREADABLE");error=(error or "")+"; "+repr(exc)
            if stage["index"]==2 and not violations:
                ok,details=audit_gate(out.read_text(errors="replace")+"\n"+err.read_text(errors="replace"),plan["endpoints"])
                event["axiom_gate"]=details
                if not ok:violations.append("FULL_AUDIT_AXIOM_GATE")
            if STOP_REQUESTED is not None and "CONTROLLER_STOP_REQUEST" not in violations:
                violations.append("CONTROLLER_STOP_REQUEST")
            event.update({"end":utc(),"exit_code":code,"timed_out":timed,"error":error,"active_ns":active,"active_seconds":sec(active),
              "cleanup_ns":clean,"cleanup_seconds":sec(clean),"violations":violations,"status":"PASS" if not violations else "FAIL",
              "stdout":pin(out) if out.exists() else None,"stderr":pin(err) if err.exists() else None,
              "same_frozen_identity_verified_after":not any(x=="FROZEN_IDENTITY_CHANGED_OR_UNREADABLE" for x in violations)})
            result.update({"active_ns":used,"active_seconds":sec(used),"cleanup_ns":clean_total,"cleanup_seconds":sec(clean_total),
              "total_historical_plus_new_active_seconds":str(D(plan["ledger"]["oldActiveSeconds"])+D(used)/D(NS)),
              "total_historical_plus_new_cleanup_seconds":str(D(plan["ledger"]["oldCleanupSeconds"])+D(clean_total)/D(NS)),
              "status":"RUNNING" if not violations else "FAILED_"+violations[0]})
            durable(ROOT/"RESULT.json",result)
            print(json.dumps({"stage":stage["name"],"status":event["status"],"pid":event["pid"],"active_seconds":sec(active),"violations":violations}),flush=True)
            if violations:break
        if STOP_REQUESTED is not None:result["status"]="INTERRUPTED_STOP_REQUEST"
        elif len(result["stages"])==2 and all(x["status"]=="PASS" for x in result["stages"]):result["status"]="CONTINUATION_TWO_PASS_EXACT_SAME_OBJECT"
        result["stop_request_signal"]=STOP_REQUESTED
        result["finished"]=utc();result["admission_owner"]=365;result["automatic_admission"]=False
        durable(ROOT/"RESULT.json",result)
    finally:
        restore_errors=[]
        for sig,old_handler in handlers.items():
            try:signal.signal(sig,old_handler)
            except BaseException as exc:restore_errors.append(repr(exc))
        if restore_errors:
            result["status"]="FAILED_SIGNAL_HANDLER_RESTORE"
            result["handler_restore_errors"]=restore_errors
            durable(ROOT/"RESULT.json",result)
    print(json.dumps({"status":result["status"],"result":pin(ROOT/"RESULT.json")}),flush=True)
    return 0 if result["status"]=="CONTINUATION_TWO_PASS_EXACT_SAME_OBJECT" else 1
if __name__=="__main__":
    if len(sys.argv)==2 and sys.argv[1]=="prepare":prepare()
    elif len(sys.argv)==3 and sys.argv[1]=="run":raise SystemExit(run(sys.argv[2]))
    else:raise SystemExit("usage: CONTROLLER.py prepare | CONTROLLER.py run EXPLICIT_ACTIVATION_JSON")
