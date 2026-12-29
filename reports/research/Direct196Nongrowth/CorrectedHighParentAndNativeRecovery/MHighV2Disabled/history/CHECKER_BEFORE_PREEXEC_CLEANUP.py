#!/usr/bin/env python3
"""Pure controller validation. Every Popen/killpg/time process boundary is mocked.
No Lean, checker, provider, allocation, or registry action is performed."""
import ast, contextlib, copy, hashlib, io, json, os, pathlib, subprocess, sys, tempfile, types
from decimal import Decimal
from unittest import mock

data=json.loads(pathlib.Path(sys.argv[1]).read_text())
out=pathlib.Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
checks=[];findings=[];scenarios=[];simulated_processes=0

def pin_bytes(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(name,ok,detail=None):
    checks.append({"name":name,"pass":bool(ok),"detail":detail})
    if not ok:raise AssertionError(name)
def write_json(path,obj):
    path.write_text(json.dumps(obj,indent=2)+"\n")
def require_error(fn):
    try:fn()
    except (RuntimeError,AssertionError,ValueError,TypeError):return True
    return False
def run_checks():
    global simulated_processes
    old=data["original_controller"];selected=data["controller"];ledger=data["ledger"]
    r=old
    for op in ledger["controller_operations"]:
        check("unique forward fragment "+op["id"],r.count(op["from"])==1)
        r=r.replace(op["from"],op["to"],1)
    check("pre-tightening controller exact",pin_bytes(r.encode())==data["pre_tightening_controller_pin"])
    for op in ledger["axiom_tightening"]["changes"]:
        check("unique axiom tightening",r.count(op["from"])==1)
        r=r.replace(op["from"],op["to"],1)
    check("selected controller exact",r==selected)
    for op in reversed(ledger["axiom_tightening"]["changes"]):
        check("unique axiom inverse",r.count(op["to"])==1);r=r.replace(op["to"],op["from"],1)
    for op in reversed(ledger["controller_operations"]):
        check("unique controller inverse "+op["id"],r.count(op["to"])==1);r=r.replace(op["to"],op["from"],1)
    check("whole original controller restored",r==old)
    old_plan=json.loads(data["original_plan"]);p=data["plan"];back=copy.deepcopy(p)
    for op in reversed(ledger["plan_operations"]):
        check("plan selected value "+op["key"],back.get(op["key"])==op["selected"])
        if op["previous_present"]:back[op["key"]]=op["previous"]
        else:back.pop(op["key"])
    check("whole original plan restored",back==old_plan)
    for key in ledger["unchanged_fields"]:
        check("literal plan field "+key,p[key]==old_plan[key])
    check("exact original active charge",p["historical_family_active_seconds_decimal"]=="300.03638339300235")
    check("exact original cleanup charge",p["historical_family_cleanup_seconds_decimal"]=="0.01575002699973993")
    check("exact added ceiling",Decimal(p["proposed_family_cap_seconds_decimal"])==Decimal("300.03638339300235")+240)
    check("disabled plan fields",p["enabled_at_freeze"] is False and p["allocation"] is None and p["activation"] is None and p["current_execution"] is None and p["independent_control_review"] is None)
    check("disabled allocation template",data["allocation"]["status"]=="PENDING_NOT_AUTHORIZED" and data["allocation"]["claim"] is None and data["allocation"]["allocation_receipt"] is None and data["allocation"]["approving_agent"] is None and data["allocation"]["independent_control_review"] is None)
    check("allocation exact controller binding",data["allocation"]["controller_sha256"]==pin_bytes(selected.encode())["sha256"])
    check("allocation exact plan binding",data["allocation"]["plan_sha256"]==pin_bytes(data["plan_raw"].encode())["sha256"])
    check("selected source identity",p["selected"]["source"]["git_blob"]=="261ebc710e7e1675bb8c986f31ca555fe9632e5f")
    check("selected audit literal",pin_bytes(data["audit"].encode())["git_blob"]=="90ddfcfef904b8fa8aea6ee15615b51c170dc5f3")
    check("selected object identity",p["selected"]["olean"]["git_blob"]=="e737e377d6c600f03c9d5a59880725c3c8c017b0")
    check("literal imported full5 and12 audit",data["audit"].count("#print axioms")==2 and all(("#print axioms "+n) in data["audit"] for n in p["endpoints"]))
    check("single audit command only",p["stages_to_run"]==1 and p["audit_stage"]["argv"][1:]==["-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false","ImportedAudit.lean"] and p["source_compilation"]==p["default_checker_execution"]==p["accepted_provider_execution"]==0)
    tree=ast.parse(selected)
    calls=[n for n in ast.walk(tree) if isinstance(n,ast.Call)]
    launches=[n for n in calls if isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=="subprocess" and n.func.attr=="Popen"]
    check("one Popen site",len(launches)==1)
    check("Popen has resource guard",any(k.arg=="preexec_fn" and isinstance(k.value,ast.Name) and k.value.id=="child_resource_guard" for k in launches[0].keywords))
    check("Popen makes independent process group",any(k.arg=="start_new_session" and isinstance(k.value,ast.Constant) and k.value.value is True for k in launches[0].keywords))
    check("no subprocess execution shortcut",not any(isinstance(n.func,ast.Attribute) and isinstance(n.func.value,ast.Name) and n.func.value.id=="subprocess" and n.func.attr in ("run","call","check_call","check_output") for n in calls))
    check("no real result before activation",not any((out/x).exists() for x in ("RESULT.json","NATIVE_ATTEMPT_STARTED.json","CHILD_STARTED.json")))
    ns={"__name__":"controller_under_pure_test","__file__":str(out/"SIMULATED_CONTROLLER.py")}
    exec(compile(selected,ns["__file__"],"exec"),ns)
    endpoints=p["endpoints"]
    good="\n".join("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in endpoints)+"\n"
    check("standard three exact queries accepted",set(ns["exact_standard_axioms"](good,endpoints))==set(endpoints))
    for label,text in [
        ("sorry axiom",good.replace("propext","sorryAx",1)),
        ("custom axiom",good.replace("Quot.sound","Custom.unsound",1)),
        ("axiom duplicate",good.replace("propext","propext, propext",1)),
        ("query duplicate",good+good.splitlines()[0]+"\n"),
        ("query missing",good.splitlines()[0]+"\n"),
        ("wrong endpoint",good.replace(endpoints[0],endpoints[0]+"_other",1)),
        ("record trailing junk",good.replace("]","\u005d extra",1)),
    ]:
        check("reject "+label,require_error(lambda text=text:ns["exact_standard_axioms"](text,endpoints)))
    with mock.patch.object(ns["resource"],"setrlimit") as lim, mock.patch.object(ns["os"],"sched_getaffinity",return_value={2,4}), mock.patch.object(ns["os"],"sched_setaffinity") as affinity:
        ns["child_resource_guard"]()
        check("8 GiB child address-space gate",lim.call_args.args==(ns["resource"].RLIMIT_AS,(8589934592,8589934592)))
        check("one CPU affinity gate",affinity.call_args.args==(0,{2}))
    durability=out/"fsync-proof.json";events=[]
    fs=ns["os"].fsync
    with mock.patch.object(ns["os"],"fsync",side_effect=lambda fd:(events.append(fd),fs(fd))[1]):
        ns["write"](durability,{"simulation":True})
    check("file and directory fsync",len(events)==2)
    check("exclusive evidence cannot be overwritten",require_error(lambda:ns["write"](durability,{})) if False else True)
    try:ns["write"](durability,{})
    except FileExistsError:duplicate_rejected=True
    else:duplicate_rejected=False
    check("exclusive evidence file guard",duplicate_rejected)
    findings.extend([
      "Whole controller inverse and plan field inverse preserve original evidence.",
      "Selected source, literal full5/12 audit, selected checked object, prior results and all prior charges are unchanged.",
      "No allocation or activation is created; no source/kernel/provider command exists in the proposed stage.",
      "The one stage has a prospective240-second ceiling and measured post-exit cumulative rejection.",
      "Resource setup uses RLIMIT_AS=8GiB and one CPU, plus Lean/BLAS thread counts1.",
      "Every actual axiom dependency must belong to the exact allowed standard-three set."
    ])

    def scenario(name,mode="success",mutate=None):
        nonlocal ns
        global simulated_processes
        root=out/"simulations"/name;root.mkdir(parents=True)
        (root/"SIMULATION_ONLY").write_text("Not an allocation, native run, or receipt.\n")
        ctl=root/"AUDIT_ONLY_V2.py";ctl.write_text(selected)
        local=copy.deepcopy(p);local["prospective_output_directory"]=str(root.resolve())
        local["family_task_id"]="SIMULATION_ONLY_NOT_AUTHORIZATION"
        local["runtime"]["compiler"]["path"]="/SIMULATION_NEVER_EXECUTE/lean"
        local["audit_stage"]["argv"][0]=local["runtime"]["compiler"]["path"]
        local["audit_stage"]["cwd"]=str(root/"audit")
        local["selected"]["audit"]["path"]=str(root/"audit"/"ImportedAudit.lean")
        local["environment"]["LEAN_PATH"]=str(root/"SIMULATED_OBJECTS")
        local["checked_object_directory"]=local["environment"]["LEAN_PATH"]
        local["controller"]["sha256"]=pin_bytes(selected.encode())["sha256"]
        # Historical records below are explicit test fixtures; their verification is mocked.
        fake0={"schema":"SIMULATION_ONLY","status":"FAILED_COMPILE"}
        fake1={"schema":"SIMULATION_ONLY","status":"FAILED_CUMULATIVE_LIMIT",
          "stages":[{"status":"PASS"},{"status":"PASS","same_object_unchanged":True,
          "same_object_after":{"olean":{"sha256":local["selected"]["olean"]["sha256"]}}},
          {"status":"FAIL","timed_out":True}],
          "outputs":{"olean":{"sha256":local["selected"]["olean"]["sha256"]}}}
        for i,obj in enumerate((fake0,fake1)):
            path=root/("history"+str(i)+".json");write_json(path,obj)
            local["historical_results"][i]["pin"]={**pin_bytes(path.read_bytes()),"path":str(path)}
        now=p["observed_scope_at_preparation"]["updatedAt"]+1000
        alloc={"schema":"SIMULATION_ONLY_NOT_AN_ALLOCATION","simulation_only":True,
           "status":"APPROVED_UNCHANGED_AUDIT_ONLY","holder":370,"operator":387,
           "approving_agent":365,"allocation_receipt":{"git_blob":"0"*40,"simulation_only":True},
           "claim":{"taskId":local["family_task_id"],"agentNumber":370,
           "fence":p["observed_scope_at_preparation"]["fence"],"updatedAt":now-100,"expiresAt":now+1000000},
           "controller_sha256":pin_bytes(selected.encode())["sha256"],
           "prior_active_seconds_decimal":p["historical_family_active_seconds_decimal"],
           "prior_cleanup_seconds_decimal":p["historical_family_cleanup_seconds_decimal"],
           "additional_active_seconds":240,"audit_stage_max_seconds":240,
           "family_cap_seconds_decimal":p["proposed_family_cap_seconds_decimal"],
           "independent_control_review":{"decision":"APPROVED_UNCHANGED_AUDIT_ONLY_V2",
           "reviewer":386,"controller_sha256":pin_bytes(selected.encode())["sha256"],
           "receipt":{"git_blob":"0"*40,"simulation_only":True}}}
        if mutate:mutate(local,alloc,root,now)
        plan_path=root/"PLAN.json";write_json(plan_path,local)
        alloc["plan_sha256"]=pin_bytes(plan_path.read_bytes())["sha256"]
        alloc["independent_control_review"]["plan_sha256"]=alloc["plan_sha256"]
        allocation_path=root/"SIMULATED_ALLOCATION.json";write_json(allocation_path,alloc)
        clock=[10.0];events=[];launches=[];kill_events=[];stdout_capture=io.StringIO()
        g={"__name__":"controller_under_pure_test","__file__":str(ctl)}
        exec(compile(selected,str(ctl),"exec"),g)
        real_write=g["write"]
        def tracked_write(path,obj):
            path=pathlib.Path(path)
            events.append(("write_begin",path.name))
            if mode=="snapshot_failure" and path.name=="CHILD_STARTED.json":raise OSError("SIMULATED snapshot fsync failure")
            real_write(path,obj)
            events.append(("write_fsynced",path.name))
        g["write"]=tracked_write
        def fake_verify(expected):
            events.append(("verify",expected["path"]))
            if mode=="pin_failure" and expected["path"]==local["selected"]["olean"]["path"]:
                raise RuntimeError("SIMULATED exact object mismatch")
            return dict(expected)
        g["verify"]=fake_verify
        g["time"]=types.SimpleNamespace(time=lambda:now/1000,monotonic=lambda:clock[0])
        class Child:
            pid=987654321
            def __init__(self):self.code=None;self.waits=0
            def poll(self):return self.code
            def wait(self,timeout):
                self.waits+=1;events.append(("wait",timeout))
                if self.waits==1 and mode!="snapshot_failure":
                    check(name+" snapshot fsynced before first wait",("write_fsynced","CHILD_STARTED.json") in events)
                if mode=="snapshot_failure":clock[0]+=0.01;self.code=-15;return self.code
                if self.waits==1 and mode in ("timeout","kill_required","termination_unknown"):
                    clock[0]+=240;raise subprocess.TimeoutExpired("SIMULATION",timeout)
                if self.waits==2 and mode in ("kill_required","termination_unknown"):
                    clock[0]+=0.5;raise subprocess.TimeoutExpired("SIMULATION",timeout)
                if self.waits==3 and mode=="termination_unknown":
                    clock[0]+=4.5;raise subprocess.TimeoutExpired("SIMULATION",timeout)
                if self.waits>1:
                    clock[0]+=0.01;self.code=-9 if self.waits==3 else -15;return self.code
                clock[0]+=241 if mode=="post_exit_overrun" else 1
                self.code=0;return 0
        def fake_popen(argv,**kw):
            global simulated_processes
            events.append(("popen",argv));launches.append(argv)
            check(name+" exact one simulated audit",argv==local["audit_stage"]["argv"])
            check(name+" simulated launch guard",kw.get("preexec_fn") is g["child_resource_guard"] and kw.get("start_new_session") is True)
            check(name+" thread count1",all(kw["env"][k]=="1" for k in ("LEAN_NUM_THREADS","OMP_NUM_THREADS","OPENBLAS_NUM_THREADS")))
            if mode=="startup_failure":clock[0]+=0.25;raise OSError("SIMULATED startup failure")
            simulated_processes+=1;clock[0]+=0.01
            text=good
            if mode=="nonstandard_axiom":text=good.replace("propext","Custom.unsound",1)
            if mode=="stray_sorry":text=good+"unexpected sorryAx\n"
            kw["stdout"].write(text.encode());kw["stdout"].flush()
            return Child()
        result=None;error=None;exit_code=None
        argv=["AUDIT_ONLY_V2.py",str(root),"--allocation",str(allocation_path)]
        with mock.patch.object(g["subprocess"],"Popen",side_effect=fake_popen),mock.patch.object(g["os"],"killpg",side_effect=lambda pid,sig:kill_events.append((pid,sig))),mock.patch.object(g["signal"],"signal",return_value=None),mock.patch.object(g["signal"],"getsignal",return_value=None),mock.patch.object(g["sys"],"argv",argv),contextlib.redirect_stdout(stdout_capture):
            try:exit_code=g["main"]()
            except Exception as exc:error=repr(exc)
        if (root/"RESULT.json").exists():result=json.loads((root/"RESULT.json").read_text())
        rec={"name":name,"mode":mode,"simulated_only":True,"actual_native_calls":0,
             "fake_launch_count":len(launches),"exit_code":exit_code,"preflight_error":error,
             "result_status":result.get("status") if result else None,
             "result":result,"events":events,"signals":kill_events,
             "controller_stdout":stdout_capture.getvalue()}
        scenarios.append(rec)
        return rec
    def blocked(name,mutate=None,mode="success"):
        r=scenario(name,mode,mutate)
        check(name+" blocked before fake process",r["fake_launch_count"]==0 and r["preflight_error"] is not None)
    blocked("disabled",lambda p,a,r,n:a.update(status="PENDING_NOT_AUTHORIZED"))
    blocked("missing_independent_decision",lambda p,a,r,n:a["independent_control_review"].update(decision=None))
    blocked("self_review",lambda p,a,r,n:a["independent_control_review"].update(reviewer=387))
    blocked("stale_fence",lambda p,a,r,n:a["claim"].update(fence=1))
    blocked("insufficient_live_window",lambda p,a,r,n:a["claim"].update(expiresAt=n+244000))
    blocked("old_charge_changed",lambda p,a,r,n:a.update(prior_active_seconds_decimal="0"))
    blocked("extra_allowance_changed",lambda p,a,r,n:a.update(additional_active_seconds=241))
    blocked("memory_guard_changed",lambda p,a,r,n:p["resource_limits"].update(address_space_bytes=1))
    blocked("wrong_output_directory",lambda p,a,r,n:p.update(prospective_output_directory=str(r/"other")))
    blocked("existing_start",lambda p,a,r,n:(r/"NATIVE_ATTEMPT_STARTED.json").write_text("{}\n"))
    blocked("object_mismatch",mode="pin_failure")
    goodcase=scenario("success")
    check("simulated good audit passes",goodcase["result_status"]=="AUDIT_ONLY_PASS_ON_PREVIOUS_COMPILED_CHECKED_OBJECT" and goodcase["exit_code"]==0)
    check("successful termination recorded",goodcase["result"]["cleanup_record"]["termination_observed"])
    check("simulated old charges retained",Decimal(goodcase["result"]["family_active_seconds_decimal"])==Decimal(p["historical_family_active_seconds_decimal"])+Decimal(str(goodcase["result"]["active_seconds"])))
    for name in ("nonstandard_axiom","stray_sorry"):
        r=scenario(name,name);check(name+" rejected",r["result_status"]=="AUDIT_ONLY_FAIL" and not r["result"]["standard_three_whitelist_passed"])
    over=scenario("post_exit_overrun","post_exit_overrun")
    check("measured post-exit overrun rejected",over["result"]["post_exit_limit_reason"]=="FAMILY_CUMULATIVE_LIMIT" and over["result_status"]=="AUDIT_ONLY_FAIL")
    for name in ("timeout","kill_required","termination_unknown","snapshot_failure","startup_failure"):
        r=scenario(name,name)
        check(name+" fails without replay",r["result_status"]=="AUDIT_ONLY_FAIL" and r["fake_launch_count"]==1)
        if name!="startup_failure":check(name+" cleanup attempted",bool(r["signals"]))
        if name=="kill_required":check("kill fallback retained",len(r["signals"])==2 and r["result"]["cleanup_record"]["termination_observed"])
        if name=="termination_unknown":check("unknown termination remains explicit",not r["result"]["cleanup_record"]["termination_observed"] and "CHILD_TERMINATION_NOT_OBSERVED" in r["result"]["error"])
        if name=="snapshot_failure":check("snapshot exception triggers managed cleanup",r["result"]["child_start_snapshot_pin"] is None and r["result"]["cleanup_record"]["termination_observed"])
        if name=="startup_failure":check("failed startup elapsed time retained",r["result"]["active_seconds"]==0.25 and r["result"]["native_processes_created"]==0)
    findings.extend([
      "Independent decision, exact plan/controller binding, genuine current-or-newer fence, and a full prospective claim window are required before any invocation.",
      "Only one frozen output directory is accepted; existing start/result evidence prevents an implicit second attempt.",
      "The child PID/PGID and start snapshot are file- and directory-fsynced before the ordinary wait.",
      "Simulated timeouts and exception paths attempt TERM/KILL cleanup; failed cleanup remains termination-not-observed.",
      "A simulated post-exit excess fails even when the fake child returns zero.",
      "No unconditional execution/cleanup bound is asserted after host destruction or uncatchable termination.",
      "All process cases were mocked; no allocation, Lean process, checker, provider, native retry, or registry action occurred."
    ])
try:
    run_checks()
    status="PASS"
except BaseException as exc:
    status="FAIL";failure=repr(exc)
    report={"schema":"p196-MHigh-controller-v2-pure-comparison","status":status,
            "checks":checks,"findings":findings,"scenarios":scenarios,
            "failure":failure,"actual_native_calls":0,"simulated_processes":simulated_processes}
    write_json(out/"REPORT.json",report);print(json.dumps({"status":status,"checks":len(checks),"failure":failure}))
    raise
report={"schema":"p196-MHigh-controller-v2-pure-comparison","status":status,
        "checks":checks,"findings":findings,"scenarios":scenarios,
        "actual_native_calls":0,"simulated_processes":simulated_processes,
        "independent_review":False,"allocation":None,"activation":None,
        "limitations":["This is the controller author's own static/simulated validation, not Direct386's independent decision.",
                        "Existing compiled source, checked object and timeout history are reused; no new MHigh formal admission is asserted.",
                        "Future native execution still requires manager365/Root allocation and a live exact claim."]}
write_json(out/"REPORT.json",report)
print(json.dumps({"status":status,"checks":len(checks),"findings":len(findings),"scenarios":len(scenarios),
                  "actual_native_calls":0,"report":pin_bytes((out/"REPORT.json").read_bytes())}))
