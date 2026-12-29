#!/usr/bin/env python3
"""Independent bounded control review. No controller main, native process, or old checker is run."""
import ast, copy, hashlib, json, os as real_os, re, signal as real_signal, subprocess as real_subprocess, sys, types
from decimal import Decimal
from pathlib import Path
ROOT=Path(__file__).resolve().parent
D=json.loads((ROOT/"INPUT.json").read_text())
checks=[]; scenarios=[]; findings=D["findings_before_repair"]; native_calls=0
def ck(value,label,detail=None):
    row={"id":label,"pass":bool(value)}
    if detail is not None:row["detail"]=detail
    checks.append(row)
    if not value:raise AssertionError(label)
def blob(s):
    b=s.encode() if isinstance(s,str) else s
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def sha(s):return hashlib.sha256(s.encode()).hexdigest()
def forbidden(*a,**k):
    global native_calls
    native_calls+=1
    raise AssertionError("FORBIDDEN_PROCESS_OPERATION")
def record_scenario(name,expected,action):
    outcome="accepted";error=None
    try:action()
    except RuntimeError as exc:outcome="rejected";error=str(exc)
    scenarios.append({"name":name,"expected":expected,"outcome":outcome,"error":error,"simulation_only":True})
    ck(outcome==expected,name)
def block_exec(stmts,namespace):
    exec(compile(ast.fix_missing_locations(ast.Module(body=copy.deepcopy(stmts),type_ignores=[])),"<exact-controller-block>","exec"),namespace)
def target(n,name):
    return isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id==name for t in n.targets)
def iscall(n,name):
    return isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id==name
def run_review():
    old=D["original"]["controller"];s=D["selected"]["controller"]
    p=json.loads(D["selected"]["plan"]);op=json.loads(D["original"]["plan"])
    a0=json.loads(D["selected"]["allocation_template"]);delta=json.loads(D["selected"]["delta"])
    for name,body,pin in [
      ("original-controller",old,D["original"]["controller_pin"]),
      ("original-plan",D["original"]["plan"],D["original"]["plan_pin"]),
      ("selected-controller",s,D["selected"]["controller_pin"]),
      ("selected-plan",D["selected"]["plan"],D["selected"]["plan_pin"]),
      ("selected-allocation",D["selected"]["allocation_template"],D["selected"]["allocation_template_pin"]),
      ("selected-delta",D["selected"]["delta"],D["selected"]["delta_pin"])]:
        ck(blob(body)==pin,"identity:"+name)
    rebuilt=old
    for i,o in enumerate(delta["ops"]):
        ck(rebuilt.count(o["from"])==1,"forward-anchor:"+str(i))
        rebuilt=rebuilt.replace(o["from"],o["to"],1)
    ck(rebuilt==s,"whole-forward-delta")
    inv=s
    for i,o in enumerate(reversed(delta["ops"])):
        ck(inv.count(o["to"])==1,"inverse-anchor:"+str(i))
        inv=inv.replace(o["to"],o["from"],1)
    ck(inv==old,"whole-inverse-delta")
    ck(len(delta["ops"])==3,"exact-three-control-repairs")
    for k in ["selected","accepted_closure","runtime","environment","checked_object_directory","audit_stage","endpoints","historical_results","historical_family_active_seconds_decimal","historical_family_cleanup_seconds_decimal","proposed_additional_active_seconds","proposed_audit_stage_max_seconds","proposed_family_cap_seconds_decimal"]:
        ck(p[k]==op[k],"unchanged-plan:"+k)
    ck(p["controller"]["sha256"]==sha(s),"plan-controller-sha")
    ck(a0["controller_sha256"]==sha(s) and a0["plan_sha256"]==sha(D["selected"]["plan"]),"template-pair-binding")
    ck(a0["status"]=="PENDING_NOT_AUTHORIZED" and a0["allocation_receipt"] is None and a0["claim"] is None,"template-disabled")
    ck(p["enabled_at_freeze"] is False and p["allocation"] is None and p["activation"] is None,"plan-disabled")
    ck(p["stages_to_run"]==1 and p["source_compilation"]==p["default_checker_execution"]==p["accepted_provider_execution"]==0,"audit-only-stage")
    ck(p["audit_stage"]["argv"]==[p["runtime"]["compiler"]["path"],"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false","ImportedAudit.lean"],"literal-strict-audit-command")
    ck(p["resource_limits"]=={"address_space_bytes":8589934592,"cpu_count":1},"resource-plan")
    ck(p["allowed_axioms"]==["propext","Classical.choice","Quot.sound"],"standard-three-plan")
    ck(p["selected"]["source"]["git_blob"]=="261ebc710e7e1675bb8c986f31ca555fe9632e5f","selected-Lean-source")
    ck(p["selected"]["audit"]["git_blob"]=="90ddfcfef904b8fa8aea6ee15615b51c170dc5f3","unchanged-full-audit")
    ck(p["selected"]["olean"]["git_blob"]=="e737e377d6c600f03c9d5a59880725c3c8c017b0","same-checked-object")
    for e in D["exact_local_evidence"]:
        ck(e["whole_read"] and all(e["actual_pin"][k]==e[k] for k in ["bytes","sha256","git_blob"]),"local-pin:"+e["role"])
        if e["text"] is not None:ck(blob(e["text"])==e["git_blob"],"literal-evidence:"+e["role"])
    ev={e["role"]:e for e in D["exact_local_evidence"]}
    r0=json.loads(ev["historical:original"]["text"]);r1=json.loads(ev["historical:selected"]["text"])
    ck(r0["status"]=="FAILED_COMPILE","old-failed-source-preserved")
    ck([x["status"] for x in r1["stages"]]==["PASS","PASS","FAIL"] and r1["stages"][2]["timed_out"],"compile-kernel-only-audit-incomplete")
    ck(r1["stages"][1]["same_object_unchanged"] and r1["outputs"]["olean"]["sha256"]==p["selected"]["olean"]["sha256"],"old-exact-object-check")
    ck(str(r0["active_seconds"]+r1["active_seconds"])==p["historical_family_active_seconds_decimal"],"preserved-serialized-float-ledger")
    ck(str(r1["cleanup_seconds"])==p["historical_family_cleanup_seconds_decimal"],"preserved-cleanup-ledger")
    ck(p["historical_family_active_seconds_decimal"]=="300.03638339300235","exact-old-active")
    ck(Decimal(p["historical_family_active_seconds_decimal"])+Decimal(240)==Decimal(p["proposed_family_cap_seconds_decimal"]),"no-cost-reset")
    audit=ev["selected:audit"]["text"]
    ck(len(re.findall(r"(?m)^example\b",audit))==2,"both-literal-examples-retained")
    for ep in p["endpoints"]:ck("#print axioms "+ep in audit,"literal-axiom-query:"+ep.rsplit(".",1)[1])
    mod=ast.parse(s);defs={n.name:n for n in mod.body if isinstance(n,ast.FunctionDef)}
    ck("main" in defs and sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="Popen" for n in ast.walk(mod))==1,"single-Popen-site")
    main=defs["main"];ns={"__builtins__":__builtins__,"re":re,"Path":Path,"json":json,"Decimal":Decimal}
    pure=["require","exact_standard_axioms","child_resource_guard","cleanup_child","write"]
    block_exec([defs[n] for n in pure],ns)
    body=main.body
    claim_start=next(i for i,n in enumerate(body) if target(n,"claim"))
    prior_start=next(i for i,n in enumerate(body) if target(n,"prior"))
    historical_start=next(i for i,n in enumerate(body) if target(n,"historical"))
    status_start=next(i for i,n in enumerate(body) if isinstance(n,ast.Expr) and iscall(n.value,"require") and "allocation is not approved" in ast.get_source_segment(s,n))
    now=(p["observed_scope_at_preparation"]["updatedAt"]//1000+2)*1000
    claim={"taskId":p["family_task_id"],"agentNumber":370,"fence":p["observed_scope_at_preparation"]["fence"],"updatedAt":now-500,"expiresAt":now+900000,"status":"active"}
    allocation={**copy.deepcopy(a0),"status":"APPROVED_UNCHANGED_AUDIT_ONLY","holder":370,"operator":387,"approving_agent":365,
      "allocation_receipt":{"git_blob":"1"*40,"simulation_only":True},
      "independent_control_review":{"decision":"APPROVED_UNCHANGED_AUDIT_ONLY_V2","reviewer":386,"plan_sha256":sha(D["selected"]["plan"]),"controller_sha256":sha(s),"receipt":{"git_blob":"2"*40,"simulation_only":True}},
      "claim":claim}
    common={"p":p,"a":allocation,"plan_pin":{"sha256":sha(D["selected"]["plan"])},"controller_pin":{"sha256":sha(s)},"time":types.SimpleNamespace(time=lambda:now/1000),"root":ROOT/"not-an-execution-directory"}
    def execute_part(stmts,overrides=None):
        env=dict(ns);env.update(copy.deepcopy({k:v for k,v in common.items() if k!="time"}));env["time"]=common["time"]
        if overrides:env.update(overrides)
        block_exec(stmts,env);return env
    alloc_stmts=body[status_start:claim_start];claim_stmts=body[claim_start:prior_start];budget_stmts=body[prior_start:historical_start]
    record_scenario("allocation-valid-simulation","accepted",lambda:execute_part(alloc_stmts))
    for label,modify in [
      ("allocation-disabled",lambda a:a.update(status="PENDING_NOT_AUTHORIZED")),
      ("allocation-no-receipt",lambda a:a.update(allocation_receipt=None)),
      ("independent-decision-missing",lambda a:a.update(independent_control_review={})),
      ("author-self-review",lambda a:a["independent_control_review"].update(reviewer=387)),
      ("review-wrong-controller",lambda a:a["independent_control_review"].update(controller_sha256="0"*64))]:
        aa=copy.deepcopy(allocation);modify(aa)
        record_scenario(label,"rejected",lambda aa=aa:execute_part(alloc_stmts,{"a":aa}))
    record_scenario("active-current-claim","accepted",lambda:execute_part(claim_stmts))
    for label,changes in [
      ("released-claim",{"status":"released"}),("completed-claim",{"status":"completed"}),("expired-claim",{"expiresAt":now}),
      ("older-fence",{"fence":1}),("older-claim-observation",{"updatedAt":p["observed_scope_at_preparation"]["updatedAt"]-1}),
      ("wrong-task",{"taskId":"different-task"}),("future-updated-claim",{"updatedAt":now+1})]:
        aa=copy.deepcopy(allocation);aa["claim"].update(changes)
        record_scenario(label,"rejected",lambda aa=aa:execute_part(claim_stmts,{"a":aa}))
    record_scenario("exact-budget-simulation","accepted",lambda:execute_part(budget_stmts))
    for label,changes in [
      ("extra-budget-changed",{"additional_active_seconds":241}),("audit-cap-changed",{"audit_stage_max_seconds":239}),
      ("old-active-reset",{"prior_active_seconds_decimal":"0"}),("old-cleanup-reset",{"prior_cleanup_seconds_decimal":"0"}),
      ("family-cap-changed",{"family_cap_seconds_decimal":"540.0"})]:
        aa=copy.deepcopy(allocation);aa.update(changes)
        record_scenario(label,"rejected",lambda aa=aa:execute_part(budget_stmts,{"a":aa}))
    final_windows=[n for n in ast.walk(main) if iscall(n,"require") and len(n.args)>1 and isinstance(n.args[1],ast.Constant) and str(n.args[1].value).startswith("Fresh live claim must cover")]
    ck(len(final_windows)==2,"early-and-final-window-checks")
    windows=sorted(final_windows,key=lambda n:n.lineno)
    pw=next(n for n in ast.walk(main) if isinstance(n,ast.With) and any(target(c,"child") for c in n.body))
    popen_index=next(i for i,n in enumerate(pw.body) if target(n,"child"))
    ck(popen_index>0 and isinstance(pw.body[popen_index-1],ast.Expr) and pw.body[popen_index-1].value is windows[-1],"fresh-window-immediately-before-Popen")
    for label,expiry,expected in [("final-window-sufficient",now+245001,"accepted"),("final-window-boundary",now+245000,"rejected"),("fsync-consumed-window",now+240000,"rejected")]:
        cc={**claim,"expiresAt":expiry}
        record_scenario(label,expected,lambda cc=cc:execute_part([ast.Expr(value=windows[-1])],{"claim":cc,"cap":240}))
    popens=[n for n in ast.walk(main) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="Popen"]
    popen=popens[0];kw={x.arg:x.value for x in popen.keywords}
    ck(isinstance(kw["start_new_session"],ast.Constant) and kw["start_new_session"].value is True,"new-process-group-boundary")
    ck(isinstance(kw["preexec_fn"],ast.Name) and kw["preexec_fn"].id=="child_resource_guard","preexec-resource-guard")
    wait_calls=[n for n in ast.walk(main) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="wait"]
    child_write=next(n for n in ast.walk(main) if iscall(n,"write") and '"CHILD_STARTED.json"' in ast.get_source_segment(s,n))
    ck(popen.lineno<child_write.lineno<min(n.lineno for n in wait_calls),"durable-child-record-before-ordinary-wait")
    ck('"pgid":child.pid' in s and '"pgid_binding":"Popen(start_new_session=True)"' in s,"recorded-PID-PGID-binding")
    ck("cleanup_record=cleanup_child(child)" in s and "except BaseException as exc:" in s,"managed-exception-cleanup")
    # Real file-only durability check in this review directory; no foreign files or native child.
    fs_events=[]
    def fsync(fd):fs_events.append(("fsync",fd));real_os.fsync(fd)
    def open_dir(path,flags):fd=real_os.open(path,flags);fs_events.append(("open_dir",fd));return fd
    def close_dir(fd):fs_events.append(("close_dir",fd));real_os.close(fd)
    ns["os"]=types.SimpleNamespace(open=open_dir,close=close_dir,fsync=fsync,O_RDONLY=real_os.O_RDONLY,O_DIRECTORY=real_os.O_DIRECTORY)
    durable_path=ROOT/"fsync-review.json";ns["write"](durable_path,{"simulation_only":True})
    ck([x[0] for x in fs_events]==["fsync","open_dir","fsync","close_dir"],"file-and-directory-fsync-order")
    ck(json.loads(durable_path.read_text())=={"simulation_only":True},"exact-durable-file")
    resource_events=[]
    ns["resource"]=types.SimpleNamespace(RLIMIT_AS=9,setrlimit=lambda a,b:resource_events.append(("limit",a,b)))
    ns["os"]=types.SimpleNamespace(sched_getaffinity=lambda _: {3,7},sched_setaffinity=lambda pid,cpus:resource_events.append(("affinity",pid,cpus)))
    ns["child_resource_guard"]()
    ck(resource_events==[("limit",9,(8589934592,8589934592)),("affinity",0,{3})],"actual-resource-function-mocked")
    # Cleanup functions execute only against mock signals, time, and a mock child.
    class Child:
        pid=71001
        def __init__(self,initial,waits,poll_error=False):self.code=initial;self.waits=list(waits);self.poll_error=poll_error;self.events=[]
        def poll(self):
            self.events.append("poll")
            if self.poll_error:raise OSError("mock poll failure")
            return self.code
        def wait(self,timeout):
            self.events.append(("wait",timeout))
            if not self.waits:return self.code
            x=self.waits.pop(0)
            if isinstance(x,BaseException):raise x
            self.code=x;return x
    cleanup_cases=[
      ("already-exited-leader",0,[],False,False),
      ("leader-exits-after-TERM",None,[0],False,False),
      ("TERM-timeout-KILL-exit",None,[real_subprocess.TimeoutExpired("mock",0.5),-9],False,False),
      ("leader-never-observed",None,[real_subprocess.TimeoutExpired("mock",0.5),real_subprocess.TimeoutExpired("mock",4.5)],False,False),
      ("poll-exception",None,[-9],True,False),
      ("KILL-error",0,[],False,True)]
    for name,initial,waits,poll_error,kill_error in cleanup_cases:
        events=[];ticks=iter([100.0,100.125])
        def killpg(pgid,sig):
            events.append(("signal",pgid,sig))
            if kill_error and sig==9:raise PermissionError("mock group KILL failure")
        ns["os"]=types.SimpleNamespace(killpg=killpg)
        ns["time"]=types.SimpleNamespace(monotonic=lambda:next(ticks))
        sig_events=[]
        ns["signal"]=types.SimpleNamespace(SIGINT=2,SIGTERM=15,SIGKILL=9,SIG_IGN=1,getsignal=lambda s:("original",s),signal=lambda s,h:sig_events.append((s,h)))
        ns["subprocess"]=types.SimpleNamespace(TimeoutExpired=real_subprocess.TimeoutExpired,Popen=forbidden)
        child=Child(initial,waits,poll_error);res=ns["cleanup_child"](child)
        ck(events==[("signal",71001,15),("signal",71001,9)],"cleanup-signals:"+name)
        ck(res["group_final_sigkill_attempted"] and not res["group_exhaustion_verified"] and res["termination_scope"]=="leader_only","cleanup-qualified:"+name)
        ck(sig_events[-2:]==[(2,("original",2)),(15,("original",15))],"restore-handlers:"+name)
        if name=="leader-never-observed":ck(not res["termination_observed"] and bool(res["errors"]),"unknown-leader-retained")
        if kill_error:ck(bool(res["errors"]),"group-KILL-error-retained")
        scenarios.append({"name":name,"simulation_only":True,"events":events,"result":res})
    eps=p["endpoints"];good="\n".join("'"+n+"' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in eps)+"\n"
    record_scenario("exact-standard-axioms","accepted",lambda:ns["exact_standard_axioms"](good,eps))
    for name,text in [("nonstandard-axiom",good.replace("Quot.sound","Unexpected.axiom",1)),("missing-query",good.splitlines()[0]),
      ("duplicate-query",good+good.splitlines()[0]),("trailing-axiom-garbage",good.replace("]\n","] junk\n",1))]:
        record_scenario(name,"rejected",lambda text=text:ns["exact_standard_axioms"](text,eps))
    active_i=next(i for i,n in enumerate(body) if target(n,"active_decimal"))
    unchanged_i=next(i for i,n in enumerate(body) if target(n,"unchanged"))
    limit_stmts=body[active_i:unchanged_i]
    for active,expected in [(239.0,None),(240.0,None),(240.000001,"FAMILY_CUMULATIVE_LIMIT")]:
        env=dict(ns,active=active,prior=Decimal(p["historical_family_active_seconds_decimal"]),maximum=Decimal(240),cap=240.0,family_cap=Decimal(p["proposed_family_cap_seconds_decimal"]))
        block_exec(limit_stmts,env);ck(env["limit"]==expected,"strict-post-exit:"+str(active))
    passed=next(n.value for n in body if target(n,"passed"))
    for label,change in [("pass",{}),("zero-exit-overrun",{"limit":"FAMILY_CUMULATIVE_LIMIT"}),("timeout",{"timed_out":True}),("exception",{"error":"mock failure"}),("identity-change",{"unchanged":False}),("axiom-failure",{"axioms_ok":False}),("nonzero",{"code":1})]:
        env={"code":0,"timed_out":False,"error":None,"limit":None,"unchanged":True,"axioms_ok":True};env.update(change)
        got=eval(compile(ast.Expression(body=copy.deepcopy(passed)),"<exact-pass-predicate>","eval"),{},env)
        ck(got==(label=="pass"),"final-pass-gate:"+label)
    axioms_pred=next(n.value for n in body if target(n,"axioms_ok"))
    ck(eval(compile(ast.Expression(body=copy.deepcopy(axioms_pred)),"<exact-axiom-predicate>","eval"),{},{"axiom_error":None,"text":good+"sorryAx"}) is False,"stray-sorry-global-rejection")
    ck(native_calls==0,"no-native-or-controller-main-invocation")
    ck(D["old_author_receipt"]["replayed"] is False,"old-author155-not-replayed")
    return p

status="PASS";error=None;p=None
try:p=run_review()
except BaseException as exc:status="FAIL";error=repr(exc)
report={"schema":"direct386-independent-MHigh-control-report-v1","status":status,"checks":len(checks),"passed":sum(x["pass"] for x in checks),"findings":findings,"resolved_findings":3 if status=="PASS" else None,"scenarios":scenarios,"assertions":checks,"error":error,
 "selected_controller":D["selected"]["controller_pin"],"selected_plan":D["selected"]["plan_pin"],"independent_reviewer":386,
 "decision":"APPROVED_UNCHANGED_AUDIT_ONLY_V2" if status=="PASS" else "HOLD_CONTROL_FINDING",
 "decision_scope":"Control source/API only. This is neither an allocation nor activation, nor evidence of native success. Root/365 must authenticate all external receipts and a current live claim.",
 "native_processes_created":native_calls,"controller_main_calls":0,"lean_calls":0,"old_author_checker_calls":0,
 "source_audit_changes":0,"historical_active_seconds":"300.03638339300235","historical_cleanup_seconds":"0.01575002699973993",
 "qualifications":["8GiB is RLIMIT_AS, not an RSS/cgroup proof.","Cleanup sends final group SIGKILL; it does not prove process-group exhaustion under kernel/host failure.","Historical decimal ledger preserves the original serialized floating-point sum; no counter reset.","Mocked functions and exact AST blocks are not native execution.","Adjacent MLow controller authorship disclosed."]}
with (ROOT/"REPORT.json").open("x") as f:f.write(json.dumps(report,indent=2,default=str)+"\n")
print(json.dumps({"status":status,"checks":len(checks),"passed":report["passed"],"resolved_findings":report["resolved_findings"],"error":error,"native":native_calls}))
raise SystemExit(0 if status=="PASS" else 1)
