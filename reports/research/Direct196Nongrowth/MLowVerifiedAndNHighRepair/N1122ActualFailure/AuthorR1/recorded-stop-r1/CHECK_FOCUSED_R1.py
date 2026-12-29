#!/usr/bin/env python3
"""Focused R1 author check: literal delta and selected AST fragments with fake objects only."""
import ast, hashlib, json, sys, traceback, types
from pathlib import Path
checks=[]; traces=[]
def ck(n,v):
    checks.append({"name":n,"passed":bool(v)})
    if not v: raise AssertionError(n)
def pin(b):
    if isinstance(b,str): b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def mod(nodes): return ast.fix_missing_locations(ast.Module(body=nodes,type_ignores=[]))
def compile_nodes(nodes,label): return compile(mod(nodes),label,"exec")
root=Path(sys.argv[1]); raw=(root/"CHECK_INPUT.json").read_text(); x=json.loads(raw)
status="FAIL"; failure=None
try:
    for group in ("selected","prior"):
        for name,v in x[group].items(): ck("identity "+group+"."+name,pin(v["body"])==v["pin"])
    s=x["selected"]["controller"]["body"]; old=x["prior"]["controller"]["body"]
    d=json.loads(x["selected"]["delta"]["body"]); p=json.loads(x["selected"]["plan"]["body"]); op=json.loads(x["prior"]["plan"]["body"])
    inv=s
    for e in reversed(d["edits"]):
        ck("inverse "+e["label"],inv.count(e["after"])==e["count"])
        inv=inv.replace(e["after"],e["before"])
    ck("whole unchanged R0 recovered",inv==old)
    for k in ("root","bounds","old_accounting","selected","dependencies","runtime_files","environment","stages","new_target_outputs","original_observation","endpoints","public_arities","execution_authorized","additional_allowance_allocated","preparation_claim_notice"):
        ck("unchanged plan "+k,p[k]==op[k])
    ck("independent/final activation still absent",p["independent_controller_review"] is None and p["final_manager_activation"] is None)
    ck("same attempt marker boundary",s.count('ROOT / "ATTEMPT_STARTED.json"')==old.count('ROOT / "ATTEMPT_STARTED.json"') and 'ROOT = Path(__file__).resolve().parent' in s)
    ck("successor PLAN bound in every identity",s.count("PLAN_PATH")==6 and 'PLAN_PATH = ROOT / "PLAN.R1.json"' in s and 'ROOT / "PLAN.json"' not in s)
    ck("plan binds selected controller",p["controller"]["git_blob"]==pin(s)["git_blob"])
    a=ast.parse(s); b=ast.parse(old)
    fs={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)}
    fo={n.name:n for n in b.body if isinstance(n,ast.FunctionDef)}
    changed={n for n in fo if ast.get_source_segment(s,fs[n])!=ast.get_source_segment(old,fo[n])}
    ck("exact changed function boundary",changed=={"load_plan","preflight","require_activation","interrupted","run"})
    ck("only pending-stop reader added",set(fs)-set(fo)=={"managed_stop_signals"})
    for n in ("cleanup_group","restrict_child","post_exit_violations","axiom_gate","observe_old","require_room"):
        ck("literal reused boundary "+n,ast.get_source_segment(s,fs[n])==ast.get_source_segment(old,fo[n]))
    ck("handler has no call or raise",not any(isinstance(n,(ast.Call,ast.Raise)) for n in ast.walk(fs["interrupted"])))
    ck("handler writes stop state",any(isinstance(n,ast.Global) and "MANAGED_STOP_SIGNAL" in n.names for n in ast.walk(fs["interrupted"])))
    run=fs["run"]
    stage_nodes=[n for n in ast.walk(run) if isinstance(n,ast.Try) and any(isinstance(v,ast.Call) and isinstance(v.func,ast.Name) and v.func.id=="cleanup_group" for q in n.finalbody for v in ast.walk(q))]
    ck("unique stage cleanup",len(stage_nodes)==1)
    stage=stage_nodes[0]
    old_stage=next(n for n in ast.walk(fo["run"]) if isinstance(n,ast.Try) and any(isinstance(v,ast.Call) and isinstance(v.func,ast.Name) and v.func.id=="cleanup_group" for q in n.finalbody for v in ast.walk(q)))
    ck("cleanup fragment literal to R0",[ast.get_source_segment(s,n) for n in stage.finalbody]==[ast.get_source_segment(old,n) for n in old_stage.finalbody])
    stages=next(n for n in ast.walk(run) if isinstance(n,ast.For) and ast.unparse(n.target)=="stage")
    after_cleanup=stages.body[stages.body.index(stage)+1]
    ck("stop checked after cleanup",isinstance(after_cleanup,ast.If) and ast.unparse(after_cleanup.test)=="managed_stop_signals()")
    monitor=next(n for n in ast.walk(run) if isinstance(n,ast.While))
    ck("monitor tests stop first",isinstance(monitor.body[0],ast.If) and ast.unparse(monitor.body[0].test)=="managed_stop_signals()")
    popen=next(n for n in ast.walk(run) if isinstance(n,ast.Assign) and isinstance(n.value,ast.Call) and isinstance(n.value.func,ast.Attribute) and n.value.func.attr=="Popen")
    launch_try=next(n for n in ast.walk(run) if isinstance(n,ast.Try) and popen in n.body)
    precheck=launch_try.body[launch_try.body.index(popen)-1]
    ck("stop tested immediately before sole Popen",isinstance(precheck,ast.If) and ast.unparse(precheck.test)=="managed_stop_signals()")
    outer=next(n for n in run.body if isinstance(n,ast.Try))
    ck("terminal accounting mask installed",isinstance(outer.finalbody[0],ast.Assign) and "pthread_sigmask" in ast.unparse(outer.finalbody[0]))
    ck("no signal request reset in run",not any(isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=="MANAGED_STOP_SIGNAL" for t in n.targets) for n in ast.walk(run)))
    helpers=compile_nodes([fs["interrupted"],fs["managed_stop_signals"]],"<selected-R1-stop-functions>")
    stage_code=compile_nodes(stage.finalbody+[after_cleanup],"<selected-R1-cleanup-finally>")
    final_code=compile_nodes(outer.finalbody,"<selected-R1-terminal-accounting>")
    class FakePath:
        def __truediv__(self,name): return self
        def exists(self): return False
    def fixture(inject_clock=None,inject_mask=False,inject_cleanup=False,cleanup_error=False,pending=()):
        events=[]; ticks=[0]; ns={"MANAGED_STOP_SIGNAL":None,"NS":1000000000}
        class Sig:
            SIGINT=2; SIGTERM=15; SIGKILL=9; SIG_BLOCK=0; SIG_SETMASK=2
            def __init__(self): self.mask=set();self.pending=set(pending)
            def sigpending(self):return set(self.pending)
            def request(self,signum=15):
                if signum in self.mask:self.pending.add(signum)
                else:ns["interrupted"](signum,None)
            def pthread_sigmask(self,mode,new):
                previous=set(self.mask);events.append(["mask",mode,sorted(new)])
                if inject_mask and mode==self.SIG_BLOCK:self.request()
                self.mask=set(new) if mode==self.SIG_SETMASK else self.mask|set(new)
                if mode==self.SIG_SETMASK:
                    for sig in sorted(self.pending-self.mask):
                        self.pending.remove(sig);ns["interrupted"](sig,None)
                return previous
            def signal(self,sig,handler):events.append(["restore_handler",sig]);return None
        sig=Sig()
        def clock():
            ticks[0]+=1;events.append(["clock",ticks[0]])
            if ticks[0]==inject_clock:sig.request()
            return ticks[0]*1000000
        def cleanup(proc,available,rss):
            events.append(["cleanup",proc.pid])
            if inject_cleanup:sig.request()
            if cleanup_error:raise RuntimeError("mock_cleanup_error")
            return {"cleanup_ns":3000000,"cleanup_seconds":"0.003","exit_code":0,"errors":[],"group_vacancy_observed":True,"leader_termination_observed":True}
        ns.update(signal=sig,time=types.SimpleNamespace(monotonic_ns=clock),traceback=types.SimpleNamespace(format_exc=lambda:"mock exception"),
          os=types.SimpleNamespace(killpg=lambda pg,signum:events.append(["kill",pg,signum])),
          cleanup_group=cleanup,seconds=lambda n:str(n/1000000000),ROOT=FakePath())
        exec(helpers,ns)
        ns.update(start_ns=0,active_ns=0,proc=types.SimpleNamespace(pid=14567),reason=None,error=None,
          cleanup_available=5000000000,cleanup={"cleanup_ns":0,"errors":[],"exit_code":None,"group_vacancy_observed":False,"leader_termination_observed":False},
          plan={"bounds":{"sampled_group_rss_bytes":3221225472}},out_path=FakePath(),err_path=FakePath())
        return ns,events
    for mode,opts in [
        ("baseline",{}),("signal_first_timestamp",{"inject_clock":1}),
        ("signal_second_timestamp",{"inject_clock":2}),("signal_mask_entry",{"inject_mask":True}),
        ("signal_during_cleanup",{"inject_cleanup":True}),
        ("cleanup_exception_with_signal",{"inject_cleanup":True,"cleanup_error":True})]:
        ns,ev=fixture(**opts);error=None
        try:exec(stage_code,ns)
        except BaseException as e:error=repr(e)
        traces.append({"case":mode,"events":ev,"error":error,"signal":ns["MANAGED_STOP_SIGNAL"],"reason":ns["reason"],"active":ns["active_ns"],"cleanup":ns["cleanup"]})
        ck(mode+" cleanup reached",any(v[0]=="cleanup" for v in ev))
        ck(mode+" no managed exception escape",error is None)
        ck(mode+" mask restored",ns["signal"].mask==set())
        if opts:ck(mode+" stop retained",ns["MANAGED_STOP_SIGNAL"]==15 and ns["reason"]=="MANAGED_STOP_REQUEST")
        if opts.get("cleanup_error"):ck(mode+" emergency group KILL",["kill",14567,9] in ev and "CLEANUP_EXCEPTION_UNRECONCILED" in ns["cleanup"]["errors"])
    launch_code=compile_nodes([precheck,popen],"<selected-R1-prelaunch-and-fake-Popen>")
    for mode,flag,pending in [("recorded_before_launch",15,()),("pending_masked_before_launch",None,(15,)),("no_stop_fake_launch",None,())]:
        ns,ev=fixture(pending=pending);ns["MANAGED_STOP_SIGNAL"]=flag
        fake_calls=[]
        ns.update(subprocess=types.SimpleNamespace(Popen=lambda *args,**kw:fake_calls.append("Popen") or types.SimpleNamespace(pid=1)),
          stage={"argv":["fake"],"cwd":"/fake","name":"fake"},env={},out=None,err=None,cpu=0)
        error=None
        try:exec(launch_code,ns)
        except BaseException as e:error=repr(e)
        traces.append({"case":mode,"fake_Popen_calls":len(fake_calls),"error":error})
        ck(mode+" safe launch decision",len(fake_calls)==(1 if mode=="no_stop_fake_launch" else 0))
        ck(mode+" expected stop exception",(error is None)==(mode=="no_stop_fake_launch"))
    for mode,flag in [("recorded_at_iteration_start",15),("recorded_during_sample",None)]:
        ns,ev=fixture();ns["MANAGED_STOP_SIGNAL"]=flag; samples=[]
        def sample(pgid):
            samples.append(pgid);ns["interrupted"](15,None);return [],0
        ns.update(group_members=sample,proc=types.SimpleNamespace(pid=12,poll=lambda:None),
          samples=0,peak_rss=0,cap_ns=10000000000,last_heartbeat=0,stage={"name":"strict_compile"},
          used_active=0,reason=None,durable=lambda *args:None,utc=lambda:"mock")
        ns["time"].sleep=lambda delay:ev.append(["sleep",delay])
        exec(compile_nodes([monitor],"<selected-R1-supervision-loop>"),ns)
        traces.append({"case":mode,"events":ev,"sample_count":len(samples),"reason":ns["reason"]})
        ck(mode+" stop observed before next sample",ns["reason"]=="MANAGED_STOP_REQUEST" and len(samples)==(0 if flag else 1))
        ck(mode+" monitor delays bounded25ms",all(e[1]<=0.025 for e in ev if e[0]=="sleep"))
    for mode,flag,pending,write_error in [
        ("terminal_all_pass",None,(),False),("terminal_recorded_stop",15,(),False),
        ("terminal_pending_stop",None,(15,),False),("terminal_write_failure",15,(),True)]:
        ns,ev=fixture(pending=pending);ns["MANAGED_STOP_SIGNAL"]=flag;writes=[]
        def durable(path,value):
            writes.append(json.loads(json.dumps(value)))
            if write_error:raise RuntimeError("mock_durable_error")
        ns.update(previous_handlers={2:"old2",15:"old15"},result={"stages":[{"status":"PASS","cleanup":{"group_vacancy_observed":True,"leader_termination_observed":True}} for _ in range(3)]},
          used_active=2000000000,used_cleanup=3000000,kept=[],utc=lambda:"mock",durable=durable)
        error=None
        try:exec(final_code,ns)
        except BaseException as e:error=repr(e)
        traces.append({"case":mode,"events":ev,"durable_statuses":[v["status"] for v in writes],"error":error})
        ck(mode+" handlers and mask restored",["restore_handler",2] in ev and ["restore_handler",15] in ev and ns["signal"].mask==set())
        ck(mode+" expected terminal status",writes[-1]["status"]==("THREEPASS_EXACT_SELECTED_TARGET" if mode=="terminal_all_pass" else "FAILED_MANAGED_STOP_REQUEST"))
        ck(mode+" unknown old cost retained",writes[-1]["old_actual_active_seconds"] is None and writes[-1]["combined_family_actual_bound"] is None)
        ck(mode+" durable exception not hidden",(error is not None)==write_error)
    status="PASS_FOCUSED_RECORDED_STOP_R1"
except BaseException:
    failure=traceback.format_exc()
report={"schema":"support388-N1122-recorded-stop-author-report-v1","status":status,
 "checks":checks,"check_count":len(checks),"passed_checks":sum(c["passed"] for c in checks),"traces":traces,
 "failure":failure,"input":pin(raw),"checker":pin(Path(__file__).read_bytes()),
 "selected":{"controller":x["selected"]["controller"]["pin"],"plan":x["selected"]["plan"]["pin"]},
 "reused":x["reused_receipts"],"author105_and_peer46_reexecuted":False,
 "controller_module_imports":0,"controller_preflight_calls":0,"controller_run_calls":0,
 "native_calls":0,"real_processes":0,"real_signals":0,"process_probes":0,"allocation":None,"activation":None,
 "qualification":"Pure selected AST fragments with fake objects; full native execution remains disabled. Terminal stop gate checks recorded and pending requests before durable terminal publication; no native child remains at that terminal gate."}
out=root/"AUTHOR_FOCUSED_REPORT.json"
with out.open("x") as f:f.write(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":status,"checks":len(checks),"traces":len(traces),"report":pin(out.read_bytes()),"failure":failure}))
if failure:raise SystemExit(1)
