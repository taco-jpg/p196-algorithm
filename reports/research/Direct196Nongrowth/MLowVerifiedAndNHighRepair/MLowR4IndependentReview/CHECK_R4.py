#!/usr/bin/env python3
"""Focused independent ML04 comparison. Executes selected AST fragments only with fake objects."""
import ast, hashlib, json, sys, traceback, types
from pathlib import Path
checks=[]; traces=[]
def ck(name,ok):
    checks.append({"name":name,"passed":bool(ok)})
    if not ok: raise AssertionError(name)
def pin(b):
    if isinstance(b,str): b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def module(body): return ast.fix_missing_locations(ast.Module(body=body,type_ignores=[]))
def segment(s,n): return ast.get_source_segment(s,n)
root=Path(sys.argv[1]); raw=(root/"INPUT.json").read_text(); x=json.loads(raw)
status="FAIL"; failure=None
try:
    for k,v in x["files"].items(): ck("exact identity "+k,pin(v["body"])==v["pin"])
    f=x["files"]; s=f["controller"]["body"]; old=f["parent_controller"]["body"]
    p=json.loads(f["plan"]["body"]); op=json.loads(f["parent_plan"]["body"]); d=json.loads(f["inverse"]["body"])
    z=s
    for e in reversed(d["operations"]):
        ck("unique inverse "+e["label"],z.count(e["after"])==1)
        z=z.replace(e["after"],e["before"])
    ck("whole R3 inverse",z==old)
    ck("plan exact changed-key boundary",{k for k in p if p.get(k)!=op.get(k)}=={"controller","repair_history","managed_signal_policy"})
    ck("old nested history preserved",p["repair_history"][0]==op["repair_history"])
    ck("new repair binds closed ML04",p["repair_history"][-1]["finding"]==x["reused"]["R3_finding"])
    ck("selected controller binding",p["controller"]["git_blob"]==pin(s)["git_blob"])
    ck("disabled limits and historical accounting unchanged",p["execution_enabled"] is False and p["ledger"]==op["ledger"] and p["additional_budget_ns"]==360000000000)
    ck("only checker240 audit120",[(r["name"],r["max_seconds"]) for r in p["stages"]]==[("same_object_default_kernel_checker",240),("literal_full5_full12_imported_audit",120)])
    a=ast.parse(s); b=ast.parse(old)
    fs={n.name:n for n in a.body if isinstance(n,ast.FunctionDef)}
    fo={n.name:n for n in b.body if isinstance(n,ast.FunctionDef)}
    ck("new helper only",set(fs)-set(fo)=={"supervised_wait"})
    for n in sorted(set(fo)-{"managed_interrupt","cleanup","run"}):
        ck("unchanged boundary "+n,segment(s,fs[n])==segment(old,fo[n]))
    h=fs["managed_interrupt"]
    ck("handler cannot raise or call",not any(isinstance(n,(ast.Raise,ast.Call)) for n in ast.walk(h)))
    ck("handler records first signal", "if STOP_REQUESTED is None:STOP_REQUESTED=signum" in segment(s,h))
    r=fs["run"]
    popens=[n for n in ast.walk(r) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="Popen"]
    ck("one Popen retained",len(popens)==1)
    launch=segment(s,r)
    ck("prelaunch stop plus same fresh authority",launch.index("STOP_REQUESTED_BEFORE_POPEN_")<launch.index("proc=subprocess.Popen") and "CLAIM_ROOM_CHANGED_IMMEDIATELY_BEFORE_POPEN" in launch)
    ck("no attempted flag bypass", "clean_attempted" not in s)
    stage=[n for n in ast.walk(r) if isinstance(n,ast.Try) and any(isinstance(c,ast.Call) and isinstance(c.func,ast.Name) and c.func.id=="cleanup" for q in n.finalbody for c in ast.walk(q))]
    ck("unique unconditional stage-finally cleanup",len(stage)==1)
    ck("no SIG_IGN drops recorded requests","SIG_IGN" not in s)
    ck("outer handlers restored after durable accounting",launch.rfind('durable(ROOT/"RESULT.json",result)')>launch.index('if STOP_REQUESTED is not None:result["status"]="INTERRUPTED_STOP_REQUEST"') and 'finally:\n        restore_errors=[]' in launch)
    ck("selected cleanup bookkeeping inside KILL finally", "try:\n        start=time.monotonic_ns()" in segment(s,fs["cleanup"]) and "os.killpg(pgid,signal.SIGKILL)" in segment(s,fs["cleanup"]))
    helpers=compile(module([fs[n] for n in ("managed_interrupt","supervised_wait","cleanup")]),"<selected-MLow-R4-helpers>","exec")
    final=compile(module(stage[0].finalbody),"<selected-MLow-R4-stage-finally>","exec")
    class MockTimeout(Exception): pass
    def fixture(interrupt_at=None,clock_error_at=None,stop_during_wait=False):
        ev=[]; count=[0]; ns={"NS":1000000000,"STOP_REQUESTED":None}
        def clock():
            count[0]+=1; ev.append(["clock",count[0]])
            if count[0]==interrupt_at: ns["managed_interrupt"](15,None)
            if count[0]==clock_error_at: raise RuntimeError("mock_clock_error")
            return count[0]*1000000
        class Proc:
            pid=32123
            def wait(self,timeout):
                ev.append(["wait",timeout])
                if stop_during_wait:
                    ns["managed_interrupt"](15,None)
                    raise MockTimeout()
                return 0
        ns.update(time=types.SimpleNamespace(monotonic_ns=clock),signal=types.SimpleNamespace(SIGTERM=15,SIGKILL=9),
          os=types.SimpleNamespace(killpg=lambda pg,sig:ev.append(["kill",pg,sig])),
          subprocess=types.SimpleNamespace(TimeoutExpired=MockTimeout))
        exec(helpers,ns)
        ns.update(proc=Proc(),start=0,active=0,clean=0,error=None,event={})
        return ns,ev
    for mode,when,bad in [("normal_finally",None,None),("signal_active_timestamp",1,None),("signal_cleanup_timestamp",2,None),("signal_cleanup_entry",3,None),("signal_after_leader_wait",5,None),("cleanup_entry_clock_exception",None,3)]:
        ns,ev=fixture(when,bad); err=None
        try: exec(final,ns)
        except BaseException as ex: err=repr(ex)
        trace={"mode":mode,"events":ev,"error":err,"stop":ns["STOP_REQUESTED"],"event":ns["event"],"accounted_active":ns["active"],"accounted_cleanup":ns["clean"]}
        traces.append(trace)
        ck(mode+" no cleanup escape",err is None)
        ck(mode+" final group KILL",["kill",32123,9] in ev)
        if when is not None: ck(mode+" stop retained in accounting",ns["STOP_REQUESTED"]==15 and "CONTROLLER_INTERRUPTED_SIGNAL_15" in ns["error"])
        if bad is not None: ck(mode+" unknown cleanup disclosed",ns["event"].get("cleanup_completion_unreconciled") is True)
    for mode,already,during,cap in [("stopped_before_wait",True,False,240000000000),("signal_during_bounded_wait",False,True,240000000000),("normal_bounded_wait",False,False,240000000000),("expired_before_wait",False,False,1)]:
        ns,ev=fixture(stop_during_wait=during)
        if already: ns["managed_interrupt"](2,None)
        ans=ns["supervised_wait"](ns["proc"],0,cap)
        traces.append({"mode":mode,"events":ev,"result":ans,"stop":ns["STOP_REQUESTED"]})
        waits=[e[1] for e in ev if e[0]=="wait"]
        ck(mode+" waits bounded50ms",all(0<=w<=0.05 for w in waits))
        ck(mode+" expected outcome",(ans[2] is not None if already or during else ans[1] if cap==1 else ans==(0,False,None)))
    # Exact final status branch with a recorded stop must veto two already-PASS stages.
    target=next(n for n in ast.walk(r) if isinstance(n,ast.If) and isinstance(n.test,ast.Compare) and isinstance(n.test.left,ast.Name) and n.test.left.id=="STOP_REQUESTED" and any(isinstance(q,ast.Constant) and q.value=="INTERRUPTED_STOP_REQUEST" for q in ast.walk(n)))
    ns={"STOP_REQUESTED":15,"result":{"stages":[{"status":"PASS"},{"status":"PASS"}]}}
    exec(compile(module([target]),"<selected-terminal-stop-gate>","exec"),ns)
    ck("recorded stop vetoes final acceptance",ns["result"]["status"]=="INTERRUPTED_STOP_REQUEST")
    status="PASS_FOCUSED_ML04_REPAIR_SOURCE_AND_MOCKED_PATHS"
except BaseException:
    failure=traceback.format_exc()
report={"schema":"support388-MLow-R4-focused-independent-report-v1","status":status,"reviewer":388,
 "candidate_author":386,"input":pin(raw),"checker":pin(Path(__file__).read_bytes()),
 "selected":{"controller":x["files"]["controller"]["pin"],"plan":x["files"]["plan"]["pin"]},
 "checks":checks,"check_count":len(checks),"passed_checks":sum(c["passed"] for c in checks),"traces":traces,"failure":failure,
 "reused":x["reused"],"old78_old28_author57_reexecuted":False,
 "controller_imports":0,"controller_prepare_calls":0,"controller_run_calls":0,"native_calls":0,
 "real_processes_created":0,"real_signals_sent":0,"process_probes":0,"allocation":None,"activation":None}
out=root/"REPORT.json"
with out.open("x") as g:g.write(json.dumps(report,indent=2)+"\n")
print(json.dumps({"status":status,"checks":len(checks),"traces":len(traces),"report":pin(out.read_bytes()),"failure":failure}))
if failure: raise SystemExit(1)
