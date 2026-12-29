#!/usr/bin/env python3
"""Focused R3 source/AST review with pure mocks. Never imports or runs the controller."""
import ast,hashlib,json,types
from pathlib import Path
R=Path(__file__).resolve().parent
checks=[]
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def ck(n,c,e=None):
 checks.append({"name":n,"pass":bool(c),"evidence":e})
 if not c:raise AssertionError(n)
d=json.loads((R/"INPUT.json").read_text())
for k in ["selected_controller","selected_plan","inverse","old_controller","old_plan"]:
 ck("exact "+k,pin(d[k]["body"])==d[k]["pin"])
new=d["selected_controller"]["body"];old=d["old_controller"]["body"];ledger=json.loads(d["inverse"]["body"])
tmp=new
for op in reversed(ledger["operations"]):
 ck("unique inverse "+op["id"],tmp.count(op["after"])==1)
 tmp=tmp.replace(op["after"],op["before"],1)
ck("whole R2 controller recovered",tmp==old)
p=json.loads(d["selected_plan"]["body"]);q=json.loads(d["old_plan"]["body"])
allowed={"controller","managed_signal_policy","repair_history"}
ck("only stated PLAN changes",{k:v for k,v in p.items() if k not in allowed}=={k:v for k,v in q.items() if k not in allowed})
ck("ledger exact",p["ledger"]==q["ledger"])
ck("all selected bindings exact",p["selected"]==q["selected"])
ck("stages and limits exact",p["stages"]==q["stages"] and p["additional_budget_ns"]==q["additional_budget_ns"])
ck("disabled retained",p["execution_enabled"] is False)
ck("old78 not replayed",d["old_peer"]["replay"] is False)
tree=ast.parse(new);f={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
ck("new handler raises",isinstance(f["managed_interrupt"].body[0],ast.Raise))
run=f["run"];clean=f["cleanup"]
def calls(node,attribute):
 return [n for n in ast.walk(node) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr==attribute]
outer=[n for n in ast.walk(run) if isinstance(n,ast.Try) and calls(n,"Popen")]
ck("one supervision try",len(outer)==1);outer=outer[0]
timeout=[n for n in ast.walk(outer) if isinstance(n,ast.ExceptHandler) and isinstance(n.type,ast.Attribute) and n.type.attr=="TimeoutExpired"]
ck("one timeout handler",len(timeout)==1);timeout=timeout[0]
ck("outer error handler catches managed RuntimeError",any(isinstance(h.type,ast.Name) and h.type.id=="BaseException" for h in outer.handlers))
clock=[n for n in ast.walk(clean.body[0]) if isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=="monotonic_ns"]
ck("first cleanup statement reads clock",len(clock)==1)
ck("clock precedes protected masking try",isinstance(clean.body[0],ast.Assign) and isinstance(clean.body[1],ast.Assign) and
   next(i for i,n in enumerate(clean.body) if isinstance(n,ast.Try))>0)
timeout_text=ast.get_source_segment(new,timeout)
ck("attempt flag set before cleanup",timeout_text.index("clean_attempted=True")<timeout_text.index("cleanup(proc)"))
except_text=ast.get_source_segment(new,outer.handlers[0])
ck("outer retry gated by attempted flag","if proc is not None and not clean_attempted:" in except_text)
ck("supervision finally restores only, no cleanup",not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Name) and n.func.id=="cleanup" for x in outer.finalbody for n in ast.walk(x)))
# Compile only exact helper definitions and the exact timeout/exception/finally statements.
# Every external object below is a pure in-memory fake; no OS signal or child exists.
class FakeSignal:
 SIGINT=2;SIGTERM=15;SIGKILL=9;SIG_IGN="ignore"
 def __init__(self):self.records=[]
 def getsignal(self,s):return "old-handler"
 def signal(self,s,h):self.records.append((s,h));return "old-handler"
class FakeOS:
 def __init__(self):self.kills=[]
 def killpg(self,p,s):self.kills.append((p,s))
class FakeProc:
 pid=123456
 def __init__(self):self.waits=0
 def wait(self,timeout):self.waits+=1;return 0
class FakeTimeout(Exception):pass
signal=FakeSignal();os=FakeOS();proc=FakeProc()
env={"signal":signal,"os":os,"subprocess":types.SimpleNamespace(TimeoutExpired=FakeTimeout),"NS":1000000000}
defs=ast.Module(body=[f["managed_interrupt"],f["cleanup"]],type_ignores=[])
exec(compile(ast.fix_missing_locations(defs),"<exact-pure-helper-definitions>","exec"),env)
class FakeTime:
 def __init__(self):self.calls=0
 def monotonic_ns(self):
  self.calls+=1
  if self.calls==2:env["managed_interrupt"](15,None)
  return 100
time=FakeTime();env["time"]=time
env.update(proc=proc,start=0,active=0,timed=False,clean_attempted=False,code=None,clean=0,error=None,handlers={2:"old-handler",15:"old-handler"})
model=ast.Module(body=[ast.Try(body=timeout.body,handlers=outer.handlers,orelse=[],finalbody=outer.finalbody)],type_ignores=[])
exec(compile(ast.fix_missing_locations(model),"<exact-timeout-control-path-with-fakes>","exec"),env)
outcome={"clock_calls":time.calls,"clean_attempted":env["clean_attempted"],"active":env["active"],
         "error":env["error"],"group_kill_calls":os.kills,"process_wait_calls":proc.waits,
         "handler_calls":signal.records,"real_processes":0,"real_signals":0}
ck("managed signal reached cleanup entry",time.calls==2 and "CONTROLLER_INTERRUPTED_SIGNAL_15" in env["error"])
ck("attempt flag prevents retry",env["clean_attempted"] is True)
ck("no process-group kill on modeled path",os.kills==[])
ck("no wait in cleanup on modeled path",proc.waits==0)
finding={"id":"ML04","severity":"BLOCK_ACTIVATION","title":"Managed signal before cleanup protection skips the only group cleanup",
 "source":d["selected_controller"]["pin"],"plan":d["selected_plan"]["pin"],
 "timeout_handler_line":timeout.lineno,"cleanup_entry_line":clean.body[0].lineno,"outer_error_line":outer.handlers[0].lineno,
 "path":"Timeout marks clean_attempted=True. A managed signal raises during cleanup's first clock initialization before its masking try. The outer handler catches it but skips cleanup because the attempted flag is already true. Its finally only restores handlers.",
 "consequence":"The static controller has a path that returns to failure accounting without attempting group termination. No actual process liveness or native failure is claimed.",
 "recommended_repair":"A non-raising stop-request handler checked before launch and during bounded supervision avoids asynchronous cleanup-entry exceptions. Retain bounded cleanup/accounting and exact historical bindings."}
report={"schema":"support388-MLow-R3-independent-focused-report-v1","status":"HOLD_CONCRETE_CONTROL_DEFECT","checks":checks,"check_count":len(checks),"findings":[finding],"mock_countercondition":outcome,
 "selected_controller":d["selected_controller"]["pin"],"selected_plan":d["selected_plan"]["pin"],
 "input":pin((R/"INPUT.json").read_bytes()),"checker":pin(Path(__file__).read_bytes()),
 "R2_review_reused":d["old_peer"],"R2_replays":0,"comparisons":1,
 "controller_imports":0,"controller_prepare_calls":0,"controller_run_calls":0,"native_calls":0,"real_signals":0,"process_probes":0,
 "source_or_audit_changes":0,"allocation":None,"activation":None}
for name,value in [("REPORT.json",report),("COUNTERCONDITION.json",outcome),("FINDING.json",finding)]:
 with (R/name).open("x") as h:h.write(json.dumps(value,indent=2)+"\n")
print(json.dumps({"status":report["status"],"checks":len(checks),"findings":1,"mock_group_kills":len(os.kills),"native":0}))
