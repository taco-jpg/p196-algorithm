#!/usr/bin/env python3
"""Data-only R3 source construction. No controller prepare/run or native invocation."""
import ast,hashlib,json,pathlib
ROOT=pathlib.Path(__file__).resolve().parent
d=json.loads((ROOT/"BUILD_INPUT.json").read_text())
assert str(ROOT)==d["targetRoot"]
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(n,b):
 p=ROOT/n;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b)
 return {"path":str(p),**pin(b)}
old=d["oldControllerRaw"];oldplan=d["oldPlanRaw"]
assert pin(old.encode())["git_blob"]==d["oldControllerPin"]
assert pin(oldplan.encode())["git_blob"]==d["oldPlanPin"]
new=old
for op in d["operations"]:
 assert new.count(op["before"])==1,op["id"]
 new=new.replace(op["before"],op["after"],1)
inv=new
for op in reversed(d["operations"]):
 assert inv.count(op["after"])==1,op["id"]
 inv=inv.replace(op["after"],op["before"],1)
assert inv==old
ast.parse(new)
source=write("CONTROLLER.py",new.encode())
oldp=json.loads(oldplan);p=json.loads(oldplan)
assert p["execution_enabled"] is False
p["controller"]=source
p["managed_signal_policy"]={"signals":["SIGINT","SIGTERM"],"supervision":"Install a handler that raises a caught RuntimeError inside the supervision try; restore previous handlers in finally.","cleanup":"Mask both managed signals while TERM/KILL cleanup runs, then restore saved handlers; retain original PGID and final group SIGKILL."}
p["repair_history"]={"old_controller":d["oldControllerPin"],"old_plan":d["oldPlanPin"],"old_complete":d["oldComplete"],"old_peer":d["oldPeer"],"request":d["request"],"previous_repair":oldp["repair_history"],"status":"DISABLED_PENDING_FOCUSED_REVIEW_ALLOCATION_ACTIVATION","execution":0}
changed=("controller","managed_signal_policy","repair_history")
assert {k:v for k,v in p.items() if k not in changed}=={k:v for k,v in oldp.items() if k not in changed}
plan=write("PLAN.json",(json.dumps(p,indent=2)+"\n").encode())
history=[write("history/CONTROLLER.R2.py",old.encode()),write("history/PLAN.R2.json",oldplan.encode())]
(ROOT/"logs").mkdir()
ledger={"schema":"mlow-disabled-control-r3-exact-inverse","old_controller":d["oldControllerPin"],"selected_controller":source,"old_plan":d["oldPlanPin"],"selected_plan":plan,"operations":d["operations"],"plan_changed_keys":list(changed),"inverse_exact":True,"old_plan_raw":oldplan,"old_peer":d["oldPeer"],"request":d["request"],"native_calls":0,"prepare_calls":0,"old78_replay":0,"source_or_audit_changes":0,"old_result_changes":0}
lp=write("EXACT_CHANGE_LEDGER.json",(json.dumps(ledger,indent=2)+"\n").encode())
report={"schema":"mlow-disabled-r3-construction","status":"DISABLED_MANAGED_SIGNAL_SUCCESSOR_FROZEN","source":source,"plan":plan,"ledger":lp,"history":history,"operations":len(d["operations"]),"exact_inverse":True,"python_ast_parse":True,"prepare_calls":0,"native_calls":0,"functional_comparisons":0,"old78_replay":0}
write("BUILD_REPORT.json",(json.dumps(report,indent=2)+"\n").encode())
print(json.dumps(report))
