#!/usr/bin/env python3
"""Exact disabled control repair only. Never imports or executes the native controller."""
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
p=json.loads(oldplan);oldp=json.loads(oldplan)
assert p["execution_enabled"] is False
p["controller"]=source
p["pid_receipt_policy"]="launch intent durable before Popen; child PID/PGID/start/resource selection fsynced in RESULT.json before wait"
p["repair_history"]={"old_controller":d["oldControllerPin"],"old_plan":d["oldPlanPin"],"old_complete":d["oldComplete"],"scope":d["scope"],"independent_reviewer":388,"status":"DISABLED_PENDING_365_ALLOCATION_AND_ROOT_ACTIVATION","execution":0}
assert {k:v for k,v in p.items() if k not in ("controller","pid_receipt_policy","repair_history")}=={k:v for k,v in oldp.items() if k not in ("controller","pid_receipt_policy")}
plan=write("PLAN.json",(json.dumps(p,indent=2)+"\n").encode())
history=[write("history/CONTROLLER.R1.py",old.encode()),write("history/PLAN.R1.json",oldplan.encode())]
(ROOT/"logs").mkdir()
ledger={"schema":"mlow-disabled-control-r2-exact-inverse","old_controller":d["oldControllerPin"],"selected_controller":source,"old_plan":d["oldPlanPin"],"selected_plan":plan,"operations":d["operations"],"plan_changed_keys":["controller","pid_receipt_policy","repair_history"],"inverse_exact":True,"old_plan_raw":oldplan,"native_processes_created":0,"prepare_calls":0,"source_or_audit_changes":0,"old_result_changes":0,"selected_functional_review":"pending independent388; original24 author checks not replayed","qualification":"Final group SIGKILL is attempted even after leader exit; this is not proof that all descendants terminated under an uninterruptible kernel or host loss."}
ledgerpin=write("EXACT_CHANGE_LEDGER.json",(json.dumps(ledger,indent=2)+"\n").encode())
report={"schema":"mlow-disabled-control-r2-construction","status":"DISABLED_SOURCE_SUCCESSOR_BUILT","selected_controller":source,"selected_plan":plan,"ledger":ledgerpin,"history":history,"operations":len(d["operations"]),"inverse_exact":True,"python_ast_parsed":True,"prepare_calls":0,"native_processes_created":0,"functional_comparisons":0,"old_comparison_replay":0}
write("BUILD_REPORT.json",(json.dumps(report,indent=2)+"\n").encode())
print(json.dumps(report))
