#!/usr/bin/env python3
"""Data-only R1 successor construction; controller/native execution is forbidden."""
import ast, hashlib, json, sys
from pathlib import Path
def pin(b):
    if isinstance(b,str): b=b.encode()
    return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def ref(p): return dict(path=str(p),**pin(Path(p).read_bytes()))
def put(p,b):
    p=Path(p); p.parent.mkdir(parents=True,exist_ok=True)
    b=b.encode() if isinstance(b,str) else b
    with p.open("xb") as f: f.write(b)
    assert p.read_bytes()==b
    return ref(p)
def js(x): return json.dumps(x,indent=2,ensure_ascii=False)+"\n"
ip=Path(sys.argv[1]); x=json.loads(ip.read_text()); root=Path(x["root"]); w=root/"recorded-stop-r1"
assert not any((root/n).exists() for n in ("ATTEMPT_STARTED.json","RESULT.json"))
for v in x["before"].values():
    assert pin(v["body"])==v["pin"] and Path(v["path"]).read_bytes()==v["body"].encode()
old=x["before"]["controller"]["body"]; s=old
for e in x["edits"]:
    assert s.count(e["before"])==e["count"], e["label"]
    s=s.replace(e["before"],e["after"])
assert pin(s)==x["selected_controller_pin"]
inverse=s
for e in reversed(x["edits"]):
    assert inverse.count(e["after"])==e["count"],e["label"]
    inverse=inverse.replace(e["after"],e["before"])
assert inverse==old
ast.parse(s)
controller=put(root/x["selected_controller_name"],s)
p=json.loads(x["before"]["plan"]["body"]); oldp=json.loads(x["before"]["plan"]["body"])
for v in p["selected"].values():
    assert all(ref(v["path"])[k]==v[k] for k in ("bytes","sha256","git_blob"))
hist={}
for v in x["history"]:
    assert pin(v["body"])==v["pin"]
    hist[v["name"]]=put(w/"history"/v["name"],v["body"])
p.update(input=ref(ip),builder=ref(__file__),controller=controller)
for k,v in x["before"].items(): p["history"]["recorded_stop:parent_"+k]=ref(v["path"])
p["history"]["recorded_stop:parent_author105"]=ref(root/"AUTHOR_CONTROL_REPORT.json")
for k,v in hist.items(): p["history"]["recorded_stop:"+k]=v
p["controller_revision"]="R1_RECORDED_STOP_SOURCE_SUCCESSOR_ONLY"
p["superseded_controller_and_plan"]={"controller":x["before"]["controller"]["pin"],"plan":x["before"]["plan"]["pin"],"unchanged_physical_files":True,"reason":"Independent N1122-C01 signal/cleanup entry finding","parent_author105":x["parent_author105"],"peer_HOLD46":x["peer_HOLD46"]}
p["preparation_successor_notice"]=x["preparation_notice"]
p["shared_attempt_boundary"]=x["limitations"]["shared_recovery_attempt_marker"]
p["cleanup_policy"]="Managed SIGINT/SIGTERM record only. Check recorded/pending stops before Popen, every bounded supervision iteration and result gates. Retain launch/cleanup masks; mask final accounting, then restore handlers/mask. Always attempt final group KILL; cumulative cleanup <=5 seconds; preserve unresolved state."
p["managed_signal_qualification"]=x["limitations"]["signal_scope"]
for k in ("bounds","old_accounting","selected","dependencies","runtime_files","environment","stages","new_target_outputs","original_observation","endpoints","public_arities","execution_authorized","additional_allowance_allocated","preparation_claim_notice"):
    assert p[k]==oldp[k],k
plan=put(root/x["selected_plan_name"],js(p))
t=json.loads(x["parent_template"])
t.update(plan_git_blob=plan["git_blob"],controller_git_blob=controller["git_blob"])
t["independent_controller_review"].update(plan_git_blob=plan["git_blob"],controller_git_blob=controller["git_blob"])
template=put(w/"ACTIVATION_REQUIRED_TEMPLATE.R1.json",js(t))
delta=put(w/"EXACT_DELTA.json",js({"schema":"N1122-recorded-stop-delta-v1","before":{k:v["pin"] for k,v in x["before"].items()},"after":{"controller":controller,"plan":plan},"edits":x["edits"],"inverse_equal":True,"same_root_marker_outputs":True,"source_audit_stage_commands_unchanged":True,"old_actual_cost":None,"native":0}))
for v in x["before"].values(): assert Path(v["path"]).read_bytes()==v["body"].encode()
r={"schema":"N1122-recorded-stop-construction-v1","status":"DISABLED_PENDING_FOCUSED_REVIEW_AND_FINAL_ACTIVATION","input":ref(ip),"builder":ref(__file__),"controller":controller,"plan":plan,"template":template,"delta":delta,"history":hist,"literal_edit_groups":len(x["edits"]),"inverse_equal":True,"same_recovery_root":str(root),"same_attempt_limit":1,"selected":p["selected"],"old_actual_cost":None,"old_process_state":"UNKNOWN_NOT_PROBED","controller_imports":0,"controller_preflight_calls":0,"controller_run_calls":0,"native_processes":0,"accepted_provider_executions":0,"allocation":None,"activation":None}
rr=put(w/"CONSTRUCTION_REPORT.json",js(r))
print(js(dict(status=r["status"],controller=controller,plan=plan,delta=delta,report=rr,native=0)))
