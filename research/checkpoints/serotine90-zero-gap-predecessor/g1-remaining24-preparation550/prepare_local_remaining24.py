#!/usr/bin/env python3
"""Data-only continuation; preserve the original PASS validator and native driver."""
import argparse,hashlib,importlib.util,json,pathlib,re
P=pathlib.Path
ROOT=P("/workspace/shared/p196-root838-recovery549/remaining24-550")
OLD=P("/workspace/shared/p196-root838-recovery549/remaining25")
SEL="5cd58c742dd44bf5a415fee028d31ddafa291f22"
BUNDLE="ec288e7d833d92507be130036fb5272ffa00d22f"
HELPER="59678b73fc85273fdd1e97df277268966f77dc54"
PEER="548aceee916a09e06fc953a8e1c0cf3799dd2289"
MARKER='"CP550_PENDING_PUBLICATION"'
def ident(b):
 return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
def frozen(path,sha):
 b=P(path).read_bytes()
 if ident(b)["git_blob"]!=sha:raise RuntimeError("Frozen input changed: "+str(path))
 return b
def load():
 if P(__file__).resolve().parent!=ROOT:raise RuntimeError("Unexpected preparation root")
 hp=OLD/"prepare_local_remaining25.py";frozen(hp,HELPER)
 spec=importlib.util.spec_from_file_location("p196_original_data_preparer",hp)
 api=importlib.util.module_from_spec(spec);spec.loader.exec_module(api)
 inv=json.loads(frozen(ROOT/"SELECTION.json",SEL));bu=json.loads(frozen(ROOT/"TEMPLATES.json",BUNDLE));oi,ob=api.load_frozen()
 if len(inv["targets"])!=24 or len(bu["plans"])!=24:raise RuntimeError("Target count")
 if any(inv[k]!=oi[k] for k in ("driver","runtime","context","limits")):raise RuntimeError("Original controls changed")
 if len(inv["accepted_prefix"])!=1:raise RuntimeError("Accepted prefix count")
 accepted=api.validate_pass(oi,ob,0);pin=inv["accepted_prefix"][0]
 if any(accepted[k]!=pin[k] for k in ("module","receipt_path","receipt_identity","object")):raise RuntimeError("Original3337 custody changed")
 if pin["receipt_identity"]["git_blob"]!="5bcc1ca0458f6f827fd3115cfd9527e520463139" or pin["object"]["identity"]["git_blob"]!="2f5af571cd6abde7c0f8f4f0e778ee3dea054eab":raise RuntimeError("Wrong original3337")
 seen=set(inv["context"]["modules"])|{pin["module"],"Lean","Std"}
 prefix={"module":pin["module"],"receipt_path":pin["receipt_path"],"lib_path":pin["lib_path"]}
 for i,(t,q) in enumerate(zip(inv["targets"],bu["plans"])):
  old=oi["targets"][i+1]
  if t["module"]!=old["module"] or t["audit"]!=old["audit"] or (i and t["source"]!=old["source"]):raise RuntimeError("Unauthorized target delta")
  if not i and (t["source"]["git_blob"]!="3d4b4f7955f0ca93238663c57ed81b23047aa103" or t["source_peer"]!=PEER):raise RuntimeError("Repair selection")
  if t["local_index"]!=i or q["index"]!=i or t["module"]!=q["module"]:raise RuntimeError("Target order")
  if t["module"] in seen or not set(t["imports"])<=seen:raise RuntimeError("Dependency order")
  seen.add(t["module"])
  if ident(q["text"].encode())!=q["template_identity"] or q["text"].count(MARKER)!=1:raise RuntimeError("Template identity")
  p=json.loads(q["text"])
  if p["source_commit"]!="CP550_PENDING_PUBLICATION":raise RuntimeError("Commit placeholder")
  if p["module"]!=t["module"] or p["source"]["identity"]!=t["source"] or p["audit"]["identity"]!=t["audit"] or p["imports"]!=t["imports"] or p["endpoints"]!=t["axiom_endpoints"]:raise RuntimeError("Full target binding")
  expected=[prefix]+[{"module":a["module"],"receipt_path":inv["evidence_root"]+"/"+str(j)+"/RESULT.json","lib_path":inv["evidence_root"]+"/"+str(j)+"/lib"} for j,a in enumerate(inv["targets"][:i])]
  if p["accepted_new_modules"]!=expected:raise RuntimeError("Ordered accepted receipts")
  if p["context_receipt"]!=inv["context"]["path"] or p["context_pin"]!=inv["context"]["identity"] or p["runtime"]!=inv["runtime"]["pins"] or p["lean_root"]!=inv["runtime"]["lean_root"] or p["checker"]!=inv["runtime"]["checker"]:raise RuntimeError("Context/runtime binding")
  api.checked_bytes(p["source"]["path"],p["source"]["identity"]);api.checked_bytes(p["audit"]["path"],p["audit"]["identity"])
  if q["output_path"]!=inv["evidence_root"]+"/"+str(i):raise RuntimeError("Output scope")
 return api,inv,bu,accepted
def preflight(api,inv,bu,accepted):
 for q in bu["plans"]:api.exact_write(q["template_path"],q["text"].encode())
 r={"schema":"p196.local-remaining24-preflight.v1","status":"EXACT_PREPARED_WAITING_ROOT_PUBLISHED_COMMIT","selection_git":SEL,"templates_git":BUNDLE,"frozen_original_data_validator":HELPER,"accepted_original3337":accepted,"selected_repair_peer":PEER,"targets":24,"endpoints":49,"base_providers":141,"accepted_prefix_providers":1,"maximum_closure":166,"source_audit_texts":48,"old23_pairs_unchanged":True,"first_full_audit_unchanged":True,"failed_dc85_in_accepted_overlay":False,"original25_controls_mutated":0,"native":0,"driver_execution":0,"provider_copy":0,"provider_decode":0,"provider_replay":0}
 api.exact_write(ROOT/"PREFLIGHT.json",api.json_bytes(r));return r
def next_plan(api,inv,bu,accepted,index,commit):
 if index<0 or index>=24:raise RuntimeError("Index outside frozen24")
 if not re.fullmatch("[0-9a-f]{40}",commit):raise RuntimeError("Root-published40-digit CP550 commit required")
 ri=dict(inv);ri["source_commit"]=commit;rb=dict(bu);rb["plans"]=[]
 for old in bu["plans"]:
  q=dict(old);q["text"]=old["text"].replace(MARKER,json.dumps(commit),1);q["identity"]=ident(q["text"].encode())
  if q["text"].replace('"source_commit": '+json.dumps(commit),'"source_commit": '+MARKER,1)!=old["text"]:raise RuntimeError("Commit-only inverse")
  rb["plans"].append(q)
 q=rb["plans"][index]
 if P(q["output_path"]).exists():raise RuntimeError("Target output exists; no native retry")
 prior=[api.validate_pass(ri,rb,j) for j in range(index)]
 activation={"schema":"p196.local-remaining24-root-activation-binding.v1","source_commit":commit,"authority":"Root838 supplied published CP550 commit","selection_git":SEL,"templates_git":BUNDLE,"source_peer":PEER}
 api.exact_write(ROOT/"ACTIVATION.json",api.json_bytes(activation))
 api.checked_bytes(q["template_path"],q["template_identity"]);api.exact_write(q["plan_path"],q["text"].encode())
 r={"schema":"p196.local-remaining24-next-plan.v1","status":"READY_ROOT_ACTIVATION_REQUIRED","index":index,"module":q["module"],"source_commit":commit,"selection_git":SEL,"templates_git":BUNDLE,"plan":{"path":q["plan_path"],"identity":q["identity"]},"output":q["output_path"],"accepted_original3337":accepted,"ordered_new_pass_receipts":prior,"failed_dc85_in_accepted_overlay":False,"original25_controls_mutated":0,"native":0,"driver_execution":0,"provider_copy":0,"provider_decode":0,"provider_replay":0}
 api.exact_write(ROOT/"plans"/("READY-"+str(index).zfill(3)+".json"),api.json_bytes(r));return r
def main():
 ap=argparse.ArgumentParser();ap.add_argument("action",choices=["preflight","next"]);ap.add_argument("--index",type=int);ap.add_argument("--commit");a=ap.parse_args()
 api,inv,bu,accepted=load()
 if a.action=="preflight":
  r=preflight(api,inv,bu,accepted);summary={k:r[k] for k in ("status","targets","endpoints","source_audit_texts","native")}
 else:
  if a.index is None or a.commit is None:raise RuntimeError("--index and --commit required")
  r=next_plan(api,inv,bu,accepted,a.index,a.commit);summary={"status":r["status"],"index":r["index"],"plan":r["plan"],"accepted_original_prefix":1,"new_prior_passes":len(r["ordered_new_pass_receipts"]),"native":0}
 print(json.dumps(summary))
if __name__=="__main__":main()
