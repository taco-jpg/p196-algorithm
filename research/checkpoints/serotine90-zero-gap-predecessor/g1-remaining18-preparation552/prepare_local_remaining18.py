#!/usr/bin/env python3
"""Data-only exact successor of frozen20; reuse original PASS validator."""
import argparse,copy,hashlib,importlib.util,json,pathlib,re
P=pathlib.Path
ROOT=P("/workspace/shared/p196-root838-recovery549/remaining18-552")
OLD=ROOT.parent/"remaining20-551"
MARKER='"CP552_PENDING_PUBLICATION"'
OLD_COMMIT="1d8ed441eec7d63757bc77d8f99c7cf91aafcded"
def frozen(path,sha):
 b=P(path).read_bytes()
 if hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()!=sha:raise RuntimeError("Frozen input changed: "+str(path))
 return b
def load():
 frozen(OLD/"prepare_local_remaining20.py","08ea1252db5108c97e92a2cf357593abe1af9a17")
 sp=importlib.util.spec_from_file_location("frozen20_successor",OLD/"prepare_local_remaining20.py")
 old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)
 api,oi,ob,accepted=old.load()
 inv=json.loads(frozen(ROOT/"SELECTION.json","f0771ea7e839ca5ec15a87a8142847cd160547c5"))
 bu=json.loads(frozen(ROOT/"TEMPLATES.json","8ea3c33ae6d87144ac120b56dc49b2118c624e4a"))
 if len(inv["targets"])!=18 or len(bu["plans"])!=18 or len(inv["accepted_prefix"])!=7:raise RuntimeError("Frozen18 counts")
 if any(inv[k]!=oi[k] for k in ("driver","runtime","context","limits")):raise RuntimeError("Original controls changed")
 if inv["accepted_prefix"][:5]!=oi["accepted_prefix"]:raise RuntimeError("Original5 prefix changed")
 ro,bo=old.resolved(api,oi,ob,OLD_COMMIT,old.MARKER)
 for j in range(2):
  a=api.validate_pass(ro,bo,j);p=inv["accepted_prefix"][j+5]
  for k in ("module","receipt_path","receipt_identity","object","stages"):
   if a[k]!=p[k]:raise RuntimeError("Original20 accepted custody changed")
  if p["source"]!=oi["targets"][j]["source"] or p["audit"]!=oi["targets"][j]["audit"] or p["endpoints"]!=oi["targets"][j]["axiom_endpoints"] or p["plan"]!=bo["plans"][j]["identity"] or p["source_commit"]!=OLD_COMMIT:raise RuntimeError("Original20 full binding")
  accepted.append(a)
 f=inv["failed_prior_target"]
 api.checked_bytes(P(f["old_output"])/"RESULT.json",f["receipt"])
 api.checked_bytes(P(f["old_output"])/"compile.log",f["log"])
 if f["restoration_as_accepted"] is not False or f["source"]!=oi["targets"][2]["source"] or f["audit"]!=oi["targets"][2]["audit"]:raise RuntimeError("Failed prior retention")
 fixed=[{"module":p["module"],"receipt_path":p["receipt_path"],"lib_path":p["lib_path"]} for p in inv["accepted_prefix"]]
 seen=set(inv["context"]["modules"])|{p["module"] for p in inv["accepted_prefix"]}|{"Lean","Std"}
 for i,(t,q) in enumerate(zip(inv["targets"],bu["plans"])):
  o=oi["targets"][i+2]
  if any(t[k]!=o[k] for k in ("module","audit","imports","audit_imports","axiom_endpoints")) or (i and t["source"]!=o["source"]):raise RuntimeError("Target changed")
  if not i and t["source"]["git_blob"]!="6b0da7bedf1ab9b3ea78c999485b537453879630":raise RuntimeError("Repair changed")
  if t["local_index"]!=i or t["original_remaining20_index"]!=i+2 or q["index"]!=i:raise RuntimeError("Order changed")
  if t["module"] in seen or not set(t["imports"])<=seen:raise RuntimeError("Dependency order")
  seen.add(t["module"])
  if api.ident(q["text"].encode())!=q["template_identity"] or q["text"].count(MARKER)!=1:raise RuntimeError("Template identity")
  p=json.loads(q["text"]);expected=json.loads(ob["plans"][i+2]["text"])
  expected["source_commit"]="CP552_PENDING_PUBLICATION";expected["attempt"]="root838-g1-remaining18-local552-repaired-"+str(i)
  expected["accepted_new_modules"]=fixed+[{"module":a["module"],"receipt_path":inv["evidence_root"]+"/"+str(j)+"/RESULT.json","lib_path":inv["evidence_root"]+"/"+str(j)+"/lib"} for j,a in enumerate(inv["targets"][:i])]
  if not i:expected["source"]={"path":str(ROOT.parent/"fourth-six-repair552/Earlier000TenFourthSixObstruction.lean"),"identity":t["source"]}
  if p!=expected:raise RuntimeError("Exact plan delta")
  for k in ("source","audit"):api.checked_bytes(p[k]["path"],p[k]["identity"])
  stem="PLAN-"+str(i).zfill(3)
  if q["template_path"]!=str(ROOT/"plans"/(stem+".template.json")) or q["plan_path"]!=str(ROOT/"plans"/(stem+".json")) or q["output_path"]!=inv["evidence_root"]+"/"+str(i):raise RuntimeError("Plan path changed")
  api.checked_bytes(q["template_path"],q["template_identity"])
 if inv["counts"]!={"base_providers":141,"accepted_prefix_providers":7,"accepted_prefix_endpoints":17,"effective_initial_providers":148,"remaining_targets":18,"endpoints":37,"new_gates":54,"maximum_closure":166}:raise RuntimeError("Counts changed")
 if sum(len(t["axiom_endpoints"]) for t in inv["targets"])!=37:raise RuntimeError("Endpoint count")
 return old,api,inv,bu,accepted
def main():
 ap=argparse.ArgumentParser();ap.add_argument("action",choices=["preflight","next"]);ap.add_argument("--index",type=int);ap.add_argument("--commit");ap.add_argument("--peer");a=ap.parse_args()
 old,api,inv,bu,accepted=load()
 if a.action=="preflight":
  if P(inv["evidence_root"]).exists():raise RuntimeError("Output exists")
  out={"schema":"p196.remaining18-preflight.v1","status":"PASS_DATA_ONLY","counts":inv["counts"],"literal_old17_pairs":True,"literal_all18_full_audits":True,"native":0,"provider_actions":0}
  api.exact_write(ROOT/"PREFLIGHT.json",api.json_bytes(out))
 else:
  if a.index is None or not 0<=a.index<18 or not a.commit or not a.peer or not re.fullmatch("[0-9a-f]{40}",a.commit) or not re.fullmatch("[0-9a-f]{40}",a.peer):raise RuntimeError("Root publication and peer binding required")
  ri,rb=old.resolved(api,inv,bu,a.commit,MARKER);q=rb["plans"][a.index]
  if P(q["output_path"]).exists():raise RuntimeError("Output exists; no native retry")
  previous=[api.validate_pass(ri,rb,j) for j in range(a.index)]
  activation={"schema":"p196.remaining18-root-activation.v1","source_commit":a.commit,"source_peer":a.peer,"selected_source":"6b0da7bedf1ab9b3ea78c999485b537453879630","authority":"Root838 supplied exact published checkpoint and complete selected source peer"}
  api.exact_write(ROOT/"ACTIVATION.json",api.json_bytes(activation));api.exact_write(q["plan_path"],q["text"].encode())
  out={"schema":"p196.remaining18-next-plan.v1","status":"READY","index":a.index,"module":q["module"],"source_commit":a.commit,"source_peer":a.peer,"plan":{"path":q["plan_path"],"identity":q["identity"]},"output":q["output_path"],"accepted_original_prefix":accepted,"prior_new_passes":previous,"native":0}
  api.exact_write(ROOT/"plans"/("READY-"+str(a.index).zfill(3)+".json"),api.json_bytes(out))
 print(json.dumps({k:out[k] for k in ("status","counts","index","module","plan","native") if k in out}))
if __name__=="__main__":main()
