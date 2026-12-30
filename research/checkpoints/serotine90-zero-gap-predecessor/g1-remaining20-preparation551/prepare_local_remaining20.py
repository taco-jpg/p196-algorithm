#!/usr/bin/env python3
"""Data-only remaining20 continuation using the unchanged original full PASS validator."""
import argparse,importlib.util,json,pathlib,re
P=pathlib.Path
ROOT=P("/workspace/shared/p196-root838-recovery549/remaining20-551")
OLD=P("/workspace/shared/p196-root838-recovery549/remaining24-550")
SEL="055b8d7781a52d785b91fa875c895c209e07a220"
BUNDLE="10f98db803ce5ae76da4c270db30998d646cca07"
HELPER="34a748d078e54b45639c093994e4a561e68b1b90"
VALIDATOR="59678b73fc85273fdd1e97df277268966f77dc54"
PEER="40319cc27cd3a8774170ae1886c8a171edcda807"
MARKER='"CP551_PENDING_PUBLICATION"'
OLD_MARKER='"CP550_PENDING_PUBLICATION"'
OLD_COMMIT="0c4224a21c0cf51b9c0624aa9b3578f31fa81777"
def resolved(api,inv,bu,commit,marker):
 ri=dict(inv);ri["source_commit"]=commit;rb=dict(bu);rb["plans"]=[]
 for old in bu["plans"]:
  q=dict(old)
  if old["text"].count(marker)!=1:raise RuntimeError("Unique source_commit placeholder required")
  q["text"]=old["text"].replace(marker,json.dumps(commit),1);q["identity"]=api.ident(q["text"].encode())
  if q["text"].replace('"source_commit": '+json.dumps(commit),'"source_commit": '+marker,1)!=old["text"]:raise RuntimeError("Commit-only inverse")
  rb["plans"].append(q)
 return ri,rb
def load():
 if P(__file__).resolve().parent!=ROOT:raise RuntimeError("Unexpected preparation root")
 import hashlib
 def frozen(path,sha):
  b=P(path).read_bytes()
  if hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()!=sha:raise RuntimeError("Frozen input changed: "+str(path))
  return b
 hp=OLD/"prepare_local_remaining24.py";frozen(hp,HELPER)
 spec=importlib.util.spec_from_file_location("p196_frozen_remaining24_data_preparer",hp)
 prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
 api,oi,ob,original3337=prior.load()
 inv=json.loads(frozen(ROOT/"SELECTION.json",SEL));bu=json.loads(frozen(ROOT/"TEMPLATES.json",BUNDLE))
 if len(inv["targets"])!=20 or len(bu["plans"])!=20 or len(inv["accepted_prefix"])!=5:raise RuntimeError("Frozen20 counts")
 if any(inv[k]!=oi[k] for k in ("driver","runtime","context","limits")):raise RuntimeError("Original controls changed")
 if inv["prior_controls"]["data_helper"]["git_blob"]!=HELPER or inv["prior_controls"]["original_pass_validator"]["git_blob"]!=VALIDATOR:raise RuntimeError("Wrong original validator")
 act=json.loads(api.checked_bytes(OLD/"ACTIVATION.json",inv["prior_controls"]["activation"]["identity"]))
 if act["source_commit"]!=OLD_COMMIT or inv["prior_controls"]["activation"]["source_commit"]!=OLD_COMMIT:raise RuntimeError("Original24 activation changed")
 if inv["accepted_prefix"][0]!=oi["accepted_prefix"][0]:raise RuntimeError("Original3337 prefix changed")
 accepted=[original3337]
 for k in ("module","receipt_path","receipt_identity","object"):
  if original3337[k]!=inv["accepted_prefix"][0][k]:raise RuntimeError("Original3337 custody changed")
 ro,bo=resolved(api,oi,ob,OLD_COMMIT,OLD_MARKER)
 for j in range(4):
  a=api.validate_pass(ro,bo,j);p=inv["accepted_prefix"][j+1]
  if any(a[k]!=p[k] for k in ("module","receipt_path","receipt_identity","object","stages")):raise RuntimeError("Original24 accepted custody changed")
  if p["plan"]!=bo["plans"][j]["identity"] or p["source"]!=oi["targets"][j]["source"] or p["audit"]!=oi["targets"][j]["audit"] or p["endpoints"]!=oi["targets"][j]["axiom_endpoints"] or p["source_commit"]!=OLD_COMMIT:raise RuntimeError("Original24 full plan/text/interface binding")
  if p["lib_path"]!=oi["evidence_root"]+"/"+str(j)+"/lib" or p["original_remaining24_index"]!=j:raise RuntimeError("Original24 prefix path/order")
  accepted.append(a)
 failed=inv["failed_prior_target"]
 if failed["module"]!=oi["targets"][4]["module"] or failed["source"]!=oi["targets"][4]["source"] or failed["audit"]!=oi["targets"][4]["audit"] or failed["restoration_as_accepted"] is not False:raise RuntimeError("Failed original retention changed")
 api.checked_bytes(P(failed["old_output"])/"RESULT.json",{"git_blob":failed["receipt"]})
 api.checked_bytes(P(failed["old_output"])/"compile.log",{"git_blob":failed["log"]})
 seen=set(inv["context"]["modules"])|{p["module"] for p in inv["accepted_prefix"]}|{"Lean","Std"}
 prefixes=[{"module":p["module"],"receipt_path":p["receipt_path"],"lib_path":p["lib_path"]} for p in inv["accepted_prefix"]]
 for i,(t,q) in enumerate(zip(inv["targets"],bu["plans"])):
  old=oi["targets"][i+4]
  if any(t[k]!=old[k] for k in ("module","audit","imports","audit_imports","axiom_endpoints")) or (i and t["source"]!=old["source"]):raise RuntimeError("Unauthorized target delta")
  if not i and (t["source"]["git_blob"]!="cb2fe0b38e8085a0a725baff2e34776cf9da96d7" or t["source_peer"]!=PEER):raise RuntimeError("Repair selection")
  if t["local_index"]!=i or t["original_remaining24_index"]!=i+4 or q["index"]!=i or t["module"]!=q["module"]:raise RuntimeError("Target order")
  if t["module"] in seen or not set(t["imports"])<=seen:raise RuntimeError("Dependency order")
  seen.add(t["module"])
  if api.ident(q["text"].encode())!=q["template_identity"] or q["text"].count(MARKER)!=1:raise RuntimeError("Template identity")
  p=json.loads(q["text"]);expected=json.loads(ob["plans"][i+4]["text"])
  expected["source_commit"]="CP551_PENDING_PUBLICATION";expected["attempt"]="root838-g1-remaining20-local551-repaired-"+str(i)
  expected["accepted_new_modules"]=prefixes+[{"module":a["module"],"receipt_path":inv["evidence_root"]+"/"+str(j)+"/RESULT.json","lib_path":inv["evidence_root"]+"/"+str(j)+"/lib"} for j,a in enumerate(inv["targets"][:i])]
  if not i:expected["source"]={"path":str(ROOT/"inputs"/(t["source"]["git_blob"]+".lean")),"identity":t["source"]}
  if p!=expected:raise RuntimeError("Exact original plan delta")
  if p["source"]["identity"]!=t["source"] or p["audit"]["identity"]!=t["audit"] or p["imports"]!=t["imports"] or p["endpoints"]!=t["axiom_endpoints"]:raise RuntimeError("Full target binding")
  stem="PLAN-"+str(i).zfill(3)
  if q["template_path"]!=str(ROOT/"plans"/(stem+".template.json")) or q["plan_path"]!=str(ROOT/"plans"/(stem+".json")) or q["output_path"]!=inv["evidence_root"]+"/"+str(i):raise RuntimeError("Fresh output/plan scope")
  api.checked_bytes(p["source"]["path"],p["source"]["identity"]);api.checked_bytes(p["audit"]["path"],p["audit"]["identity"])
 if inv["counts"]!={"base_providers":141,"original_accepted_prefix":5,"accepted_prefix_endpoints":12,"effective_initial_providers":146,"remaining_targets":20,"endpoints":42,"new_gates":60,"maximum_closure":166}:raise RuntimeError("Scope counts")
 if sum(len(t["axiom_endpoints"]) for t in inv["targets"])!=42:raise RuntimeError("Endpoint count")
 return api,inv,bu,accepted
def preflight(api,inv,bu,accepted):
 if P(inv["evidence_root"]).exists():raise RuntimeError("Fresh evidence root already exists")
 for q in bu["plans"]:api.exact_write(q["template_path"],q["text"].encode())
 r={"schema":"p196.local-remaining20-preflight.v1","status":"EXACT_PREPARED_WAITING_ROOT_PUBLISHED_COMMIT","selection_git":SEL,"templates_git":BUNDLE,"frozen_original_data_validator":VALIDATOR,"frozen_original24_helper":HELPER,"accepted_original_prefix":accepted,"selected_repair_peer":PEER,"targets":20,"endpoints":42,"new_gates":60,"base_providers":141,"accepted_prefix_providers":5,"effective_initial_providers":146,"maximum_closure":166,"source_audit_texts":40,"old19_pairs_unchanged":True,"first_full_audit_unchanged":True,"failed_original_in_accepted_overlay":False,"D13_provider_added":False,"original25_and24_controls_mutated":0,"native":0,"driver_execution":0,"provider_copy":0,"provider_decode":0,"provider_replay":0}
 api.exact_write(ROOT/"PREFLIGHT.json",api.json_bytes(r));return r
def next_plan(api,inv,bu,accepted,index,commit):
 if index<0 or index>=20:raise RuntimeError("Index outside frozen20")
 if not re.fullmatch("[0-9a-f]{40}",commit):raise RuntimeError("Root-published40-digit CP551 commit required")
 ri,rb=resolved(api,inv,bu,commit,MARKER);q=rb["plans"][index]
 if P(q["output_path"]).exists():raise RuntimeError("Target output exists; no native retry")
 prior=[api.validate_pass(ri,rb,j) for j in range(index)]
 activation={"schema":"p196.local-remaining20-root-activation-binding.v1","source_commit":commit,"authority":"Root838 supplied published CP551 commit","selection_git":SEL,"templates_git":BUNDLE,"source_peer":PEER}
 api.exact_write(ROOT/"ACTIVATION.json",api.json_bytes(activation))
 api.checked_bytes(q["template_path"],q["template_identity"]);api.exact_write(q["plan_path"],q["text"].encode())
 r={"schema":"p196.local-remaining20-next-plan.v1","status":"READY_ROOT_ACTIVATION_REQUIRED","index":index,"module":q["module"],"source_commit":commit,"selection_git":SEL,"templates_git":BUNDLE,"plan":{"path":q["plan_path"],"identity":q["identity"]},"output":q["output_path"],"accepted_original_prefix":accepted,"ordered_new_pass_receipts":prior,"failed_original_in_accepted_overlay":False,"D13_provider_added":False,"original25_and24_controls_mutated":0,"native":0,"driver_execution":0,"provider_copy":0,"provider_decode":0,"provider_replay":0}
 api.exact_write(ROOT/"plans"/("READY-"+str(index).zfill(3)+".json"),api.json_bytes(r));return r
def main():
 ap=argparse.ArgumentParser();ap.add_argument("action",choices=["preflight","next"]);ap.add_argument("--index",type=int);ap.add_argument("--commit");a=ap.parse_args()
 api,inv,bu,accepted=load()
 if a.action=="preflight":
  r=preflight(api,inv,bu,accepted);summary={k:r[k] for k in ("status","targets","endpoints","source_audit_texts","native")}
 else:
  if a.index is None or a.commit is None:raise RuntimeError("--index and --commit required")
  r=next_plan(api,inv,bu,accepted,a.index,a.commit);summary={"status":r["status"],"index":r["index"],"plan":r["plan"],"accepted_original_prefix":5,"new_prior_passes":len(r["ordered_new_pass_receipts"]),"native":0}
 print(json.dumps(summary))
if __name__=="__main__":main()
