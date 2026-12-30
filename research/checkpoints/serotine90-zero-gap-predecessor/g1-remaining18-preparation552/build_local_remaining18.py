#!/usr/bin/env python3
"""Prepare only unentered remaining18 exact original targets; no Lean execution."""
import copy,hashlib,importlib.util,json,pathlib
R=pathlib.Path("/workspace/shared/p196-root838-recovery549")
OLD=R/"remaining20-551"
NEW=R/"remaining18-552"
OLD_COMMIT="1d8ed441eec7d63757bc77d8f99c7cf91aafcded"
REPAIR=R/"fourth-six-repair552/Earlier000TenFourthSixObstruction.lean"
def ident(b):
 return {"bytes":len(b),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest()}
assert ident((OLD/"prepare_local_remaining20.py").read_bytes())["git_blob"]=="08ea1252db5108c97e92a2cf357593abe1af9a17"
spec=importlib.util.spec_from_file_location("frozen20",OLD/"prepare_local_remaining20.py")
prior=importlib.util.module_from_spec(spec);spec.loader.exec_module(prior)
api,oi,ob,oldpasses=prior.load()
ro,bo=prior.resolved(api,oi,ob,OLD_COMMIT,prior.MARKER)
passes=[api.validate_pass(ro,bo,i) for i in range(2)]
assert ident(REPAIR.read_bytes())["git_blob"]=="6b0da7bedf1ab9b3ea78c999485b537453879630"
prefix=copy.deepcopy(oi["accepted_prefix"])
for j,a in enumerate(passes):
 q=copy.deepcopy(a);q["lib_path"]=oi["evidence_root"]+"/"+str(j)+"/lib"
 q["source"]=oi["targets"][j]["source"];q["audit"]=oi["targets"][j]["audit"]
 q["endpoints"]=oi["targets"][j]["axiom_endpoints"];q["source_commit"]=OLD_COMMIT
 q["plan"]=bo["plans"][j]["identity"];q["original_remaining20_index"]=j
 prefix.append(q)
inv=copy.deepcopy(oi)
inv.update({"schema":"p196.local-remaining18-selection.v1","status":"PREPARED_ROOT_PUBLICATION_AND_SOURCE_PEER_PENDING","source_commit":"CP552_PENDING_PUBLICATION","preparation_root":str(NEW),"evidence_root":str(R/"native-remaining18-552"),"accepted_prefix":prefix,"targets":[]})
inv["prior20"]={"helper":ident((OLD/"prepare_local_remaining20.py").read_bytes()),"selection":ident((OLD/"SELECTION.json").read_bytes()),"templates":ident((OLD/"TEMPLATES.json").read_bytes()),"activation":ident((OLD/"ACTIVATION.json").read_bytes()),"source_commit":OLD_COMMIT,"new_passes":passes}
inv["failed_prior_target"]={"module":oi["targets"][2]["module"],"source":oi["targets"][2]["source"],"audit":oi["targets"][2]["audit"],"old_output":oi["evidence_root"]+"/2","receipt":ident((R/"native-remaining20-551/2/RESULT.json").read_bytes()),"log":ident((R/"native-remaining20-551/2/compile.log").read_bytes()),"restoration_as_accepted":False}
bundle={"schema":"p196.local-remaining18-templates.v1","source_commit_placeholder":"CP552_PENDING_PUBLICATION","permitted_resolution":"Only one source_commit string after live CP552 publication; no provider replay","plans":[]}
fixed=[{"module":p["module"],"receipt_path":p["receipt_path"],"lib_path":p["lib_path"]} for p in prefix]
for i,ot in enumerate(oi["targets"][2:]):
 t=copy.deepcopy(ot);t["local_index"]=i;t["original_remaining20_index"]=i+2
 if i==0:
  t["original_source"]=ot["source"];t["source"]=ident(REPAIR.read_bytes());t["source_peer"]="PENDING_CANONICAL892_REVIEW";t["source_repair"]="80811462a6207fd2a75d231470b1cba5d70845cc"
 inv["targets"].append(t)
 p=json.loads(ob["plans"][i+2]["text"]);p["source_commit"]="CP552_PENDING_PUBLICATION";p["attempt"]="root838-g1-remaining18-local552-repaired-"+str(i)
 p["accepted_new_modules"]=fixed+[{"module":z["module"],"receipt_path":inv["evidence_root"]+"/"+str(j)+"/RESULT.json","lib_path":inv["evidence_root"]+"/"+str(j)+"/lib"} for j,z in enumerate(inv["targets"][:i])]
 if i==0:p["source"]={"path":str(REPAIR),"identity":t["source"]}
 text=api.json_bytes(p).decode();stem="PLAN-"+str(i).zfill(3)
 bundle["plans"].append({"index":i,"module":p["module"],"template_path":str(NEW/"plans"/(stem+".template.json")),"plan_path":str(NEW/"plans"/(stem+".json")),"output_path":inv["evidence_root"]+"/"+str(i),"template_identity":ident(text.encode()),"text":text})
 assert p["imports"]==t["imports"] and p["endpoints"]==t["axiom_endpoints"] and p["audit"]["identity"]==t["audit"]
inv["counts"]={"base_providers":141,"accepted_prefix_providers":7,"accepted_prefix_endpoints":17,"effective_initial_providers":148,"remaining_targets":18,"endpoints":37,"new_gates":54,"maximum_closure":166}
assert sum(len(t["axiom_endpoints"]) for t in inv["targets"])==37
seen=set(inv["context"]["modules"])|{p["module"] for p in prefix}|{"Lean","Std"}
for t,p in zip(inv["targets"],bundle["plans"]):
 assert t["module"] not in seen and set(t["imports"])<=seen
 seen.add(t["module"])
 q=json.loads(p["text"])
 for k in ("source","audit"):api.checked_bytes(q[k]["path"],q[k]["identity"])
(NEW/"plans").mkdir(parents=True,exist_ok=True)
for name,obj in (("SELECTION.json",inv),("TEMPLATES.json",bundle)):
 api.exact_write(NEW/name,api.json_bytes(obj))
for p in bundle["plans"]:api.exact_write(p["template_path"],p["text"].encode())
print(json.dumps({"selection":ident((NEW/"SELECTION.json").read_bytes()),"templates":ident((NEW/"TEMPLATES.json").read_bytes()),"counts":inv["counts"],"native":0,"runnable_plans":0}))
