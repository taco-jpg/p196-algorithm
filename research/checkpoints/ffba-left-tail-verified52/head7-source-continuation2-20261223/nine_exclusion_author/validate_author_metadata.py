#!/usr/bin/env python3
"""Seal exact author metadata; no Lean execution or project-source imports."""
from pathlib import Path
import hashlib,json,re
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91")
O=R/"tail59a6"/"final_author_packet"
D=R/"tail59a6"/"author_recovery_draft.json"
draft=json.loads(D.read_bytes());checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def git(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def ck(n,v):checks.append({"name":n,"pass":bool(v)})
def ident(s):b=s.encode();return {"bytes":len(b),"sha256":sha(b),"git_blob":git(b)}
def j(n):return json.loads(draft[n])
ck("draft_identity",len(D.read_bytes())==223732 and sha(D.read_bytes())=="fde2ea1e15520aff17b2c539f68c06ecd1d0540f2734317ed8f8bfd8b86fa355")
dm=j("manifest.json")
for x in dm["files"]:ck("draft/"+x["path"],ident(draft[x["path"]])=={k:x[k] for k in ["bytes","sha256","git_blob"]})
s=draft["RootEightPhaseFortyNineSevenNineExclusion.lean"];si=j("source_identity.json");decl=j("new_declarations.json")
ck("source_identity",ident(s)=={k:si[k] for k in ["bytes","sha256","git_blob"]})
ck("source_imports",re.findall(r"^import\s+(\S+)\s*$",s,re.M)==si["imports"])
audits=re.findall(r"^#print\s+axioms\s+(\S+)\s*$",s,re.M)
q="UniformCapLeftTailDynamics.PhaseFortyNineSevenNineExclusion."
ck("source_audits",[x if x.startswith("UniformCapLeftTailDynamics.") else q+x for x in audits]==si["audits"])
ck("body_count",len(re.findall(r"^(?:private )?theorem ",s,re.M))==len(decl["theorems"])==17)
ck("definition_count",len(re.findall(r"^def ",s,re.M))==len(decl["definitions"])==2)
for x in decl["theorems"]:
 ck("new_header/"+x["name"],s.count(x["header"])==1 and sha(x["header"].encode())==x["header_sha256"])
for x in decl["definitions"]:
 ck("new_definition/"+x["name"],x["text"] in s and sha(x["text"].encode())==x["sha256"])
B=R/"tail59a6_root_peer"/"inputs"/"exact_supplier_sources.json"
ck("source_bank_pin",sha(B.read_bytes())=="1cf92694f5014fdb937b0498c3e2ff9cf0dad96ba6176d0669584391a71f3ff2")
bank=json.loads(B.read_bytes())
for h,x in bank.items():ck("full_source/"+h,sha(x["content"].encode())==h)
for x in j("supplier_bindings.json"):
 v=bank[x["sha256"]]["content"]
 ck("supplier/"+x["module"],ident(v)=={k:x[k] for k in ["bytes","sha256","git_blob"]})
 ck("supplier_imports/"+x["module"],re.findall(r"^import\s+(\S+)\s*$",v,re.M)==x["imports"])
for x in j("project_contracts.json"):
 v=bank[x["source_sha256"]]["content"]
 ck("project_contract/"+x["module"]+"/"+x["name"],sha(x["text"].encode())==x["sha256"] and x["text"] in v and git(v.encode())==x["source_git_blob"])
stdrows=json.loads((R/"tail59a6_root_peer"/"validation"/"standard_readback.json").read_bytes())["rows"]
for i,x in enumerate(j("standard_contracts.json")):
 options=[z for z in stdrows if z["name"]==x["name"] and z["source_sha256"]==x["source_sha256"]]
 ck("standard_route/"+str(i),len(options)==1)
 v=Path(options[0]["source_path"]).read_bytes()
 ck("standard_source/"+str(i),sha(v)==x["source_sha256"] and git(v)==x["source_git_blob"])
 ck("standard_contract/"+str(i),sha(x["text"].encode())==x["sha256"] and x["text"] in v.decode())
mc=j("macro_contract.json");supplier=bank[mc["supplier"]["sha256"]]["content"]
ck("macro_exact",sha(mc["text"].encode())==mc["sha256"] and mc["text"] in supplier and mc["name"] in s)
core=json.loads((R/"native624"/"controls"/"core623.json").read_bytes());authority={x["module"]:x for x in core["pairs"]}
ck("core623_pin",sha((R/"native624"/"controls"/"core623.json").read_bytes())=="b12c0801401178fa3430f0ce68a412aa37253e2f06060d3e6fd0cd130fa7b9e6")
for x in j("supplier_bindings.json"):
 if x["module"] in authority:ck("accepted_tuple/"+x["module"],x["sha256"]==authority[x["module"]]["source_sha256"] and x["imports"]==authority[x["module"]]["imports"])
pr=(R/"tail59a6_root_peer"/"review.json").read_bytes();peer=json.loads(pr)
ck("independent_peer_pin",sha(pr)=="e98aec3b8f14d877b5d0216c1ae86ffaa448cfc02260e235adbc8fe077c16bcd")
ck("independent_peer_scope",peer["subject"]["sha256"]==si["sha256"] and peer["subject"]["proof_bodies"]==17 and peer["validation"]["data_checks"]==155 and peer["validation"]["all_pass"] and peer["validation"]["source_corrections"]==[])
ck("whole_parent_records",peer["parent_preservation"]==j("parent_preservation.json"))
ck("no_native624_expansion",si["module"] not in [x["module"] for x in json.loads((R/"native624"/"controls"/"target_plan.json").read_bytes())["targets"]] and si["module"] not in authority)
O.mkdir(parents=True,exist_ok=True)
fail=[x for x in checks if not x["pass"]]
result={"schema":"p196-tail59a6-final-author-data-validation/v1","date":"2026-12-23","status":"PASS" if not fail else "FAIL","checks":len(checks),"failures":fail,"all_checks":checks,"source_changed":False,"compiler_checker_provider_calls":0}
(O/"author_validation.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"checks":len(checks),"failures":fail,"source":si["sha256"],"independent_peer_checks":155}))
