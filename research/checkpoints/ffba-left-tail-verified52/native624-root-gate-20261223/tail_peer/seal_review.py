#!/usr/bin/env python3
"""Seal only local review data; never imports project controls."""
from pathlib import Path
import hashlib,json
A=Path("/workspace/scratch/ffba608bf883/ffba_recovery91/native624")
R=A.parent/"native624_tail_peer"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"computed_git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def write(p,d):p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+"\n")
report=read(R/"review.json")
names=["provider/copy_original621_selected288.py","provider/copy621_spec.json","provider/selected288_pairs.json","controls/run_new_targets.py","controls/restore_runtime36.py","controls/target_plan.json","controls/controls_manifest.json","controls/workflow.template.yml.txt","controls/accepted288_closure.json","controls/core623.json"]
report["current_pins"]=[{"path":n,**pin((A/n).read_bytes())} for n in names]
validation=read(R/"validation.json")
assert validation["checks"]==4772 and validation["failures"]==[]
assert len(read(R/"code_findings.json"))==20
for x in read(R/"input_readbacks.json"):
 b=(A/x["path"]).read_bytes();v=pin(b)
 assert (v["bytes"],v["sha256"],v["computed_git_blob"])==(x["bytes"],x["sha256"],x["git_blob"])
for k,v in read(R/"adopted_authority.json").items():
 if isinstance(v,dict) and "file" in v:
  q=pin((R/v["file"]).read_bytes());assert q["bytes"]==v["bytes"] and q["sha256"]==v["sha256"]
write(R/"review.json",report)
exclude={"manifest.json","local_readback.json","COMPLETE_REVIEW_MAP.json"}
files=[]
for p in sorted(R.rglob("*")):
 if p.is_file() and p.name not in exclude:
  assert not p.is_symlink()
  files.append({"path":str(p.relative_to(R)),**pin(p.read_bytes())})
manifest={"schema":"p196-native624-tail-peer-manifest/v1","date":"2026-12-23","status":"COMPLETE_STATIC_REVIEW_NO_SUBJECT_CORRECTION","files":files,"payload_files":len(files),"payload_bytes":sum(x["bytes"] for x in files),"validation_checks":4772,"compiler_checker_provider_calls":0,"activation_owner":"Root"}
write(R/"manifest.json",manifest)
rows=files+[{"path":"manifest.json",**pin((R/"manifest.json").read_bytes())}]
for x in rows:assert pin((R/x["path"]).read_bytes())=={k:v for k,v in x.items() if k!="path"}
binding={"schema":"p196-native624-tail-full-local-readback/v1","date":"2026-12-23","root":str(R),"status":"ALL_EXACT","files":rows,"file_count":len(rows),"bytes":sum(x["bytes"] for x in rows),"subject_author_files_rechecked_unchanged":82,"subject_author_bytes":4875741,"independent_checks":4772,"computed_git_identity_only":True,"remote_publication_claimed":False,"subject_native_execution":False}
write(R/"local_readback.json",binding)
mapping={x["path"]:(R/x["path"]).read_text() for x in rows}
mapping["local_readback.json"]=(R/"local_readback.json").read_text()
write(R/"COMPLETE_REVIEW_MAP.json",mapping)
for n in ["review.json","manifest.json","local_readback.json","COMPLETE_REVIEW_MAP.json"]:print(json.dumps({"path":str(R/n),**pin((R/n).read_bytes())}))
print(json.dumps({"sealed_payload_files":len(files),"bound_files":len(rows),"map_files":len(mapping),"bound_bytes":binding["bytes"],"checks":4772,"status":"PASS"}))
