#!/usr/bin/env python3
"""Data-only reuse of 92 prior exact pairs and3 new verified parents for minimal context."""
from pathlib import Path
import hashlib,json,re
ROOT=Path("/workspace/scratch/da84c8fe8002/verification/context-extractor-core-001")
PLAN=json.loads((ROOT/"PLAN.json").read_text())
RUNTIME=Path("/workspace/scratch/da84c8fe8002/runtime/lean-4.19.0-linux")
def ident(p):
 b=p.read_bytes()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def exact(p,i):assert ident(p)==i,(str(p),ident(p),i)
assert not (ROOT/"PREFLIGHT.json").exists(),"Completed preflight is immutable"
rows=[];edges=[]
for p in PLAN["providers"]:
 for f in p["files"]:
  origin=Path(f["reuse_path"]);exact(origin,f["identity"])
  dest=ROOT/("sources" if f["extension"]=="lean" else "lib")/(p["module"].replace(".","/")+"."+f["extension"])
  before=ident(dest) if dest.exists() else None
  assert before is None or before==f["identity"],str(dest)
  dest.parent.mkdir(parents=True,exist_ok=True)
  if not dest.exists():dest.symlink_to(origin)
  exact(dest,f["identity"]);exact(origin,f["identity"])
  rows.append({"module":p["module"],"extension":f["extension"],"path":str(dest),"reuse_path":str(origin),"before":before,"after":ident(dest),"origin_before_after_exact":True})
 source=ROOT/"sources"/(p["module"].replace(".","/")+".lean")
 imports=re.findall(r"^import\s+(\S+)",source.read_text(),re.M)
 assert imports==p["imports"],(p["module"],imports)
 edges.append({"module":p["module"],"imports":imports})
t=PLAN["targets"][0]
for field in ["source","audit"]:exact(ROOT/t[field],t[field+"_identity"])
assert re.findall(r"^import\s+(\S+)",(ROOT/t["source"]).read_text(),re.M)==t["imports"]
assert len(re.findall(r"^example\b",(ROOT/t["audit"]).read_text(),re.M))==1
assert len(re.findall(r"^#print\s+axioms\b",(ROOT/t["audit"]).read_text(),re.M))==1
for ref in PLAN["local_custody"]:
 exact(Path(ref["path"]),ref["identity"])
pins_path=Path(PLAN["standard_pins"]["path"]);pins=json.loads(pins_path.read_text())
assert ident(pins_path)["git_blob"]==PLAN["standard_pins"]["git_blob"]
mismatch=[]
for f in pins["files"]:
 p=RUNTIME/f["path"]
 if not p.is_file():mismatch.append({"path":str(p),"status":"MISSING"});continue
 b=p.read_bytes()
 if len(b)!=f["bytes"] or hashlib.sha256(b).hexdigest()!=f["sha256"]:mismatch.append({"path":str(p),"status":"HASH_MISMATCH"})
assert not mismatch,mismatch
pre={"schema":"P196_MANAGER365_CONTEXT_EXTRACTOR_PREFLIGHT_V1","status":"ALL_190_PROVIDER_FILES_AND_TARGET_AUDIT_EXACT","current_supervisor":"Root/Manager365","actor":"392","plan":ident(ROOT/"PLAN.json"),"restore_script":ident(Path(__file__)),"provider_file_count":len(rows),"provider_modules":len(PLAN["providers"]),"provider_reuse":rows,"provider_import_edges":edges,"source_object_admission_joins":PLAN["providers"],"local_custody":PLAN["local_custody"],"standard_pin_count":len(pins["files"]),"standard_pin_identity":ident(pins_path),"standard_mismatch":mismatch,"original_setup_failure":"NONE_IN_THIS_TARGET; context default-path404 is retained as a historical data lookup, not a native failure.","provider_compile":0,"provider_replay":0,"uniform_recompile":0,"uniform_replay":0,"proof_commands_executed":0}
(ROOT/"PREFLIGHT.json").write_text(json.dumps(pre,indent=2)+"\n")
print(json.dumps({"status":pre["status"],"provider_files":len(rows),"standard_pins":len(pins["files"]),"preflight":ident(ROOT/"PREFLIGHT.json")}))
