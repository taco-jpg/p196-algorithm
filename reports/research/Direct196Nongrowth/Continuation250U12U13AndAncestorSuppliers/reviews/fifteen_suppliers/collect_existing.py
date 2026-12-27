#!/usr/bin/env python3
"""Read existing dossiers only. No Lean/checker invocation, mutation, or network."""
from pathlib import Path
import hashlib,json,re,subprocess,sys
ROOT=Path("/workspace/scratch/ab208c869d0b")
OUT=ROOT/"research_cache/fifteen_supplier_custody_review"
LABELS=["one_low_terminal_rows_native","fourteen_physical_core_native","seven_fifteen_following_native"]
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
texts={};descriptors={};observations={};missing=[]
def read(p,text=False):
 p=Path(p);key=str(p)
 if key in descriptors:return
 if not p.is_file():missing.append(key);return
 before=p.stat();h=hashlib.sha256();g=hashlib.sha1(b"blob "+str(before.st_size).encode()+b"\0")
 chunks=[] if text else None
 with p.open("rb") as f:
  while True:
   b=f.read(1024*1024)
   if not b:break
   h.update(b);g.update(b)
   if chunks is not None:chunks.append(b)
 after=p.stat()
 if (before.st_dev,before.st_ino,before.st_size,before.st_mtime_ns)!=(after.st_dev,after.st_ino,after.st_size,after.st_mtime_ns):raise RuntimeError("changed while read "+key)
 descriptors[key]={"bytes":after.st_size,"sha256":h.hexdigest(),"git_blob":g.hexdigest(),"mode":after.st_mode&0o7777,"read_basis":"complete existing file bytes, stable stat before/after"}
 if chunks is not None:texts[key]=b"".join(chunks).decode("utf-8")
for label in LABELS:
 base=ROOT/"research_cache"/label/"attempt1"
 for rel in ["ACTIVATION.json","RESULT.json","ENDPOINTS.json","ImportedAudit.lean","evidence/dependency-reuse.json"]+[f"evidence/{stage}.{ext}" for stage in ["compile","replay","audit"] for ext in ["json","log"]]:read(base/rel,True)
 act=json.loads(texts[str(base/"ACTIVATION.json")])
 rel=act["module"].replace(".","/")
 for ext in [".lean",".olean"]:read(base/"work"/(rel+ext),ext==".lean")
 for name in ["source","audit","endpoints"]:
  read(act[name]["local_path"],True)
 read(act["source_packet"]["local_path"],False)
 for name in ["stage_helper","runtime_control","runtime_receipt"]:read(act[name],True)
 for name in ["compiler","checker"]:read(act[name],False)
 read(act["driver"]["local_path"],True)
 dep=json.loads(texts[str(base/"evidence/dependency-reuse.json")])
 for rel,d in dep["files"].items():
  for side in ["source","destination"]:read(d[side],not rel.endswith(".olean"))
 observations[label]={"base":str(base),"work_inventory":sorted(str(x.relative_to(base/"work")) for x in (base/"work").rglob("*") if x.is_file())}
sp=ROOT/"recovery/continuation235/STATE.json"
state=json.loads(sp.read_text());read(sp,False)
ip=ROOT/"research_cache/paired_thirteen_return/generic/context/ROOT_CURRENT_SUPPLIER_INDEX.json"
read(ip,True)
wanted=("ElevenFiveFourMirroredFifteenFollowing","ElevenFiveFourMirroredFifteenTwelveExclusion")
accepted_matches=[]
def search(x,path):
 if isinstance(x,dict):
  direct=" ".join(v for v in x.values() if isinstance(v,str))
  if any(t in direct for t in wanted):accepted_matches.append({"path":path,"record":x})
  for k,v in x.items():search(v,path+[str(k)])
 elif isinstance(x,list):
  for i,v in enumerate(x):search(v,path+[str(i)])
search(state["accepted"],["accepted"])
state_evidence={
 "state_path":str(sp),"state_pin":descriptors[str(sp)],"accepted_exact_target_matches":accepted_matches,
 "bounded_qualification":"Absence only in this saved accepted catalog and exact local named-file inventory; not a global repository absence assertion.",
 "original_observations":{
  k:state["continuation226_odd78_seven4_and_return_core"]["observations"][k]
  for k in ["one_low_terminal14","fourteen_physical_core"]},
 "seven_fifteen_observation":state["continuation232_actual_paired_and_odd8_sources"]["observations"]["seven_fifteen"],
 "historical_packet":state["continuation_0648"]["mirrored_repairs"]["six_rows"]
}
cmd=["rg","--files","--hidden","research_cache","original_artifacts","-g","*.lean","-g","*.lean.txt","-g","*.olean","-g","*.trace"]
r=subprocess.run(cmd,cwd=ROOT,text=True,capture_output=True,check=True)
named_matches=[p for p in r.stdout.splitlines() if any(p.endswith(t+ext) for t in wanted for ext in [".lean",".lean.txt",".olean",".trace"])]
out={"schema":"p196-fifteen-supplier-existing-custody-inputs-v1","scope":"DATA_ONLY_EXISTING_ORIGINALS","reviewer_native":0,"provider_original_fetch":0,"ref_mutation":0,
 "texts":texts,"file_descriptors":descriptors,"missing_files":missing,
 "originals":observations,"saved_state":state_evidence,
 "named_file_inventory":{"command":cmd,"exit_code":r.returncode,"examined_paths":len(r.stdout.splitlines()),"exact_target_matches":named_matches}}
OUT.mkdir(parents=True,exist_ok=True)
b=(json.dumps(out,ensure_ascii=False,sort_keys=True,indent=2)+"\n").encode()
with (OUT/"COLLECTED.json").open("xb") as f:f.write(b)
print(json.dumps({"status":"DATA_COLLECTION_COMPLETE","output":str(OUT/"COLLECTED.json"),"pin":pin(b),"text_files":len(texts),"complete_file_reads":len(descriptors),"missing":missing,"exact_target_named_files":named_matches}))

