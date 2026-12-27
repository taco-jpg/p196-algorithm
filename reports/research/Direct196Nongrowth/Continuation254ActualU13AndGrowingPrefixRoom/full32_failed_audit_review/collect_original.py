#!/usr/bin/env python3
"""Collect immutable DATA for the single repaired full32 audit; never execute Lean."""
import argparse,base64,hashlib,json,pathlib,re
ROOT=pathlib.Path("/workspace/scratch/ab208c869d0b")
BASE=ROOT/"research_cache/seven_eleven_finite_corridor_native"
OUT=ROOT/"research_cache/seven_eleven_audit_repair_original_review"
def pin_bytes(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def pin_file(p):
 p=pathlib.Path(p);size=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b"blob "+str(size).encode()+b"\0")
 with p.open("rb") as f:
  while True:
   b=f.read(1024*1024)
   if not b:break
   s.update(b);g.update(b)
 return dict(bytes=size,sha256=s.hexdigest(),git_blob=g.hexdigest())
def main():
 ap=argparse.ArgumentParser();ap.add_argument("--prepare-only",action="store_true");v=ap.parse_args()
 current=BASE/"audit_proof_repair1";result_path=current/"RESULT.json"
 if not v.prepare_only and not result_path.is_file():raise SystemExit("WAITING_FOR_ACTUAL_RESULT: no complete original review input was produced")
 files={};blobs={}
 def add(label,p,binary=False):
  p=pathlib.Path(p);b=p.read_bytes();pin=pin_bytes(b);encoding="base64" if binary else "utf-8"
  body=base64.b64encode(b).decode() if binary else b.decode()
  previous=blobs.setdefault(pin["git_blob"],dict(encoding=encoding,content=body))
  assert previous==dict(encoding=encoding,content=body)
  files[label]=dict(local_path=str(p),**pin)
  return json.loads(b) if not binary and p.suffix==".json" else b
 a=add("current_activation",current/"ACTIVATION.json")
 old=add("original_activation",a["original_activation"]["local_path"])
 orig=add("original_result",a["original_result"]["local_path"])
 cont=add("prior_continuation_result",a["prior_failed_continuation"]["local_path"])
 add("prior_continuation_activation",BASE/"audit_continuation2/ACTIVATION.json")
 for label,key in [("source","source"),("original_audit","original_audit"),("repaired_audit","audit"),("metadata","endpoints"),("repair","repair"),("runtime_control","runtime_control")]:
  add(label,a[key]["local_path"])
 add("target_object",a["object"]["local_path"],True)
 reuse=add("original_dependency_reuse",a["original_dependency_reuse"]["local_path"])
 add("new_installed_audit",current/"ImportedAudit.lean")
 add("new_installed_metadata",current/"ENDPOINTS.json")
 add("new_installed_original_result",current/"ORIGINAL_RESULT.json")
 add("new_dependency_reuse",current/"evidence/dependency-reuse.json")
 add("new_placement",current/"evidence/placement.json")
 add("driver",ROOT/"recovery/run_bound_audit_proof_repair.py")
 add("original_driver",old["driver"]["local_path"])
 add("stage_helper",old["stage_helper"])
 add("prior_review",ROOT/"research_cache/seven_eleven_full_audit_repair_review/cloud_complete/REVIEW.json")
 add("runtime_receipt",old["runtime_receipt"])
 for s in ["compile","replay","audit"]:
  add("original_"+s+"_record",BASE/"attempt1/evidence"/(s+".json"))
  add("original_"+s+"_log",BASE/"attempt1/evidence"/(s+".log"))
 add("prior_continuation_audit_record",BASE/"audit_continuation2/evidence/audit.json")
 add("prior_continuation_audit_log",BASE/"audit_continuation2/evidence/audit.log")
 add("prior_continuation_placement",BASE/"audit_continuation2/evidence/placement.json")
 if not v.prepare_only:
  add("current_result",result_path)
  add("new_audit_record",current/"evidence/audit.json")
  add("new_audit_log",current/"evidence/audit.log")
 dependencies=[]
 for name,entry in sorted(reuse["files"].items()):
  p=pathlib.Path(entry["destination"]);observed=pin_file(p)
  assert observed["bytes"]==entry["bytes"] and observed["sha256"]==entry["sha256"],name
  d=dict(path=name,local_path=str(p),observed=observed,original_local_path=entry["source"])
  original=pathlib.Path(entry["source"])
  if original.is_file():
   d["original_observed"]=pin_file(original);assert d["original_observed"]==observed,name
  else:d["original_observed"]=None
  if name.endswith(".lean"):d["literal_imports"]=re.findall(r"^import +(.+)$",p.read_text(),re.M)
  dependencies.append(d)
 runtime_binaries={name:dict(local_path=old[name],**pin_file(old[name])) for name in ["compiler","checker"]}
 manifest_path=pathlib.Path(old["runtime_receipt"]).parent/"runtime_manifest.json"
 manifest_raw=manifest_path.read_bytes();manifest=json.loads(manifest_raw)
 runtime_manifest=dict(local_path=str(manifest_path),observed=pin_bytes(manifest_raw),projection={k:manifest[k] for k in ["schema","toolchain","checker_commit","lean_path","checker_path","lean_sha256","checker_sha256","control_sha256","p196_compilations","p196_replays","purpose","source_checkout"]})
 work=pathlib.Path(old["output"])/"work"
 inventory=sorted(p.relative_to(work).as_posix() for p in work.rglob("*") if p.is_file())
 data=dict(schema="p196-seven-eleven-repaired-audit-original-inputs-v1",collection_status="PREPARED_STATIC_ONLY" if v.prepare_only else "COMPLETE_ORIGINAL_EVIDENCE",files=files,blobs=blobs,actual_dependencies=dependencies,actual_runtime_binaries=runtime_binaries,actual_runtime_manifest=runtime_manifest,actual_work_inventory=inventory,collection_qualification="Target object and all text bodies retained. Every copied dependency, original source location when present, compiler, checker and runtime manifest was read and hashed locally. Dependency/runtime binary bodies are not duplicated in this input; the observations are bound to the unchanged accepted authority and stage snapshots. No executable proof code was imported or run.",new_native_processes=0,provider_original_acquisitions=0,ref_mutations=0)
 raw=json.dumps(data,ensure_ascii=False,indent=2)+"\n";OUT.mkdir(parents=True,exist_ok=True);dest=OUT/("PREPARED_INPUTS.json" if v.prepare_only else "INPUTS.json");dest.write_text(raw)
 print(json.dumps(dict(status=data["collection_status"],path=str(dest),pin=pin_bytes(raw.encode()),raw_files=len(files),distinct_bodies=len(blobs),copied_files=len(dependencies),native=0)))
if __name__=="__main__":main()
