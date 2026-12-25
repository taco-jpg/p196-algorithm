#!/usr/bin/env python3
"""Read-only audit of the actual original sparse-pilot artifact. Does not run Lean."""
import hashlib, json, sys, zipfile
from pathlib import Path, PurePosixPath
BOOTSTRAP="f49d74883cb362c5d7599e82d9c456ac17f4f7e0"
BASE="2330d30ef6ed6e7baf95035ad86601f364eaec0b"
ACTIVATION_SHA="b02c889299412e74ef803f17f55caf4b6f8dfe7537a2763fc85a7de69515b100"
PROFILE_SHA="e63eb4b73d5b82632f066075974913e7d6cc35c1928c85fb5b6c9521c90f79bb"
ALLOWED={"propext","Classical.choice","Quot.sound"}
def sha(b): return hashlib.sha256(b).hexdigest()
def filehash(p):
 h=hashlib.sha256()
 with p.open("rb") as f:
  for b in iter(lambda:f.read(1<<20),b""): h.update(b)
 return h.hexdigest()
def emit(path,obj):
 raw=(json.dumps(obj,indent=2,sort_keys=True)+"\n").encode()
 if path.exists(): assert path.read_bytes()==raw,path
 else:
  with path.open("xb") as f:f.write(raw)
 return {"path":str(path),"sha256":sha(raw),"bytes":len(raw)}
def audit(archive,metadata,activation,profile,out):
 meta=json.loads(metadata.read_bytes()); conf=json.loads(activation.read_bytes())
 prof=json.loads(profile.read_bytes())
 assert sha(activation.read_bytes())==ACTIVATION_SHA
 assert sha(profile.read_bytes())==PROFILE_SHA
 assert conf["source_equivalent_base"]==BASE
 assert meta["workflow_run"]["id"]==51705040388
 assert meta["workflow_run"]["head_sha"]==BOOTSTRAP
 assert archive.stat().st_size==meta["size_in_bytes"]
 assert filehash(archive)==meta["digest"].removeprefix("sha256:")
 out.mkdir(parents=True,exist_ok=True)
 with zipfile.ZipFile(archive) as z:
  names=z.namelist()
  assert len(names)==len(set(names))
  records={}
  for info in z.infolist():
   p=PurePosixPath(info.filename)
   assert not p.is_absolute() and ".." not in p.parts
   if info.is_dir(): continue
   assert (info.external_attr>>16)&0o170000 != 0o120000
   h=hashlib.sha256(); size=0
   with z.open(info) as f:
    for b in iter(lambda:f.read(1<<20),b""):h.update(b);size+=len(b)
   assert size==info.file_size
   records[info.filename]={"bytes":size,"sha256":h.hexdigest(),"zip_mode":(info.external_attr>>16)&0o7777}
  inventory={"status":"PASS_ORIGINAL_ARCHIVE_METADATA_CRC_AND_ALL_MEMBER_HASHES","archive_sha256":filehash(archive),"archive_bytes":archive.stat().st_size,"member_count":len(records),"files":records}
  emit(out/"ZIP_INVENTORY.json",inventory)
  def obj(n): return json.loads(z.read(n))
  def match(n,pin):
   assert records[n]["sha256"]==pin["sha256"] and records[n]["bytes"]==pin["bytes"],n
  if "FAILURE.json" in records:
   result={"status":"ACTUAL_FAILURE_ARTIFACT_AUTHENTICATED","failure":obj("FAILURE.json"),"acceptance_present":"acceptance_receipt.json" in records,"complete_present":"COMPLETE.json" in records,"no_reexecution":True}
   print(json.dumps(emit(out/"ACTUAL_ARCHIVE_AUDIT.json",result)));return
  complete=obj("COMPLETE.json")
  assert complete["status"]=="INCREMENTAL_CANONICAL_PASS_AND_OBJECTS_PRESERVED"
  report=obj("round_0001/verification.json"); acceptance=obj("acceptance_receipt.json")
  source=obj("round_0001/source_receipt.json"); finish=obj("round_0001/verification_exit.json")
  export=obj("accepted_objects/FILE_MANIFEST.json")
  er=obj("accepted_objects_receipt.json")
  restored=obj("IMPORT_RESTORE.json"); compared=obj("IMPORT_COMPARE_AFTER.json")
  assert report["status"]=="passed" and report["errors"]==[]
  assert report["mode"]=="changed" and report["base"]==BASE
  assert source["bootstrap"]==acceptance["bootstrap"]==export["bootstrap"]==BOOTSTRAP
  assert source["commit"]==report["source_commit"]==acceptance["commit"]==export["source_commit"]==finish["source_commit"]
  assert source["tree"]==acceptance["tree"]==export["source_tree"]
  assert finish["exit_code"]==0 and not finish["timed_out"] and finish["termination_reason"] is None
  assert finish["operation"]=="official_verify"
  command=finish["command"]
  assert command[:4]==["python3","tools/verify.py","--changed",BASE]
  assert command[4]=="--report-json" and command[5].endswith("/round_0001/verification.json")
  match("processes/official_verify/output.log",{"sha256":finish["log_sha256"],"bytes":finish["log_bytes"]})
  assert z.read("round_0001/verification_exit.json")==z.read("processes/official_verify/exit_receipt.json")
  assert export["schema_version"]==2 and export["receipt_kind"]=="incremental_official_only"
  assert export["separate_full_build_performed"] is False and export["official_verify_invocations"]==1
  assert er["manifest_sha256"]==records["accepted_objects/FILE_MANIFEST.json"]["sha256"]
  assert er["manifest_bytes"]==records["accepted_objects/FILE_MANIFEST.json"]["bytes"]
  assert complete["acceptance_sha256"]==records["acceptance_receipt.json"]["sha256"]
  assert complete["accepted_export_receipt_sha256"]==records["accepted_objects_receipt.json"]["sha256"]
  assert acceptance["verification_report_sha256"]==records["round_0001/verification.json"]["sha256"]
  assert export["verification_report_sha256"]==acceptance["verification_report_sha256"]
  own={m:r["sha256"] for m,r in prof["source_modules"].items()}
  assert len(own)==4 and acceptance["own_source_modules"]==own
  assert set(report["requested_build_modules"])==set(own)==set(export["own_modules"])
  assert report["toolchain"]=="leanprover/lean4:v4.19.0"
  assert report["verification_script_sha256"]==conf["policy"]["tools/verify.py"]["sha256"]
  assert report["verification_support_sha256"]["lean_source.py"]==conf["policy"]["tools/lean_source.py"]["sha256"]
  assert set(report["allowed_axioms"])==ALLOWED
  for p in ("rules","build","kernel_replay","axioms"): assert report["phases"][p]["status"]=="passed"
  replay=report["phases"]["kernel_replay"]
  assert replay["incomplete_count"]==0 and set(replay["accepted_module_keys"])==set(own)
  assert replay["requested_replay_count"]==4 and replay["accepted_unchanged_count"]==0
  endpoint_count=0
  for a in report["endpoint_audits"].values():
   assert set(a["requested"])==set(a["observed_axioms"])
   endpoint_count+=len(a["requested"])
   for axioms in a["observed_axioms"].values(): assert set(axioms)<=ALLOWED
  assert endpoint_count==1==report["phases"]["axioms"]["endpoint_entries_checked"]
  material={"modules":report["source_modules_sha256"],"registry":report["registry_sha256"],"toolchain":report["toolchain"]}
  assert sha(json.dumps(material,sort_keys=True).encode())==report["source_tree_sha256"]
  assert export["verification_source_tree_sha256"]==acceptance["source_tree_sha256"]==report["source_tree_sha256"]
  manifest_rows={r["path"]:r for r in export["files"]}
  assert len(manifest_rows)==len(export["files"])==export["file_count"]
  assert sum(r["bytes"] for r in manifest_rows.values())==export["total_bytes"]
  observed={n.removeprefix("accepted_objects/") for n in records if n.startswith("accepted_objects/")}
  assert observed==set(manifest_rows)|{"FILE_MANIFEST.json"}
  for rel,row in manifest_rows.items():match("accepted_objects/"+rel,row)
  receipt_map={"acceptance_receipt.json":"acceptance_receipt.json","verification.json":"round_0001/verification.json","source_receipt.json":"round_0001/source_receipt.json","verification_exit.json":"round_0001/verification_exit.json","IMPORT_RESTORE.json":"IMPORT_RESTORE.json","IMPORT_COMPARE_AFTER.json":"IMPORT_COMPARE_AFTER.json"}
  for name,source_name in receipt_map.items(): assert z.read("accepted_objects/receipts/"+name)==z.read(source_name)
  ledger=obj("accepted_objects/lean/.lake/kernel-replay-ok.json")
  rows={r["module"]:r for r in export["P196_import_closure"]}
  actual_keys={}
  for module,row in rows.items():
   source_rel="lean/"+module.replace(".","/")+".lean"
   object_rel="lean/.lake/build/lib/lean/"+module.replace(".","/")+".olean"
   assert row["source"]==source_rel and row["olean"]==object_rel
   assert row["source_sha256"]==report["source_modules_sha256"][module]==manifest_rows[source_rel]["sha256"]
   h=hashlib.sha256(report["toolchain"].encode())
   with z.open("accepted_objects/"+object_rel) as f:
    for b in iter(lambda:f.read(1<<20),b""):h.update(b)
   trace_rel=object_rel.removesuffix(".olean")+".trace"
   if trace_rel in manifest_rows:h.update(z.read("accepted_objects/"+trace_rel))
   key=h.hexdigest();actual_keys[module]=key
   assert key==row["official_replay_key"]
   if module in own:
    assert own[module]==row["source_sha256"]
    assert key==ledger[module]==replay["accepted_module_keys"][module]
    assert row["replay_scope"]=="EXACT_SELECTED_REPORT_AND_ORIGINAL_LEDGER_MATCH"
  old=obj("original/accepted_objects/FILE_MANIFEST.json")
  match("original/accepted_objects/FILE_MANIFEST.json",conf["upstream"]["manifest"])
  old_rows={r["module"]:r for r in old["P196_import_closure"]}
  assert set(rows)==set(old_rows)|set(own)
  assert set(restored["preserved_modules"])==set(old_rows)
  assert len(restored["required_modules"])==110
  assert compared["status"]=="OLD_IMPORT_BYTES_MODES_AND_KEYS_UNCHANGED"
  assert compared["old_import_modules"]==len(old_rows) and compared["after_official_verification"] is True
  assert set(compared["new_ledger_modules"])==set(own)
  assert export["parent_import_manifest_sha256"]==conf["upstream"]["manifest"]["sha256"]
  for module,row in old_rows.items():
   assert actual_keys[module]==row["official_replay_key"]==restored["keys"][module]
  old_files={r["path"]:r for r in old["files"]}
  for rel,row in old_files.items():
   if rel.startswith("receipts/") or rel=="lean/.lake/kernel-replay-ok.json":continue
   assert rel in manifest_rows
   assert (row["bytes"],row["sha256"],row["mode"])==(manifest_rows[rel]["bytes"],manifest_rows[rel]["sha256"],manifest_rows[rel]["mode"])
  assert obj("ORIGINAL_ARTIFACT_AFTER.json")["unchanged"] is True
  result={"status":"PASS_AUTHENTIC_INCREMENTAL_ORIGINAL_SPARSE_PILOT_ACCEPTANCE_AND_EXPORT","run_id":51705040388,"job_id":159835321431,"bootstrap":BOOTSTRAP,"source_commit":source["commit"],"source_tree":source["tree"],"official_command":command,"official_elapsed_seconds":finish["elapsed_seconds"],"source_modules":own,"selected_replay_keys":{m:actual_keys[m] for m in sorted(own)},"new_modules":len(own),"endpoint_count":endpoint_count,"old_preserved_modules":len(old_rows),"required_old_modules":len(restored["required_modules"]),"export_modules":len(rows),"export_files":export["file_count"],"export_bytes":export["total_bytes"],"receipt_hashes":{n:records[n] for n in ["COMPLETE.json","acceptance_receipt.json","round_0001/verification.json","round_0001/verification_exit.json","round_0001/source_receipt.json","accepted_objects/FILE_MANIFEST.json","accepted_objects_receipt.json","IMPORT_RESTORE.json","IMPORT_COMPARE_AFTER.json"]},"original_import_objects_unchanged":True,"new_Lean_execution_by_auditor":False,"new_kernel_replay_by_auditor":False,"full_checkB_asserted":False,"P196_resolved":False}
  print(json.dumps(emit(out/"ACTUAL_ARCHIVE_AUDIT.json",result)))
if __name__=="__main__":
 assert len(sys.argv)==6,"archive metadata activation profile output_directory"
 audit(*(Path(a) for a in sys.argv[1:]))

