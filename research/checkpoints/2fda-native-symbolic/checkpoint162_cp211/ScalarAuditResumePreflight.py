#!/usr/bin/env python3
"""Pin audit-only controls and preserve the original125 failed-audit disposition."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil
PACKET=Path(os.environ["P196_PACKET"])
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"
WORKFLOW=".github/workflows/2fda-original125-scalar-audit.yml"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 act=json.loads((PACKET/"ACTIVATE.json").read_bytes())
 assert act["operation_id"]=="2fda-original125-scalar-same-object-audit-only"
 copied=OUT/"controls";copied.mkdir(parents=True,exist_ok=False);rows=[]
 for row in act["controls"]:
  rel=PurePosixPath(row["path"])
  assert not rel.is_absolute() and ".." not in rel.parts
  assert row["path"].startswith(str(PACKET)+"/") or row["path"]==WORKFLOW
  raw=(Path.cwd()/rel).read_bytes();assert pin(raw)==row["pin"],row["path"]
  if rel.suffix==".py":ast.parse(raw,filename=row["path"])
  dest=copied/rel.name;assert not dest.exists();dest.write_bytes(raw);rows.append(row)
 shutil.copyfile(PACKET/"ACTIVATE.json",copied/"ACTIVATE.json")
 cfg=json.loads((PACKET/"native162-inputs.json").read_bytes())
 assert cfg["operation"]=="IMPORTED_AUDIT_ONLY_SAME_ORIGINAL125_OBJECT"
 assert cfg["targets"]==[] and len(cfg["parents"])==1
 assert cfg["candidate"]["source"]["blob"]=="473bb4564c9055fc005b1bcaab960488eb7169b9"
 assert cfg["candidate"]["object"]["blob"]=="108921f9df9456e2f50ace3a3955a86077fbb7c3"
 assert cfg["executed_audit"]["blob"]=="08b330c8c919db22a918646bcfb01e1c00b98a32"
 assert pin((PACKET/"native162_driver.py").read_bytes())["blob"]=="914da06346d34b6659f6dabe7f60300fe315a139"
 assert cfg["counts"]=={"accepted_parents":1,"existing_candidate_objects":1,"source_compiles":0,"official_replays":0,"new_imported_audits":1,"exports":3}
 report={"schema":"p196.original125.scalar-audit-only.preflight.v1","status":"PASSED",
  "commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,
  "native_proof_invocations":0,"source_compiles":0,"original_result_status":"FAILED_IMPORTED_AUDIT",
  "candidate_object":cfg["candidate"]["object"],"executed_audit":cfg["executed_audit"]}
 (OUT/"control-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","controls":len(rows),"source_compiles":0,"new_imported_audits":1}),flush=True)
if __name__=="__main__":main()
