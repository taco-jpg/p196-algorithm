#!/usr/bin/env python3
"""Pin audit-only controls and preserve the original126 failed-audit disposition."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil
PACKET=Path(os.environ["P196_PACKET"])
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"
WORKFLOW=".github/workflows/2fda-original126-double-zero-audit.yml"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 act=json.loads((PACKET/"ACTIVATE.json").read_bytes())
 assert act["operation_id"]=="2fda-original126-double-zero-same-object-audit-only"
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
 assert cfg["operation"]=="IMPORTED_AUDIT_ONLY_SAME_ORIGINAL126_OBJECT"
 assert cfg["targets"]==[] and len(cfg["parents"])==174
 assert cfg["candidate"]["source"]["blob"]=="db40fa01d4b50554278af770ef660215ea8c3bfe"
 assert cfg["candidate"]["object"]["blob"]=="4dab9408e4044832fcc58f3fcc1c9b04364db5da"
 assert cfg["executed_audit"]["blob"]=="2c7e2cb84dc01c1db8f66eef1f002b9f96a3303c"
 assert pin((PACKET/"native162_driver.py").read_bytes())["blob"]=="914da06346d34b6659f6dabe7f60300fe315a139"
 assert cfg["counts"]=={"accepted_parents":174,"existing_candidate_objects":1,"source_compiles":0,"official_replays":0,"new_imported_audits":1,"exports":4}
 report={"schema":"p196.original126.double-zero-audit-only.preflight.v1","status":"PASSED",
  "commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,
  "native_proof_invocations":0,"source_compiles":0,"original_result_status":"FAILED_IMPORTED_AUDIT",
  "candidate_object":cfg["candidate"]["object"],"executed_audit":cfg["executed_audit"]}
 (OUT/"control-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","controls":len(rows),"source_compiles":0,"new_imported_audits":1}),flush=True)
if __name__=="__main__":main()
