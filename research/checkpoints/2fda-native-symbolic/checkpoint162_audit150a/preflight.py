#!/usr/bin/env python3
"""Pin audit-only controls and preserve the original150 failed-audit disposition."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil
PACKET=Path(os.environ["P196_PACKET"])
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"
WORKFLOW=".github/workflows/2fda-original150-finite-five-audit150a.yml"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 act=json.loads((PACKET/"ACTIVATE.json").read_bytes())
 assert act["operation_id"]=="2fda-original150-finite-five-same-object-audit-only-150a"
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
 assert cfg["operation"]=="IMPORTED_AUDIT_ONLY_SAME_ORIGINAL150_OBJECT"
 assert cfg["targets"]==[] and len(cfg["parents"])==106
 assert cfg["candidate"]["source"]["blob"]=="8f30c8b2548c2d5ceefe89775eec82c1e2c49e49"
 assert cfg["candidate"]["object"]["blob"]=="faa8965a5e807520fab9ce5dfdd55878b586fb28"
 assert cfg["executed_audit"]["blob"]=="8cf595b4f668739b018f399b691a5fd95701e69a"
 assert pin((PACKET/"native162_driver.py").read_bytes())["blob"]=="914da06346d34b6659f6dabe7f60300fe315a139"
 assert cfg["counts"]=={"accepted_parents":106,"existing_candidate_objects":1,"source_compiles":0,"official_replays":0,"new_imported_audits":1,"exports":2}
 report={"schema":"p196.original150.finite-five-audit-only.preflight.v1","status":"PASSED",
  "commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,
  "native_proof_invocations":0,"source_compiles":0,"original_result_status":"FAILED_IMPORTED_AUDIT",
  "candidate_object":cfg["candidate"]["object"],"executed_audit":cfg["executed_audit"]}
 (OUT/"control-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","controls":len(rows),"source_compiles":0,"new_imported_audits":1}),flush=True)
if __name__=="__main__":main()
