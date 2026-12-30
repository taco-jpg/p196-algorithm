#!/usr/bin/env python3
"""Bind exact original085 audit continuation controls before any Lean command."""
from pathlib import Path,PurePosixPath
import ast,hashlib,json,os,shutil
PACKET=Path(os.environ["P196_PACKET"])
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 act=json.loads((PACKET/"ACTIVATE.json").read_bytes())
 assert act["operation_id"]=="original085-imported-audit-continuation"
 copied=OUT/"controls";copied.mkdir(parents=True,exist_ok=False);rows=[]
 for row in act["controls"]:
  rel=PurePosixPath(row["path"])
  assert not rel.is_absolute() and ".." not in rel.parts
  assert row["path"].startswith(str(PACKET)+"/") or row["path"]==".github/workflows/2fda-checkpoint162-audit085.yml"
  path=Path.cwd()/rel;raw=path.read_bytes();assert pin(raw)==row["pin"]
  if path.suffix==".py":ast.parse(raw,filename=str(path))
  target=copied/path.name;assert not target.exists();target.write_bytes(raw)
  rows.append(row)
 shutil.copyfile(PACKET/"ACTIVATE.json",copied/"ACTIVATE.json")
 cfg=json.loads((PACKET/"native162-inputs.json").read_bytes())
 oldraw=(PACKET/"original085-inputs.json").read_bytes()
 assert pin(oldraw)==cfg["original_configuration"]
 old=json.loads(oldraw)
 assert cfg["parents"]==old["parents"] and len(cfg["parents"])==132
 assert cfg["targets"]==[] and len(cfg["resumptions"])==2
 assert cfg["policy"]["new_source_compilations"]==0 and cfg["policy"]["new_official_replays"]==0
 assert cfg["policy"]["new_imported_audits"]==2
 assert pin((PACKET/"native162_driver.py").read_bytes())==cfg["original_driver"]==old["provenance"]["driver"]
 assert [x["source"] for x in cfg["resumptions"]]==act["sources"]
 assert [x["object"] for x in cfg["resumptions"]]==act["objects"]
 assert [x["source"]["blob"] for x in cfg["resumptions"]]==["c3933a81eae23ff755c216e63b247a5fa8d08dac","f32262cf90c97b1d6e2b959983b980dab3eb7ab9"]
 for spec in cfg["resumptions"]:
  prior=next(t for t in old["targets"] if t["module"]==spec["module"])
  assert all(spec[k]==prior[k] for k in ("source","imports","endpoints","namespace","key"))
  assert spec["source_compilations"]==0 and spec["official_replays"]==0 and spec["current_audit_invocations"]==0
  for name in ("source","audit_source"):
   path=PACKET/("audit-"+spec["key"]+".lean" if name=="audit_source" else "source-"+spec["key"]+".lean")
   assert pin(path.read_bytes())==spec[name]
 result={"schema":"p196.native085.audit-only-control-preflight.v1","status":"PASSED",
  "commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,
  "accepted_provider_count":132,"resumptions":2,"native_proof_invocations":0,
  "source_compilations":0,"official_replays":0,"accepted_provider_compilations":0}
 (OUT/"control-preflight.json").write_text(json.dumps(result,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","resumptions":2,"source_compilations":0,"official_replays":0}),flush=True)
if __name__=="__main__":main()
