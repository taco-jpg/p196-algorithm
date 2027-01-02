#!/usr/bin/env python3
"""Bind original179 controls and first-entry source/provider identities before Lean."""
from pathlib import Path, PurePosixPath
import ast, hashlib, json, os, re, shutil
PACKET=Path(os.environ["P196_PACKET"])
OUT=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"
def pin(raw):
 return {"blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),"sha256":hashlib.sha256(raw).hexdigest(),"bytes":len(raw)}
def external(n):
 return n in ("Std","Lean") or n.startswith("Init.")
def main():
 assert os.environ["GITHUB_REPOSITORY"]=="taco-jpg/p196-algorithm"
 assert os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 act=json.loads((PACKET/"ACTIVATE.json").read_bytes())
 assert act["operation_id"]=="p196-2fda-native179-original-double-zero-connected-proof-and-measured-edge-repair"
 copied=OUT/"controls";copied.mkdir(parents=True,exist_ok=False)
 rows=[]
 for row in act["controls"]:
  rel=PurePosixPath(row["path"])
  assert not rel.is_absolute() and ".." not in rel.parts
  assert row["path"].startswith(str(PACKET)+"/") or row["path"]==".github/workflows/2fda-checkpoint162-native.yml"
  path=Path.cwd()/rel;raw=path.read_bytes()
  assert pin(raw)==row["pin"],row["path"]
  if path.suffix==".py":ast.parse(raw,filename=row["path"])
  target=copied/path.name;assert not target.exists();target.write_bytes(raw)
  rows.append({"path":row["path"],"pin":row["pin"]})
 shutil.copyfile(PACKET/"ACTIVATE.json",copied/"ACTIVATE.json")
 cfg=json.loads((PACKET/"native162-inputs.json").read_bytes())
 assert cfg["counts"]=={"parents":464,"targets":9,"exports":11}
 assert len(cfg["parents"])==464 and len(cfg["targets"])==9
 assert cfg["operation_boundary"]["source_native_entries"]==0
 assert cfg["provenance"]["original073_excluded"] is True
 assert pin((PACKET/"native162_driver.py").read_bytes())["blob"]=="914da06346d34b6659f6dabe7f60300fe315a139"
 assert [t["source"] for t in cfg["targets"]]==act["sources"]
 seen=set();source_ids=set()
 for row in cfg["parents"]:
  assert row["module"] not in seen
  assert all(n in seen or external(n) for n in row["imports"]),row["module"]
  seen.add(row["module"]);source_ids.add(row["source"]["blob"])
 for spec in cfg["targets"]:
  assert spec["module"] not in seen and spec["source"]["blob"] not in source_ids
  assert all(n in seen or external(n) for n in spec["imports"]),spec["module"]
  assert spec["native_status"]=="NEVER_STARTED" and spec["current_source_invocations"]==0
  assert spec["prior_source_invocation_count"]==0 and spec["expected_object"] is None
  assert spec["source"]["blob"] not in ("0633a958d60bde65b797d2110cde1ae0e1b430ab","2bd429649aa754f9a93e0a39a00593257ba783ec","3aa91d73aa8832718f17f5a3f65bdd2c9c97b1f7","841e35222ac58dcd42e9b53e080800c0d583a00f","5b5c6beb115581e191cebd97a8930b86775cac90")
  src=PACKET/"source"/(spec["module"].replace(".","/")+".lean")
  raw=src.read_bytes();assert pin(raw)==spec["source"]
  assert re.findall(r"^import\s+(\S+)\s*$",raw.decode("utf-8"),re.M)==spec["imports"]
  seen.add(spec["module"]);source_ids.add(spec["source"]["blob"])
 report={"schema":"p196.native179.control-preflight.v1","status":"PASSED","commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,"accepted_provider_count":464,"first_entry_sources":act["sources"],"native_driver":"Original078 driver with pinned literal-audit allowlist, complete pp.deepTerms/maxSteps printing and ellipsis rejection; strict, same-object default replay, warning gate and proof resource limits unchanged.","native_proof_invocations":0,"accepted_provider_compilations":0}
 (OUT/"control-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","controls":len(rows),"targets":9,"accepted_parents":464}),flush=True)
if __name__=="__main__":main()
