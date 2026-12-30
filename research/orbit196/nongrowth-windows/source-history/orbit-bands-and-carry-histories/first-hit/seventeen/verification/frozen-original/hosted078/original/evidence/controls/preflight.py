#!/usr/bin/env python3
"""Bind original078 controls and current-operation and historical source/provider identities before Lean."""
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
 assert act["operation_id"]=="original078-c2-bzero-frontier-and-returned-scalar"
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
 assert cfg["counts"]=={"parents":185,"targets":8,"exports":27}
 assert len(cfg["parents"])==185 and len(cfg["targets"])==8
 assert cfg["operation_boundary"]["current_operation_native_entries"]==0
 assert cfg["provenance"]["original073_scope"]==["3aa91d73aa8832718f17f5a3f65bdd2c9c97b1f7","9a1c5269ffb7dab3ac4a839a3d967fc807ef1f6f"]
 assert cfg["provenance"]["all_other_original073_excluded"] is True
 hist=json.loads((PACKET/"Original073Observation.json").read_bytes())
 assert hist["strict_start_known_for_3aa"]==1 and hist["terminal_original_strict_outcome"] is None
 assert hist["original_object_identity"] is None and hist["original_dispatcher_restarted"] is False
 assert hist["selected_original_sources"][0]["current_execution_status"]["original_target_state"]["observed"]["driver_exit"]==-9
 assert hist["selected_original_sources"][1]["current_execution_status"]["original_target_state"]["status"]=="ORIGINAL_BLOCKED_NO_STAGE_ENTRY"
 custody=json.loads((PACKET/"Returned5b5cCustody.json").read_bytes())
 assert custody["seq"]==21430 and custody["actor"]=="agent:797" and custody["target"]=="agent:970"
 assert "returned explicitly UNENTERED" in custody["payload"]["text"]
 assert pin((PACKET/"native162_driver.py").read_bytes())["blob"]=="e99b5a845654dbdc71ddb855db5bfe99192b6469"
 assert [t["source"] for t in cfg["targets"]]==act["sources"]
 seen=set();source_ids=set()
 for row in cfg["parents"]:
  assert row["module"] not in seen
  assert all(n in seen or external(n) for n in row["imports"]),row["module"]
  seen.add(row["module"]);source_ids.add(row["source"]["blob"])
 for spec in cfg["targets"]:
  assert spec["module"] not in seen and spec["source"]["blob"] not in source_ids
  assert all(n in seen or external(n) for n in spec["imports"]),spec["module"]
  assert spec["current_operation_native_entries"]==0 and spec["expected_object"] is None
  if spec["source"]["blob"]=="3aa91d73aa8832718f17f5a3f65bdd2c9c97b1f7":
   assert spec["native_status"]=="REVERIFY_ORIGINAL073_INTERRUPTED"
   assert spec["current_source_invocations"] is None and spec["prior_source_invocation_count"] is None
   assert spec["known_prior_strict_starts"]==1 and spec["prior_strict_terminal_verdict"] is None
  else:
   assert spec["native_status"]=="NEVER_STARTED" and spec["current_source_invocations"]==0
   assert spec["prior_source_invocation_count"]==0
  assert spec["source"]["blob"] not in ("4017ac7074783f62e0fd4639779a3bc8dfaea205","841e35222ac58dcd42e9b53e080800c0d583a00f")
  if spec["source"]["blob"]=="5b5c6beb115581e191cebd97a8930b86775cac90":
   assert spec["literal_type_audit"]==pin((PACKET/"Literal5b5cAudit.lean").read_bytes())
   assert spec["literal_type_audit"]["blob"]=="b4589593e28c8067ce47f1c03055cb19fadca53e"
   assert spec["custody_return"]==pin((PACKET/"Returned5b5cCustody.json").read_bytes())
  else:
   assert "literal_type_audit" not in spec
  src=PACKET/"source"/(spec["module"].replace(".","/")+".lean")
  raw=src.read_bytes();assert pin(raw)==spec["source"]
  assert re.findall(r"^import\s+(\S+)\s*$",raw.decode("utf-8"),re.M)==spec["imports"]
  seen.add(spec["module"]);source_ids.add(spec["source"]["blob"])
 report={"schema":"p196.native078.control-preflight.v1","status":"PASSED","commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"checked_controls":rows,"accepted_provider_count":185,"current_operation_sources":act["sources"],"first_entry_sources":[s["source"] for s in cfg["targets"] if s["native_status"]=="NEVER_STARTED"],"original073_reverification":[s["source"] for s in cfg["targets"] if s["native_status"]=="REVERIFY_ORIGINAL073_INTERRUPTED"],"native_driver":"Original strict/default replay/resources preserved; only returned5b5c adds the pinned literal type example to its imported audit.","native_proof_invocations":0,"accepted_provider_compilations":0}
 (OUT/"control-preflight.json").write_text(json.dumps(report,indent=2)+"\n")
 print(json.dumps({"control_preflight":"PASSED","controls":len(rows),"targets":8,"accepted_parents":185}),flush=True)
if __name__=="__main__":main()
