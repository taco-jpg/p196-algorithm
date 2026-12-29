#!/usr/bin/env python3
"""Verify the physical recovery handoff and install the unchanged native driver."""
import hashlib,json,os
from pathlib import Path
def pin(b):
 return {"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"sha256":hashlib.sha256(b).hexdigest(),"bytes":len(b)}
def exact(path,p):
 b=path.read_bytes();assert pin(b)==p;return b
def main():
 root=Path(os.environ["P196_PACKET"]);donor=Path(os.environ["RUNNER_TEMP"])/"incoming195-donor";plan=Path(os.environ["P196_NATIVE_PLAN"])
 spec=json.loads((root/"recovery-spec.json").read_bytes())
 original=json.loads(exact(root/"declared-native-inputs.json",spec["inputs"]["target_template"]))
 completion=json.loads((donor/"evidence/completion.json").read_bytes())
 assert completion["status"]=="PHYSICAL_RECOVERY_PASSED_TARGET_NOT_EXECUTED"
 assert completion["pairs"]==195 and completion["proof_invocations"]==0 and completion["new_object_encodings"]==0
 raw=exact(donor/"bound-native-inputs.json",completion["configuration"]);cfg=json.loads(raw)
 report=json.loads(exact(donor/"evidence/materialization.json",completion["materialization"]))
 base=json.loads(exact(donor/"bound-donor-inputs.json",completion["bound_donor_configuration"]))
 assert report["status"]=="PASSED" and report["qualification"]=="PHYSICAL_RECOVERY_ONLY_ORIGINAL_NATIVE_AUTHORITIES_RETAINED"
 assert report["configuration"]==completion["bound_donor_configuration"]
 assert report["parents"]==195 and report["files"]==390 and report["newly_bound_git_ids"]==292
 assert all(report[k]==0 for k in ("provider_compilations","provider_replays","proof_invocations","new_object_encodings","archive_recompressions"))
 assert len(cfg["parents"])==len(base["parents"])==len(original["parents"])==195
 assert cfg["parents"]==base["parents"]
 assert report["rows"]==[{k:r[k] for k in ("module","source","object","imports")} for r in cfg["parents"]]
 assert {k:v for k,v in cfg.items() if k!="parent_reuse"}==base
 assert {k:v for k,v in base.items() if k!="parents"}=={k:v for k,v in original.items() if k!="parents"}
 changes={"source":0,"object":0}
 for before,after in zip(original["parents"],cfg["parents"]):
  assert all(before[k]==after[k] for k in ("module","imports","locators","native_authority"))
  for kind in ("source","object"):
   assert all(before[kind][k]==after[kind][k] for k in ("sha256","bytes"))
   if before[kind]["blob"] is None:changes[kind]+=1
   else:assert before[kind]["blob"]==after[kind]["blob"]
   assert isinstance(after[kind]["blob"],str) and len(after[kind]["blob"])==40
 assert changes=={"source":140,"object":152}
 reuse=cfg["parent_reuse"]
 assert reuse["materialization"]==completion["materialization"] and reuse["configuration"]==completion["bound_donor_configuration"]
 assert reuse["original_materialization_status"]=="PASSED" and reuse["accepted_parent_pairs"]==195
 driver=exact(root/"native162_driver.py",spec["unchanged_driver"])
 assert not plan.exists();plan.mkdir(parents=True)
 for name,data in (("native162_driver.py",driver),("native162-inputs.json",raw)):
  p=plan/name
  with p.open("xb") as f:f.write(data)
  p.chmod(0o444)
 controls=Path(os.environ["RUNNER_TEMP"])/"p196-2fda-native162"/"evidence"/"controls"
 controls.mkdir(parents=True,exist_ok=True)
 (controls/"bound-native-inputs.json").write_bytes(raw)
 evidence={"schema":"p196.cp162.incoming195.root-handoff.v1","status":"PASSED_PHYSICAL_HANDOFF_ONLY","configuration":pin(raw),"original_driver":pin(driver),"materialization":completion["materialization"],"pairs":195,"files":390,"newly_bound_git_ids":changes,"target_changed":False,"provider_proof_invocations":0,"target_native_status":"NOT_EXECUTED"}
 (controls/"root-binding-checks.json").write_text(json.dumps(evidence,indent=2)+"\n")
 print(json.dumps(evidence))
if __name__=="__main__":main()
