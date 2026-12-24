#!/usr/bin/env python3
"""Bind actual canonical acceptance to this source and unchanged imported bytes."""
import hashlib, json, os
from pathlib import Path
from restore_inputs import FOUNDATION, TARGET, SOURCE, STEM, IR, EXPECTED, read_checked
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/forward"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
report=json.loads((tmp/"serotine90-forward-verification.json").read_text())
assert report["source_commit"]==os.environ["GITHUB_SHA"]
assert report["status"]=="passed" and report["errors"]==[]
assert report["requested_build_modules"]==[TARGET]
assert report["requested_audit_projects"]==["Actual196ZeroGapCarryCompletion"]
assert report["phases"]["build"]["selected_module_count"]==1
assert report["phases"]["axioms"]["endpoint_entries_checked"]==3
for phase in ["rules","build","kernel_replay","axioms"]:
 assert report["phases"][phase]["status"]=="passed"
r=report["phases"]["kernel_replay"]
assert r["module_count"]==1 and r["requested_replay_count"]==1
assert r["accepted_unchanged_count"]==0 and r["incomplete_count"]==0
assert set(r["accepted_module_keys"])=={TARGET}
audit=report["endpoint_audits"]["Actual196ZeroGapCarryCompletion"]
assert audit["requested"]==manifest["endpoints"]
assert set(audit["observed_axioms"])==set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
 assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
files=[SOURCE]+[STEM+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]+[IR+".c",IR+".c.hash"]
records={}
for name in files:
 data=read_checked(root,name)
 records[name]={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
targetstem=root/("lean/.lake/build/lib/lean/"+TARGET.replace(".","/"))
targetobject=Path(str(targetstem)+".olean").read_bytes()
targettrace=Path(str(targetstem)+".trace").read_bytes()
key=hashlib.sha256(b"leanprover/lean4:v4.19.0"+targetobject+targettrace).hexdigest()
assert r["accepted_module_keys"][TARGET]==key
ledger=json.loads((root/"lean/.lake/kernel-replay-ok.json").read_text())
assert ledger[TARGET]==key
log=(tmp/"serotine90-forward-verification.log").read_text()
unexpected=[line for line in log.splitlines() if FOUNDATION in line and any(word in line for word in ["Built ","Rebuilt ","Compiling "])]
assert not unexpected, unexpected
result={"source_commit":os.environ["GITHUB_SHA"],"status":"EXACT_NEW_MODULE_ACCEPTED",
 "fresh_module":TARGET,"fresh_replay_key":key,"audited_endpoints":manifest["endpoints"],
 "dependency_files_unchanged":records,"unexpected_dependency_build_log_lines":unexpected,
 "evidence_limit":"Byte equality alone does not prove absence of compilation; actual canonical log is also retained."}
(tmp/"serotine90-forward-acceptance.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
