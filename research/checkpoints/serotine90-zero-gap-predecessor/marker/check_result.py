#!/usr/bin/env python3
"""Bind actual canonical acceptance to this source and unchanged imported bytes."""
import hashlib, json, os
from pathlib import Path
import subprocess
TARGET="P196.Actual196NongrowthAdjacency.ZeroGapInteriorMarker"
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/marker"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
report=json.loads((tmp/"serotine90-marker-verification.json").read_text())
assert report["source_commit"]==os.environ["GITHUB_SHA"]
assert report["status"]=="passed" and report["errors"]==[]
assert report["requested_build_modules"]==[TARGET]
assert report["requested_audit_projects"]==["Actual196ZeroGapInteriorMarker"]
assert report["phases"]["build"]["selected_module_count"]==1
assert report["phases"]["axioms"]["endpoint_entries_checked"]==2
for phase in ["rules","build","kernel_replay","axioms"]:
 assert report["phases"][phase]["status"]=="passed"
r=report["phases"]["kernel_replay"]
assert r["module_count"]==1 and r["requested_replay_count"]==1
assert r["accepted_unchanged_count"]==0 and r["incomplete_count"]==0
assert set(r["accepted_module_keys"])=={TARGET}
audit=report["endpoint_audits"]["Actual196ZeroGapInteriorMarker"]
assert audit["requested"]==manifest["endpoints"]
assert set(audit["observed_axioms"])==set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
 assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
donor=tmp/"serotine90-marker-forward-donor"
bindings=json.loads((donor/"artifact-bindings.json").read_text())
records={}
for module,expected_key in manifest["accepted_dependencies"].items():
 rel=module.replace(".","/")
 source=root/("lean/"+rel+".lean")
 stem=root/("lean/.lake/build/lib/lean/"+rel)
 obj=Path(str(stem)+".olean").read_bytes()
 trace=Path(str(stem)+".trace").read_bytes()
 key=hashlib.sha256(b"leanprover/lean4:v4.19.0"+obj+trace).hexdigest()
 assert key==expected_key,(module,key)
 if module.endswith("IncomingCarry"):
  assert hashlib.sha256(source.read_bytes()).hexdigest()=="eb64f794e7aaa4aee35069be48cb483331fffff91523945942a082834e49fa1a"
 else:
  names=["lean/"+rel+".lean"]+["lean/.lake/build/lib/lean/"+rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]
  names += ["lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]]
  for name in names:
   data=(root/name).read_bytes()
   assert len(data)==bindings["files"][name]["bytes"]
   assert hashlib.sha256(data).hexdigest()==bindings["files"][name]["sha256"]
 records[module]={"source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"accepted_key":key}
targetstem=root/("lean/.lake/build/lib/lean/"+TARGET.replace(".","/"))
targetobject=Path(str(targetstem)+".olean").read_bytes()
targettrace=Path(str(targetstem)+".trace").read_bytes()
key=hashlib.sha256(b"leanprover/lean4:v4.19.0"+targetobject+targettrace).hexdigest()
assert r["accepted_module_keys"][TARGET]==key
ledger=json.loads((root/"lean/.lake/kernel-replay-ok.json").read_text())
assert ledger[TARGET]==key
log=(tmp/"serotine90-marker-verification.log").read_text()
unexpected=[line for line in log.splitlines() if any(dep in line for dep in manifest["accepted_dependencies"]) and any(word in line for word in ["Built ","Rebuilt ","Compiling "])]
assert not unexpected, unexpected
result={"source_commit":os.environ["GITHUB_SHA"],"status":"EXACT_NEW_MODULE_ACCEPTED",
 "fresh_module":TARGET,"fresh_replay_key":key,"audited_endpoints":manifest["endpoints"],
 "dependency_identities_unchanged":records,"unexpected_dependency_build_log_lines":unexpected,
 "evidence_limit":"Byte equality alone does not prove absence of compilation; actual canonical log is also retained."}
(tmp/"serotine90-marker-acceptance.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
