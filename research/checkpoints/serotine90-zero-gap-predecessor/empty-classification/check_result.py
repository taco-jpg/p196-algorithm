#!/usr/bin/env python3
"""Bind one new physical classification and 24 unchanged accepted dependencies."""
import hashlib, json, os
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/empty-classification"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
targets=[t["module"] for t in manifest["targets"]]
assert len(manifest["accepted_dependencies"])==24
assert set(manifest["dependency_donors"])==set(manifest["accepted_dependencies"])
assert set(manifest["dependency_donors"].values())<={"product","own","collar"}
report=json.loads((tmp/"serotine90-empty-classification-verification.json").read_text())
assert report["source_commit"]==os.environ["GITHUB_SHA"]
assert report["status"]=="passed" and report["errors"]==[]
assert set(report["requested_build_modules"])==set(targets)
assert len(report["requested_build_modules"])==1
assert report["requested_audit_projects"]==["Actual196ZeroGapEmptyCollarClassification"]
assert report["phases"]["build"]["selected_module_count"]==1
assert report["phases"]["axioms"]["endpoint_entries_checked"]==3
for phase in ["rules","build","kernel_replay","axioms"]:
 assert report["phases"][phase]["status"]=="passed"
r=report["phases"]["kernel_replay"]
assert r["module_count"]==1 and r["requested_replay_count"]==1
assert r["accepted_unchanged_count"]==0 and r["incomplete_count"]==0
assert set(r["accepted_module_keys"])==set(targets)
audit=report["endpoint_audits"]["Actual196ZeroGapEmptyCollarClassification"]
assert audit["requested"]==manifest["endpoints"]
assert set(audit["observed_axioms"])==set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
 assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
donors={"product":tmp/"serotine90-empty-classification-donor","own":tmp/"serotine90-empty-classification-own-donor","collar":tmp/"serotine90-empty-classification-collar-donor"}
bindings_by_donor={name:json.loads((path/"artifact-bindings.json").read_text()) for name,path in donors.items()}
records={}
for module,expected_key in manifest["accepted_dependencies"].items():
 bindings=bindings_by_donor[manifest["dependency_donors"][module]]
 rel=module.replace(".","/")
 source=root/("lean/"+rel+".lean")
 stem=root/("lean/.lake/build/lib/lean/"+rel)
 obj=Path(str(stem)+".olean").read_bytes()
 trace=Path(str(stem)+".trace").read_bytes()
 key=hashlib.sha256(b"leanprover/lean4:v4.19.0"+obj+trace).hexdigest()
 assert key==expected_key,(module,key)
 names=["lean/"+rel+".lean"]+["lean/.lake/build/lib/lean/"+rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]
 names += ["lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]]
 for name in names:
  data=(root/name).read_bytes()
  assert len(data)==bindings["files"][name]["bytes"]
  assert hashlib.sha256(data).hexdigest()==bindings["files"][name]["sha256"]
 records[module]={"source_sha256":hashlib.sha256(source.read_bytes()).hexdigest(),"accepted_key":key,"unchanged_file_count":len(names)}
ledger=json.loads((root/"lean/.lake/kernel-replay-ok.json").read_text())
new_keys={}
for target in targets:
 stem=root/("lean/.lake/build/lib/lean/"+target.replace(".","/"))
 obj=Path(str(stem)+".olean").read_bytes()
 trace=Path(str(stem)+".trace").read_bytes()
 key=hashlib.sha256(b"leanprover/lean4:v4.19.0"+obj+trace).hexdigest()
 assert r["accepted_module_keys"][target]==key
 assert ledger[target]==key
 new_keys[target]=key
log=(tmp/"serotine90-empty-classification-verification.log").read_text()
unexpected=[line for line in log.splitlines() if any(dep in line for dep in manifest["accepted_dependencies"]) and any(word in line for word in ["Built ","Rebuilt ","Building ","Compiling "])]
assert not unexpected,unexpected
result={"source_commit":os.environ["GITHUB_SHA"],"status":"EXACT_NEW_MODULES_ACCEPTED",
 "fresh_modules":targets,"fresh_replay_keys":new_keys,"audited_endpoints":manifest["endpoints"],
 "observed_axioms":audit["observed_axioms"],"dependency_identities_unchanged":records,
 "unexpected_dependency_build_log_lines":unexpected,
 "evidence_limit":"Original inputs restored byte-exactly; canonical logs retained to check actual build scope.",
 "scope_limit":"SAME admissible source of width at least12 with j=5 marker; two literal growth successors, three zero terminal carries and globally low fifth image. Marker3/6/8 excluded. Two scalar carry-coupling helpers are also audited. No actual196 realization or all-time verdict."}
(tmp/"serotine90-empty-classification-acceptance.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
