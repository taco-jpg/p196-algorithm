#!/usr/bin/env python3
"""Bind three new physical marker modules and 26 unchanged accepted dependencies."""
import hashlib, json, os
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
targets=[t["module"] for t in manifest["targets"]]
assert len(manifest["accepted_dependencies"])==26
assert set(manifest["dependency_donors"])==set(manifest["accepted_dependencies"])
assert set(manifest["dependency_donors"].values())<={"product","own","collar","classification","nonempty"}
report=json.loads((tmp/"serotine90-marker-neighbours-verification.json").read_text())
assert report["source_commit"]==os.environ["GITHUB_SHA"]
assert report["status"]=="passed" and report["errors"]==[]
assert set(report["requested_build_modules"])==set(targets)
assert len(report["requested_build_modules"])==3
assert report["requested_audit_projects"]==["Actual196ZeroGapMarkerNeighbourRestrictions"]
assert report["phases"]["build"]["selected_module_count"]==3
assert report["phases"]["axioms"]["endpoint_entries_checked"]==5
for phase in ["rules","build","kernel_replay","axioms"]:
 assert report["phases"][phase]["status"]=="passed"
r=report["phases"]["kernel_replay"]
assert r["module_count"]==3 and r["requested_replay_count"]==3
assert r["accepted_unchanged_count"]==0 and r["incomplete_count"]==0
assert set(r["accepted_module_keys"])==set(targets)

# Retain the original compiled OneInverse object for its first official replay.
intake=json.loads((tmp/"serotine90-marker-neighbours-intake.json").read_text())
one_inverse="P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsOneInverse"
pending=intake["unaccepted_compiled_target"]
assert pending["module"]==one_inverse and pending["official_acceptance"] is False
assert pending["kernel_replay_pending"] is True and pending["imported_endpoint_audit_pending"] is True
assert pending["source_commit"]=="954b02761a9ddeba06d5114ec86b02b8c07e3628"
assert pending["artifact_id"]==17807511679 and pending["run_id"]==51682312496
assert pending["ledger_installed_from_failed_packet"] is False
plan=intake["unaccepted_target_install_plan"]
assert plan==intake["installed_unaccepted_target_files"] and len(plan)==7
rel=one_inverse.replace(".","/")
expected_pending={"lean/.lake/build/lib/lean/"+rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]}
expected_pending|={"lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]}
assert set(plan)==expected_pending==set(intake["unaccepted_target_stat_fingerprints"])
for name,identity in plan.items():
 path=root/name
 assert path.is_file() and not path.is_symlink()
 data=path.read_bytes()
 assert len(data)==identity["bytes"] and hashlib.sha256(data).hexdigest()==identity["sha256"]
 stat=path.stat()
 assert {"inode":stat.st_ino,"mtime_ns":stat.st_mtime_ns,"ctime_ns":stat.st_ctime_ns}==intake["unaccepted_target_stat_fingerprints"][name],("Pending proof cache was rewritten",name)
assert r["accepted_module_keys"][one_inverse]==pending["expected_first_replay_key"]
assert len(intake["installed_original_files"])==183
assert intake["target_ledger_entry_absent"] is True

# Preserve the original compiled Arithmetic object for its first official replay.
arithmetic="P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic"
arithmetic_pending=intake["unaccepted_arithmetic_target"]
assert arithmetic_pending["module"]==arithmetic and arithmetic_pending["official_acceptance"] is False
assert arithmetic_pending["kernel_replay_pending"] is True and arithmetic_pending["imported_endpoint_audit_pending"] is True
assert arithmetic_pending["source_commit"]=="be373a554e902a762526daf86c0d5011c676be87"
assert arithmetic_pending["artifact_id"]==17808918326 and arithmetic_pending["run_id"]==51687687576
assert arithmetic_pending["source_git_blob"]=="689bfeda04b761e5f755aa13f869c80d7e8db888"
assert arithmetic_pending["original_report_status"]=="incomplete"
assert arithmetic_pending["ledger_installed_from_failed_packet"] is False
arithmetic_plan=intake["unaccepted_arithmetic_install_plan"]
assert arithmetic_plan==intake["installed_unaccepted_arithmetic_files"] and len(arithmetic_plan)==7
arithmetic_rel=arithmetic.replace(".","/")
expected_arithmetic={"lean/.lake/build/lib/lean/"+arithmetic_rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]}
expected_arithmetic|={"lean/.lake/build/ir/"+arithmetic_rel+s for s in [".c",".c.hash"]}
assert set(arithmetic_plan)==expected_arithmetic==set(intake["unaccepted_arithmetic_stat_fingerprints"])
for name,identity in arithmetic_plan.items():
 path=root/name
 assert path.is_file() and not path.is_symlink()
 data=path.read_bytes()
 assert len(data)==identity["bytes"] and hashlib.sha256(data).hexdigest()==identity["sha256"]
 stat=path.stat()
 assert {"inode":stat.st_ino,"mtime_ns":stat.st_mtime_ns,"ctime_ns":stat.st_ctime_ns}==intake["unaccepted_arithmetic_stat_fingerprints"][name],("Pending Arithmetic cache was rewritten",name)
assert r["accepted_module_keys"][arithmetic]==arithmetic_pending["expected_first_replay_key"]
assert intake["original_input_file_count"]==197
assert len(set(intake["installed_original_files"])|set(plan)|set(arithmetic_plan))==197
for module,pending_record in [(one_inverse,pending),(arithmetic,arithmetic_pending)]:
 name="lean/"+module.replace(".","/")+".lean"
 data=(root/name).read_bytes()
 source_record=pending_record["used_files"][name]
 assert len(data)==source_record["bytes"] and hashlib.sha256(data).hexdigest()==source_record["sha256"]
physical="P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"
physical_rel=physical.replace(".","/")
expected_absent={"lean/.lake/build/lib/lean/"+physical_rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]}
expected_absent|={"lean/.lake/build/ir/"+physical_rel+s for s in [".c",".c.hash"]}
assert set(intake["target_products_absent"])==expected_absent and len(intake["target_products_absent"])==7

audit=report["endpoint_audits"]["Actual196ZeroGapMarkerNeighbourRestrictions"]
assert audit["requested"]==manifest["endpoints"]
assert set(audit["observed_axioms"])==set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
 assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
donors={"product":tmp/"serotine90-marker-neighbours-donor","own":tmp/"serotine90-marker-neighbours-own-donor","collar":tmp/"serotine90-marker-neighbours-collar-donor","classification":tmp/"serotine90-marker-neighbours-classification-donor","nonempty":tmp/"serotine90-marker-neighbours-nonempty-donor"}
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
log=(tmp/"serotine90-marker-neighbours-verification.log").read_text()
unexpected=[line for line in log.splitlines() if any(dep in line for dep in manifest["accepted_dependencies"]) and any(word in line for word in ["Built ","Rebuilt ","Building ","Compiling "])]
assert not unexpected,unexpected
unexpected_cached=[line for line in log.splitlines() if any(module in line for module in [one_inverse,arithmetic]) and any(word in line for word in ["Built ","Rebuilt ","Building ","Compiling "])]
assert not unexpected_cached,unexpected_cached
result={"source_commit":os.environ["GITHUB_SHA"],"status":"EXACT_NEW_MODULES_ACCEPTED",
 "fresh_modules":targets,"fresh_replay_keys":new_keys,"audited_endpoints":manifest["endpoints"],
 "observed_axioms":audit["observed_axioms"],"dependency_identities_unchanged":records,
 "unexpected_dependency_build_log_lines":unexpected,
 "unexpected_cached_target_build_log_lines":unexpected_cached,
 "original_one_inverse_pending_compile":{"source_commit":pending["source_commit"],"artifact_id":pending["artifact_id"],"first_replay_key":pending["expected_first_replay_key"],"seven_products_and_stat_fingerprints_unchanged":True},
 "original_arithmetic_pending_compile":{"source_commit":arithmetic_pending["source_commit"],"artifact_id":arithmetic_pending["artifact_id"],"first_replay_key":arithmetic_pending["expected_first_replay_key"],"seven_products_and_stat_fingerprints_unchanged":True},
 "evidence_limit":"26 accepted imports and both original pending target objects restored exactly; all three first official replays and five audits required. Both seven-product hashes and stat fingerprints remain unchanged; cached-target build messages are rejected.",
 "scope_limit":"SAME complete source and its literal five-step history refine the surviving4/7 cases to exact source-neighbour and second-growth-neighbour sets, retaining actual high and low carry boundaries. Scalar and full physical endpoints, and complete fixed-word one-predecessor controls with first palindrome7, are audited. No orbit196 membership or all-time verdict."}
(tmp/"serotine90-marker-neighbours-acceptance.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
