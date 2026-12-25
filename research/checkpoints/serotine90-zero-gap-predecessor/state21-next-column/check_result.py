#!/usr/bin/env python3
"""Bind two new State21 physical modules and 28 unchanged accepted dependencies."""
import hashlib, json, os
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/state21-next-column"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
targets=[t["module"] for t in manifest["targets"]]
assert len(manifest["accepted_dependencies"])==28
assert set(manifest["dependency_donors"])==set(manifest["accepted_dependencies"])
assert set(manifest["dependency_donors"].values())<={"product","own","collar","classification","nonempty","neighbour"}
report=json.loads((tmp/"serotine90-state21-next-column-verification.json").read_text())
assert report["source_commit"]==os.environ["GITHUB_SHA"]
assert report["status"]=="passed" and report["errors"]==[]
assert set(report["requested_build_modules"])==set(targets)
assert len(report["requested_build_modules"])==2
assert report["requested_audit_projects"]==["Actual196ZeroGapMarkerState21"]
assert report["phases"]["build"]["selected_module_count"]==2
assert report["phases"]["axioms"]["endpoint_entries_checked"]==4
for phase in ["rules","build","kernel_replay","axioms"]:
 assert report["phases"][phase]["status"]=="passed"
r=report["phases"]["kernel_replay"]
assert r["module_count"]==2 and r["requested_replay_count"]==2
assert r["accepted_unchanged_count"]==0 and r["incomplete_count"]==0
assert set(r["accepted_module_keys"])==set(targets)

# Reuse the original compiled NextColumn only for its FIRST official acceptance.
intake=json.loads((tmp/"serotine90-state21-next-column-intake.json").read_text())
assert intake["status"]=="EXACT_ACCEPTED_STATE21_IMPORTS_READY"
assert intake["carrier_commit"]==os.environ["GITHUB_SHA"]
assert intake["accepted_module_keys"]==manifest["accepted_dependencies"]
assert intake["dependency_donors"]==manifest["dependency_donors"]
assert intake["installed_original_files"]==intake["validated_install_plan"]
assert len(intake["installed_original_files"])==197
assert intake["target_ledger_entry_absent"] is True
next_column="P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21NextColumn"
source_neighbours="P196.Actual196NongrowthAdjacency.ZeroGapMarkerState21SourceNeighbours"
pending=intake["unaccepted_next_column_target"]
assert pending["module"]==next_column and pending["official_acceptance"] is False
assert pending["kernel_replay_pending"] is True and pending["imported_endpoint_audit_pending"] is True
assert pending["source_commit"]=="9771033e0caa78fd8c83c2bf20677f4b4bb3cafc"
assert pending["artifact_id"]==17810916914 and pending["run_id"]==51691528935
assert pending["source_git_blob"]=="461de314dce4a4146e6821100432f2be61725c3f"
assert pending["original_report_status"]!="passed"
assert pending["ledger_installed_from_failed_packet"] is False
assert pending["failed_source_neighbours_products_installed"]==0
assert pending["original_accepted_import_file_count"]==197
plan=intake["unaccepted_next_column_install_plan"]
assert plan==intake["installed_unaccepted_next_column_files"] and len(plan)==7
rel=next_column.replace(".","/")
expected_pending={"lean/.lake/build/lib/lean/"+rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]}
expected_pending|={"lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]}
assert set(plan)==expected_pending==set(intake["unaccepted_next_column_stat_fingerprints"])
compiled_donor=tmp/"serotine90-state21-next-column-compiled-donor"
compiled_binding_raw=(compiled_donor/"artifact-bindings.json").read_bytes()
assert len(compiled_binding_raw)==154920
assert hashlib.sha256(compiled_binding_raw).hexdigest()=="d69ba278f76e0cdc038e2fba0e7e9c7510ca087cf18b6a415f7c327d29a6c3ac"
compiled_binding=json.loads(compiled_binding_raw)
for name,identity in plan.items():
 assert identity==compiled_binding["files"][name]
 path=root/name
 assert path.is_file() and not path.is_symlink()
 data=path.read_bytes()
 assert len(data)==identity["bytes"] and hashlib.sha256(data).hexdigest()==identity["sha256"]
 stat=path.stat()
 assert {"inode":stat.st_ino,"mtime_ns":stat.st_mtime_ns,"ctime_ns":stat.st_ctime_ns}==intake["unaccepted_next_column_stat_fingerprints"][name],("Pending NextColumn cache was rewritten",name)
assert r["accepted_module_keys"][next_column]==pending["expected_first_replay_key"]
assert intake["original_input_file_count"]==204
assert len(set(intake["installed_original_files"])|set(plan))==204
name="lean/"+rel+".lean"
data=(root/name).read_bytes()
source_record=pending["used_files"][name]
assert source_record==compiled_binding["files"][name]
assert len(data)==source_record["bytes"] and hashlib.sha256(data).hexdigest()==source_record["sha256"]
assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==pending["source_git_blob"]
source_rel=source_neighbours.replace(".","/")
expected_absent={"lean/.lake/build/lib/lean/"+source_rel+s for s in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]}
expected_absent|={"lean/.lake/build/ir/"+source_rel+s for s in [".c",".c.hash"]}
assert set(intake["target_products_absent"])==expected_absent and len(intake["target_products_absent"])==7

audit=report["endpoint_audits"]["Actual196ZeroGapMarkerState21"]
assert audit["requested"]==manifest["endpoints"]
assert set(audit["observed_axioms"])==set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
 assert set(axioms)<={"propext","Classical.choice","Quot.sound"}
donors={"product":tmp/"serotine90-state21-next-column-donor","own":tmp/"serotine90-state21-next-column-own-donor","collar":tmp/"serotine90-state21-next-column-collar-donor","classification":tmp/"serotine90-state21-next-column-classification-donor","nonempty":tmp/"serotine90-state21-next-column-nonempty-donor","neighbour":tmp/"serotine90-state21-next-column-neighbour-donor"}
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
original_ledger_raw=(donors["neighbour"]/"lean/.lake/kernel-replay-ok.json").read_bytes()
assert len(original_ledger_raw)==2747
assert hashlib.sha256(original_ledger_raw).hexdigest()=="9fe824c5203c9579feee7dc04b94eca459e257bb9bd4b86e13005b04cb971c4f"
original_ledger=json.loads(original_ledger_raw)
assert all(target not in original_ledger for target in targets)
assert all(ledger.get(module)==key for module,key in original_ledger.items())
new_keys={}
for target in targets:
 stem=root/("lean/.lake/build/lib/lean/"+target.replace(".","/"))
 obj=Path(str(stem)+".olean").read_bytes()
 trace=Path(str(stem)+".trace").read_bytes()
 key=hashlib.sha256(b"leanprover/lean4:v4.19.0"+obj+trace).hexdigest()
 assert r["accepted_module_keys"][target]==key
 assert ledger[target]==key
 new_keys[target]=key
assert ledger=={**original_ledger,**new_keys}
log=(tmp/"serotine90-state21-next-column-verification.log").read_text()
unexpected=[line for line in log.splitlines() if any(dep in line for dep in manifest["accepted_dependencies"]) and any(word in line for word in ["Built ","Rebuilt ","Building ","Compiling "])]
assert not unexpected,unexpected
unexpected_pending=[line for line in log.splitlines() if next_column in line and any(word in line for word in ["Built ","Rebuilt ","Building ","Compiling "])]
assert not unexpected_pending,unexpected_pending
result={"source_commit":os.environ["GITHUB_SHA"],"status":"EXACT_NEW_MODULES_ACCEPTED",
 "fresh_modules":targets,"fresh_replay_keys":new_keys,"audited_endpoints":manifest["endpoints"],
 "observed_axioms":audit["observed_axioms"],"dependency_identities_unchanged":records,
 "unexpected_dependency_build_log_lines":unexpected,
 "compiled_next_column_reused_without_rebuild":{"module":next_column,"original_source_commit":pending["source_commit"],
  "original_artifact_id":pending["artifact_id"],"original_run_id":pending["run_id"],
  "unchanged_original_product_count":7,"original_metadata_fingerprints_unchanged":True,
  "first_official_replay_key":new_keys[next_column],"unexpected_build_log_lines":unexpected_pending},
 "evidence_limit":"Original inputs restored byte-exactly; canonical logs retained to check actual build scope.",
 "scope_limit":"Under the SAME complete source and literal five-step history, marker4 followed by second-growth coefficient4 forces the next second-growth coefficient into {9,14,17,18}. The corresponding two source neighbours lie in the stated correlated sets, including the exceptional14/9 pair with its actual inward carry0. Two scalar and two complete physical endpoints are audited. No orbit196 membership or all-time verdict."}
(tmp/"serotine90-state21-next-column-acceptance.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
