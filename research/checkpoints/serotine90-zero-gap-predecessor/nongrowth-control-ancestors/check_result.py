#!/usr/bin/env python3
"""Bind two new control proofs to two unchanged accepted import identities."""
import hashlib, json, os
from pathlib import Path
root=Path(".")
tmp=Path(os.environ["RUNNER_TEMP"])
packet=root/"research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors"
manifest=json.loads((packet/"candidate-inputs.json").read_text())
targets=[t["module"] for t in manifest["targets"]]
dependencies=manifest["accepted_dependencies"]
producer=manifest["producer"]
prefix="serotine90-nongrowth-control-ancestors"
donor=tmp/(prefix+"-donor")
toolchain=b"leanprover/lean4:v4.19.0"
allowed={"propext","Classical.choice","Quot.sound"}
def build_paths(module):
 rel=module.replace(".","/")
 return ["lean/.lake/build/lib/lean/"+rel+s for s in
         [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]]+[
         "lean/.lake/build/ir/"+rel+s for s in [".c",".c.hash"]]
def checked_bytes(directory,name,row):
 path=directory/name
 assert path.is_file() and not path.is_symlink(),name
 data=path.read_bytes()
 assert len(data)==row["bytes"] and hashlib.sha256(data).hexdigest()==row["sha256"],name
 return data
def key_at(directory,module):
 rel="lean/.lake/build/lib/lean/"+module.replace(".","/")
 return hashlib.sha256(toolchain+(directory/(rel+".olean")).read_bytes()+
                       (directory/(rel+".trace")).read_bytes()).hexdigest()
assert len(targets)==2 and len(set(targets))==2 and len(dependencies)==2
assert manifest["dependency_donors"]=={m:"neighbour" for m in dependencies}
report=json.loads((tmp/(prefix+"-verification.json")).read_text())
assert report["schema"]==1 and report["source_commit"]==os.environ["GITHUB_SHA"]
assert report["mode"]=="changed" and report["base"]==manifest["base_commit"]
assert report["status"]=="passed" and report["errors"]==[]
assert report["toolchain"]==toolchain.decode() and set(report["allowed_axioms"])==allowed
assert report["verification_script_sha256"]=="825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"
assert report["verification_support_sha256"]["lean_source.py"]=="95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"
assert report["requested_build_modules"]==sorted(targets)
assert report["requested_audit_projects"]==[manifest["registry_key"]]
for phase in ["rules","build","kernel_replay","axioms"]:
 assert report["phases"][phase]["status"]=="passed"
 assert report["phases"][phase].get("errors",[])==[]
assert report["phases"]["build"]["returncode"]==0
assert report["phases"]["build"]["selected_module_count"]==2
assert report["phases"]["axioms"]["endpoint_entries_checked"]==2
replay=report["phases"]["kernel_replay"]
assert replay["module_count"]==2 and replay["requested_replay_count"]==2
assert replay["accepted_unchanged_count"]==0 and replay["incomplete_count"]==0
assert set(replay["accepted_module_keys"])==set(targets)
audit=report["endpoint_audits"][manifest["registry_key"]]
assert audit["requested"]==manifest["endpoints"]
assert set(audit["observed_axioms"])==set(manifest["endpoints"])
for axioms in audit["observed_axioms"].values():
 assert isinstance(axioms,list) and set(axioms)<=allowed

intake=json.loads((tmp/(prefix+"-intake.json")).read_text())
assert intake["status"]=="EXACT_ACCEPTED_CONTROL_ANCESTOR_IMPORTS_READY"
assert intake["carrier_commit"]==os.environ["GITHUB_SHA"]
assert intake["target_modules"]==targets and intake["requested_new_audits"]==manifest["endpoints"]
assert intake["accepted_module_keys"]==dependencies
assert intake["dependency_donors"]==manifest["dependency_donors"]
assert intake["target_ledger_entry_absent"] is True
for name in ["source_overwrites","ledger_entries_synthesized","compiler_invocations",
             "lake_build_invocations","kernel_replay_invocations","new_mathematical_results"]:
 assert intake[name]==0
expected_install={name for module in dependencies for name in build_paths(module)}
expected_install.add("lean/.lake/kernel-replay-ok.json")
assert len(expected_install)==15
assert set(intake["installed_original_files"])==expected_install
assert intake["installed_original_files"]==intake["validated_install_plan"]
assert set(intake["target_products_absent"])=={
 name for module in targets for name in build_paths(module)}
assert len(intake["target_products_absent"])==14
provenance=intake["producer"]
for name in ["source_commit","base_commit","run_id","run_attempt","artifact_id","artifact_name"]:
 assert provenance[name]==producer[name]
assert provenance["expected_zip_bytes"]==producer["zip_bytes"]
assert provenance["expected_zip_sha256"]==producer["zip_sha256"]
assert provenance["official_acceptance"] is True
assert provenance["validated_fresh_keys"]==producer["accepted_keys"]
assert provenance["validated_fresh_modules"]==list(producer["accepted_keys"])
assert len(provenance["validated_fresh_modules"])==3
assert len(provenance["validated_audited_endpoints"])==5
for name,row in intake["used_original_files"].items():
 checked_bytes(donor,name,row)
binding_raw=(donor/"artifact-bindings.json").read_bytes()
assert [len(binding_raw),hashlib.sha256(binding_raw).hexdigest()]==producer["binding_pin"]
bindings=json.loads(binding_raw)
assert bindings["source_commit"]==producer["source_commit"] and bindings["missing"]==[]
assert len(bindings["files"])==producer["binding_count"]
original_report=json.loads((donor/"serotine90-marker-neighbours-verification.json").read_text())
original_acceptance=json.loads((donor/"serotine90-marker-neighbours-acceptance.json").read_text())
assert original_report["status"]=="passed" and original_acceptance["status"]=="EXACT_NEW_MODULES_ACCEPTED"
assert original_acceptance["fresh_replay_keys"]==provenance["validated_fresh_keys"]
assert original_acceptance["audited_endpoints"]==provenance["validated_audited_endpoints"]
assert original_acceptance["original_one_inverse_pending_compile"]["seven_products_and_stat_fingerprints_unchanged"] is True
assert intake["live_ledger"]["donor"]=="neighbour" and intake["live_ledger"]["entries_synthesized"]==0
ledger_name="lean/.lake/kernel-replay-ok.json"
original_ledger_raw=checked_bytes(donor,ledger_name,intake["live_ledger"])
original_ledger=json.loads(original_ledger_raw)
assert all(module not in original_ledger for module in targets)
records={}
for module,expected_key in dependencies.items():
 source_name="lean/"+module.replace(".","/")+".lean"
 names=[source_name]+build_paths(module)
 for name in names:
  checked_bytes(root,name,bindings["files"][name])
 key=key_at(root,module)
 assert key==expected_key,(module,key)
 records[module]={"source_sha256":hashlib.sha256((root/source_name).read_bytes()).hexdigest(),
                  "accepted_key":key,"unchanged_file_count":len(names)}
ledger=json.loads((root/ledger_name).read_text())
assert all(ledger.get(module)==key for module,key in original_ledger.items())
fresh={}
for target in manifest["targets"]:
 module=target["module"]
 data=(root/target["source_path"]).read_bytes()
 assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==target["source_git_blob"]
 assert report["source_modules_sha256"][module]==hashlib.sha256(data).hexdigest()
 key=key_at(root,module)
 assert replay["accepted_module_keys"][module]==key and ledger[module]==key
 fresh[module]=key
log=(tmp/(prefix+"-verification.log")).read_text()
unexpected=[line for line in log.splitlines() if
 any(dep in line for dep in dependencies) and
 any(word in line for word in ["Built ","Rebuilt ","Building ","Compiling "])]
assert not unexpected,unexpected
result={"source_commit":os.environ["GITHUB_SHA"],"status":"EXACT_NEW_MODULES_ACCEPTED",
 "fresh_modules":targets,"fresh_replay_keys":fresh,"audited_endpoints":manifest["endpoints"],
 "observed_axioms":audit["observed_axioms"],"dependency_identities_unchanged":records,
 "unexpected_dependency_build_log_lines":unexpected,
 "validated_original_neighbour_producer":provenance,
 "evidence_limit":"Exactly two fresh official replays and two imported audits; only Foundation and accepted OneInverse products were restored. The original three-module/five-audit producer receipt and original OneInverse seven-product preservation were validated.",
 "scope_limit":"Two fixed nonzero-unit canonical seeds reach the exact paired controls after two nongrowth steps and first hit a palindrome at8. Separate explicit zero-unit numeric seeds reach the literal targets after three width32 steps and first hit at9. No actual196 membership, universal inverse census, or all-time conclusion."}
(tmp/(prefix+"-acceptance.json")).write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps(result,sort_keys=True))
