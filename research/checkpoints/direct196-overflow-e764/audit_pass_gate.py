"""Audit and preserve an already downloaded successful source-pinned gate report.
This script does not build, replay, mutate refs, or fetch binary caches.
"""
import hashlib, json, sys, zipfile
from pathlib import Path

def sha(data):
    return hashlib.sha256(data).hexdigest()

m=json.load(sys.stdin)
root=Path(m["destination"])
root.mkdir(parents=True,exist_ok=True)
archive=root/m["archive_name"]
assert sha(archive.read_bytes())==m["artifact_sha256"]
report_path=root/"direct196-e764-verification.json"
report=json.loads(report_path.read_bytes())
assert report["source_commit"]==m["source_commit"]
assert report["base"]==m["baseline"]
assert report["status"]=="passed" and not report["errors"]
assert set(report["phases"])=={"rules","build","kernel_replay","axioms"}
for phase in report["phases"].values():
    assert phase["status"]=="passed" and not phase.get("errors",[])
registry=json.loads(m["files"]["lean/registry.d/Direct196Overflow.json"])["Direct196Overflow"]
requested=report["requested_build_modules"]
assert len(requested)==len(set(requested))
assert set(requested)==set(registry["modules"])==set(m["sources"])
assert report["requested_audit_projects"]==["Direct196Overflow"]
assert report["phases"]["build"]["returncode"]==0
assert report["phases"]["build"]["selected_module_count"]==len(requested)
replay=report["phases"]["kernel_replay"]
assert replay["module_count"]==len(requested)
assert replay["incomplete_count"]==0
assert replay["requested_replay_count"]+replay["accepted_unchanged_count"]==len(requested)
assert set(replay["accepted_module_keys"])==set(requested)
for key in replay["accepted_module_keys"].values():
    assert len(key)==64 and all(c in "0123456789abcdef" for c in key)
eps=registry["endpoints"]
audit=report["endpoint_audits"]["Direct196Overflow"]
assert audit["requested"]==eps
assert set(audit["observed_axioms"])==set(eps)
assert report["phases"]["axioms"]["endpoint_entries_checked"]==len(eps)
assert set(report["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"}
assert all(set(a)<=set(report["allowed_axioms"]) for a in audit["observed_axioms"].values())
matched={}
for module,source in m["sources"].items():
    data=source.encode("utf-8")
    h=sha(data)
    assert h==report["source_modules_sha256"][module],module
    out=root/"inputs"/(module.replace(".","/")+".lean")
    out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(data)
    matched[module]={"bytes":len(data),"sha256":h}
input_hashes={}
for rel,source in m["files"].items():
    data=source.encode("utf-8")
    out=root/"inputs"/rel
    out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(data)
    input_hashes[rel]={"bytes":len(data),"sha256":sha(data)}
assert input_hashes["tools/verify.py"]["sha256"]==report["verification_script_sha256"]
assert input_hashes["tools/lean_source.py"]["sha256"]==report["verification_support_sha256"]["lean_source.py"]
assert m["files"]["lean/lean-toolchain"].strip()==report["toolchain"]
composite=sha(json.dumps({"modules":report["source_modules_sha256"],
    "registry":report["registry_sha256"],"toolchain":report["toolchain"]},
    sort_keys=True).encode())
assert composite==report["source_tree_sha256"]
log_name="workflow_job"+str(m["job_id"])+".log"
(root/log_name).write_bytes(m["log"].encode("utf-8"))
assert "ALL CHECKS PASSED" in m["log"]
files={}
for p in (archive,report_path,root/log_name):
    data=p.read_bytes();files[p.name]={"bytes":len(data),"sha256":sha(data)}
receipt={
 "schema":"direct196-evidence-v2",
 "status":"PASSED_SOURCE_PINNED",
 "repository":"taco-jpg/p196-algorithm",
 "branch":"research/direct196-overflow-e764",
 "source_commit":report["source_commit"],
 "baseline":report["base"],"run_id":m["run_id"],"job_id":m["job_id"],
 "run_attempt":1,"artifact_id":m["artifact_id"],
 "artifact_digest_verified":True,
 "original_artifact_members":[],
 "files":files,
 "requested_modules":requested,"requested_module_count":len(requested),
 "requested_endpoints":eps,"requested_endpoint_count":len(eps),
 "matched_pinned_sources":matched,"pinned_support_inputs":input_hashes,
 "phase_status":{k:v["status"] for k,v in report["phases"].items()},
 "official_kernel_replay":replay,
 "endpoint_axiom_audits":audit,
 "allowed_axioms":report["allowed_axioms"],
 "source_tree_sha256":report["source_tree_sha256"],
 "source_tree_composite_reconstructed":True,
 "registry_sha256_reported":report["registry_sha256"],
 "verification_script_sha256_matched":report["verification_script_sha256"],
 "verification_support_sha256_matched":report["verification_support_sha256"],
 "toolchain":report["toolchain"],"compiler_version":report["compiler_version"],
 "binary_key_recomputation":False,
 "local_build_or_replay":False,
 "limitations":[
   "The unchanged original artifact contains the complete verifier JSON, not the .olean/.trace cache.",
   "Official replay keys are preserved exactly as reported; no local binary-key recomputation was possible.",
   "All five requested source files and pinned verifier/support/toolchain bytes were matched. The repository-wide module inventory and aggregate registry digest remain reported data; only their composite source-tree digest was reconstructed.",
   "No local build, replay, rerun, source change, or ref mutation was performed by this evidence audit."
 ]
}
with zipfile.ZipFile(archive) as z:
    receipt["original_artifact_members"]=z.namelist()
out=root/("Direct196Overflow_"+m["short"]+"_receipt.json")
out.write_text(json.dumps(receipt,indent=2)+"\n",encoding="utf-8")
(root/"audit_pass_input.json").write_text(json.dumps(m,indent=2)+"\n",encoding="utf-8")
print(json.dumps({"receipt":str(out),"status":receipt["status"],
 "modules":len(requested),"endpoints":len(eps),"fresh_replays":replay["requested_replay_count"],
 "cached_replays":replay["accepted_unchanged_count"],"files":files},indent=2))
