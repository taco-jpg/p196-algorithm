"""Maintenance-only recovery of a passed exact-source integration; no Lean calls."""
import hashlib, json, os, pathlib, importlib.util, shutil, zipfile
root=pathlib.Path(".")
temp=pathlib.Path(os.environ["RUNNER_TEMP"])
artifact=temp/"previous-integration"
out=root/"reports/research/W20ScalarT240Outer53Consequences"
packet=root/"research/checkpoints/4363-joint53-bits"
checkpoint=root/"research/checkpoints/4363-outer53-consequences"
def sha(data): return hashlib.sha256(data).hexdigest()
def unique(name):
    matches=list(artifact.rglob(name))
    assert len(matches)==1,(name,matches)
    return matches[0]
raw=unique("outer53-consequences-integration-verification.json").read_bytes()
r=json.loads(raw)
assert r["source_commit"]=="d678993aa77f33e37217153f1f121e342b59dcab"
assert r["base"]=="3552e7c06c849305909e17ac0a299226905c7dc5"==os.environ["INTEGRATION_BASE"]
assert r["status"]=="passed" and r["errors"]==[]
support_spec=importlib.util.spec_from_file_location("accepted_archives",checkpoint/"integration-support.py")
support=importlib.util.module_from_spec(support_spec)
support_spec.loader.exec_module(support)
# Read and authenticate the eight original accepted objects, without compiling or changing the ledger.
_,keys,bindings,toolchain=support.accepted_dependencies()
assert r["toolchain"]==toolchain
assert r["verification_script_sha256"]==support.POLICY["tools/verify.py"]
assert r["verification_support_sha256"]=={"lean_source.py":support.POLICY["tools/lean_source.py"]}
expected=support.PORTS["expected_keys"]
kr=r["phases"]["kernel_replay"]
assert r["phases"]["build"]["status"]=="passed"
assert kr["status"]=="passed" and kr["errors"]==[] and kr["incomplete_count"]==0
assert kr["accepted_module_keys"]==expected and kr["requested_replay_count"]==0 and kr["accepted_unchanged_count"]==3
assert r["phases"]["axioms"]["status"]=="passed" and r["phases"]["axioms"]["endpoint_entries_checked"]==6
assert set(r["requested_build_modules"])==set(expected)
assert set(r["endpoint_audits"][support.PROJECT]["observed_axioms"])==set(support.ENDPOINTS)
assert all(set(a)<=set(r["allowed_axioms"]) for a in r["endpoint_audits"][support.PROJECT]["observed_axioms"].values())
# Compare the COMPLETE registered source-byte map and registry from the original actual integration, not merely three source names.
modules={".".join(p.relative_to(root/"lean").with_suffix("").parts):sha(p.read_bytes()) for p in (root/"lean/P196").rglob("*.lean")}
assert modules==r["source_modules_sha256"]
registry=json.loads((root/"lean/registry.json").read_text())
for p in sorted((root/"lean/registry.d").glob("*.json")):
    frag=json.loads(p.read_text())
    assert list(frag)==[p.stem] and p.stem not in registry["projects"]
    registry["projects"].update(frag)
registry_hash=sha(json.dumps(registry,sort_keys=True).encode())
assert registry_hash==r["registry_sha256"]
assert sha(json.dumps({"modules":modules,"registry":registry_hash,"toolchain":toolchain},sort_keys=True).encode())==r["source_tree_sha256"]
ledger_raw=unique("outer53-consequences-integration-ledger.json").read_bytes()
ledger=json.loads(ledger_raw)
assert all(ledger.get(m)==k for m,k in keys.items())
# Keep the original receipt and ledger byte-for-byte; never substitute a new source_commit.
assert not (out/"integration-verification.json").exists()
(out/"integration-verification.json").write_bytes(raw)
(out/"integration-kernel-replay-ledger.json").write_bytes(ledger_raw)
previous_graft=unique("INTEGRATION_GRAFT.json").read_bytes()
graft=json.loads(previous_graft)
assert graft["base"]==r["base"] and graft["activation"]=="663684e55e4ba358b9007bae91be3321992bb89a"
(checkpoint/"INTEGRATION_GRAFT.previous.json").write_bytes(previous_graft)
# All four actual reference failures have precise, independently evidenced dispositions.
dp=root/"docs/REFERENCE_DISPOSITIONS.json"
dispositions=json.loads(dp.read_text())
prefix=str(packet)
branch="research/4363-joint53-bit-projection"
branch_commit="499af6739bf946cc8ae814990c901d0a8fd5059b"
branch_target=prefix+"/receipt.json"
assert (root/branch_target).is_file()
assert sha((packet/"OuterJoint53Bits.lean.txt").read_bytes())=="9dea2ea8bd62cecaebfdb1e65311a2a02b41a6aa961d8ce2abd9b9c45a5c7423"
archive=packet/"original-input.zip"
assert sha(archive.read_bytes())=="f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777"
internal="research/checkpoints/4363-w20-t240/"
with zipfile.ZipFile(archive) as z:
    assert {internal+x for x in ("cdcl-model.json","sat-mapping.json","encoding-receipt.json","cdcl_encoding.py","remaining.cnf")}<=set(z.namelist())
new_rows=[]
for suffix,tag in [("CONTROL_WORKFLOW.original.yml.txt","ORIGINAL"),("CONTROL_WORKFLOW.yml.txt","RELOCATED")]:
    new_rows.append({"id":"REF-4363-BITS-BRANCH-"+tag,"source":prefix+"/"+suffix,"initial_audit_line":5,"initial_reference":branch,"disposition":"historical_branch_identifier","resolved_path":branch_target,"original_commit":branch_commit,"url":"https://github.com/taco-jpg/p196-algorithm/tree/"+branch_commit,"explanation":"The trigger is a historical Git branch identifier, not a filesystem path. The exact completed control branch was read at this commit; the mapped local receipt records its original output. No new control execution."})
new_rows.append({"id":"REF-4363-BITS-DRAFT-RELOCATION","source":prefix+"/CONTROL_WORKFLOW.original.yml.txt","initial_audit_line":47,"initial_reference":prefix+"/OuterJoint53Bits.lean","disposition":"historical_path_with_canonical_copy","resolved_path":prefix+"/OuterJoint53Bits.lean.txt","original_commit":"3942050c3b0b72efa78a8a9223b3295b51be48cf","source_sha256":"9dea2ea8bd62cecaebfdb1e65311a2a02b41a6aa961d8ce2abd9b9c45a5c7423","explanation":"The exact historical draft bytes are retained with the excluded Lean-text extension; the original artifact workflow remains byte-for-byte preserved. The separately accepted canonical Lean source is not this draft."})
new_rows.append({"id":"REF-4363-BITS-ARCHIVE-PREFIX","source":prefix+"/emit_joint53_bits.original.py.txt","initial_audit_line":18,"initial_reference":internal,"disposition":"verified_archive_directory","resolved_path":str(archive),"archive_sha256":"f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777","explanation":"This is a ZIP-internal member prefix, not a checkout directory. The exact retained archive was SHA256 checked and all five required members verified present under the literal prefix. The old emitter bytes remain unchanged."})
assert len({x["id"] for x in dispositions["references"]+new_rows})==len(dispositions["references"])+4
dispositions["references"].extend(new_rows)
dp.write_text(json.dumps(dispositions,indent=2)+"\n")
record={"status":"ORIGINAL_INTEGRATION_PASS_EXACT_COMPLETE_SOURCE_MAP_REBOUND_MAINTENANCE_PENDING","previous_run":51624764093,"previous_job":159569192583,"artifact_id":17783214571,"artifact_zip_sha256":"abc08dd9d5b7de390ea2f193d80b617e707fffb36bc0ffe7362bd48b7bb5b4ec","original_integration_source_commit":r["source_commit"],"original_integration_source_commit_remote_status":"Not present through API after failed unpushed job; complete source map and registry independently rebound without rewriting receipt.","original_integration_base":r["base"],"current_graft_commit":os.popen("git rev-parse HEAD").read().strip(),"receipt_sha256":sha(raw),"ledger_sha256":sha(ledger_raw),"source_tree_sha256":r["source_tree_sha256"],"source_module_count":len(modules),"original_new_module_keys_reused":3,"original_new_fresh_replays":0,"original_endpoint_audits":6,"new_lean_build_calls":0,"new_replay_calls":0,"new_axiom_audit_calls":0,"new_producer_calls":0,"accepted_keys":expected,"reference_disposition_ids":[x["id"] for x in new_rows]}
(checkpoint/"INTEGRATION_RECOVERY.json").write_text(json.dumps(record,indent=2)+"\n")
print(json.dumps(record,sort_keys=True))
