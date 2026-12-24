"""Preserve the failed Gate10 receipt; no Lean execution or mathematical search."""
import hashlib,json,sys
from pathlib import Path
root=Path("/workspace/scratch/e764f03360d4/research/direct196_overflow_e764/evidence/55c5a7a1")
given=json.load(sys.stdin)
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
archive=root/"Direct196Overflow_55c5a7a1_full.zip"
report_file=root/"extracted/direct196-e764-verification.json"
ab=archive.read_bytes(); rb=report_file.read_bytes(); r=json.loads(rb)
assert len(ab)==287740 and sha(ab)=="e7bb26ae5a9972d3665b00d9d4738b94caf4b7672fd4553038b7923891f8a41d"
assert len(rb)==769016 and sha(rb)=="9742acadf6799002d0a085604ae408c1cda5954eb76225b99ea1b80287dd4dba"
assert r["source_commit"]=="55c5a7a16bc6023af9dd2dea64cf3815efee7def"
assert r["base"]=="48aaf16d3595e5cc262c6d53e906f4fd78814932"
assert r["status"]=="failed" and r["errors"]==["lake build failed"]
assert r["phases"]["rules"]["status"]=="passed"
assert r["phases"]["build"]["status"]=="failed" and r["phases"]["build"]["returncode"]==1
assert "kernel_replay" not in r["phases"] and "axioms" not in r["phases"]
assert len(r["source_modules_sha256"])==6540
reg=given["registry"]; regraw=reg["content"].encode(); assert blob(regraw)==reg["blob"]
p=json.loads(regraw)["Direct196Overflow"]
assert len(p["modules"])==73 and len(p["endpoints"])==120
assert sorted(p["modules"])==sorted(r["requested_build_modules"])
assert r["requested_audit_projects"]==["Direct196Overflow"]
checked={}
for name,item in given["lean_sources"].items():
    raw=item["content"].encode()
    assert sha(raw)==r["source_modules_sha256"][name],name
    assert blob(raw)==item["blob"],name
    checked[name]={"git_blob":item["blob"],"bytes":len(raw),"sha256":sha(raw)}
assert len(checked)==7
support={}
for path,item in given["support"].items():
    raw=item["content"].encode(); assert blob(raw)==item["blob"],path
    support[path]={"git_blob":item["blob"],"bytes":len(raw),"sha256":sha(raw)}
assert support["tools/verify.py"]["sha256"]==r["verification_script_sha256"]
assert support["tools/lean_source.py"]["sha256"]==r["verification_support_sha256"]["lean_source.py"]
assert given["support"]["lean/lean-toolchain"]["content"].strip()==r["toolchain"]
fp=sha(json.dumps({"modules":r["source_modules_sha256"],"registry":r["registry_sha256"],"toolchain":r["toolchain"]},sort_keys=True).encode())
assert fp==r["source_tree_sha256"]
receipt={"schema":"direct196-original-artifact-recovery-v2","status":"FAILED_UNACCEPTED",
 "source_commit":r["source_commit"],"baseline":r["base"],"run_id":51571900381,"job_id":159392380585,
 "artifact_id":17762916079,"artifact_digest_verified":True,
 "original_archive":{"file":archive.name,"bytes":len(ab),"sha256":sha(ab)},
 "original_report":{"file":report_file.name,"bytes":len(rb),"sha256":sha(rb)},
 "requested_modules":73,"requested_endpoints":120,"source_manifest_entries":6540,
 "source_tree_sha256_reconstructed":fp,"registry_git_blob":reg["blob"],
 "registry_sha256_reported":r["registry_sha256"],"selected_source_bytes_verified":checked,
 "support_bytes_verified":support,"toolchain":r["toolchain"],"compiler_version_reported":r["compiler_version"],
 "reported_phase_status":{"rules":"passed","build":"failed"},"official_kernel_replay":"not_reached",
 "standalone_endpoint_audit":"not_reached","binary_replay_key_recomputation":False,
 "new_build_or_replay":False,"limitations":[
 "Successful individual compilation in this failed gate does not constitute acceptance.",
 "Seven changed Lean source byte hashes were independently checked; the other source files were not independently rehashed.",
 "The embedded complete source map and registry hash reconstruct the original fingerprint; the whole merged registry was not independently reconstructed.",
 "No Lean build, replay, trajectory computation or inverse search was performed."]}
out=root/"Direct196Overflow_55c5a7a1_receipt.json"; data=(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode()
if out.exists():assert out.read_bytes()==data
else:out.write_bytes(data)
print(json.dumps({"receipt":str(out),"bytes":len(data),"sha256":sha(data),"git_blob":blob(data),"selected_sources_checked":len(checked),"status":receipt["status"]}))
