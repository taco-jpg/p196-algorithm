"""Exact source and metadata audit of the preserved failed Gate6.
No build, official replay, or ref mutation is performed.
"""
import argparse, hashlib, json, re, zipfile
from pathlib import Path

p=argparse.ArgumentParser(description=__doc__)
p.add_argument("root",type=Path)
p.add_argument("previous",type=Path)
a=p.parse_args()
sha=lambda b:hashlib.sha256(b).hexdigest()
git=lambda b:hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
m=json.loads((a.root/"audit_failed_input.json").read_text())
rp=a.root/"direct196-e764-verification.json"
rpt=json.loads(rp.read_text())
out=a.root/"Direct196Overflow_b9f9ce7f_receipt.json"
r=json.loads(out.read_text())
old=json.loads((a.previous/"Direct196Overflow_41a0613c_receipt.json").read_text())
assert rpt["source_commit"]==m["source_commit"]=="b9f9ce7ffdb86378f3123844bf669ea487f3b69a"
assert rpt["base"]=="48aaf16d3595e5cc262c6d53e906f4fd78814932"
assert rpt["status"]=="failed" and set(rpt["phases"])=={"rules","build"}
assert rpt["phases"]["rules"]["status"]=="passed"
assert rpt["phases"]["build"]["status"]=="failed"
assert rpt["phases"]["build"]["returncode"]!=0
reg=json.loads(m["registry_text"])["Direct196Overflow"]
assert len(reg["modules"])==len(set(reg["modules"]))==42
assert set(reg["modules"])==set(m["sources"])==set(rpt["requested_build_modules"])
assert len(reg["endpoints"])==64
for module,source in m["sources"].items():
    data=source.encode()
    assert sha(data)==rpt["source_modules_sha256"][module]
    assert git(data)==m["source_git_blobs"][module]
    r["matched_pinned_sources"][module]["git_blob"]=git(data)
support={}
for path,source in m["files"].items():
    data=source.encode()
    assert git(data)==m["files_git_blobs"][path]
    support[path]={"bytes":len(data),"sha256":sha(data),"git_blob":git(data)}
for path in ["tools/verify.py","tools/lean_source.py","lean/lean-toolchain",
             ".github/workflows/direct196-e764-research.yml"]:
    assert support[path]==old["pinned_support_inputs"][path]
assert support["tools/verify.py"]["sha256"]==rpt["verification_script_sha256"]
assert support["tools/lean_source.py"]["sha256"]==rpt["verification_support_sha256"]["lean_source.py"]
assert m["files"]["lean/lean-toolchain"].strip()==rpt["toolchain"]
composite=sha(json.dumps({"modules":rpt["source_modules_sha256"],
                         "registry":rpt["registry_sha256"],"toolchain":rpt["toolchain"]},
                        sort_keys=True).encode())
assert composite==rpt["source_tree_sha256"]
run,job,artifact=m["run"],m["job"],m["artifact"]
assert run["head_sha"]==artifact["workflow_run"]["head_sha"]==rpt["source_commit"]
assert run["status"]==job["status"]=="completed"
assert run["conclusion"]==job["conclusion"]=="failure"
assert run["id"]==job["run_id"]==artifact["workflow_run"]["id"]==m["run_id"]
assert job["id"]==m["job_id"] and artifact["id"]==m["artifact_id"]
archive=a.root/"Direct196Overflow_b9f9ce7f_full.zip"
raw=archive.read_bytes()
assert len(raw)==artifact["size_in_bytes"]
assert artifact["digest"]=="sha256:"+sha(raw)
with zipfile.ZipFile(archive) as z:
    assert z.namelist()==[rp.name] and z.read(rp.name)==rp.read_bytes()
assert "INTERNAL PANIC: out of memory" in m["log"]
for module,line in [("ZeroGapA","17:58"),("ZeroGapA","21:68"),
                    ("ZeroGapB","25:53"),("ZeroGapB","30:47")]:
    assert f"{module}.lean:{line}: unsolved goals" in m["log"]
part=sha(bytes.fromhex(sha(m["files"]["lean/lean-toolchain"].encode())))
restore=re.findall(r"Cache restored from key:\s*(\S+)",m["log"])[-1]
save=re.findall(r"Cache saved with key:\s*(\S+)",m["log"])[-1]
cache_run=json.loads((a.root/"restored_cache_run51556506455.json").read_text())
assert cache_run["id"]==51556506455
assert cache_run["head_sha"]=="03e9672dab81b6b96ac915f581808584516de6e3"
assert restore==f"lake-{part}-{cache_run['head_sha']}-{cache_run['id']}-1"
assert save==f"direct196-e764-{part}-{rpt['source_commit']}-{m['run_id']}-1"
assert (a.root/"workflow_job159355571627.log").read_text()==m["log"]
r["schema"]="direct196-failure-evidence-v2"
r["original_zip_unchanged"]=True
r["original_artifact_members"]=[rp.name]
r["source_tree_composite_reconstructed"]=True
r["source_manifest_entries"]=len(rpt["source_modules_sha256"])
r["pinned_support_inputs"]=support
r["verification_scope"]="Failed changed-file research gate; no new group acceptance or main-gate claim."
r["run_metadata"]={k:run[k] for k in ["id","head_sha","head_branch","status","conclusion",
                                    "run_attempt","created_at","updated_at"]}
r["artifact_metadata"]={k:artifact[k] for k in ["id","name","size_in_bytes","digest",
                                              "created_at","expires_at"]}
r["report_errors"]=rpt["errors"]
r["source_tree_sha256"]=rpt["source_tree_sha256"]
r["dependency_cache_metadata"]={
    "toolchain_cache_hash_component":part,"restored_cache_key":restore,
    "saved_cache_key":save,
    "restored_cache_run_metadata":{k:cache_run[k] for k in
        ["id","head_sha","head_branch","status","conclusion","path"]},
    "scope":"The workflow saved its dependency/build cache even though the gate failed. This is not official kernel acceptance.",
    "binary_key_recomputation":False}
r["requested_endpoints_sha256"]=sha(json.dumps(reg["endpoints"]).encode())
r["requested_endpoints_location"]="Exact source commit lean/registry.d/Direct196Overflow.json"
r.pop("requested_endpoints",None)
r["limitations"][-1]=(
    "All42 selected source bytes and Git blobs plus verifier/support/toolchain/workflow inputs were "
    "matched. All repository module hashes remain reported data; their aggregate source-tree "
    "composite was independently reconstructed.")
out.write_text(json.dumps(r,indent=2)+"\n")
print(json.dumps({"receipt":str(out),"bytes":out.stat().st_size,"sha256":sha(out.read_bytes()),
                  "status":r["status"],"modules":42,"requested_endpoints":64,
                  "source_manifest_entries":r["source_manifest_entries"],
                  "official_kernel_replay":"not_reached"},indent=2))
