#!/usr/bin/env python3
"""Preserve the exact first hosted width2 retry artifact; execute no proof tools."""
import argparse, datetime, hashlib, json, os, pathlib, stat, urllib.request, zipfile
BASE = pathlib.Path(__file__).resolve().parent
EXPECTED_SIZE = 10543576
EXPECTED_SHA = "b27a0a72e739f5e7529b8d9362ee8ff37b684cd37f0c1a068d8f1f37c610bae2"
def digest(b): return hashlib.sha256(b).hexdigest()
def save(path, data):
    if path.exists():
        if path.read_bytes() != data: raise RuntimeError("Existing evidence differs: " + str(path))
    else:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f: f.write(data)
def main():
    parser = argparse.ArgumentParser(); parser.add_argument("--url", required=True); args = parser.parse_args()
    archive = BASE / "original-final.zip"
    if archive.exists(): data = archive.read_bytes()
    else:
        with urllib.request.urlopen(args.url, timeout=45) as response: data = response.read(EXPECTED_SIZE + 1)
    if len(data) != EXPECTED_SIZE or digest(data) != EXPECTED_SHA: raise RuntimeError("Artifact digest/size mismatch")
    save(archive, data)
    entries=[]
    with zipfile.ZipFile(archive) as z:
        seen=set()
        for info in z.infolist():
            relative=pathlib.PurePosixPath(info.filename)
            if relative.is_absolute() or ".." in relative.parts or "\\" in info.filename or str(relative) != info.filename.rstrip("/"):
                raise RuntimeError("Unsafe artifact path: " + info.filename)
            if info.filename in seen: raise RuntimeError("Duplicate archive member")
            seen.add(info.filename)
            mode=(info.external_attr >> 16) & 0xffff
            if stat.S_ISLNK(mode): raise RuntimeError("Artifact symlink")
            if info.is_dir(): continue
            if stat.S_IFMT(mode) not in [0,stat.S_IFREG]: raise RuntimeError("Nonregular archive member")
            b=z.read(info)
            save(BASE / "snapshot" / relative, b)
            entries.append({"path":info.filename,"bytes":len(b),"sha256":digest(b)})
    manifest=json.loads((BASE/"snapshot/artifact_manifest.json").read_text())
    actual={x["path"]:x for x in entries}
    if set(actual) != {"artifact_manifest.json"} | {x["snapshot"] for x in manifest["files"]}: raise RuntimeError("Artifact inventory coverage differs")
    for x in manifest["files"]:
        a=actual[x["snapshot"]]
        if a["bytes"]!=x["bytes"] or a["sha256"]!=x["sha256"]: raise RuntimeError("Manifest member binding differs")
    if manifest["source_sha256"] != "a364df36d5624385ee542891e31d23abcf78b92676ac9005672fded40c7ca72d": raise RuntimeError("Source differs")
    if manifest["controller_sha256"] != "11dcd0a991f7dc26100d4d6fb007e53a3225473bdf64d38ec866999131b544f6": raise RuntimeError("Controller differs")
    if str(manifest["github_run_id"]) != "51668827495" or manifest["github_sha"] != "bfc88e9bc9ba9f9ea396ba096595b12a808c6e25": raise RuntimeError("Run/head differs")
    receipt={"schema":"p196-depth2-actual-artifact-intake-v1","status":"EXACT_ARCHIVE_AND_MEMBER_IDENTITIES_VERIFIED_NATIVE_ACCEPTANCE_PENDING_REVIEW","artifact_id":17802227615,"run_id":51668827495,"job_id":159715849823,"head":"bfc88e9bc9ba9f9ea396ba096595b12a808c6e25","archive_sha256":EXPECTED_SHA,"archive_bytes":len(data),"members":entries,"manifest_sha256":digest((BASE/"snapshot/artifact_manifest.json").read_bytes()),"native_processes_launched":0,"graph_queries":0,"proof_credit":0}
    save(BASE/"artifact_intake.json",(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode())
    print(json.dumps({"status":receipt["status"],"archive_sha256":EXPECTED_SHA,"archive_bytes":len(data),"members":len(entries)}))
if __name__=="__main__": main()
