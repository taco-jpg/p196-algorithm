#!/usr/bin/env python3
"""Publish one audit-only continuation and its original-stage provenance by a scoped nonforce push."""
import base64, hashlib, json, os, pathlib, re, subprocess, tarfile
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
SOURCE=os.environ["GITHUB_SHA"]
REPO="taco-jpg/p196-algorithm"
BRANCH="ci/serotine94-c382-future-sixth-native"
PREFIX="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c422-EightSeven-audit-only"
TOKEN=os.environ["GH_TOKEN"]
SINGLE_BLOB_BYTES=8*1024**2
CHUNK_BYTES=4*1024**2

def require(ok,message):
    if not ok:raise RuntimeError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob "+str(len(data)).encode("ascii")+b"\0"+data).hexdigest()

def save_json(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+".tmp")
    tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    os.replace(tmp,path)

def store_blob(path,data):
    require(path.startswith(PREFIX+"/run-") and "\\" not in path and
      all(x not in ("",".","..") for x in path.split("/")),"Exact evidence path")
    dest=ROOT/path
    require(not dest.exists() and not dest.is_symlink(),"Evidence destination already exists")
    require(dest.resolve().is_relative_to((ROOT/PREFIX).resolve()),"Evidence write escaped prefix")
    dest.parent.mkdir(parents=True,exist_ok=True)
    dest.write_bytes(data)
    require(dest.read_bytes()==data,"Exact evidence write")
    return git_blob(data)

def git(args, *, authenticated=False):
    env = dict(os.environ)
    if authenticated:
        auth = base64.b64encode(("x-access-token:" + TOKEN).encode()).decode()
        env.update(GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                   GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + auth)
    result = subprocess.run(["git", *args], cwd=ROOT, env=env, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=240)
    require(result.returncode == 0, "Git command failed: " + args[0] + ": " + result.stderr[:1500])
    return result.stdout.strip()

def publish_file(entries,path,data):
    """Retain exact bytes, splitting only the transport if one blob is too large."""
    require(path.startswith(PREFIX+"/run-") and ".." not in path.split("/"),"Evidence path escaped its run directory")
    record={"path":path,"bytes":len(data),"sha256":sha(data)}
    if len(data)<=SINGLE_BLOB_BYTES:
        object_sha=store_blob(path,data)
        entries.append({"path":path,"mode":"100644","type":"blob","sha":object_sha})
        record.update(storage="single_blob",blob_sha=object_sha)
        return record
    parts=[]
    for index,offset in enumerate(range(0,len(data),CHUNK_BYTES)):
        payload=data[offset:offset+CHUNK_BYTES]
        part_path=path+".part-"+str(index).zfill(4)
        object_sha=store_blob(part_path,payload)
        entries.append({"path":part_path,"mode":"100644","type":"blob","sha":object_sha})
        parts.append({"index":index,"offset":offset,"path":part_path,"blob_sha":object_sha,
                      "bytes":len(payload),"sha256":sha(payload)})
    descriptor={"schema":"p196-exact-file-chunks-v1","reconstructed_path":path,
                "bytes":len(data),"sha256":sha(data),"parts":parts,
                "reconstruction":"Concatenate parts in index order; verify each part and the complete byte count/SHA256 before use."}
    descriptor_data=(json.dumps(descriptor,indent=2,sort_keys=True)+"\n").encode()
    descriptor_path=path+".parts.json";descriptor_sha=store_blob(descriptor_path,descriptor_data)
    entries.append({"path":descriptor_path,"mode":"100644","type":"blob","sha":descriptor_sha})
    record.update(storage="concatenated_chunks",blob_sha=None,parts=parts,
                  parts_manifest_path=descriptor_path,parts_manifest_blob_sha=descriptor_sha,
                  parts_manifest_sha256=sha(descriptor_data))
    return record

def main():
    require(os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_REF_NAME"]==BRANCH,"Finite ref mismatch")
    require(os.environ["GITHUB_EVENT_NAME"]=="push","Finite push event required")
    require(re.fullmatch(r"[0-9a-f]{40}",SOURCE) is not None,"Invalid source commit")
    require(git(["rev-parse","HEAD"])==SOURCE,"Checkout moved after proof attempt")
    raw=(HERE/"gate_manifest.json").read_bytes()
    require(sha(raw)==os.environ["P196_EXPECTED_MANIFEST_SHA256"],"Pinned manifest changed")
    manifest=json.loads(raw)
    require(manifest["schema"]=="P196_C422_EIGHTSEVEN_AUDIT_ONLY_V1","Exact EightSeven audit-only continuation manifest")
    require(manifest["finite_branch"]==BRANCH,"Manifest finite ref mismatch")
    require(manifest["evidence_prefix"]==PREFIX,"Exact new evidence prefix")
    for row in manifest["files"]:
        path=ROOT/row["path"]
        require(path.is_file() and not path.is_symlink(),"Pinned input missing: "+row["path"])
        data=path.read_bytes()
        require(len(data)==row["bytes"] and sha(data)==row["sha256"],"Pinned input changed: "+row["path"])
        require(git_blob(data)==row["blob"],"Pinned Git blob changed: "+row["path"])
    require(OUT.is_dir(),"Actual evidence directory missing")
    require(git(["ls-remote","origin","refs/heads/"+BRANCH],authenticated=True).split()[0]==SOURCE,
      "Finite branch advanced; no ref mutation")
    run_id=os.environ["GITHUB_RUN_ID"];attempt=os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdigit() and attempt.isdigit(),"Invalid workflow evidence identity")
    destination=PREFIX+"/run-"+run_id+"-"+attempt
    require(not (ROOT/destination).exists(),"Evidence destination already exists")
    paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())
    require(paths,"No actual evidence to preserve")
    inventory={str(p.relative_to(OUT)):{"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
      for p in paths if p.name!="SHA256SUMS.json"}
    save_json(OUT/"SHA256SUMS.json",inventory)
    paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())
    archive=pathlib.Path(os.environ["RUNNER_TEMP"])/("r94-c322-evidence-"+run_id+"-"+attempt+".tar.gz")
    with tarfile.open(archive,"w:gz") as handle:
        for path in paths:handle.add(path,arcname=str(path.relative_to(OUT)),recursive=False)
    archive_data=archive.read_bytes()
    require(len(archive_data)<95_000_000,"Evidence archive exceeds the finite archive budget")
    entries=[]
    archive_record=publish_file(entries,destination+"/actual-evidence.tar.gz",archive_data)
    save_json(OUT/"persistence-carrier.json",{"status":"ARCHIVE_BYTES_PRESERVED",
      "source_commit":SOURCE,**archive_record})
    readable={}
    for path in sorted(OUT.iterdir()):
        if path.is_file() and not path.is_symlink() and path.suffix in {".json",".log",".lean",".txt"}:
            data=path.read_bytes();data.decode("utf-8")
            readable[path.name]=publish_file(entries,destination+"/"+path.name,data)
    for name in ["gate_manifest.json","dependency-carriers.json","target-registry.json","run_gate.py","persist.py","source-context.json"]:
        data=(HERE/name).read_bytes()
        readable["controls/"+name]=publish_file(entries,destination+"/controls/"+name,data)
    acceptance_path=OUT/"acceptance.json"
    acceptance=json.loads(acceptance_path.read_bytes()) if acceptance_path.is_file() else None
    summary={"schema":"p196-r94-actual-evidence-publication-v1","status":"EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH",
      "source_commit":SOURCE,"branch":BRANCH,"run_id":int(run_id),"attempt":int(attempt),
      "archive":archive_record,"readable_files":readable,"mathematical_acceptance":acceptance,
      "core_supplemental_audit_completion":None,
      "mathematical_status":"passed" if acceptance and acceptance.get("status")=="passed" else "incomplete_or_failed",
      "scope":"Actual evidence only. No proof, dependency compilation, or kernel replay is executed by publication.",
      "catalog_metadata":"Separate metadata-only updates may follow; preserved mathematical acceptance must be reused.",
      "p196":"UNRESOLVED"}
    summary_data=(json.dumps(summary,indent=2,sort_keys=True)+"\n").encode()
    publication_path=destination+"/PUBLICATION.json"
    publication_sha=store_blob(publication_path,summary_data)
    entries.append({"path":publication_path,"mode":"100644","type":"blob","sha":publication_sha})
    require(len({e["path"] for e in entries})==len(entries),"Duplicate evidence destination")
    require(all(e["path"].startswith(destination+"/") for e in entries),"Evidence path escape")
    require(git(["ls-remote","origin","refs/heads/"+BRANCH],authenticated=True).split()[0]==SOURCE,
      "Finite branch advanced before commit; no ref mutation")
    git(["add","--sparse","--",destination])
    changed=git(["diff","--cached","--name-status",SOURCE]).splitlines()
    require(changed and all(line.startswith("A\t"+destination+"/") for line in changed),"Add-only evidence scope")
    require({line[2:] for line in changed}=={e["path"] for e in entries},"Complete exact evidence additions")
    git(["-c","user.name=P196 evidence preservation","-c","user.email=actions@users.noreply.github.com",
      "commit","-m","Preserve C357 GSeven9 actual evidence without proof reruns [skip ci]"])
    published=git(["rev-parse","HEAD"])
    require(git(["rev-list","--parents","-n","1",published]).split()==[published,SOURCE],"Evidence exact sole parent")
    tree=git(["ls-tree","-r","--full-tree",published,"--",destination]).splitlines()
    actual=[]
    for line in tree:
        meta,path=line.split("\t",1)
        mode,kind,oid=meta.split()
        require(mode=="100644" and kind=="blob","Only ordinary evidence blobs")
        actual.append((path,oid))
    require(sorted(actual)==sorted((e["path"],e["sha"]) for e in entries),"Complete published blob identities")
    git(["push","origin","HEAD:refs/heads/"+BRANCH],authenticated=True)
    require(git(["ls-remote","origin","refs/heads/"+BRANCH],authenticated=True).split()[0]==published,"Evidence ref readback")
    result={"status":"EVIDENCE_PUBLISHED_ON_EXISTING_FINITE_BRANCH","source_commit":SOURCE,
      "evidence_commit":published,"branch":BRANCH,"path":destination,"additions":len(changed),
      "modifications":0,"deletions":0,"archive_sha256":sha(archive_data),"archive_bytes":len(archive_data),
      "mathematical_status":summary["mathematical_status"],"new_proof_processes":0,
      "new_original_log_calls":0,"p196":"UNRESOLVED"}
    save_json(OUT/"persistence-result.json",result)
    print(json.dumps(result),flush=True)

if __name__=="__main__":
    main()
