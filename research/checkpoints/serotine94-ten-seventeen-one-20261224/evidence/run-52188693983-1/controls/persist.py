#!/usr/bin/env python3
"""Publish actual gate evidence on its existing finite ref, never rerun mathematics."""
import base64, hashlib, json, os, pathlib, re, subprocess, tarfile, urllib.error, urllib.parse, urllib.request

REPO="taco-jpg/p196-algorithm"
BRANCH="research/serotine94-ten-seventeen-one-verify-20261224"
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
SOURCE=os.environ["GITHUB_SHA"]
PREFIX="research/checkpoints/serotine94-ten-seventeen-one-20261224/evidence"
SINGLE_BLOB_BYTES=8*1024**2
CHUNK_BYTES=4*1024**2
def require(ok,message):
    if not ok: raise RuntimeError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def save(path,value):
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_name(path.name+".tmp")
    tmp.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
    os.replace(tmp,path)
class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self,request,fp,code,msg,headers,newurl): return None
def api(method,path,payload=None):
    require(path.startswith("/repos/"+REPO+"/git/"),"Unexpected API scope")
    headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github+json",
             "X-GitHub-Api-Version":"2022-11-28","Content-Type":"application/json"}
    data=None if payload is None else json.dumps(payload,separators=(",",":")).encode()
    request=urllib.request.Request("https://api.github.com"+path,data=data,headers=headers,method=method)
    try:
        with urllib.request.build_opener(NoRedirect()).open(request,timeout=60) as response:
            raw=response.read(2*1024**2+1)
            require(len(raw)<=2*1024**2,"Oversized GitHub metadata response")
            return json.loads(raw)
    except urllib.error.HTTPError as exc:
        body_bytes=exc.read(4096)
        body=body_bytes.decode("utf-8",errors="replace")
        token=os.environ.get("GH_TOKEN","")
        if token: body=body.replace(token,"[REDACTED_TOKEN]")
        # Response body only; authentication/request/response headers are never logged.
        raise RuntimeError("GitHub "+method+" failed with HTTP "+str(exc.code)+" at "+path+
          "; response_body_first_"+str(len(body_bytes))+"_bytes="+json.dumps(body,ensure_ascii=False)) from None
    except urllib.error.URLError:
        raise RuntimeError("GitHub "+method+" transport failed at "+path) from None
def ref_sha():
    result=api("GET","/repos/"+REPO+"/git/ref/heads/"+urllib.parse.quote(BRANCH,safe="/"))
    require(result["ref"]=="refs/heads/"+BRANCH and result["object"]["type"]=="commit","Unexpected finite ref")
    return result["object"]["sha"]
def blob(data):
    require(len(data)<=SINGLE_BLOB_BYTES,"Git blob exceeds the bounded transport part size")
    result=api("POST","/repos/"+REPO+"/git/blobs",{"content":base64.b64encode(data).decode("ascii"),"encoding":"base64"})
    require(re.fullmatch(r"[0-9a-f]{40}",result["sha"]) is not None,"Missing created blob identity")
    return result["sha"]
def publish_file(entries,path,data):
    """Retain exact bytes, splitting only the transport if one blob is too large."""
    require(path.startswith(PREFIX+"/run-") and ".." not in path.split("/"),"Evidence path escaped its run directory")
    record={"path":path,"bytes":len(data),"sha256":sha(data)}
    if len(data)<=SINGLE_BLOB_BYTES:
        object_sha=blob(data)
        entries.append({"path":path,"mode":"100644","type":"blob","sha":object_sha})
        record.update(storage="single_blob",blob_sha=object_sha)
        return record
    parts=[]
    for index,offset in enumerate(range(0,len(data),CHUNK_BYTES)):
        payload=data[offset:offset+CHUNK_BYTES]
        part_path=path+".part-"+str(index).zfill(4)
        object_sha=blob(payload)
        entries.append({"path":part_path,"mode":"100644","type":"blob","sha":object_sha})
        parts.append({"index":index,"offset":offset,"path":part_path,"blob_sha":object_sha,
                      "bytes":len(payload),"sha256":sha(payload)})
    descriptor={"schema":"p196-exact-file-chunks-v1","reconstructed_path":path,
                "bytes":len(data),"sha256":sha(data),"parts":parts,
                "reconstruction":"Concatenate parts in index order; verify each part and the complete byte count/SHA256 before use."}
    descriptor_data=(json.dumps(descriptor,indent=2,sort_keys=True)+"\n").encode()
    descriptor_path=path+".parts.json";descriptor_sha=blob(descriptor_data)
    entries.append({"path":descriptor_path,"mode":"100644","type":"blob","sha":descriptor_sha})
    record.update(storage="concatenated_chunks",blob_sha=None,parts=parts,
                  parts_manifest_path=descriptor_path,parts_manifest_blob_sha=descriptor_sha,
                  parts_manifest_sha256=sha(descriptor_data))
    return record

def main():
    require(os.environ["GITHUB_REPOSITORY"]==REPO and os.environ["GITHUB_REF_NAME"]==BRANCH,"Finite ref mismatch")
    require(re.fullmatch(r"[0-9a-f]{40}",SOURCE) is not None,"Invalid source commit")
    require(subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==SOURCE,"Checkout moved after proof attempt")
    raw=(HERE/"gate_manifest.json").read_bytes()
    require(sha(raw)==os.environ["P196_EXPECTED_MANIFEST_SHA256"],"Pinned manifest changed")
    manifest=json.loads(raw);require(manifest["finite_branch"]==BRANCH,"Manifest finite ref mismatch")
    for row in manifest["files"]:
        path=ROOT/row["path"]
        require(path.is_file() and not path.is_symlink(),"Pinned input missing: "+row["path"])
        data=path.read_bytes()
        require(len(data)==row["bytes"] and sha(data)==row["sha256"],"Pinned input changed: "+row["path"])
    require(OUT.is_dir(),"Actual evidence directory missing")
    require(ref_sha()==SOURCE,"Finite branch advanced; preserving local evidence without updating any ref")
    run_id=os.environ["GITHUB_RUN_ID"];attempt=os.environ["GITHUB_RUN_ATTEMPT"]
    require(run_id.isdigit() and attempt.isdigit(),"Invalid workflow evidence identity")
    destination=PREFIX+"/run-"+run_id+"-"+attempt
    paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())
    require(paths,"No actual evidence to preserve")
    inventory={str(p.relative_to(OUT)):{"bytes":p.stat().st_size,"sha256":sha(p.read_bytes())}
               for p in paths if p.name!="SHA256SUMS.json"}
    save(OUT/"SHA256SUMS.json",inventory)
    paths=sorted(p for p in OUT.rglob("*") if p.is_file() and not p.is_symlink())
    archive=pathlib.Path(os.environ["RUNNER_TEMP"])/("r94-actual-evidence-"+run_id+"-"+attempt+".tar.gz")
    with tarfile.open(archive,"w:gz") as handle:
        for path in paths: handle.add(path,arcname=str(path.relative_to(OUT)),recursive=False)
    archive_data=archive.read_bytes()
    require(len(archive_data)<95_000_000,"Evidence archive exceeds the finite archive budget")
    entries=[]
    archive_record=publish_file(entries,destination+"/actual-evidence.tar.gz",archive_data)
    carrier={"status":"ARCHIVE_BYTES_PRESERVED","source_commit":SOURCE,**archive_record}
    save(OUT/"persistence-carrier.json",carrier);print(json.dumps(carrier),flush=True)
    readable={}
    # The archive contains every source/object/log. Top-level receipts remain directly readable.
    for path in sorted(OUT.iterdir()):
        if path.is_file() and not path.is_symlink() and path.suffix in {".json",".log",".lean",".txt"}:
            data=path.read_bytes();data.decode("utf-8")
            rel=path.name
            readable[rel]=publish_file(entries,destination+"/"+rel,data)
    for name in ["gate_manifest.json","dependency-carriers.json","ImportedAudit.lean.txt","AncestralImportedAudit.lean.txt","accepted-core-verification.json","run_gate.py","persist.py"]:
        data=(HERE/name).read_bytes()
        readable["controls/"+name]=publish_file(entries,destination+"/controls/"+name,data)
    print(json.dumps({"status":"READABLE_BLOBS_PRESERVED","files":readable}),flush=True)
    acceptance_path=OUT/"acceptance.json"
    acceptance=json.loads(acceptance_path.read_text()) if acceptance_path.is_file() else None
    core_path=OUT/"core-audit-completion.json"
    core_audit=json.loads(core_path.read_text()) if core_path.is_file() else None
    summary={"schema":"p196-r94-actual-evidence-publication-v1","status":"EVIDENCE_PREPARED_FOR_SAME_FINITE_BRANCH",
        "source_commit":SOURCE,"branch":BRANCH,"run_id":int(run_id),"attempt":int(attempt),
        "archive":archive_record,
        "readable_files":readable,"mathematical_acceptance":acceptance,
        "core_supplemental_audit_completion":core_audit,
        "mathematical_status":"passed" if acceptance and acceptance.get("status")=="passed" else "incomplete_or_failed",
        "scope":"Actual evidence only. No proof, dependency compilation, or kernel replay is executed by publication.",
        "catalog_metadata":"Separate metadata-only updates may follow; preserved mathematical acceptance must be reused.",
        "p196":"UNRESOLVED"}
    summary_data=(json.dumps(summary,indent=2,sort_keys=True)+"\n").encode()
    entries.append({"path":destination+"/PUBLICATION.json","mode":"100644","type":"blob","sha":blob(summary_data)})
    require(len({entry["path"] for entry in entries})==len(entries),"Duplicate evidence destination")
    require(all(entry["path"].startswith(destination+"/") for entry in entries),"Evidence write escaped its run directory")
    require(ref_sha()==SOURCE,"Finite branch advanced before commit creation; no ref was changed")
    parent=api("GET","/repos/"+REPO+"/git/commits/"+SOURCE)
    require(parent["sha"]==SOURCE,"Candidate commit identity mismatch")
    tree=api("POST","/repos/"+REPO+"/git/trees",{"base_tree":parent["tree"]["sha"],"tree":entries})
    commit=api("POST","/repos/"+REPO+"/git/commits",{
        "message":"Preserve R94 ancestry and core audit actual evidence [skip ci]",
        "tree":tree["sha"],"parents":[SOURCE],
        "author":{"name":"github-actions[bot]","email":"41898282+github-actions[bot]@users.noreply.github.com"}})
    record={"status":"COMMIT_CREATED_REF_NOT_YET_UPDATED","source_commit":SOURCE,"evidence_commit":commit["sha"],
        "branch":BRANCH,"path":destination,"archive_sha256":sha(archive_data),
        "archive_bytes":len(archive_data),"mathematical_status":summary["mathematical_status"]}
    save(OUT/"persistence-result.json",record)
    print(json.dumps(record),flush=True)
    require(ref_sha()==SOURCE,"Finite branch advanced; immutable evidence commit preserved without ref update")
    updated=api("PATCH","/repos/"+REPO+"/git/refs/heads/"+urllib.parse.quote(BRANCH,safe="/"),
                {"sha":commit["sha"],"force":False})
    require(updated["ref"]=="refs/heads/"+BRANCH and updated["object"]["sha"]==commit["sha"],"Unexpected ref update result")
    record["status"]="PUBLISHED_ON_SAME_FINITE_BRANCH"
    save(OUT/"persistence-result.json",record)
    print(json.dumps(record),flush=True)

if __name__=="__main__":
    try: main()
    except Exception as exc:
        OUT.mkdir(parents=True,exist_ok=True)
        save(OUT/"persistence-failure.json",{"status":"failed","exception":type(exc).__name__,"message":str(exc),
            "source_commit":SOURCE,"branch":BRANCH,"mathematical_rerun_requested":False})
        raise
