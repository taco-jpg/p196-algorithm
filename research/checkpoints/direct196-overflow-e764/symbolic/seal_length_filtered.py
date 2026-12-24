#!/usr/bin/env python3
"""Seal saved inputs, outputs, partial cursors and exact executed sources."""
import argparse, hashlib, json, os, zipfile
from pathlib import Path

def sha(data):
    return hashlib.sha256(data).hexdigest()

def record(path, data):
    return dict(path=path, bytes=len(data), sha256=sha(data),
        git_blob=hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest())

def main():
    here=Path(__file__).resolve().parent
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--directory",required=True,type=Path)
    p.add_argument("--out",required=True,type=Path)
    p.add_argument("--repo-root",type=Path,default=here.parents[3])
    p.add_argument("--workflow",default=".github/workflows/direct196-length-filter-e764.yml")
    a=p.parse_args()
    if a.out.exists():
        raise SystemExit("Archive exists; do not overwrite saved evidence")
    if a.out.resolve().is_relative_to(a.directory.resolve()):
        raise SystemExit("Archive output must be outside the evidence directory")
    a.directory.mkdir(parents=True,exist_ok=True)
    paths=[here/n for n in ("prepare_length_filtered.py","continue_length_filtered.py",
        "seal_length_filtered.py","longcompatible_nfa.py","nfa_quotient.py","length_filter_contract.md")]
    paths += [a.repo_root/"lean/P196/Direct196Overflow"/(n+".lean")
        for n in ("RegularInverse","RegularQuotient","RegularLengthFilter")]
    paths.append(a.repo_root/a.workflow)
    sources=[]
    for path in paths:
        data=path.read_bytes()
        relative=path.resolve().relative_to(a.repo_root.resolve())
        dest=a.directory/"SOURCE"/relative
        dest.parent.mkdir(parents=True,exist_ok=True)
        dest.write_bytes(data)
        sources.append(record(relative.as_posix(),data))
    files=[record(p.relative_to(a.directory).as_posix(),p.read_bytes())
        for p in sorted(a.directory.rglob("*")) if p.is_file() and p != a.directory/"MANIFEST.json"]
    statuses={}
    for f in ("A","B"):
        p=a.directory/f/"STATUS.json"
        statuses[f]=json.loads(p.read_text()) if p.exists() else dict(
            status="NO_COMPLETED_STATUS_RECEIPT",
            scope="Inspect preserved files and job log; no result inferred.")
    manifest=dict(status="COMPUTATIONAL_EVIDENCE_ONLY",checkout=os.environ.get("GITHUB_SHA"),
        operation="Filter saved depth8 languages; only new layers9..14",
        source_files=sources,files=files,family_statuses=statuses,
        formal_scope="Generic Lean sources are archived; numeric DFA instances and ordinary ancestry are not certified.")
    raw=(json.dumps(manifest,indent=2)+"\n").encode()
    (a.directory/"MANIFEST.json").write_bytes(raw)
    a.out.parent.mkdir(parents=True,exist_ok=True)
    with zipfile.ZipFile(a.out,"w",compression=zipfile.ZIP_DEFLATED) as z:
        for p in sorted(a.directory.rglob("*")):
            if p.is_file():
                info=zipfile.ZipInfo(p.relative_to(a.directory).as_posix(),(2020,1,1,0,0,0))
                info.compress_type=zipfile.ZIP_DEFLATED
                info.external_attr=0o100644<<16
                z.writestr(info,p.read_bytes())
    packed=a.out.read_bytes()
    print(json.dumps(dict(archive=str(a.out),bytes=len(packed),sha256=sha(packed),
        manifest_sha256=sha(raw),statuses={f:r["status"] for f,r in statuses.items()},
        source_commit=os.environ.get("GITHUB_SHA"))))

if __name__=="__main__":
    main()
