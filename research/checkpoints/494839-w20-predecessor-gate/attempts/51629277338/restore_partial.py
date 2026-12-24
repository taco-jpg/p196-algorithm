#!/usr/bin/env python3
"""Reassemble and unpack the exact unaccepted partial ZIP; never install a cache."""
import argparse, hashlib, io, json, os, pathlib, stat, zipfile
def digest(raw): return hashlib.sha256(raw).hexdigest()
parser=argparse.ArgumentParser()
parser.add_argument("--output", required=True)
args=parser.parse_args()
here=pathlib.Path(__file__).resolve().parent
record=json.loads((here/"PARTS.json").read_text())
assert record["status"]=="UNACCEPTED_PARTIAL_CANONICAL_OUTPUTS"
assert record["artifact_id"]==17785707199
assert record["zip_sha256"]=="82e2348d8896894a62f4b569c19313110954f31789c4a2ce5ba282821eb1c0ef"
chunks=[]
for index,p in enumerate(record["parts"]):
    assert p["index"]==index and p["path"]=="partial.zip.part"+str(index).zfill(3)
    f=here/p["path"]
    assert f.is_file() and not f.is_symlink()
    raw=f.read_bytes()
    assert len(raw)==p["bytes"] and digest(raw)==p["sha256"]
    chunks.append(raw)
raw=b"".join(chunks)
assert len(raw)==record["zip_bytes"]==11650962 and digest(raw)==record["zip_sha256"]
output=pathlib.Path(args.output)
assert output.is_absolute() and not output.exists()
for parent in output.parents:
    assert not parent.is_symlink()
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    entries=z.infolist()
    assert len(entries)==108 and len({e.filename.casefold() for e in entries})==108
    for e in entries:
        name=pathlib.PurePosixPath(e.filename)
        assert not name.is_absolute() and ".." not in name.parts and "\\" not in e.filename
        assert not e.is_dir() and not stat.S_ISLNK(e.external_attr >> 16)
    output.mkdir(parents=True)
    for e in entries:
        dest=output.joinpath(*pathlib.PurePosixPath(e.filename).parts)
        dest.parent.mkdir(parents=True,exist_ok=True)
        with dest.open("xb") as f: f.write(z.read(e))
print(json.dumps({"status":"UNACCEPTED_PARTIAL_ZIP_REASSEMBLED","artifact_id":17785707199,
 "source_commit":record["source_commit"],"zip_sha256":record["zip_sha256"],
 "members":108,"directory":str(output),"cache_installed":False,"ledger_modified":False}))
