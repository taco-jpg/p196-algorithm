#!/usr/bin/env python3
"""Repackage an already verified runtime ZIP without executing tools or proofs."""
import argparse
import hashlib
import json
import os
import tempfile
import zipfile
from pathlib import Path

def digest(path):
    h=hashlib.sha256()
    with path.open("rb") as f:
        for b in iter(lambda:f.read(1024*1024),b""):h.update(b)
    return h.hexdigest()

def save(path,value):
    data=(json.dumps(value,indent=2,sort_keys=True)+"\n").encode()
    fd,name=tempfile.mkstemp(dir=path.parent,prefix=path.name+".")
    with os.fdopen(fd,"wb") as f:f.write(data);f.flush();os.fsync(f.fileno())
    os.replace(name,path)

def main():
    p=argparse.ArgumentParser()
    p.add_argument("--source",type=Path,required=True)
    p.add_argument("--control",type=Path,required=True)
    p.add_argument("--output",type=Path,required=True)
    a=p.parse_args()
    out=a.output.resolve();out.mkdir(parents=True,exist_ok=True)
    assert not (out/"parts_manifest.json").exists()
    control=json.loads(a.control.read_text())
    original=control["source_artifact"]
    status={"status":"INCOMPLETE","tool_builds":0,"p196_compilations":0,"p196_replays":0}
    save(out/"parts_receipt.json",status)
    try:
        assert a.source.stat().st_size==original["bytes"]
        assert digest(a.source)==original["sha256"]
        with zipfile.ZipFile(a.source) as z:
            assert z.testzip() is None
            assert len(z.namelist())==len(set(z.namelist()))
            receipt=json.loads(z.read("export_receipt.json"))
            manifest=z.read("runtime_manifest.json")
            assert receipt["status"]=="PASS_TOOL_EXPORT"
            assert receipt["lean_sha256"]==control["lean_sha256"]
            assert receipt["checker_sha256"]==control["checker_sha256"]
            assert receipt["p196_compilations"]==receipt["p196_replays"]==0
            assert hashlib.sha256(manifest).hexdigest()==control["runtime_manifest_sha256"]
            assert receipt["manifest_sha256"]==control["runtime_manifest_sha256"]
            assert receipt["bundle_sha256"]==control["runtime_bundle_sha256"]
        parts=[];offset=0
        with a.source.open("rb") as source:
            index=0
            while True:
                block=source.read(control["part_bytes"])
                if not block:break
                path=out/("part%02d.bin"%index)
                with path.open("xb") as f:
                    f.write(block);f.flush();os.fsync(f.fileno())
                h=hashlib.sha256(block).hexdigest()
                assert path.stat().st_size==len(block) and digest(path)==h
                parts.append({"name":path.name,"index":index,"offset":offset,
                    "bytes":len(block),"sha256":h})
                offset+=len(block);index+=1
        assert offset==original["bytes"] and len(parts)==control["part_count"]
        joined=hashlib.sha256()
        for part in parts:
            with (out/part["name"]).open("rb") as f:
                for b in iter(lambda:f.read(1024*1024),b""):joined.update(b)
        assert joined.hexdigest()==original["sha256"]
        manifest={"schema":"p196-runtime-exact-byte-parts-v1",
            "source_artifact":original,"parts":parts,
            "reassembled_name":"P196_Lean4.19_Checker_e11f_Runtime.zip",
            "runtime_manifest_sha256":control["runtime_manifest_sha256"],
            "runtime_bundle_sha256":control["runtime_bundle_sha256"],
            "lean_sha256":control["lean_sha256"],"checker_sha256":control["checker_sha256"],
            "tool_builds":0,"p196_compilations":0,"p196_replays":0}
        save(out/"parts_manifest.json",manifest)
        status.update({"status":"PASS_EXACT_BYTE_PARTS","part_count":len(parts),
            "source_sha256":original["sha256"],
            "manifest_sha256":digest(out/"parts_manifest.json")})
        save(out/"parts_receipt.json",status)
        print("BEGIN_RUNTIME_PARTS_MANIFEST")
        print((out/"parts_manifest.json").read_text(),end="")
        print("END_RUNTIME_PARTS_MANIFEST")
        print("BEGIN_RUNTIME_PARTS_RECEIPT")
        print((out/"parts_receipt.json").read_text(),end="")
        print("END_RUNTIME_PARTS_RECEIPT")
    except BaseException as error:
        status.update({"status":"FAILED","error_type":type(error).__name__,"error":str(error)})
        save(out/"parts_receipt.json",status)
        raise

if __name__=="__main__":main()
