#!/usr/bin/env python3
"""Restore the sixteen original accepted Fifth objects from their verified archive."""
import argparse, hashlib, json, os, zipfile
from pathlib import Path, PurePosixPath

ROOT=Path(__file__).resolve().parents[3]
DIR=ROOT/"reports/research/W20ScalarT240FifthDomains"
ORIGINAL_BLOB="ed302c9ecb0bf6594cbd4d7bfae2e8b2792bde75"
def sha(b): return hashlib.sha256(b).hexdigest()
def git_blob(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def object_key(toolchain,obj,trace):
    h=hashlib.sha256(toolchain.encode());h.update(obj)
    if trace is not None:h.update(trace)
    return h.hexdigest()
def main():
    ap=argparse.ArgumentParser();ap.add_argument("--check-only",action="store_true");a=ap.parse_args()
    archive=DIR/"accepted-objects.zip";receipt_path=DIR/"accepted-objects.json"
    if not archive.exists() or not receipt_path.exists():
        print(json.dumps({"status":"NO_ACCEPTED_ARCHIVE","restored_modules":0}));return
    original=(DIR/"verification.json").read_bytes()
    assert git_blob(original)==ORIGINAL_BLOB,"Original accepted receipt changed"
    old=json.loads(original);expected=old["phases"]["kernel_replay"]["accepted_module_keys"]
    assert old["status"]=="passed" and len(expected)==16
    receipt=json.loads(receipt_path.read_text());raw=archive.read_bytes()
    assert receipt["status"]=="ACCEPTED_OBJECTS" and receipt["module_objects_present"]==16
    assert len(raw)==receipt["bytes"] and sha(raw)==receipt["sha256"]
    toolchain=(ROOT/"lean/lean-toolchain").read_text().strip()
    metadata={"original-verification.json","integration-verification.json","artifact-recovery.json","kernel-replay-ok-selected.json"}
    with zipfile.ZipFile(archive) as z:
        names=z.namelist();assert len(names)==len(set(names))
        mb=z.read("MANIFEST.json");assert sha(mb)==receipt["manifest_sha256"]
        m=json.loads(mb)
        assert m["status"]=="ACCEPTED_OBJECTS" and m["source_commit"]==receipt["source_commit"]
        assert m["toolchain"]==toolchain and m["original_accepted_module_keys"]==expected
        assert set(names)==set(m["files"])|{"MANIFEST.json"}
        payload={};owners={}
        for name,info in m["files"].items():
            p=PurePosixPath(name);assert not p.is_absolute() and ".." not in p.parts
            b=z.read(name);assert len(b)==info["bytes"] and sha(b)==info["sha256"],name
            payload[name]=b
            if name in metadata:continue
            matches=[]
            for module in expected:
                for folder in ["lean/.lake/build/lib/lean","lean/.lake/build/ir"]:
                    stem=folder+"/"+module.replace(".","/")+"."
                    if name.startswith(stem) and "/" not in name[len(stem):]:matches.append(module)
            assert len(matches)==1,name
            owners[name]=matches[0]
        assert payload["original-verification.json"]==original
        selected=json.loads(payload["kernel-replay-ok-selected.json"])
        for module,key in expected.items():
            src=ROOT/"lean"/Path(*module.split(".")).with_suffix(".lean")
            current=sha(src.read_bytes())
            assert current==m["module_source_sha256"][module]==old["source_modules_sha256"][module],module
            stem="lean/.lake/build/lib/lean/"+module.replace(".","/")
            actual=object_key(toolchain,payload[stem+".olean"],payload.get(stem+".trace"))
            assert actual==key and selected.get(module)==key,module
    if a.check_only:
        print(json.dumps({"status":"ACCEPTED_ARCHIVE_BINDINGS_PASS","modules":16,"writes":0}));return
    ledger_path=ROOT/"lean/.lake/kernel-replay-ok.json"
    ledger=json.loads(ledger_path.read_text()) if ledger_path.exists() else {}
    for name in sorted(owners):
        target=ROOT/name
        assert target.resolve().is_relative_to((ROOT/"lean/.lake").resolve()),name
        assert all(not q.is_symlink() for q in (target,*target.parents) if q.is_relative_to(ROOT/"lean/.lake")),name
        target.parent.mkdir(parents=True,exist_ok=True)
        b=payload[name]
        if target.exists() and target.read_bytes()==b:continue
        tmp=target.with_name(target.name+".fifth-restore.tmp")
        with tmp.open("wb") as f:f.write(b);f.flush();os.fsync(f.fileno())
        tmp.replace(target)
    for module,key in expected.items():
        stem=ROOT/"lean/.lake/build/lib/lean"/Path(*module.split("."))
        trace=stem.with_suffix(".trace")
        rel_trace=trace.relative_to(ROOT).as_posix()
        if rel_trace not in payload and trace.exists():trace.unlink()
        actual=object_key(toolchain,stem.with_suffix(".olean").read_bytes(),trace.read_bytes() if trace.exists() else None)
        assert actual==key,module
        ledger[module]=key
    ledger_path.parent.mkdir(parents=True,exist_ok=True)
    tmp=ledger_path.with_suffix(".json.fifth-restore.tmp")
    with tmp.open("w") as f:json.dump(ledger,f,sort_keys=True);f.write("\n");f.flush();os.fsync(f.fileno())
    tmp.replace(ledger_path)
    print(json.dumps({"status":"ORIGINAL_ACCEPTED_OBJECTS_RESTORED","modules":16,
        "ledger_entries":"Only the sixteen immutable original accepted keys, after exact object verification",
        "archive_sha256":receipt["sha256"]}))
if __name__=="__main__":main()
