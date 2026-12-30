#!/usr/bin/env python3
"""Preserve exact Fifth build artifacts; never modify sources or replay ledgers."""
import argparse, hashlib, json, os, zipfile
from pathlib import Path

ROOT=Path(__file__).resolve().parents[3]
REPORT=ROOT/"reports/research/W20ScalarT240FifthDomains/verification.json"
def sha(b): return hashlib.sha256(b).hexdigest()
def module_key(module, toolchain):
    stem=ROOT/"lean/.lake/build/lib/lean"/Path(*module.split("."))
    obj=stem.with_suffix(".olean")
    if not obj.is_file(): return None
    h=hashlib.sha256(toolchain.encode()); h.update(obj.read_bytes())
    trace=stem.with_suffix(".trace")
    if trace.is_file(): h.update(trace.read_bytes())
    return h.hexdigest()
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--stage",choices=["built","verified"],required=True)
    a=ap.parse_args()
    old=json.loads(REPORT.read_text())
    assert old["status"]=="passed"
    assert old["source_commit"]=="234593c4c7680d431285ab55ec7b127e7001437c"
    expected=old["phases"]["kernel_replay"]["accepted_module_keys"]
    assert len(expected)==16
    toolchain=(ROOT/"lean/lean-toolchain").read_text().strip()
    source_hashes={}
    payload={}
    for module in sorted(expected):
        src=ROOT/"lean"/Path(*module.split(".")).with_suffix(".lean")
        source_hashes[module]=sha(src.read_bytes())
        assert source_hashes[module]==old["source_modules_sha256"][module],module
        for folder in ["lean/.lake/build/lib/lean","lean/.lake/build/ir"]:
            stem=ROOT/folder/Path(*module.split("."))
            for p in sorted(stem.parent.glob(stem.name+".*")):
                if p.is_file():
                    assert not p.is_symlink()
                    payload[p.relative_to(ROOT).as_posix()]=p.read_bytes()
    tmp=Path(os.environ["RUNNER_TEMP"])
    new_path=tmp/"t240-fifth-domains-verification.json"
    new=json.loads(new_path.read_text()) if new_path.exists() else None
    keys={m:module_key(m,toolchain) for m in sorted(expected)}
    ledger_path=ROOT/"lean/.lake/kernel-replay-ok.json"
    ledger=json.loads(ledger_path.read_text()) if ledger_path.exists() else {}
    observed={m:ledger[m] for m,k in keys.items() if k is not None and ledger.get(m)==k}
    payload["kernel-replay-ok-selected.json"]=(json.dumps(observed,indent=2,sort_keys=True)+"\n").encode()
    accepted=False
    if new is not None and new.get("status")=="passed":
        assert new["source_commit"]==os.environ["GITHUB_SHA"]
        assert new["phases"]["kernel_replay"]["accepted_module_keys"]==keys
        assert new["verification_script_sha256"]==old["verification_script_sha256"]
        assert new["verification_support_sha256"]==old["verification_support_sha256"]
        accepted=True
    payload["original-verification.json"]=REPORT.read_bytes()
    if new_path.exists(): payload["integration-verification.json"]=new_path.read_bytes()
    recovery=tmp/"fifth-artifact-recovery.json"
    if recovery.exists(): payload["artifact-recovery.json"]=recovery.read_bytes()
    manifest={
        "status":"ACCEPTED_OBJECTS" if accepted else "BUILD_ARTIFACTS_OFFICIAL_STATUS_PENDING",
        "stage":a.stage,"source_commit":os.environ["GITHUB_SHA"],
        "run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":os.environ["GITHUB_RUN_ATTEMPT"],
        "toolchain":toolchain,"original_accepted_source":old["source_commit"],
        "module_source_sha256":source_hashes,"original_accepted_module_keys":expected,
        "current_module_keys":keys,"kernel_ledger_modified":False,
        "scope":"Only sixteen Fifth modules. Their imported object dependencies are not bundled.",
        "files":{p:{"bytes":len(b),"sha256":sha(b)} for p,b in sorted(payload.items())}
    }
    manifest_bytes=(json.dumps(manifest,indent=2,sort_keys=True)+"\n").encode()
    out=tmp/("fifth-objects-"+a.stage+".zip")
    with zipfile.ZipFile(out,"x",compression=zipfile.ZIP_DEFLATED,compresslevel=6) as z:
        for p,b in sorted(payload.items()): z.writestr(p,b)
        z.writestr("MANIFEST.json",manifest_bytes)
    with zipfile.ZipFile(out) as z:
        assert set(z.namelist())==set(payload)|{"MANIFEST.json"}
        assert z.read("MANIFEST.json")==manifest_bytes
        for p,meta in manifest["files"].items():
            b=z.read(p); assert len(b)==meta["bytes"] and sha(b)==meta["sha256"],p
    receipt={"status":manifest["status"],"archive":out.name,
        "bytes":out.stat().st_size,"sha256":sha(out.read_bytes()),
        "manifest_sha256":sha(manifest_bytes),"files":len(payload),
        "module_objects_present":sum(v is not None for v in keys.values()),
        "source_commit":os.environ["GITHUB_SHA"],"stage":a.stage}
    (tmp/("fifth-objects-"+a.stage+".json")).write_text(json.dumps(receipt,indent=2)+"\n")
    print(json.dumps(receipt),flush=True)
if __name__=="__main__": main()
