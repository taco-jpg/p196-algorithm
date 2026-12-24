#!/usr/bin/env python3
"""Reuse original accepted imports; verify one new automatic-history module."""
from pathlib import Path
import base64, hashlib, json, os, shutil, subprocess, sys, tarfile, urllib.request, time

ROOT=Path(__file__).resolve().parents[3]
PACKET=Path(__file__).resolve().parent
BASE="0b3a3214a5d47072939d78b7e082caba4b46e266"
SCOPE="P196.Actual196NongrowthAdjacency.OuterElevenAutomaticHistory"
PARTS=("OuterElevenAutomaticHistory",)
MODULES=[SCOPE]
SOURCES=[Path("lean")/Path(*module.split(".")).with_suffix(".lean") for module in MODULES]
PROJECT="OuterElevenAutomaticHistory"
REGISTRY=Path("lean/registry.d/OuterElevenAutomaticHistory.json")
PROTECTED=("tools/verify.py","tools/lean_source.py","lean/registry.json","lean/lakefile.toml",
           "lean/lean-toolchain","lean/lake-manifest.json",".github/workflows/verify.yml")
TOOLCHAIN="leanprover/lean4:v4.19.0"
TEMP=Path(os.environ["RUNNER_TEMP"])
EVIDENCE=TEMP/"r95-auto-evidence"
EVIDENCE.mkdir(exist_ok=True)
ORIGINAL="a082a2560803c28970e9e931f28af6fbc3590ba7"
IMPORT_KEYS={
 "P196.Foundations.LychrelDigitSums":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7",
 "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction":"f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9",
 "P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix":"ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3"}
F9="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"

def sha(data): return hashlib.sha256(data).hexdigest()
def digest(path): return sha(Path(path).read_bytes())
def git(*args): return subprocess.check_output(["git","-C",str(ROOT),*args])
def record(name,value): (EVIDENCE/name).write_text(json.dumps(value,indent=2)+"\n")

def obtain(url,name,size,pin):
    path=TEMP/name
    if not path.exists():
        req=urllib.request.Request(url,headers={"User-Agent":"p196-r95-exact-input-reuse"})
        with urllib.request.urlopen(req,timeout=120) as response, path.open("wb") as out:
            count=0
            while True:
                chunk=response.read(1024*1024)
                if not chunk: break
                count+=len(chunk)
                if count>size: raise RuntimeError("archive exceeds pinned size")
                out.write(chunk)
    if path.stat().st_size!=size or digest(path)!=pin:
        raise RuntimeError("archive identity mismatch: "+name)
    return path

def preflight():
    assert git("merge-base","--is-ancestor",BASE,"HEAD")==b""
    for part,source in zip(PARTS,SOURCES):
        assert (ROOT/source).read_bytes()==(PACKET/("sources/"+part+".lean.txt")).read_bytes()
    for path in PROTECTED:
        assert git("show",BASE+":"+path)==(ROOT/path).read_bytes(), "changed verification control: "+path
    paths=git("diff","--name-only",BASE,"HEAD").decode().splitlines()
    assert sorted(p for p in paths if p.startswith("lean/") and p.endswith(".lean"))==sorted(map(str,SOURCES))
    allowed=set(map(str,SOURCES))|{str(REGISTRY),".github/workflows/research-serotine95-auto.yml"}
    assert all(p in allowed or p.startswith("research/checkpoints/serotine95-outer11-automatic-history/") for p in paths)
    registry=json.loads((ROOT/REGISTRY).read_text())
    assert set(registry)=={PROJECT}
    target=registry[PROJECT]
    assert target["modules"]==MODULES
    assert len(target["endpoints"])==6 and len(set(target["endpoints"]))==6
    assert set(target["endpoint_modules"])==set(target["endpoints"])
    assert set(target["endpoint_modules"].values())==set(MODULES)
    record("preflight.json",{"status":"PASS","base":BASE,"head":git("rev-parse","HEAD").decode().strip(),
       "source_sha256":{module:digest(ROOT/source) for module,source in zip(MODULES,SOURCES)},
       "changed_paths":paths,"unchanged_controls":list(PROTECTED),"new_modules":MODULES})

def restore():
    preflight()
    archive=obtain(
      "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/37e939127d4b814595dfe62a9826050ade0133ec/research/checkpoints/serotine92-incoming-predecessor-prefix/evidence/run-51660194844-1/actual-evidence.tar.gz",
      "r95-original92.tar.gz",5577941,
      "2991615f49b52ae2e53d3c7f49d2319641d8d816d97f1756b75af25c734fc8c8")
    pins=json.loads((PACKET/"original92_SHA256SUMS.json").read_text())
    bodies={}
    with tarfile.open(archive,"r:gz") as tar:
        for name,pin in pins.items():
            member=tar.getmember(name)
            assert member.isfile()
            fp=tar.extractfile(member)
            assert fp is not None
            data=fp.read()
            assert len(data)==pin["bytes"] and sha(data)==pin["sha256"], name
            bodies[name]=data
    old=json.loads(bodies["verification.json"])
    accept=json.loads(bodies["acceptance.json"])
    dep=json.loads(bodies["dependency-acceptance.json"])
    assert old["status"]=="passed" and old["phases"]["kernel_replay"]["status"]=="passed"
    assert old["source_commit"]==ORIGINAL and old["toolchain"]==TOOLCHAIN
    assert accept["status"]=="passed" and accept["source_commit"]==ORIGINAL
    assert dep["status"]=="freshly-checked-regeneration" and dep["new_mathematical_credit"]==0
    assert dep["ledger_manually_changed"] is False
    assert old["phases"]["kernel_replay"]["accepted_module_keys"][F9]==IMPORT_KEYS[F9]==accept["target_key"]
    assert accept["foundation_key"]==IMPORT_KEYS["P196.Foundations.LychrelDigitSums"]
    assert accept["prefix_key"]==dep["prefix_key"]==IMPORT_KEYS["P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]
    for values in [accept["axioms"],dep["observed_axioms"]]:
        assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in values.values())
    files={}
    cache_paths=set()
    for module in IMPORT_KEYS:
        for suffix in [".olean",".olean.hash",".ilean",".ilean.hash",".trace"]:
            cache_paths.add(str(Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(suffix)))
        for suffix in [".c",".c.hash"]:
            cache_paths.add(str(Path("lean/.lake/build/ir")/Path(*module.split(".")).with_suffix(suffix)))
    for rel in cache_paths:
        name="actual-files/"+rel
        data=bodies[name]
        target=ROOT/rel
        target.parent.mkdir(parents=True,exist_ok=True)
        target.write_bytes(data)
        files[rel]=pins[name]
    for module,key in IMPORT_KEYS.items():
        source=Path("lean")/Path(*module.split(".")).with_suffix(".lean")
        original_source="actual-files/"+str(source)
        assert (ROOT/source).read_bytes()==bodies[original_source]
        files[str(source)]=pins[original_source]
        obj=Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(".olean")
        trace=obj.with_suffix(".trace")
        assert old["source_modules_sha256"][module]==digest(ROOT/source)
        assert sha(TOOLCHAIN.encode()+(ROOT/obj).read_bytes()+(ROOT/trace).read_bytes())==key
    for rel in ["tools/verify.py","tools/lean_source.py","lean/lean-toolchain"]:
        assert (ROOT/rel).read_bytes()==bodies["actual-files/"+rel]
    ledger_bytes=bodies["actual-kernel-replay-ok.json"]
    assert json.loads(ledger_bytes)=={F9:IMPORT_KEYS[F9]}
    ledger=ROOT/"lean/.lake/kernel-replay-ok.json"
    ledger.parent.mkdir(parents=True,exist_ok=True)
    ledger.write_bytes(ledger_bytes)
    olddir=EVIDENCE/"original92"
    olddir.mkdir(exist_ok=True)
    for name in ["verification.json","acceptance.json","dependency-acceptance.json","actual-kernel-replay-ok.json",
                 "prefix-object-recovery-official-replay.json","prefix-object-recovery-imported-audit.json",
                 "target-imported-type-audit.json","official-checker-identity.json"]:
        (olddir/name).write_bytes(bodies[name])
    record("accepted-imports.json",{"status":"PASS","original_source_commit":ORIGINAL,
        "archive_sha256":digest(archive),"accepted_keys":IMPORT_KEYS,
        "native_processes_started":0,"ledger_generated":False,"ledger_original_sha256":sha(ledger_bytes),"files":files})
    print("R95_AUTO_RESTORED_ORIGINAL_IMPORTS "+json.dumps(IMPORT_KEYS))

def audit():
    path=PACKET/"sources/ImportedAudit.lean.txt"
    audit_path=TEMP/"R95AutoImportedAudit.lean"
    audit_path.write_bytes(path.read_bytes())
    command=["lake","env","lean","-j1","-DwarningAsError=true",str(audit_path)]
    started=time.time()
    proc=subprocess.run(command,cwd=ROOT/"lean",capture_output=True,text=True,timeout=1200)
    (EVIDENCE/"imported-audit.stdout.log").write_text(proc.stdout)
    (EVIDENCE/"imported-audit.stderr.log").write_text(proc.stderr)
    record("imported-audit.json",{"command":command,"returncode":proc.returncode,"elapsed_seconds":time.time()-started,
          "source_sha256":digest(path)})
    print(proc.stdout)
    print(proc.stderr,file=sys.stderr)
    if proc.returncode: raise SystemExit(proc.returncode)

def post():
    preflight()
    old=json.loads((EVIDENCE/"accepted-imports.json").read_text())
    for rel,entry in old["files"].items():
        assert digest(ROOT/rel)==entry["sha256"], "old import changed: "+rel
    actual=json.loads((TEMP/"r95-auto-verification.json").read_text())
    assert actual["status"]=="passed"
    assert actual["source_commit"]==git("rev-parse","HEAD").decode().strip()
    assert actual["mode"]=="changed" and actual["base"]==BASE
    assert sorted(actual["requested_build_modules"])==sorted(MODULES)
    assert actual["requested_audit_projects"]==[PROJECT]
    target=json.loads((ROOT/REGISTRY).read_text())[PROJECT]
    names=target["endpoints"]
    ax=actual["endpoint_audits"][PROJECT]
    assert ax["requested"]==names and set(ax["observed_axioms"])==set(names)
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in ax["observed_axioms"].values())
    bindings={}
    for module,source in zip(MODULES,SOURCES):
        assert actual["source_modules_sha256"][module]==digest(ROOT/source)
        obj=ROOT/"lean/.lake/build/lib/lean"/Path(*module.split(".")).with_suffix(".olean")
        trace=obj.with_suffix(".trace")
        key=sha(TOOLCHAIN.encode()+obj.read_bytes()+trace.read_bytes())
        assert actual["phases"]["kernel_replay"]["accepted_module_keys"][module]==key
        bindings[module]={"source_sha256":digest(ROOT/source),"object_sha256":digest(obj),
                         "trace_sha256":digest(trace),"actual_replay_key":key}
    assert json.loads((EVIDENCE/"imported-audit.json").read_text())["returncode"]==0
    record("accepted-target.json",{"status":"PASS","source_commit":actual["source_commit"],
        "bindings":bindings,"endpoints":names,"observed_axioms":ax["observed_axioms"],
        "old_dependency_credit":0,"canonical_report_sha256":digest(TEMP/"r95-auto-verification.json")})
    print("R95_AUTO_ACCEPTED "+json.dumps(json.loads((EVIDENCE/"accepted-target.json").read_text())))

def collect():
    for rel in [*SOURCES,REGISTRY]:
        if (ROOT/rel).is_file():
            dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
    for module in MODULES:
        for suffix in [".olean",".olean.hash",".trace",".ilean",".ilean.hash"]:
            rel=Path("lean/.lake/build/lib/lean")/Path(*module.split(".")).with_suffix(suffix)
            if (ROOT/rel).is_file():
                dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
        for suffix in [".c",".c.hash"]:
            rel=Path("lean/.lake/build/ir")/Path(*module.split(".")).with_suffix(suffix)
            if (ROOT/rel).is_file():
                dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
    ledger=ROOT/"lean/.lake/kernel-replay-ok.json"
    if ledger.is_file(): shutil.copyfile(ledger,EVIDENCE/"original-replay-ledger.json")
    for name in ["r95-auto-verification.json","r95-auto-verification.log"]:
        if (TEMP/name).is_file(): shutil.copyfile(TEMP/name,EVIDENCE/name)
    logs=TEMP/"r95-auto-native-logs"
    if logs.exists(): shutil.copytree(logs,EVIDENCE/"raw-native-logs",dirs_exist_ok=True)
    for name in ["prepare_auto_gate.py","capture_auto_verifier.py","original92_SHA256SUMS.json"]:
        shutil.copyfile(PACKET/name,EVIDENCE/name)
    shutil.copyfile(PACKET/"sources/ImportedAudit.lean.txt",EVIDENCE/"ImportedAudit.lean.txt")
    record("artifact-bindings.json",{"head":git("rev-parse","HEAD").decode().strip(),"base":BASE,
        "files":{str(p.relative_to(EVIDENCE)):digest(p) for p in EVIDENCE.rglob("*") if p.is_file()}})
    bundle=TEMP/"r95-auto-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_AUTO_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw)}))
    encoded=base64.b64encode(raw).decode()
    for i in range(0,len(encoded),6000): print("R95_AUTO_B64 "+encoded[i:i+6000])

if __name__=="__main__":
    globals()[sys.argv[1]]()
