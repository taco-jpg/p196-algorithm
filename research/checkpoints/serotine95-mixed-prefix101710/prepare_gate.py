#!/usr/bin/env python3
"""Exact original-input restoration and evidence for one new Growth module."""
from pathlib import Path
import base64, hashlib, json, os, shutil, subprocess, sys, tarfile, urllib.request, time

ROOT=Path(__file__).resolve().parents[3]
PACKET=Path(__file__).resolve().parent
BASE="1ebf9816f741ad9af197e866959ebf1100bdac8a"
MODULE="P196.Actual196NongrowthAdjacency.MixedPrefix101710.Growth"
PROJECT="MixedPrefix101710Growth"
SOURCE=Path("lean/P196/Actual196NongrowthAdjacency/MixedPrefix101710/Growth.lean")
REGISTRY=Path("lean/registry.d/MixedPrefix101710Growth.json")
PROTECTED=("tools/verify.py","tools/lean_source.py","lean/registry.json","lean/lakefile.toml",
           "lean/lean-toolchain","lean/lake-manifest.json",".github/workflows/verify.yml")
TOOLCHAIN="leanprover/lean4:v4.19.0"
TEMP=Path(os.environ["RUNNER_TEMP"])
EVIDENCE=TEMP/"r95-growth-evidence"
EVIDENCE.mkdir(exist_ok=True)

def sha(data): return hashlib.sha256(data).hexdigest()
def digest(path): return sha(Path(path).read_bytes())
def git(*args): return subprocess.check_output(["git","-C",str(ROOT),*args])
def record(name,value): (EVIDENCE/name).write_text(json.dumps(value,indent=2)+"\n")

def obtain(url,name,size,pin):
    path=TEMP/name
    if not path.exists():
        req=urllib.request.Request(url,headers={"User-Agent":"p196-r95-exact-input-recovery"})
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

def read_member(path,name):
    with tarfile.open(path,"r:gz") as tar:
        m=tar.getmember(name)
        assert m.isfile()
        f=tar.extractfile(m)
        assert f is not None
        return f.read()

def preflight():
    assert git("merge-base","--is-ancestor",BASE,"HEAD")==b""
    assert (ROOT/SOURCE).read_bytes()==(PACKET/"sources/Growth.lean.txt").read_bytes()
    for path in PROTECTED:
        assert git("show",BASE+":"+path)==(ROOT/path).read_bytes(), "changed verification control: "+path
    paths=git("diff","--name-only",BASE,"HEAD").decode().splitlines()
    assert sorted(p for p in paths if p.startswith("lean/") and p.endswith(".lean"))==[str(SOURCE)]
    allowed={str(SOURCE),str(REGISTRY),".github/workflows/research-serotine95-growth.yml"}
    assert all(p in allowed or p.startswith("research/checkpoints/serotine95-mixed-prefix101710/") for p in paths)
    registry=json.loads((ROOT/REGISTRY).read_text())
    assert set(registry)=={PROJECT}
    assert registry[PROJECT]["modules"]==[MODULE]
    assert registry[PROJECT]["endpoints"]==[
       "P196.Actual196NongrowthAdjacency.MixedPrefix101710.overflow_outer_ten_second_le_nine",
       "P196.Actual196NongrowthAdjacency.MixedPrefix101710.overflow_five_eight_third_le_thirteen"]
    record("preflight.json",{"status":"PASS","base":BASE,"head":git("rev-parse","HEAD").decode().strip(),
       "source_sha256":digest(ROOT/SOURCE),"source_blob":git("hash-object",str(ROOT/SOURCE)).decode().strip(),
       "changed_paths":paths,"unchanged_controls":list(PROTECTED),"new_modules":[MODULE]})

def restore():
    preflight()
    report_carrier=obtain(
      "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/4ef4a70e4e8bb00a93175a48c3feba90ae875c79/research/checkpoints/serotine69-predecessor-cycle/accepted_imports.tar.gz",
      "r95-original-report.tar.gz",1997594,
      "68601fb14387e8c1dbd0858a33a85ca3bdf89a1fea2c9d5a45417ecce62c1e93")
    report_bytes=read_member(report_carrier,"original_92af_verification.json")
    assert sha(report_bytes)=="8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
    old=json.loads(report_bytes)
    assert old["status"]=="passed" and old["phases"]["kernel_replay"]["status"]=="passed"
    assert old["source_commit"]=="92af573a93dc23479019fd189ca711318fb086a1"
    assert old["toolchain"]==TOOLCHAIN
    (EVIDENCE/"original_92af_verification.json").write_bytes(report_bytes)
    archive=obtain(
      "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/f38034a850439fab86fdc12de19f703a5a8d18e1/reports/research/Direct196NongrowthOverflow/accepted_import_cache.tar.gz",
      "r95-foundation-cache.tar.gz",15917511,
      "4009e32097055197da9e91532af05b83745e816572bb536a0fe773822873d036")
    pin=json.loads((PACKET/"foundation_binding.json").read_text())
    files=pin["files"]
    for kind,entry in files.items():
        data=read_member(archive,entry["path"])
        assert len(data)==entry["bytes"] and sha(data)==entry["sha256"]
        target=ROOT/entry["path"]
        if kind=="source":
            assert target.read_bytes()==data
        else:
            target.parent.mkdir(parents=True,exist_ok=True)
            target.write_bytes(data)
    src=(ROOT/files["source"]["path"]).read_bytes()
    obj=(ROOT/files["object"]["path"]).read_bytes()
    trace=(ROOT/files["trace"]["path"]).read_bytes()
    key=sha(TOOLCHAIN.encode()+obj+trace)
    assert old["source_modules_sha256"][pin["module"]]==sha(src)
    assert old["phases"]["kernel_replay"]["accepted_module_keys"][pin["module"]]==key==pin["computed_object_trace_key"]
    record("accepted-imports.json",{"status":"PASS","module":pin["module"],"original_source_commit":old["source_commit"],
        "source_sha256":sha(src),"object_sha256":sha(obj),"trace_sha256":sha(trace),"accepted_replay_key":key,
        "native_processes_started":0,"ledger_generated":False,"files":files})
    print("R95_RESTORED_ORIGINAL_FOUNDATION "+key)

def audit():
    path=PACKET/"sources/GrowthAudit.lean.txt"
    audit_path=TEMP/"R95GrowthImportedAudit.lean"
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
    for kind,entry in old["files"].items():
        assert digest(ROOT/entry["path"])==entry["sha256"], "old import changed: "+kind
    actual=json.loads((TEMP/"r95-growth-verification.json").read_text())
    assert actual["status"]=="passed"
    assert actual["source_commit"]==git("rev-parse","HEAD").decode().strip()
    assert actual["mode"]=="changed" and actual["base"]==BASE
    assert actual["requested_build_modules"]==[MODULE]
    assert actual["requested_audit_projects"]==[PROJECT]
    assert actual["source_modules_sha256"][MODULE]==digest(ROOT/SOURCE)
    names=json.loads((ROOT/REGISTRY).read_text())[PROJECT]["endpoints"]
    ax=actual["endpoint_audits"][PROJECT]
    assert ax["requested"]==names and set(ax["observed_axioms"])==set(names)
    assert all(set(v)<={"propext","Classical.choice","Quot.sound"} for v in ax["observed_axioms"].values())
    obj=ROOT/"lean/.lake/build/lib/lean"/Path(*MODULE.split(".")).with_suffix(".olean")
    trace=obj.with_suffix(".trace")
    key=sha(TOOLCHAIN.encode()+obj.read_bytes()+trace.read_bytes())
    assert actual["phases"]["kernel_replay"]["accepted_module_keys"][MODULE]==key
    imported=json.loads((EVIDENCE/"imported-audit.json").read_text())
    assert imported["returncode"]==0
    record("accepted-target.json",{"status":"PASS","source_commit":actual["source_commit"],"module":MODULE,
        "source_sha256":digest(ROOT/SOURCE),"object_sha256":digest(obj),"trace_sha256":digest(trace),
        "actual_replay_key":key,"endpoints":names,"observed_axioms":ax["observed_axioms"],
        "old_dependency_credit":0,"canonical_report_sha256":digest(TEMP/"r95-growth-verification.json")})
    print("R95_ACCEPTED "+json.dumps(json.loads((EVIDENCE/"accepted-target.json").read_text())))

def collect():
    for rel in [SOURCE,REGISTRY]:
        if (ROOT/rel).is_file():
            dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
    for suffix in [".olean",".trace",".ilean"]:
        rel=Path("lean/.lake/build/lib/lean")/Path(*MODULE.split(".")).with_suffix(suffix)
        if (ROOT/rel).is_file():
            dest=EVIDENCE/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(ROOT/rel,dest)
    ledger=ROOT/"lean/.lake/lean4checker-replay.json"
    if ledger.is_file(): shutil.copyfile(ledger,EVIDENCE/"original-replay-ledger.json")
    for name in ["r95-growth-verification.json","r95-growth-verification.log"]:
        if (TEMP/name).is_file(): shutil.copyfile(TEMP/name,EVIDENCE/name)
    logs=TEMP/"r95-growth-native-logs"
    if logs.exists(): shutil.copytree(logs,EVIDENCE/"raw-native-logs",dirs_exist_ok=True)
    for name in ["prepare_gate.py","capture_verifier.py","foundation_binding.json"]:
        shutil.copyfile(PACKET/name,EVIDENCE/name)
    shutil.copyfile(PACKET/"sources/GrowthAudit.lean.txt",EVIDENCE/"GrowthAudit.lean.txt")
    record("artifact-bindings.json",{"head":git("rev-parse","HEAD").decode().strip(),"base":BASE,
        "files":{str(p.relative_to(EVIDENCE)):digest(p) for p in EVIDENCE.rglob("*") if p.is_file()}})
    bundle=TEMP/"r95-growth-evidence.tar.gz"
    with tarfile.open(bundle,"w:gz") as tar:
        for path in sorted(EVIDENCE.rglob("*")):
            if path.is_file(): tar.add(path,arcname=str(path.relative_to(EVIDENCE)),recursive=False)
    raw=bundle.read_bytes()
    print("R95_BUNDLE "+json.dumps({"bytes":len(raw),"sha256":sha(raw)}))
    encoded=base64.b64encode(raw).decode()
    for i in range(0,len(encoded),6000): print("R95_B64 "+encoded[i:i+6000])

if __name__=="__main__":
    globals()[sys.argv[1]]()
