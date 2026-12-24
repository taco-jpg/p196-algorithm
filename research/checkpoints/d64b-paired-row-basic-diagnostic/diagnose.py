"""Capture the full diagnostics of the one previously failed, unchanged Lean module."""
from pathlib import Path
import hashlib, json, os, resource, subprocess, time, traceback

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"d64b-paired-row-basic-diagnostic"
OUT.mkdir(parents=True,exist_ok=True)
PARENT="3d2d228fd3b528ae4e3e111c8050ffc9d075f883"
BRANCH="research/d64b-paired-row-support"
MP=ROOT/"research/checkpoints/d64b-paired-row-support-gates/manifest.json"
MH="b77226e009383be1cd5b383f5e22ec698a8c090af4a0d0bf0ba7eae12fce272c"
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*args):
    return subprocess.run(["git",*args],cwd=ROOT,check=True,capture_output=True,text=True).stdout.strip()
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(600,600))
record={"status":"PENDING","original_queries":0,"official_replays":0,
        "canonical_gate_claimed":False,"commands":[]}
def run(name,args):
    started=time.monotonic()
    try:
        p=subprocess.run(args,cwd=ROOT/"lean",stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limits,
            env={**os.environ,"LEAN_NUM_THREADS":"1"})
        data=p.stdout; rc=p.returncode
    except subprocess.TimeoutExpired as e:
        data=e.stdout or b""; rc=None
    (OUT/(name+".log")).write_bytes(data)
    row={"name":name,"argv":args,"returncode":rc,
         "wall_seconds":time.monotonic()-started,"stdout_sha256":hashlib.sha256(data).hexdigest(),
         "stdout_bytes":len(data)}
    record["commands"].append(row)
    print("FULL_DIAGNOSTIC_BEGIN "+name,flush=True)
    print(data.decode("utf-8",errors="replace"),flush=True)
    print("FULL_DIAGNOSTIC_END "+name,flush=True)
    return rc
try:
    assert os.environ["GITHUB_REF_NAME"]==BRANCH
    assert os.environ["GITHUB_EVENT_NAME"]=="push"
    assert git("rev-parse","HEAD")==os.environ["GITHUB_SHA"]
    assert git("rev-parse","HEAD^")==PARENT
    assert sha(MP)==MH
    m=json.loads(MP.read_text())
    for row in m["modules"].values():
        assert sha(ROOT/row["path"])==row["sha256"],row["path"]
        assert git("hash-object",row["path"])==row["git_blob"],row["path"]
    for name,expected in m["unchanged_tools_git_blobs"].items():
        assert git("hash-object","tools/"+name)==expected,name
    for name,expected in m["unchanged_lean_inputs_git_blobs"].items():
        assert git("hash-object","lean/"+name)==expected,name
    assert (ROOT/"lean/lean-toolchain").read_text().strip()==m["toolchain"]
    allowed={".github/workflows/research-d64b-paired-row-support.yml",
             ".github/workflows/research-d64b-paired-row-basic-diagnostic.yml",
             "research/checkpoints/d64b-paired-row-basic-diagnostic/diagnose.py",
             "research/checkpoints/d64b-paired-row-basic-diagnostic/prepared.json"}
    changed=set(git("diff","--name-only",PARENT,"HEAD").splitlines())
    assert changed==allowed,sorted(changed)
    assert not git("status","--porcelain")
    dep=ROOT/"lean/.lake/build/lib/lean/P196/N228OddCellJoin/Basic.olean"
    record.update(source_commit=os.environ["GITHUB_SHA"],parent=PARENT,branch=BRANCH,
        manifest_sha256=MH,source_sha256=m["modules"]["P196.N228PairedRowSupport.Basic"]["sha256"],
        dependency_sha256=m["modules"]["P196.N228OddCellJoin.Basic"]["sha256"],
        dependency_object_before=sha(dep) if dep.exists() else None)
    if not dep.exists():
        rc=run("missing_dependency_artifact_recovery",["lake","build","P196.N228OddCellJoin.Basic"])
        if rc!=0 or not dep.exists():
            record["status"]="DEPENDENCY_RECOVERY_FAILED"
            raise RuntimeError("Missing dependency object was not recovered")
    record["dependency_object_after"]=sha(dep)
    rc=run("unchanged_failed_Basic",["lake","env","lean","-o",str(OUT/"Basic.olean"),
        "P196/N228PairedRowSupport/Basic.lean"])
    record["status"]="DIAGNOSTIC_COMPLETE" if rc is not None else "DIAGNOSTIC_TIMEOUT"
    record["target_returncode"]=rc
    if (OUT/"Basic.olean").exists():
        record["target_object_sha256"]=sha(OUT/"Basic.olean")
except BaseException:
    record["error"]=traceback.format_exc()
    if record["status"]=="PENDING": record["status"]="DIAGNOSTIC_SETUP_FAILED"
    raise
finally:
    (OUT/"receipt.json").write_text(json.dumps(record,indent=2)+"\n")
    print("D64B_BASIC_DIAGNOSTIC_RECEIPT_BEGIN",flush=True)
    print(json.dumps(record,sort_keys=True),flush=True)
    print("D64B_BASIC_DIAGNOSTIC_RECEIPT_END",flush=True)
if record.get("target_returncode")!=0:
    raise SystemExit(record.get("target_returncode") or 1)
