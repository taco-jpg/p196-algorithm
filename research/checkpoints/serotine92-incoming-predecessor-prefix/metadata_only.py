#!/usr/bin/env python3
"""Replay metadata checks with their complete immutable historical Git inputs."""
import hashlib, json, os, pathlib, subprocess, sys, time
ROOT=pathlib.Path(__file__).resolve().parents[3]
HERE=pathlib.Path(__file__).resolve().parent
ORIGINAL="37e939127d4b814595dfe62a9826050ade0133ec"
RUN=os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"]
DEST=HERE/"metadata_repair"/("run-"+RUN)
PROOF=HERE/"evidence"/"run-51660194844-1"
def output(args):
    return subprocess.check_output(args,cwd=ROOT,text=True).strip()
def unchanged():
    assert not output(["git","diff","--name-only",ORIGINAL,"--","lean","tools",str(PROOF.relative_to(ROOT))]),"Original proof/policy/evidence changed"
unchanged()
assert hashlib.sha256((ROOT/"lean/P196/Actual196NongrowthAdjacency/IncomingPredecessorPrefix.lean").read_bytes()).hexdigest()=="f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6"
original_acceptance=json.loads((PROOF/"acceptance.json").read_text())
assert original_acceptance["status"]=="passed"
assert original_acceptance["source_commit"]=="a082a2560803c28970e9e931f28af6fbc3590ba7"
assert original_acceptance["target_key"]=="ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3"
checks=[]
def run(args):
    start=time.monotonic()
    p=subprocess.run(args,cwd=ROOT,capture_output=True,text=True,timeout=1200)
    row={"command":args,"returncode":p.returncode,"stdout":p.stdout,"stderr":p.stderr,"elapsed_seconds":time.monotonic()-start}
    checks.append(row)
    print(json.dumps({"command":args,"returncode":p.returncode,"elapsed_seconds":row["elapsed_seconds"]}),flush=True)
    if p.returncode:
        print(p.stdout[-12000:],flush=True);print(p.stderr[-12000:],flush=True)
    return p.returncode
assert run(["python3",str((HERE/"fetch_snapshot_refs.py").relative_to(ROOT))])==0
DEST.mkdir(parents=True,exist_ok=True)
scope={"source_commit":os.environ["GITHUB_SHA"],"original_evidence_commit":ORIGINAL,
       "original_mathematical_source":original_acceptance["source_commit"],
       "original_native_run":51660194844,"original_native_run_overall":"failure",
       "original_native_proof_gate":"passed","new_lean_builds":0,"new_kernel_replays":0,
       "repair":"Fetch the original six immutable historical snapshots already named in the unchanged auditor.",
       "p196":"UNRESOLVED"}
(DEST/"scope.json").write_text(json.dumps(scope,indent=2,sort_keys=True)+"\n")
for args in [
 ["python3","tools/research_catalog.py","--write"],
 ["python3","tools/research_catalog.py","--check"],
 ["python3","tools/check_references.py","--check"],
 ["python3","tools/audit_checkpoints.py","--check"],
 ["python3","tools/audit_preservation.py","--check"]]:
    run(args)
passed=all(x["returncode"]==0 for x in checks)
receipt={"status":"passed" if passed else "failed","scope":scope,"checks":checks,
         "original_acceptance_sha256":hashlib.sha256((PROOF/"acceptance.json").read_bytes()).hexdigest(),
         "original_evidence_untouched":True}
(DEST/"actual_metadata_results.json").write_text(json.dumps(receipt,indent=2,sort_keys=True)+"\n")
# The actual receipt exists before final index generation; no proof is rerun.
for args in [["python3","tools/research_catalog.py","--write"],["python3","tools/research_catalog.py","--check"]]:
    subprocess.run(args,cwd=ROOT,check=True,stdout=subprocess.DEVNULL)
unchanged()
sys.path.insert(0,str(ROOT/"tools"))
from research_catalog import OUTPUTS
subprocess.run(["git","add","--",str(DEST.relative_to(ROOT)),*OUTPUTS],cwd=ROOT,check=True)
subprocess.run(["git","-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-m","Preserve actual R92 metadata-only repair evidence [skip ci]"],cwd=ROOT,check=True)
sha=output(["git","rev-parse","HEAD"])
branch=os.environ["GITHUB_REF_NAME"]
observed=output(["git","ls-remote","--heads","origin","refs/heads/"+branch])
if observed:
    assert observed.split()[0]==os.environ["GITHUB_SHA"],"Finite ref advanced; no overwrite"
subprocess.run(["git","push","origin","HEAD:refs/heads/"+branch],cwd=ROOT,check=True)
print(json.dumps({"permanent_metadata_commit":sha,"status":receipt["status"],**scope}),flush=True)
raise SystemExit(0 if passed else 1)
