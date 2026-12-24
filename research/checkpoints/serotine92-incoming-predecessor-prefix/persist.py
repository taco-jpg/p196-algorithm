#!/usr/bin/env python3
"""Retain actual proof evidence on the existing finite CI branch."""
import hashlib, json, os, pathlib, shutil, subprocess, tarfile
ROOT=pathlib.Path(__file__).resolve().parents[3]
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r92-evidence"
DEST=HERE/"evidence"/("run-"+os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"])
DEST.mkdir(parents=True,exist_ok=True)
archive=DEST/"actual-evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tf:
    for p in sorted(OUT.rglob("*")):
        if p.is_file(): tf.add(p,arcname=str(p.relative_to(OUT)),recursive=False)
assert archive.stat().st_size<95000000
for name in ["acceptance.json","verification.json","dependency-acceptance.json","import-intake.json","preflight.json","SHA256SUMS.json"]:
    p=OUT/name
    if p.exists(): shutil.copy2(p,DEST/name)
summary={"original_source_commit":os.environ["GITHUB_SHA"],"run_id":int(os.environ["GITHUB_RUN_ID"]),"attempt":int(os.environ["GITHUB_RUN_ATTEMPT"]),"mathematical_acceptance":json.loads((OUT/"acceptance.json").read_text()) if (OUT/"acceptance.json").exists() else None,"archive_sha256":hashlib.sha256(archive.read_bytes()).hexdigest(),"archive_bytes":archive.stat().st_size,"p196":"UNRESOLVED"}
(DEST/"SUMMARY.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
# Evidence paths exist before authoritative catalog regeneration.
metadata=[]
for args in [
    ["python3","tools/research_catalog.py","--write"],
    ["python3","tools/research_catalog.py","--check"],
    ["python3","tools/check_references.py","--check"],
    ["python3","tools/audit_checkpoints.py","--check"],
    ["python3","tools/audit_preservation.py","--check"]]:
    result=subprocess.run(args,cwd=ROOT,capture_output=True,text=True)
    print(result.stdout,flush=True);print(result.stderr,flush=True)
    metadata.append({"command":args,"returncode":result.returncode,"stdout":result.stdout,"stderr":result.stderr})
(DEST/"publication_metadata.json").write_text(json.dumps({"status":"passed" if all(x["returncode"]==0 for x in metadata) else "incomplete-evidence-checkpoint-only","checks":metadata,"active_main_changed":False},indent=2)+"\n")
# Index the final metadata receipt too; mathematical status remains separate.
subprocess.run(["python3","tools/research_catalog.py","--write"],cwd=ROOT,check=True)
subprocess.run(["python3","tools/research_catalog.py","--check"],cwd=ROOT,check=True)
subprocess.run(["git","add","--",str(DEST.relative_to(ROOT))],cwd=ROOT,check=True)
# Generated files use the repository's actual authoritative output list.
import sys
sys.path.insert(0,str(ROOT/"tools"))
from research_catalog import OUTPUTS
subprocess.run(["git","add","--",*OUTPUTS],cwd=ROOT,check=True)
subprocess.run(["git","-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-m","Preserve actual R92 predecessor verification evidence [skip ci]"],cwd=ROOT,check=True)
sha=subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()
branch=os.environ["GITHUB_REF_NAME"]
observed=subprocess.check_output(["git","ls-remote","--heads","origin","refs/heads/"+branch],cwd=ROOT,text=True).strip()
if observed:
    assert observed.split()[0]==os.environ["GITHUB_SHA"],"Finite ref advanced; artifact preserved without overwriting it"
subprocess.run(["git","push","origin","HEAD:refs/heads/"+branch],cwd=ROOT,check=True)
print(json.dumps({"permanent_evidence_commit":sha,**summary}),flush=True)
