#!/usr/bin/env python3
"""Preserve actual completed and failed native outputs on the owned finite branch."""
import hashlib,json,os,pathlib,shutil,subprocess,tarfile
root=pathlib.Path(subprocess.check_output(["git","rev-parse","--show-toplevel"],text=True).strip())
temp=pathlib.Path(os.environ["RUNNER_TEMP"])
destination=root/"research/checkpoints/serotine93-ten-eight-ten-ancestry/evidence"/("run-"+os.environ["GITHUB_RUN_ID"]+"-"+os.environ["GITHUB_RUN_ATTEMPT"])
destination.mkdir(parents=True,exist_ok=True)
locations=[p for p in temp.iterdir() if p.is_dir() and p.name.startswith("r93-") and p.name!="r93-carriers"]
if os.environ.get("R93_GATE_OUTPUT"):
 p=pathlib.Path(os.environ["R93_GATE_OUTPUT"])
 if p.is_dir() and p not in locations:locations.append(p)
manifest={}
archive=destination/"actual-evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tf:
 for base in sorted(locations):
  for p in sorted(base.rglob("*")):
   if not p.is_file() or p.is_symlink():continue
   if p.stat().st_size>32*1024**2:continue
   if p.suffix in {".so",".a",".zst"} or "/toolchain/" in str(p) or "/checker-source/" in str(p):continue
   member=base.name+"/"+str(p.relative_to(base));data=p.read_bytes()
   manifest[member]={"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest()}
   tf.add(p,arcname=member,recursive=False)
   if p.name=="result.json":shutil.copy2(p,destination/(base.name+"-"+str(p.relative_to(base)).replace("/","__")))
   if p.suffix==".log" and len(data)<2*1024**2:
    name=base.name+"-"+str(p.relative_to(base)).replace("/","__")
    shutil.copy2(p,destination/name)
assert archive.stat().st_size<95000000
summary={"schema":"r93-actual-proof-evidence-v1","source_commit":os.environ["GITHUB_SHA"],"workflow_run_id":os.environ["GITHUB_RUN_ID"],"attempt":os.environ["GITHUB_RUN_ATTEMPT"],"archive_bytes":archive.stat().st_size,"archive_sha256":hashlib.sha256(archive.read_bytes()).hexdigest(),"member_count":len(manifest),"p196":"UNRESOLVED","canonical_main_integration":"PENDING"}
(destination/"SHA256SUMS.json").write_text(json.dumps(manifest,indent=2,sort_keys=True)+"\n")
(destination/"SUMMARY.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
subprocess.run(["git","add","--",str(destination.relative_to(root))],cwd=root,check=True)
subprocess.run(["git","-c","user.name=github-actions[bot]","-c","user.email=41898282+github-actions[bot]@users.noreply.github.com","commit","-m","Preserve actual R93 ancestry verification evidence [skip ci]"],cwd=root,check=True)
branch=os.environ["GITHUB_REF_NAME"]
observed=subprocess.check_output(["git","ls-remote","--heads","origin","refs/heads/"+branch],cwd=root,text=True).strip()
assert observed and observed.split()[0]==os.environ["GITHUB_SHA"],"Owned finite ref changed; original uploaded artifact remains available"
subprocess.run(["git","push","origin","HEAD:refs/heads/"+branch],cwd=root,check=True)
print(json.dumps({"permanent_commit":subprocess.check_output(["git","rev-parse","HEAD"],cwd=root,text=True).strip(),**summary}),flush=True)
