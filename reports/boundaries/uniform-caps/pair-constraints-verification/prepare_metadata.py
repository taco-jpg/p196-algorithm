#!/usr/bin/env python3
"""Prepare and audit the canonical catalog without modifying verification policy."""
import hashlib, importlib, json, os, pathlib, re, shutil, subprocess, sys, time
R=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
G=pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()/"aaec-canonical-pair-evidence"
P=R/"reports/research/AAECCanonicalPairGate"
M=json.loads((P/"manifest.json").read_bytes())
def digest(p): return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def git(*args): return subprocess.check_output(["git",*args],cwd=R,text=True).strip()
def write(name,value): (G/name).write_text(json.dumps(value,indent=2,sort_keys=True)+"\n")
G.mkdir(parents=True,exist_ok=True)
start=time.monotonic()
assert os.environ["GITHUB_REF_NAME"]==M["branch"]
assert git("rev-parse","HEAD^")==M["parent_commit"]
assert git("rev-parse","HEAD")==os.environ["GITHUB_SHA"]
subprocess.run(["git","merge-base","--is-ancestor",M["base_commit"],"HEAD"],cwd=R,check=True)
changed=set(git("diff","--name-only","--no-renames",M["scope_base_commit"],"HEAD").splitlines())
assert changed==set(M["source_intake_files"])|set(M["gate_files"]),sorted(changed)
assert M["source_files"]==M["source_intake_files"],"Audited source identity map must equal the exact frozen intake."
REG=json.loads((R/"lean/registry.d/UniformCapPairConstraints.json").read_bytes())
assert list(REG)==["UniformCapPairConstraints"]
project=REG["UniformCapPairConstraints"]
assert sorted(project["modules"])==M["expected_build_modules"]
assert sorted(project["endpoints"])==M["expected_endpoints"]
assert sorted(project["endpoint_modules"])==M["expected_endpoints"]
assert sorted({v for v in project["endpoint_modules"].values()})==M["expected_build_modules"]
active_intake=sorted(p for p in M["source_intake_files"] if p.startswith("lean/P196/") and p.endswith(".lean"))
assert active_intake==M["expected_active_source_paths"]
assert not git("status","--porcelain","--untracked-files=all"),"Checkout must begin clean."
for path,pin in M["protected_source_pins"].items(): assert digest(R/path)==pin,path
for path,pin in M["protected_git_blobs"].items(): assert git("hash-object",path)==pin,path
for path in M["protected_absent_paths"]: assert not (R/path).exists(),path
for path,rec in M["source_intake_files"].items():
    b=(R/path).read_bytes(); assert len(b)==rec["bytes"] and hashlib.sha256(b).hexdigest()==rec["sha256"],path
for path,pin in M["root_report_git_blobs"].items(): assert git("rev-parse","HEAD:"+path)==pin,path
for path,pin in M["gate_support_sha256"].items(): assert digest(R/path)==pin,path
before={p:digest(R/p) for p in [*M["source_intake_files"],*M["protected_source_pins"]]}
write("SOURCE_PREFLIGHT.json",{"status":"PASS","head":git("rev-parse","HEAD"),"base":M["base_commit"],
 "source_intake_files":len(M["source_intake_files"]),"root_reports":len(M["root_report_git_blobs"]),
 "manifest_sha256":digest(P/"manifest.json"),"actual_verification_invocations":0})
commits=set(M["historical_source_commits"])
for path in git("ls-files").splitlines():
    if pathlib.PurePosixPath(path).name!="source_manifest.json": continue
    manifest=json.loads((R/path).read_bytes())
    source=manifest.get("verified_source_commit") or manifest.get("source_commit")
    if source is None: continue
    assert isinstance(source,str) and re.fullmatch(r"[0-9a-f]{40}",source),path
    commits.add(source)
history=[]
for commit in sorted(commits):
    exists=subprocess.run(["git","cat-file","-e",commit+"^{commit}"],cwd=R,capture_output=True).returncode==0
    if not exists: subprocess.run(["git","fetch","--no-tags","--depth=1","origin",commit],cwd=R,check=True)
    assert subprocess.run(["git","cat-file","-e",commit+"^{commit}"],cwd=R,capture_output=True).returncode==0
    history.append({"commit":commit,"already_present":exists})
write("HISTORICAL_CONTEXTS.json",{"status":"PASS","commits":history})
sys.path.insert(0,str(R/"tools"))
outputs=tuple(importlib.import_module("research_catalog").OUTPUTS)
assert outputs and len(set(outputs))==len(outputs)
for path in outputs:
    p=pathlib.PurePosixPath(path);assert not p.is_absolute() and ".." not in p.parts
commands=[
 ["python3","-B","-m","unittest","discover","-s","tools","-p","test_*.py"],
 ["python3","tools/research_catalog.py","--write"],
 ["python3","tools/research_catalog.py","--check"],
 ["python3","tools/check_references.py","--check"],
 ["python3","tools/audit_checkpoints.py","--check"],
 ["python3","tools/audit_preservation.py","--check"],
 ["python3","calculation/new_structures/U44/test_alert_check.py"]]
steps=[]
for i,cmd in enumerate(commands):
    t=time.monotonic()
    with (G/("metadata_%02d.log"%i)).open("xb") as log:
        completed=subprocess.run(cmd,cwd=R,stdout=log,stderr=subprocess.STDOUT)
    steps.append({"command":cmd,"returncode":completed.returncode,"wall_seconds":time.monotonic()-t,
                  "log_sha256":digest(G/("metadata_%02d.log"%i))})
    write("METADATA_STEPS.json",{"status":"RUNNING" if completed.returncode==0 else "FAILED","steps":steps})
    if completed.returncode: raise SystemExit(completed.returncode)
assert before=={p:digest(R/p) for p in before},"Canonical source changed during metadata preparation."
changed_worktree=set(git("diff","--name-only","--no-renames","HEAD").splitlines())
assert changed_worktree<=set(outputs),sorted(changed_worktree-set(outputs))
assert not git("ls-files","--others","--exclude-standard"),"Unexpected untracked file."
with (G/"generated_catalog.patch").open("xb") as patch:
    subprocess.run(["git","diff","--binary","--no-ext-diff","--no-renames","HEAD","--",*outputs],cwd=R,stdout=patch,check=True)
catalog={}
for path in outputs:
    src=R/path;dst=G/"generated_catalog"/path;dst.parent.mkdir(parents=True,exist_ok=True)
    shutil.copyfile(src,dst);catalog[path]={"sha256":digest(dst),"bytes":dst.stat().st_size}
write("GENERATED_CATALOG.json",{"status":"GENERATED_AND_CHECKED","outputs_from":"research_catalog.OUTPUTS",
 "files":catalog,"patch_sha256":digest(G/"generated_catalog.patch"),"manual_generated_edits":False})
write("METADATA_RECEIPT.json",{"status":"PASS","steps":steps,"source_inputs_unchanged":True,
 "changed_worktree_paths":sorted(changed_worktree),"catalog_output_count":len(outputs),
 "wall_seconds":time.monotonic()-start,"canonical_changed_verifier_invoked":False,"P196_decided":False})
print(json.dumps({"status":"METADATA_PASS","evidence":str(G),"generated_outputs":len(outputs)}),flush=True)
