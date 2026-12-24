#!/usr/bin/env python3
"""Reuse the original mathematics and the unchanged canonical verifier."""
import argparse, base64, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, urllib.request
ROOT=pathlib.Path(__file__).resolve().parents[3]
LEAN=ROOT/"lean"
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r92-evidence"
OUT.mkdir(parents=True,exist_ok=True)
TARGET="P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
FOUNDATION="P196.Foundations.LychrelDigitSums"
SOURCE_SHA="f9e2424ee00c27179d752c52c7d8f779f3f9c9f6d95cbd2a34060d2eb49693f6"
PKEY="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"
FKEY="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED={"propext","Classical.choice","Quot.sound"}
def sha(data): return hashlib.sha256(data).hexdigest()
def save(name,data): (OUT/name).write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
def mbase(m): return LEAN/".lake/build/lib/lean"/m.replace(".","/")
def key(m):
    p=mbase(m)
    if not p.with_suffix(".olean").is_file(): return None
    h=hashlib.sha256((LEAN/"lean-toolchain").read_text().strip().encode())
    h.update(p.with_suffix(".olean").read_bytes())
    if p.with_suffix(".trace").exists(): h.update(p.with_suffix(".trace").read_bytes())
    return h.hexdigest()
def run(name,cmd,cwd=ROOT,timeout=1200):
    rec={"command":cmd,"cwd":str(cwd),"started_at":time.time()}
    save(name+".started.json",rec);t=time.monotonic()
    p=subprocess.Popen(cmd,cwd=cwd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,start_new_session=True)
    try: output,_=p.communicate(timeout=timeout);timed=False
    except subprocess.TimeoutExpired:
        os.killpg(p.pid,signal.SIGKILL);output,_=p.communicate();timed=True
    (OUT/(name+".log")).write_bytes(output)
    rec.update(returncode=p.returncode,timeout=timed,elapsed_seconds=time.monotonic()-t,log_sha256=sha(output),cumulative_child_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    save(name+".json",rec)
    print(output.decode(errors="replace"),flush=True);print(json.dumps({"stage":name,**rec}),flush=True)
    if p.returncode!=0 or timed: raise RuntimeError(name+" failed; original output preserved")
    return output.decode(errors="replace")
def foundation_unchanged(): assert key(FOUNDATION)==FKEY,"Original Foundation object/trace changed"
def preflight():
    assert sha((LEAN/(TARGET.replace(".","/")+".lean")).read_bytes())==SOURCE_SHA
    for m,h in [(PREFIX,"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da"),(FOUNDATION,"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57")]:
        assert sha((LEAN/(m.replace(".","/")+".lean")).read_bytes())==h
    for path in ["tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml"]:
        old=subprocess.run(["git","show",os.environ["BASE_COMMIT"]+":"+path],cwd=ROOT,capture_output=True)
        if old.returncode==0: assert (ROOT/path).read_bytes()==old.stdout,path
        else: assert not (ROOT/path).exists(),path
    assert (LEAN/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0"
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json",{"status":"passed","base":os.environ["BASE_COMMIT"],"original_source_sha256":SOURCE_SHA,"mathematical_author":"researcher10; independent review25","executor":"researcher92","new_endpoints":6})
def restore():
    req=urllib.request.Request("https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/2e4d8dbf1d70580bc265b4ca2388d8cb40586450",headers={"Authorization":"Bearer "+os.environ["GH_TOKEN"],"Accept":"application/vnd.github.raw+json"})
    with urllib.request.urlopen(req,timeout=120) as r: payload=r.read()
    if payload.startswith(b"{"):
        j=json.loads(payload);assert j["encoding"]=="base64";payload=base64.b64decode(j["content"])
    assert len(payload)==15917511 and sha(payload)=="4009e32097055197da9e91532af05b83745e816572bb536a0fe773822873d036"
    archive=pathlib.Path(os.environ["RUNNER_TEMP"])/"r92-original-imports.tar.gz";archive.write_bytes(payload)
    manifest=json.loads((HERE/"original_import_manifest.json").read_text())
    records={x["path"]:x for x in manifest["archive_members"]};restored=[]
    with tarfile.open(archive,"r:gz") as tf:
        members=tf.getmembers();assert all(m.isfile() for m in members)
        assert {m.name for m in members}==set(records)
        for m in members:
            data=tf.extractfile(m).read();rec=records[m.name]
            assert len(data)==rec["bytes"] and sha(data)==rec["sha256"],m.name
            if "P196/Foundations/LychrelDigitSums." in m.name:
                dest=(ROOT/m.name).resolve();assert ROOT in dest.parents
                if m.name.endswith(".lean"): assert dest.read_bytes()==data
                else:
                    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
                    restored.append({"path":m.name,"sha256":sha(data),"bytes":len(data)})
    foundation_unchanged()
    ledger_path=LEAN/".lake/kernel-replay-ok.json"
    ledger=json.loads(ledger_path.read_text()) if ledger_path.exists() else {}
    exact=key(PREFIX)==PKEY and ledger.get(PREFIX)==PKEY
    save("import-intake.json",{"status":"passed","archive_sha256":sha(payload),"validated_members":len(records),"restored_files":restored,"foundation_key":key(FOUNDATION),"prefix_cache_key":key(PREFIX),"prefix_original_acceptance_reused":exact,"cache_outcome":os.environ.get("CACHE_HIT",""),"prefix_recovery_reason":None if exact else "No byte-matched original Prefix object/trace with its genuine acceptance ledger after one exact original-cache restoration. Regenerate only the unchanged source; zero new mathematical credit.","ledger_manually_changed":False})
    print(json.dumps({"foundation_original_key":key(FOUNDATION),"prefix_original_acceptance_reused":exact}),flush=True)
def official_checker():
    d=LEAN/".lake/lean4checker"
    if not d.exists(): run("official-checker-clone",["git","clone","--depth","1","--branch","v4.19.0","https://github.com/leanprover/lean4checker",str(d)])
    actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=d,text=True).strip();assert actual==CHECKER_COMMIT
    run("official-checker-library",["lake","build","Lean4Checker"],cwd=d)
    run("official-checker-executable",["lake","build","lean4checker"],cwd=d)
    exe=d/".lake/build/bin/lean4checker";assert exe.exists()
    save("official-checker-identity.json",{"source_commit":actual,"executable_sha256":sha(exe.read_bytes()),"toolchain":(LEAN/"lean-toolchain").read_text().strip()})
    return exe
def axiom_audit(name,source,expected):
    destination=OUT/(name+".lean");shutil.copyfile(source,destination)
    raw=run(name,["lake","env","lean",str(destination)],cwd=LEAN)
    pairs=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",raw)
    observed={n:re.findall(r"[A-Za-z_][A-Za-z_0-9.]*",ax) for n,ax in pairs}
    observed.update({n:[] for n in re.findall(r"'([^']+)' does not depend on any axioms",raw)})
    assert set(observed)==set(expected),(observed,expected)
    assert all(set(a)<=ALLOWED for a in observed.values())
    return observed
def recover_dependency():
    intake=json.loads((OUT/"import-intake.json").read_text());foundation_unchanged()
    if intake["prefix_original_acceptance_reused"]:
        save("dependency-acceptance.json",{"status":"reused","prefix_key":PKEY,"mathematical_credit":"original theorem"});return
    run("prefix-object-recovery-build",["lake","build",PREFIX],cwd=LEAN)
    foundation_unchanged();exe=official_checker();before=key(PREFIX)
    run("prefix-object-recovery-official-replay",["lake","env",str(exe),PREFIX],cwd=LEAN)
    assert key(PREFIX)==before
    names=json.loads((HERE/"dependency_endpoints.json").read_text())
    obs=axiom_audit("prefix-object-recovery-imported-audit",HERE/"PrefixDependencyAudit.lean.txt",names)
    foundation_unchanged()
    save("dependency-acceptance.json",{"status":"freshly-checked-regeneration","source_sha256":"16c980f7c35972080a9e03e614b763f89082cf1f0da95492be0f5573ef62b1da","prefix_key":before,"object_sha256":sha(mbase(PREFIX).with_suffix(".olean").read_bytes()),"trace_sha256":sha(mbase(PREFIX).with_suffix(".trace").read_bytes()),"observed_axioms":obs,"new_mathematical_credit":0,"ledger_manually_changed":False})
def verify():
    dep=json.loads((OUT/"dependency-acceptance.json").read_text());foundation_unchanged();assert key(PREFIX)==dep["prefix_key"]
    run("target-build",["lake","build",TARGET],cwd=LEAN)
    target_before=key(TARGET)
    run("canonical-verifier",["python3","tools/verify.py","--changed",os.environ["BASE_COMMIT"],"--report-json",str(OUT/"verification.json")])
    foundation_unchanged();assert key(PREFIX)==dep["prefix_key"];assert key(TARGET)==target_before
    report=json.loads((OUT/"verification.json").read_text())
    assert report["status"]=="passed" and not report["errors"] and report["mode"]=="changed"
    assert report["source_modules_sha256"][TARGET]==SOURCE_SHA
    assert report["requested_build_modules"]==[TARGET]
    assert report["requested_audit_projects"]==["Actual196IncomingPredecessorPrefix"]
    replay=report["phases"]["kernel_replay"]
    assert replay["status"]=="passed" and not replay["errors"] and replay["incomplete_count"]==0
    assert replay["module_count"]==1 and replay["requested_replay_count"]==1 and replay["accepted_unchanged_count"]==0
    assert report["phases"]["axioms"]["endpoint_entries_checked"]==6
    audit=report["endpoint_audits"]["Actual196IncomingPredecessorPrefix"]
    assert len(audit["requested"])==6 and set(audit["observed_axioms"])==set(audit["requested"])
    assert all(set(a)<=ALLOWED for a in audit["observed_axioms"].values())
    axiom_audit("target-imported-type-audit",HERE/"ImportedAudit.lean.txt",audit["requested"])
    save("acceptance.json",{"status":"passed","source_commit":subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip(),"source_sha256":SOURCE_SHA,"target_key":key(TARGET),"endpoints":audit["requested"],"axioms":audit["observed_axioms"],"foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX),"p196":"UNRESOLVED"})
def collect():
    for m in [TARGET,PREFIX,FOUNDATION]:
        p=mbase(m);ir=LEAN/".lake/build/ir"/m.replace(".","/")
        paths=[LEAN/(m.replace(".","/")+".lean")]+list(p.parent.glob(p.name+".*"))+list(ir.parent.glob(ir.name+".*"))
        for path in paths:
            if path.is_file():
                dest=OUT/"actual-files"/path.relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    ledger=LEAN/".lake/kernel-replay-ok.json"
    if ledger.exists(): shutil.copy2(ledger,OUT/"actual-kernel-replay-ok.json")
    for path in [HERE/"ImportedAudit.lean.txt",HERE/"PrefixDependencyAudit.lean.txt",ROOT/"lean/registry.d/Actual196IncomingPredecessorPrefix.json",ROOT/"tools/verify.py",ROOT/"tools/lean_source.py",LEAN/"lean-toolchain"]:
        dest=OUT/"actual-files"/path.relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    save("SHA256SUMS.json",{str(p.relative_to(OUT)):{"sha256":sha(p.read_bytes()),"bytes":p.stat().st_size} for p in sorted(OUT.rglob("*")) if p.is_file() and p.name!="SHA256SUMS.json"})
    print(json.dumps({"evidence_directory":str(OUT),"acceptance_present":(OUT/"acceptance.json").exists()}),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("stage",choices=["preflight","restore","recover_dependency","verify","collect"]);a=p.parse_args();globals()[a.stage]()
