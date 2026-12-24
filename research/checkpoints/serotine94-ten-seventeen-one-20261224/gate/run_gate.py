#!/usr/bin/env python3
"""One new R94 module through the unchanged canonical verifier. No dependency reconstruction."""
import argparse, base64, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, urllib.request
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
LEAN=ROOT/"lean"
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
TARGET="P196.Direct196Nongrowth.TenSeventeenOneInverse"
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
FOUNDATION="P196.Foundations.LychrelDigitSums"
SOURCE_SHA="5c5ad5d13ce5fe0f354380eb80c6b1ca73ebbd8b0492a31a27e8e6d2c9bb74b6"
PKEY="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"
FKEY="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED={"propext","Classical.choice","Quot.sound"}
PROJECT="Direct196TenSeventeenOneInverse"
ENDPOINTS=["Direct196TenSeventeenOne.prefix_ten_seventeen_one_inverse","Direct196TenSeventeenOne.prefix_five_eight_ten_nongrowth_inverse","Direct196TenSeventeenOne.prefix_five_eight_ten_overflow_inverse","Direct196TenSeventeenOne.prefix_five_eight_ten_inverse"]
MANIFEST=json.loads((HERE/"gate_manifest.json").read_text())
DEPS=json.loads((HERE/"dependency-carriers.json").read_text())
def sha(data): return hashlib.sha256(data).hexdigest()
def save(name,data):
    p=OUT/name;p.parent.mkdir(parents=True,exist_ok=True)
    tmp=p.with_name(p.name+".tmp");tmp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n");os.replace(tmp,p)
def mbase(m): return LEAN/".lake/build/lib/lean"/m.replace(".","/")
def key(m):
    p=mbase(m)
    if not p.with_suffix(".olean").is_file() or not p.with_suffix(".trace").is_file(): return None
    h=hashlib.sha256((LEAN/"lean-toolchain").read_text().strip().encode())
    h.update(p.with_suffix(".olean").read_bytes())
    if p.with_suffix(".trace").exists(): h.update(p.with_suffix(".trace").read_bytes())
    return h.hexdigest()
def run(name,cmd,cwd=ROOT,timeout=1200):
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,)*2)
        resource.setrlimit(resource.RLIMIT_STACK,(64*1024**2,)*2)
        resource.setrlimit(resource.RLIMIT_CPU,(1200,)*2)
        resource.setrlimit(resource.RLIMIT_CORE,(0,0))
        os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
    rec={"command":cmd,"cwd":str(cwd),"status":"running","started_at":time.time(),
         "cpu_affinity":[min(os.sched_getaffinity(0))],"wall_seconds_limit":timeout,
         "address_space_bytes":8*1024**3,"stack_bytes":64*1024**2}
    save(name+".json",rec);t=time.monotonic();log=OUT/(name+".log")
    try:
        with log.open("wb") as stream:
            p=subprocess.Popen(cmd,cwd=cwd,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
            rec["pid"]=p.pid;save(name+".json",rec)
            try: rec["returncode"]=p.wait(timeout=timeout)
            except subprocess.TimeoutExpired:
                os.killpg(p.pid,signal.SIGKILL);p.wait();rec.update(returncode=124,timeout=True)
    except Exception as exc:
        rec["launch_error"]=type(exc).__name__;raise
    finally:
        rec["elapsed_seconds"]=time.monotonic()-t
        rec["status"]="passed" if rec.get("returncode")==0 else "failed"
        if log.exists(): rec.update(log_sha256=sha(log.read_bytes()),log_bytes=log.stat().st_size)
        save(name+".json",rec);print(json.dumps({"stage":name,**rec}),flush=True)
        if log.exists(): print(log.read_text(errors="replace"),flush=True)
    assert rec["returncode"]==0,name+" failed; actual output preserved"
    return log.read_text(errors="replace")
def relative(name):
    assert isinstance(name,str) and name and "\\" not in name
    p=pathlib.PurePosixPath(name)
    assert not p.is_absolute() and all(x not in ("",".","..") for x in name.split("/"))
    return p
def match(data,pin,label):
    assert len(data)==pin["bytes"] and sha(data)==pin["sha256"],"Byte identity mismatch: "+label
def allowed_cache_files(module):
    source="lean/"+module.replace(".","/")+".lean"
    lib="lean/.lake/build/lib/lean/"+module.replace(".","/")
    ir="lean/.lake/build/ir/"+module.replace(".","/")
    return {source}|{lib+x for x in [".olean",".trace",".ilean",".ilean.hash",".olean.hash"]}|{ir+x for x in [".c",".c.hash"]}
def check_imports():
    for row in DEPS["modules"]:
        for pin in row["files"]:
            p=ROOT/relative(pin["path"])
            assert p.is_file() and not p.is_symlink(),pin["path"]
            match(p.read_bytes(),pin,pin["path"])
        assert key(row["module"])==row["replay_key"]
    assert key(FOUNDATION)==FKEY and key(PREFIX)==PKEY==DEPS["prefix_replay_key"]
def preflight():
    assert sha((HERE/"gate_manifest.json").read_bytes())==os.environ["P196_EXPECTED_MANIFEST_SHA256"],"Manifest pin mismatch"
    assert MANIFEST["base_commit"]==os.environ["BASE_COMMIT"]
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    assert MANIFEST["target"]==TARGET and MANIFEST["project"]==PROJECT and MANIFEST["endpoints"]==ENDPOINTS
    for row in MANIFEST["files"]:
        p=ROOT/relative(row["path"])
        assert p.is_file() and not p.is_symlink(),row["path"]
        match(p.read_bytes(),row,row["path"])
    assert DEPS["status"]=="READY_EXACT_ACCEPTED_PAIR" and DEPS["archive"] is not None and DEPS["receipt_members"] is not None and DEPS["prefix_replay_key"] is not None,"LAUNCH_BLOCKED: exact accepted carrier and receipt pins are missing"
    assert [r["module"] for r in DEPS["modules"]]==[FOUNDATION,PREFIX]
    assert sha((LEAN/(TARGET.replace(".","/")+".lean")).read_bytes())==SOURCE_SHA
    for row in DEPS["modules"]:
        assert row["files"] and row["replay_key"],"LAUNCH_BLOCKED: missing accepted cache companions"
        p=LEAN/(row["module"].replace(".","/")+".lean")
        assert p.stat().st_size==row["source_bytes"] and sha(p.read_bytes())==row["source_sha256"]
    for path in ["tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml","lean/lakefile.lean","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml"]:
        old=subprocess.run(["git","show",os.environ["BASE_COMMIT"]+":"+path],cwd=ROOT,capture_output=True)
        if old.returncode==0: assert (ROOT/path).read_bytes()==old.stdout,path
        else: assert not (ROOT/path).exists(),path
    assert (LEAN/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0"
    sourcepath="lean/"+TARGET.replace(".","/")+".lean";regpath="lean/registry.d/"+PROJECT+".json"
    changed=subprocess.check_output(["git","diff","--name-only","--no-renames",os.environ["BASE_COMMIT"],"--","lean"],cwd=ROOT,text=True).splitlines()
    assert set(changed)=={sourcepath,regpath},"Exactly core source and its registry must change"
    assert not subprocess.check_output(["git","ls-files","--others","--exclude-standard","--","lean"],cwd=ROOT,text=True).strip()
    assert re.findall(r"(?m)^import\s+([\w.]+)\s*$",(ROOT/sourcepath).read_text())==[PREFIX]
    reg=json.loads((ROOT/regpath).read_text());assert set(reg)=={PROJECT}
    project=reg[PROJECT];assert project["roots"]==[TARGET] and project["modules"]==[TARGET] and project["endpoints"]==ENDPOINTS
    assert project["endpoint_modules"]=={n:TARGET for n in ENDPOINTS}
    assert not mbase(TARGET).with_suffix(".olean").exists(),"Target object must be new"
    assert not (LEAN/".lake/kernel-replay-ok.json").exists(),"No imported or invented replay ledger"
    pin=DEPS["original_report"];raw=(ROOT/relative(pin["path"])).read_bytes();match(raw,pin,"original acceptance report")
    report=json.loads(raw)
    assert report["status"]=="passed" and not report["errors"] and report["source_commit"]==pin["source_commit"]
    assert report["toolchain"]=="leanprover/lean4:v4.19.0" and set(report["allowed_axioms"])==ALLOWED
    for phase in ["rules","build","kernel_replay","axioms"]: assert report["phases"][phase]["status"]=="passed"
    for row in DEPS["modules"]: assert report["source_modules_sha256"][row["module"]]==row["source_sha256"]
    keys=report["phases"]["kernel_replay"]["accepted_module_keys"];assert keys[FOUNDATION]==FKEY and keys[PREFIX]==PKEY
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json",{"status":"passed","base":os.environ["BASE_COMMIT"],"source_sha256":SOURCE_SHA,"module":TARGET,"endpoints":ENDPOINTS,"dependency_rebuilds_requested":0,"dependency_replays_requested":0})
def restore():
    pin=DEPS["archive"];assert pin is not None,"LAUNCH_BLOCKED: accepted archive is missing"
    archive=ROOT/relative(pin["path"]);assert archive.is_file() and not archive.is_symlink()
    assert pin["bytes"]<95_000_000
    match(archive.read_bytes(),pin,"accepted pair archive")
    rows=[p for row in DEPS["modules"] for p in row["files"]]
    for row in DEPS["modules"]: assert {p["path"] for p in row["files"]}==allowed_cache_files(row["module"])
    assert len({p["path"] for p in rows})==len(rows)
    receipts=DEPS["receipt_members"]
    assert set(receipts)=={"dependency_acceptance","import_intake","checker_identity","prefix_build_json","prefix_build_log","prefix_replay_json","prefix_replay_log","prefix_audit_json","prefix_audit_log"}
    selected=rows+list(receipts.values());assert len({p["member"] for p in selected})==len(selected)
    with tarfile.open(archive,"r:gz") as tf:
        members=tf.getmembers();assert len({m.name for m in members})==len(members)
        index={m.name:m for m in members}
        for row in selected:
            relative(row["member"]);m=index.get(row["member"])
            assert m is not None and m.isfile() and m.size==row["bytes"] and m.size<64*1024**2,row["member"]
            data=tf.extractfile(m).read(m.size+1);match(data,row,row["member"])
            if "path" in row:
                dest=ROOT/relative(row["path"])
                if row["path"].endswith(".lean"): assert dest.read_bytes()==data
                else:
                    dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
            else:
                name=next(k for k,v in receipts.items() if v is row)
                suffix=".log" if name.endswith("_log") else ".json"
                (OUT/("dependency-"+name+suffix)).write_bytes(data)
    intake=json.loads((OUT/"dependency-import_intake.json").read_text())
    dep=json.loads((OUT/"dependency-dependency_acceptance.json").read_text())
    checker=json.loads((OUT/"dependency-checker_identity.json").read_text())
    assert intake["status"]=="passed" and intake["foundation_key"]==FKEY
    assert checker["source_commit"]==CHECKER_COMMIT and checker["toolchain"]=="leanprover/lean4:v4.19.0"
    assert dep["status"]=="freshly-checked-regeneration","This packet binds the actual R92 regeneration receipt"
    assert dep["source_sha256"]==DEPS["modules"][1]["source_sha256"]
    assert dep["prefix_key"]==DEPS["prefix_replay_key"]
    assert dep["object_sha256"]==sha(mbase(PREFIX).with_suffix(".olean").read_bytes())
    assert dep["trace_sha256"]==sha(mbase(PREFIX).with_suffix(".trace").read_bytes())
    assert dep["observed_axioms"] and all(set(a)<=ALLOWED for a in dep["observed_axioms"].values())
    for name in ["prefix_build","prefix_replay","prefix_audit"]:
        rec=json.loads((OUT/("dependency-"+name+"_json.json")).read_text())
        log=(OUT/("dependency-"+name+"_log.log")).read_bytes()
        assert rec["returncode"]==0 and not rec.get("timeout") and rec["log_sha256"]==sha(log),name
    replay=json.loads((OUT/"dependency-prefix_replay_json.json").read_text())
    cmd=replay["command"]
    assert cmd[:2]==["lake","env"] and len(cmd)==4 and cmd[-1]==PREFIX and pathlib.Path(cmd[-2]).name=="lean4checker"
    check_imports()
    save("import-intake.json",{"status":"EXACT_ACCEPTED_PAIR_RESTORED","archive_sha256":pin["sha256"],
      "foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX),"dependency_rebuilds_requested":0,
      "dependency_replays_requested":0,"replay_ledger_written":False})
def official_checker():
    d=LEAN/".lake/lean4checker";assert not d.exists(),"Checker must be built in this fresh gate"
    run("official-checker-init",["git","init",str(d)])
    run("official-checker-remote",["git","remote","add","origin","https://github.com/leanprover/lean4checker"],cwd=d)
    run("official-checker-fetch",["git","fetch","--depth","1","origin",CHECKER_COMMIT],cwd=d)
    run("official-checker-checkout",["git","checkout","--detach","FETCH_HEAD"],cwd=d)
    actual=subprocess.check_output(["git","rev-parse","HEAD"],cwd=d,text=True).strip();assert actual==CHECKER_COMMIT
    assert (d/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0"
    run("official-checker-build",["lake","build","Lean4Checker","lean4checker"],cwd=d)
    run("official-checker-source-unchanged",["git","diff","--exit-code","HEAD","--"],cwd=d)
    exe=d/".lake/build/bin/lean4checker";assert exe.is_file()
    save("official-checker-identity.json",{"source_commit":actual,"executable_sha256":sha(exe.read_bytes()),"toolchain":(LEAN/"lean-toolchain").read_text().strip()})
    return exe
def axiom_audit(name,source,expected):
    destination=OUT/(name+".lean");shutil.copyfile(source,destination)
    raw=run(name,["lake","env","lean","-j1","-s65536","-DwarningAsError=true",
        "-DautoImplicit=false","-DElab.async=false","-o",str(OUT/(name+".olean")),str(destination)],cwd=LEAN)
    raw=raw.replace("\n "," ");observed={}
    for endpoint in expected:
        pattern=re.escape("'"+endpoint+"'")+r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches=list(re.finditer(pattern,raw));assert len(matches)==1,endpoint
        axioms=[x.strip() for x in (matches[0].group(1) or "").split(",") if x.strip()]
        assert set(axioms)<=ALLOWED,(endpoint,axioms);observed[endpoint]=axioms
    all_names=re.findall(r"^'(.+)' (?:depends on axioms:|does not depend on any axioms)",raw,re.M)
    assert len(all_names)==len(expected) and set(all_names)==set(expected)
    return observed
def verify():
    check_imports()
    identity=json.loads((OUT/"official-checker-identity.json").read_text())
    exe=LEAN/".lake/lean4checker/.lake/build/bin/lean4checker"
    assert identity["source_commit"]==CHECKER_COMMIT and identity["toolchain"]=="leanprover/lean4:v4.19.0"
    assert sha(exe.read_bytes())==identity["executable_sha256"]
    assert os.environ.get("LEAN4CHECKER")==str(exe)
    sysroot=pathlib.Path(os.environ["LEAN_SYSROOT"]);runtime=MANIFEST["runtime"]
    assert sha((sysroot/"bin/lean").read_bytes())==runtime["compiler_sha256"]
    assert sha((sysroot/"lib/lean/libleanshared.so").read_bytes())==runtime["libleanshared_sha256"]
    assert os.environ["LEAN_NUM_THREADS"]=="1" and os.environ["KERNEL_REPLAY_JOBS"]=="1" and os.environ["KERNEL_REPLAY_BATCH_SIZE"]=="1"
    # Lake 4.19 exits with code 3 before executing a stale build closure.
    run("accepted-dependency-no-build",["lake","--no-build","build",FOUNDATION,PREFIX],cwd=LEAN)
    check_imports()
    run("canonical-verifier",["python3","tools/verify.py","--changed",os.environ["BASE_COMMIT"],"--report-json",str(OUT/"verification.json")])
    check_imports()
    report=json.loads((OUT/"verification.json").read_text())
    assert report["status"]=="passed" and not report["errors"] and report["mode"]=="changed"
    assert report["base"]==os.environ["BASE_COMMIT"] and not report.get("full_check_reasons")
    assert report["source_modules_sha256"][TARGET]==SOURCE_SHA
    assert report["requested_build_modules"]==[TARGET] and report["requested_audit_projects"]==[PROJECT]
    for phase in ["rules","build","kernel_replay","axioms"]: assert report["phases"][phase]["status"]=="passed"
    assert report["phases"]["build"]["selected_module_count"]==1
    replay=report["phases"]["kernel_replay"]
    assert not replay["errors"] and replay["incomplete_count"]==0
    assert replay["module_count"]==1 and replay["requested_replay_count"]==1 and replay["accepted_unchanged_count"]==0
    target_key=key(TARGET);assert target_key is not None and replay["accepted_module_keys"]=={TARGET:target_key}
    assert report["phases"]["axioms"]["endpoint_entries_checked"]==4
    assert set(report["endpoint_audits"])=={PROJECT}
    audit=report["endpoint_audits"][PROJECT]
    assert audit["requested"]==ENDPOINTS and set(audit["observed_axioms"])==set(ENDPOINTS)
    assert all(set(a)<=ALLOWED for a in audit["observed_axioms"].values())
    observed=axiom_audit("target-imported-type-audit",HERE/"ImportedAudit.lean.txt",ENDPOINTS)
    check_imports();assert key(TARGET)==target_key,"Target object/trace changed during imported audit"
    assert sha(exe.read_bytes())==identity["executable_sha256"]
    save("acceptance.json",{"status":"passed","source_commit":os.environ["GITHUB_SHA"],"base":os.environ["BASE_COMMIT"],
      "source_sha256":SOURCE_SHA,"target":TARGET,"target_key":target_key,"endpoints":ENDPOINTS,
      "canonical_axioms":audit["observed_axioms"],"imported_explicit_type_axioms":observed,
      "canonical_report_sha256":sha((OUT/"verification.json").read_bytes()),
      "foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX),"dependency_rebuilds_requested":0,
      "dependency_replays_requested":0,"p196":"UNRESOLVED"})
def collect():
    for m in [TARGET,PREFIX,FOUNDATION]:
        p=mbase(m);ir=LEAN/".lake/build/ir"/m.replace(".","/")
        paths=[LEAN/(m.replace(".","/")+".lean")]+list(p.parent.glob(p.name+".*"))+list(ir.parent.glob(ir.name+".*"))
        for path in paths:
            if path.is_file() and not path.is_symlink():
                dest=OUT/"actual-files"/path.relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    ledger=LEAN/".lake/kernel-replay-ok.json"
    if ledger.exists(): shutil.copy2(ledger,OUT/"actual-kernel-replay-ok.json")
    controls=[HERE/"run_gate.py",HERE/"persist.py",HERE/"gate_manifest.json",HERE/"dependency-carriers.json",HERE/"ImportedAudit.lean.txt",
      HERE/"original-accepted-report.json",ROOT/"lean/registry.d"/(PROJECT+".json"),
      ROOT/".github/workflows/serotine94-ten-seventeen-one.yml",ROOT/"tools/verify.py",
      ROOT/"tools/lean_source.py",LEAN/"lean-toolchain",LEAN/"lakefile.toml",LEAN/"lake-manifest.json"]
    for path in controls:
        if path.is_file() and not path.is_symlink():
            dest=OUT/"actual-files"/path.relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    checker=LEAN/".lake/lean4checker/.lake/build/bin/lean4checker"
    omission={"status":"DUPLICATE_TOOLING_EXECUTABLE_NOT_COPIED","runtime_path":str(checker),
      "expected_source_commit":CHECKER_COMMIT,"identity_receipt":"official-checker-identity.json",
      "build_log":"official-checker-build.log","mathematical_files_omitted":[],
      "scope":"Only duplicate official checker executable bytes are omitted. Mathematical source, object, trace, log and receipt files remain in the evidence."}
    if checker.is_file():
        omission.update(binary_bytes=checker.stat().st_size,binary_sha256=sha(checker.read_bytes()))
    else: omission["status"]="TOOLING_EXECUTABLE_NOT_AVAILABLE"
    identity=OUT/"official-checker-identity.json"
    if identity.is_file(): omission["identity_receipt_sha256"]=sha(identity.read_bytes())
    save("tooling-byte-omission.json",omission)
    if (OUT/"import-intake.json").exists():
        try:
            check_imports();save("import-postcheck.json",{"status":"passed","foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX)})
        except Exception as exc:
            save("import-postcheck.json",{"status":"failed","error":str(exc)})
            if (OUT/"acceptance.json").exists(): (OUT/"acceptance.json").rename(OUT/"acceptance-invalidated.json")
    save("SHA256SUMS.json",{str(p.relative_to(OUT)):{"sha256":sha(p.read_bytes()),"bytes":p.stat().st_size} for p in sorted(OUT.rglob("*")) if p.is_file() and p.name!="SHA256SUMS.json"})
    print(json.dumps({"evidence_directory":str(OUT),"mathematical_acceptance_present":(OUT/"acceptance.json").exists(),"p196":"UNRESOLVED"}),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("stage",choices=["preflight","restore","official_checker","verify","collect"])
    args=p.parse_args()
    try: globals()[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc)})
        raise
