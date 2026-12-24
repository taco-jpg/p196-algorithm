#!/usr/bin/env python3
"""Recover one imported-type audit, then verify two new modules canonically; reuse exact accepted imports."""
import argparse, base64, hashlib, json, os, pathlib, re, resource, shutil, signal, subprocess, tarfile, time, urllib.request
ROOT=pathlib.Path(os.environ["GITHUB_WORKSPACE"]).resolve()
LEAN=ROOT/"lean"
HERE=pathlib.Path(__file__).resolve().parent
OUT=pathlib.Path(os.environ["RUNNER_TEMP"])/"r94-evidence"
OUT.mkdir(parents=True,exist_ok=True)
CORE="P196.Direct196Nongrowth.TenSeventeenOneInverse"
TARGETS=["P196.Direct196Nongrowth.TenSeventeenOneAncestralInverse","P196.Direct196Nongrowth.TenSeventeenOneAncestralExtension"]
PREFIX="P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
FOUNDATION="P196.Foundations.LychrelDigitSums"
SOURCE_PINS={"P196.Direct196Nongrowth.TenSeventeenOneAncestralInverse":{"bytes":12676,"sha256":"4f92a3721da842ea15863eb90033b9e451c8768cc13917efb9fac4a1c62e065e"},"P196.Direct196Nongrowth.TenSeventeenOneAncestralExtension":{"bytes":8082,"sha256":"fc64fb2a78c3d9551b7573273179db796901d654db057b5c98b127dc5c6706a2"}}
CKEY="bfff48dc45a3c15898135ab531df376f8d287a7c091e82cc948bdbcb7422a33c"
PKEY="f6bfa0ed8501ca1a0ae8cf7c14e50037993b3546423deef0e2d52b317625b0a9"
FKEY="24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"
CHECKER_COMMIT="e11f65c651edd58d68ba260015d2bfde5102cd7f"
ALLOWED={"propext","Classical.choice","Quot.sound"}
PROJECT="Direct196TenSeventeenOneAncestralLayers"
CORE_PROJECT="Direct196TenSeventeenOneInverse"
ENDPOINTS=["Direct196TenSeventeenOne.AncestralInverse.incoming_fourteen","Direct196TenSeventeenOne.AncestralInverse.incoming_seven","Direct196TenSeventeenOne.AncestralInverse.incoming_three","Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_nongrowth","Direct196TenSeventeenOne.AncestralExtension.three_ten_sixteen_overflow","Direct196TenSeventeenOne.AncestralExtension.incoming_twelve_survivors"]
CORE_ENDPOINTS=["Direct196TenSeventeenOne.prefix_ten_seventeen_one_inverse","Direct196TenSeventeenOne.prefix_five_eight_ten_nongrowth_inverse","Direct196TenSeventeenOne.prefix_five_eight_ten_overflow_inverse","Direct196TenSeventeenOne.prefix_five_eight_ten_inverse"]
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
    assert key(CORE)==CKEY==DEPS["core_canonical_report"]["replay_key"]
def accepted_report(report,modules,project,endpoints,base,source_commit,source_pins):
    assert report["status"]=="passed" and not report["errors"] and report["mode"]=="changed"
    assert report["base"]==base and report["source_commit"]==source_commit and not report.get("full_check_reasons")
    assert report["toolchain"]=="leanprover/lean4:v4.19.0" and set(report["allowed_axioms"])==ALLOWED
    assert report["requested_build_modules"]==sorted(modules) and report["requested_audit_projects"]==[project]
    for module in modules: assert report["source_modules_sha256"][module]==source_pins[module]["sha256"]
    for phase in ["rules","build","kernel_replay","axioms"]: assert report["phases"][phase]["status"]=="passed"
    assert report["phases"]["build"]["returncode"]==0 and report["phases"]["build"]["selected_module_count"]==len(modules)
    replay=report["phases"]["kernel_replay"]
    assert not replay["errors"] and replay["incomplete_count"]==0
    assert replay["module_count"]==len(modules) and replay["requested_replay_count"]==len(modules) and replay["accepted_unchanged_count"]==0
    assert set(replay["accepted_module_keys"])==set(modules)
    assert report["phases"]["axioms"]["endpoint_entries_checked"]==len(endpoints)
    assert set(report["endpoint_audits"])=={project}
    audit=report["endpoint_audits"][project]
    assert audit["requested"]==endpoints and set(audit["observed_axioms"])==set(endpoints)
    assert all(set(a)<=ALLOWED for a in audit["observed_axioms"].values())
    return replay["accepted_module_keys"],audit["observed_axioms"]
def preflight():
    assert sha((HERE/"gate_manifest.json").read_bytes())==os.environ["P196_EXPECTED_MANIFEST_SHA256"],"Manifest pin mismatch"
    assert MANIFEST["base_commit"]==os.environ["BASE_COMMIT"]=="bd283fb86571a2f697378c3b2975526687a85eb9"
    assert os.environ["GITHUB_REF_NAME"]==MANIFEST["finite_branch"]
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==os.environ["GITHUB_SHA"]
    assert MANIFEST["targets"]==TARGETS and MANIFEST["project"]==PROJECT and MANIFEST["endpoints"]==ENDPOINTS
    for row in MANIFEST["files"]:
        p=ROOT/relative(row["path"])
        assert p.is_file() and not p.is_symlink(),row["path"]
        match(p.read_bytes(),row,row["path"])
    assert DEPS["status"]=="READY_EXACT_ACCEPTED_CLOSURE" and DEPS["archive"] is not None and DEPS["receipt_members"] is not None,"LAUNCH_BLOCKED: exact accepted carrier and receipt pins are missing"
    assert [r["module"] for r in DEPS["modules"]]==[FOUNDATION,PREFIX,CORE]
    for module in TARGETS: match((LEAN/(module.replace(".","/")+".lean")).read_bytes(),SOURCE_PINS[module],module)
    for row in DEPS["modules"]:
        assert row["files"] and row["replay_key"],"LAUNCH_BLOCKED: missing accepted cache companions"
        p=LEAN/(row["module"].replace(".","/")+".lean")
        assert p.stat().st_size==row["source_bytes"] and sha(p.read_bytes())==row["source_sha256"]
    for path in ["tools/verify.py","tools/lean_source.py","lean/lean-toolchain","lean/lakefile.toml","lean/lakefile.lean","lean/lake-manifest.json","lean/registry.json",".github/workflows/verify.yml"]:
        old=subprocess.run(["git","show",os.environ["BASE_COMMIT"]+":"+path],cwd=ROOT,capture_output=True)
        if old.returncode==0: assert (ROOT/path).read_bytes()==old.stdout,path
        else: assert not (ROOT/path).exists(),path
    assert (LEAN/"lean-toolchain").read_text().strip()=="leanprover/lean4:v4.19.0"
    sources={"lean/"+module.replace(".","/")+".lean" for module in TARGETS}
    regpath="lean/registry.d/"+PROJECT+".json"
    changed=subprocess.check_output(["git","diff","--name-only","--no-renames",os.environ["BASE_COMMIT"],"--","lean"],cwd=ROOT,text=True).splitlines()
    assert set(changed)==sources|{regpath},"Exactly the two new sources and their new registry must change"
    assert not subprocess.check_output(["git","ls-files","--others","--exclude-standard","--","lean"],cwd=ROOT,text=True).strip()
    expected_imports={TARGETS[0]:[CORE],TARGETS[1]:[TARGETS[0]],CORE:[PREFIX],PREFIX:[FOUNDATION],FOUNDATION:["Std"]}
    for module,imports in expected_imports.items():
        source=LEAN/(module.replace(".","/")+".lean")
        assert re.findall(r"(?m)^import\s+([\w.]+)\s*$",source.read_text())==imports,module
    reg=json.loads((ROOT/regpath).read_text());assert set(reg)=={PROJECT}
    project=reg[PROJECT];assert project["roots"]==TARGETS and project["modules"]==TARGETS and project["endpoints"]==ENDPOINTS
    assert project["endpoint_modules"]=={n:TARGETS[0 if i<3 else 1] for i,n in enumerate(ENDPOINTS)}
    for module in TARGETS: assert not mbase(module).with_suffix(".olean").exists(),"New target object already exists"
    assert not (LEAN/".lake/kernel-replay-ok.json").exists(),"No imported or invented replay ledger"
    pin=DEPS["original_report"];raw=(ROOT/relative(pin["path"])).read_bytes();match(raw,pin,"original acceptance report")
    report=json.loads(raw)
    assert report["status"]=="passed" and not report["errors"] and report["source_commit"]==pin["source_commit"]
    assert report["toolchain"]=="leanprover/lean4:v4.19.0" and set(report["allowed_axioms"])==ALLOWED
    for phase in ["rules","build","kernel_replay","axioms"]: assert report["phases"][phase]["status"]=="passed"
    for row in DEPS["modules"][:2]: assert report["source_modules_sha256"][row["module"]]==row["source_sha256"]
    keys=report["phases"]["kernel_replay"]["accepted_module_keys"];assert keys[FOUNDATION]==FKEY and keys[PREFIX]==PKEY
    pin=DEPS["core_canonical_report"];raw=(ROOT/relative(pin["path"])).read_bytes();match(raw,pin,"actual core canonical report")
    core_pin={"sha256":DEPS["modules"][2]["source_sha256"]}
    core_keys,_=accepted_report(json.loads(raw),[CORE],CORE_PROJECT,CORE_ENDPOINTS,pin["base_commit"],pin["source_commit"],{CORE:core_pin})
    assert core_keys=={CORE:CKEY}
    match((HERE/"ImportedAudit.lean.txt").read_bytes(),DEPS["core_type_audit"],"unchanged core explicit-type audit")
    assert "LEAN4CHECKER" not in os.environ
    save("preflight.json",{"status":"passed","base":os.environ["BASE_COMMIT"],"source_pins":SOURCE_PINS,"modules":TARGETS,"endpoints":ENDPOINTS,
      "core_canonical_report_sha256":pin["sha256"],"core_supplemental_type_audit":"PENDING_PATH_ONLY_RECOVERY",
      "dependency_rebuilds_requested":0,"dependency_replays_requested":0})
def restore():
    pin=DEPS["archive"];assert pin is not None,"LAUNCH_BLOCKED: accepted archive is missing"
    archive=ROOT/relative(pin["path"]);assert archive.is_file() and not archive.is_symlink()
    assert pin["bytes"]<95_000_000
    match(archive.read_bytes(),pin,"accepted three-module archive")
    rows=[p for row in DEPS["modules"] for p in row["files"]]
    for row in DEPS["modules"]: assert {p["path"] for p in row["files"]}==allowed_cache_files(row["module"])
    assert len({p["path"] for p in rows})==len(rows)
    receipts=DEPS["receipt_members"]
    assert set(receipts)=={"dependency_acceptance","import_intake","checker_identity","prefix_build_json","prefix_build_log","prefix_replay_json","prefix_replay_log","prefix_audit_json","prefix_audit_log",
      "core_canonical_report","core_canonical_run_json","core_canonical_run_log","core_original_ledger","core_failed_type_audit_json","core_failed_type_audit_log","core_checker_identity","core_runtime_identity"}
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
    core_pin=DEPS["core_canonical_report"]
    original_report=(OUT/"dependency-core_canonical_report.json").read_bytes()
    assert original_report==(ROOT/relative(core_pin["path"])).read_bytes()
    core_keys,_=accepted_report(json.loads(original_report),[CORE],CORE_PROJECT,CORE_ENDPOINTS,core_pin["base_commit"],core_pin["source_commit"],
      {CORE:{"sha256":DEPS["modules"][2]["source_sha256"]}})
    assert core_keys=={CORE:CKEY}
    original_run=json.loads((OUT/"dependency-core_canonical_run_json.json").read_text())
    original_log=(OUT/"dependency-core_canonical_run_log.log").read_bytes()
    assert original_run["status"]=="passed" and original_run["returncode"]==0 and not original_run.get("timeout")
    assert original_run["log_sha256"]==sha(original_log)
    assert original_run["command"][:4]==["python3","tools/verify.py","--changed",core_pin["base_commit"]]
    assert json.loads((OUT/"dependency-core_original_ledger.json").read_text())=={CORE:CKEY}
    failed=json.loads((OUT/"dependency-core_failed_type_audit_json.json").read_text())
    failed_log=(OUT/"dependency-core_failed_type_audit_log.log").read_bytes()
    assert failed["status"]=="failed" and failed["returncode"]!=0 and failed["log_sha256"]==sha(failed_log)
    assert b"must be contained in root directory" in failed_log
    old_checker=json.loads((OUT/"dependency-core_checker_identity.json").read_text())
    assert old_checker["source_commit"]==CHECKER_COMMIT and old_checker["toolchain"]=="leanprover/lean4:v4.19.0"
    old_runtime=json.loads((OUT/"dependency-core_runtime_identity.json").read_text())
    assert old_runtime["files"]=={"bin/lean":MANIFEST["runtime"]["compiler_sha256"],"lib/lean/libleanshared.so":MANIFEST["runtime"]["libleanshared_sha256"]}
    assert old_runtime["version"]=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    check_imports()
    assert not (LEAN/".lake/kernel-replay-ok.json").exists(),"Original ledger is evidence only"
    save("import-intake.json",{"status":"EXACT_ACCEPTED_CLOSURE_RESTORED","archive_sha256":pin["sha256"],
      "archive_origin_commit":pin["origin_commit"],"foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX),"core_key":key(CORE),
      "core_canonical_report_sha256":core_pin["sha256"],"core_supplemental_type_audit":"PENDING_PATH_ONLY_RECOVERY",
      "dependency_rebuilds_requested":0,"dependency_replays_requested":0,"replay_ledger_written":False})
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
    stem=name.replace("-","_")
    destination=OUT/(stem+".lean");shutil.copyfile(source,destination)
    raw=run(name,["lake","env","lean","-j1","-s65536","-DwarningAsError=true",
        "-DautoImplicit=false","-DElab.async=false","--root="+str(OUT),
        "-o",str(OUT/(stem+".olean")),str(destination)],cwd=LEAN)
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
    run("accepted-dependency-no-build",["lake","--no-build","build",FOUNDATION,PREFIX,CORE],cwd=LEAN)
    check_imports()
    core_observed=axiom_audit("core-imported-type-audit-recovery",HERE/"ImportedAudit.lean.txt",CORE_ENDPOINTS)
    check_imports()
    assert not (LEAN/".lake/kernel-replay-ok.json").exists(),"No accepted dependency was replayed"
    core_audit_files={}
    for suffix in [".lean",".olean"]:
        path=OUT/("core_imported_type_audit_recovery"+suffix)
        assert path.is_file()
        core_audit_files[path.name]={"bytes":path.stat().st_size,"sha256":sha(path.read_bytes())}
    for suffix in [".json",".log"]:
        path=OUT/("core-imported-type-audit-recovery"+suffix)
        core_audit_files[path.name]={"bytes":path.stat().st_size,"sha256":sha(path.read_bytes())}
    save("core-audit-completion.json",{"status":"passed","source_commit":os.environ["GITHUB_SHA"],
      "module":CORE,"endpoints":CORE_ENDPOINTS,"source_sha256":DEPS["modules"][2]["source_sha256"],
      "accepted_key":CKEY,"original_compile_and_replay_source_commit":DEPS["core_canonical_report"]["source_commit"],
      "original_compile_and_replay_run_id":DEPS["archive"]["run_id"],
      "original_canonical_report_sha256":DEPS["core_canonical_report"]["sha256"],
      "original_evidence_commit":DEPS["archive"]["origin_commit"],
      "original_evidence_archive_sha256":DEPS["archive"]["sha256"],
      "new_supplemental_audit_source_sha256":DEPS["core_type_audit"]["sha256"],
      "explicit_imported_type_axioms":core_observed,"actual_recovery_files":core_audit_files,
      "repair":"Explicit --root for the real evidence directory; original audit source bytes unchanged.",
      "core_recompilations":0,"core_kernel_replays":0,"dependency_rebuilds_requested":0,
      "dependency_replays_requested":0,"p196":"UNRESOLVED"})
    run("canonical-verifier",["python3","tools/verify.py","--changed",os.environ["BASE_COMMIT"],"--report-json",str(OUT/"verification.json")])
    check_imports()
    report=json.loads((OUT/"verification.json").read_text())
    accepted_keys,canonical_axioms=accepted_report(report,TARGETS,PROJECT,ENDPOINTS,
      os.environ["BASE_COMMIT"],os.environ["GITHUB_SHA"],SOURCE_PINS)
    target_keys={module:key(module) for module in TARGETS}
    assert all(target_keys.values()) and accepted_keys==target_keys
    observed=axiom_audit("ancestral-imported-type-audit",HERE/"AncestralImportedAudit.lean.txt",ENDPOINTS)
    check_imports()
    assert {module:key(module) for module in TARGETS}==target_keys,"A new object/trace changed during imported audit"
    assert sha(exe.read_bytes())==identity["executable_sha256"]
    save("acceptance.json",{"status":"passed","source_commit":os.environ["GITHUB_SHA"],"base":os.environ["BASE_COMMIT"],
      "source_pins":SOURCE_PINS,"targets":TARGETS,"target_keys":target_keys,"endpoints":ENDPOINTS,
      "canonical_axioms":canonical_axioms,"imported_explicit_type_axioms":observed,
      "canonical_report_sha256":sha((OUT/"verification.json").read_bytes()),
      "completed_core_supplemental_audit_sha256":sha((OUT/"core-audit-completion.json").read_bytes()),
      "foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX),"core_key":key(CORE),
      "dependency_rebuilds_requested":0,"dependency_replays_requested":0,"p196":"UNRESOLVED"})
def collect():
    for m in TARGETS+[CORE,PREFIX,FOUNDATION]:
        p=mbase(m);ir=LEAN/".lake/build/ir"/m.replace(".","/")
        paths=[LEAN/(m.replace(".","/")+".lean")]+list(p.parent.glob(p.name+".*"))+list(ir.parent.glob(ir.name+".*"))
        for path in paths:
            if path.is_file() and not path.is_symlink():
                dest=OUT/"actual-files"/path.relative_to(ROOT);dest.parent.mkdir(parents=True,exist_ok=True);shutil.copy2(path,dest)
    ledger=LEAN/".lake/kernel-replay-ok.json"
    if ledger.exists(): shutil.copy2(ledger,OUT/"actual-kernel-replay-ok.json")
    controls=[HERE/"run_gate.py",HERE/"persist.py",HERE/"gate_manifest.json",HERE/"dependency-carriers.json",
      HERE/"ImportedAudit.lean.txt",HERE/"AncestralImportedAudit.lean.txt",HERE/"accepted-core-verification.json",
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
            check_imports()
            save("import-postcheck.json",{"status":"passed","foundation_key":key(FOUNDATION),"prefix_key":key(PREFIX),"core_key":key(CORE)})
        except Exception as exc:
            save("import-postcheck.json",{"status":"failed","error":str(exc)})
            for name in ["acceptance","core-audit-completion"]:
                path=OUT/(name+".json")
                if path.exists(): path.rename(OUT/(name+"-invalidated.json"))
    save("SHA256SUMS.json",{str(p.relative_to(OUT)):{"sha256":sha(p.read_bytes()),"bytes":p.stat().st_size} for p in sorted(OUT.rglob("*")) if p.is_file() and p.name!="SHA256SUMS.json"})
    print(json.dumps({"evidence_directory":str(OUT),"mathematical_acceptance_present":(OUT/"acceptance.json").exists(),
      "core_supplemental_audit_completed":(OUT/"core-audit-completion.json").exists(),"p196":"UNRESOLVED"}),flush=True)
if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("stage",choices=["preflight","restore","official_checker","verify","collect"])
    args=p.parse_args()
    try: globals()[args.stage]()
    except Exception as exc:
        save(args.stage+"-failure.json",{"status":"blocked" if str(exc).startswith("LAUNCH_BLOCKED:") else "failed",
          "stage":args.stage,"exception":type(exc).__name__,"message":str(exc)})
        raise
