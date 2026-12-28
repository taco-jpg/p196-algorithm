from pathlib import Path
import gzip, hashlib, json, os, re, resource, signal, subprocess, time
ROOT=Path("/workspace/scratch/494839441414")
BASE=ROOT/"runtime_pending/remaining_boundaries"
ATTEMPT=BASE/"local_8c24_c1c9_attempt01"
LEAN=ROOT/"runtime_cache/official_lean4_19_0/lean-4.19.0-linux/bin/lean"
IMPORT_ROOT=ROOT/"runtime_cache/accepted_imports"
CONFIG=BASE/"CONFIG.json"
HYDRATION=BASE/"IMPORTS.json"
TOOLCHAIN=ROOT/"runtime_cache/OFFICIAL_LEAN_RUNTIME_IDENTITY.json"
ALLOWED={"propext","Classical.choice","Quot.sound"}
EXPECTED_LEAN={"git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d","bytes":8880,"sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"}
def pin(b):
    return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def dump(p,x,exclusive=False):
    b=(json.dumps(x,indent=2)+"\n").encode()
    with p.open("xb" if exclusive else "wb") as f:f.write(b);f.flush();os.fsync(f.fileno())
    assert p.read_bytes()==b
    return pin(b)
def imported_exact(rows):
    for row in rows:
        p=Path(row["path"])
        assert pin(p.read_bytes())==row["object"],("import identity",row["module"])
        assert p.stat().st_mode & 0o222 == 0,("import writable",row["module"])
config_bytes=CONFIG.read_bytes();config=json.loads(config_bytes)
hydration_bytes=HYDRATION.read_bytes();hydration=json.loads(hydration_bytes)
toolchain_bytes=TOOLCHAIN.read_bytes();toolchain=json.loads(toolchain_bytes)
assert pin(LEAN.read_bytes())==EXPECTED_LEAN==toolchain["executable"]
assert toolchain["archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
assert hydration["status"]=="EXACT_23_ORIGINALS_INSTALLED_READ_ONLY"
assert hydration["source_invocations"]==0 and len(hydration["installed"])==23
assert {r["module"] for r in hydration["installed"]}=={"P196.W20ScalarT240.Spec","P196.W20ScalarT240.Tail","P196.W20ScalarT240.GaugeDraft","P196.PaperCarryCentralizer.Classification","P196.Drafts.Agent120NeutralBandCalibration.A120Base","P196.PaperCarryCentralizer.Words","P196.W20ScalarT240.GaugeLists","P196.W20ScalarT240.ExceptionalPrefix","P196.W20ScalarT240.PrefixPhysical","P196.W20ScalarT240.PrefixTransport","P196.W20ScalarT240.OuterHead","P196.W20ScalarT240.HeadDomains","P196.W20ScalarT240.PrefixWindow45Data","P196.W20ScalarT240.PrefixWindow45Phase45Head4","P196.W20ScalarT240.PrefixWindow45Phase45Head9","P196.W20ScalarT240.PrefixWindow45Phase46","P196.W20ScalarT240.PrefixWindow45Phase47","P196.W20ScalarT240.PrefixWindow45Phase48","P196.W20ScalarT240.PrefixWindow45","P196.W20ScalarT240.OuterSecond","P196.W20ScalarT240.ExceptionalArithmetic","P196.W20ScalarT240.ExceptionalHead","P196.W20ScalarT240.PrefixWindowCaps"}
imported_exact(hydration["installed"])
assert len({r["module"] for r in hydration["installed"]})==23
assert pin((BASE/"AGENTS_CURRENT.md").read_bytes())==config["policy"]
assert len(config["sources"])==2 and sum(len(s["prints"]) for s in config["sources"])==9
for source in config["sources"]:assert pin(Path(source["source_file"]).read_bytes())==source["pin"]
ATTEMPT.mkdir(parents=True,exist_ok=True)
assert not (ATTEMPT/"BATCH_CONSUMED.json").exists(),"attempt already entered; do not replay"
work=ATTEMPT/"work";objects=ATTEMPT/"objects"
work.mkdir(exist_ok=True);objects.mkdir(exist_ok=True)
local_imports=[]
for original in hydration["installed"]:
    copied=objects.joinpath(*original["module"].split(".")).with_suffix(".olean")
    copied.parent.mkdir(parents=True,exist_ok=True)
    assert not copied.exists(),"isolated import target already exists"
    data=Path(original["path"]).read_bytes()
    with copied.open("xb") as out:out.write(data);out.flush();os.fsync(out.fileno())
    os.chmod(copied,0o444)
    assert pin(copied.read_bytes())==original["object"]
    local_imports.append({**original,"path":str(copied),"restored_from":original["path"]})
imported_exact(local_imports)
assert len(list(objects.rglob("*.olean")))==23
batch={"schema":"p196-local-remaining-boundaries-consumed-v1","status":"CONSUMED_BEFORE_FIRST_COMPILER_INVOCATION",
       "owner":"runtime_setup","config":pin(config_bytes),"toolchain":pin(toolchain_bytes),"executable":EXPECTED_LEAN,
       "hydration":pin(hydration_bytes),"authorization":config["authorization"],"scope":config["scope"],
       "limits":config["limits"],"old_source_replays":0,"original_endpoint_requests":0,
       "source_history":"NOT_INVOKED",
       "local_original_imports":local_imports,"runner_delta":"SINGLE_OBJECT_ROOT_EXACT_ORIGINAL_COPY"}
batch_pin=dump(ATTEMPT/"BATCH_CONSUMED.json",batch,True)
results=[];passed=set();batch_started=time.monotonic()
for ordinal,source in enumerate(config["sources"]):
    if any(m not in passed for m in source["depends_on_subjects"]):
        row={"module":source["module"],"source":source["pin"],"status":"BLOCKED_NOT_INVOKED","compiler_invocations":0,"reason":"required current subject did not pass","prior_status":source["prior_status"]}
        results.append(row);continue
    imported_exact(hydration["installed"])
    imported_exact(local_imports)
    for row in results:
        if row["status"]=="PASS":assert pin(Path(row["object_path"]).read_bytes())==row["object"]
    evidence=ATTEMPT/("source_"+str(ordinal));evidence.mkdir()
    source_bytes=Path(source["source_file"]).read_bytes()
    relative=Path(*source["module"].split(".")).with_suffix(".lean")
    staged=work/relative;staged.parent.mkdir(parents=True,exist_ok=True)
    staged.write_bytes(source_bytes);assert pin(staged.read_bytes())==source["pin"]
    (evidence/"SOURCE.lean.txt").write_bytes(source_bytes)
    obj=objects.joinpath(*source["module"].split(".")).with_suffix(".olean")
    obj.parent.mkdir(parents=True,exist_ok=True);assert not obj.exists()
    command=[str(LEAN),"-j1","-o",str(obj),str(relative)]
    intent={"schema":"p196-local-source-consumed-v1","status":"CONSUMED_BEFORE_COMPILER_INVOCATION",
            "module":source["module"],"source":source["pin"],"batch":batch_pin,
            "command":command,"cwd":str(work),"expected_prints":source["prints"],
            "original_imports":[{"module":x["module"],"object":x["object"]} for x in hydration["installed"]],
            "subject_dependencies":[{"module":x["module"],"object":x["object"]} for x in results if x["status"]=="PASS"],
            "executable":EXPECTED_LEAN,"limits":config["limits"],"old_source_replays":0,"original_endpoint_requests":0}
    consumed=dump(evidence/"CONSUMED.json",intent,True)
    stdout=evidence/"STDOUT.txt";stderr=evidence/"STDERR.txt"
    env=dict(os.environ)
    for name in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT"):env.pop(name,None)
    env["LEAN_PATH"]=str(objects)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS,(config["limits"]["address_space_bytes"],)*2)
    started_utc=time.strftime("%Y-%m-%dT%H:%M:%SZ",time.gmtime())
    start=time.monotonic();proc=None;rc=None;termination=None;launch_error=None
    try:
        with stdout.open("xb") as out,stderr.open("xb") as err:
            proc=subprocess.Popen(command,cwd=work,env=env,stdout=out,stderr=err,start_new_session=True,preexec_fn=limits)
            try:rc=proc.wait(timeout=config["limits"]["wall_seconds_per_source"])
            except subprocess.TimeoutExpired:
                termination="WALL_LIMIT";os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
    except BaseException as exc:
        launch_error=repr(exc)
        if proc is not None and proc.poll() is None:os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
    elapsed=time.monotonic()-start
    out_bytes=stdout.read_bytes() if stdout.exists() else b"";err_bytes=stderr.read_bytes() if stderr.exists() else b""
    text=out_bytes.decode("utf-8",errors="strict")
    audits=[{"declaration":m.group(1),"axioms":[a.strip() for a in m.group(2).split(",") if a.strip()]}
            for m in re.finditer(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text,re.S)]
    names_exact=[a["declaration"] for a in audits]==source["prints"]
    audit_ok=names_exact and all(set(a["axioms"])<=ALLOWED for a in audits)
    object_pin=pin(obj.read_bytes()) if obj.exists() else None
    status="PASS" if rc==0 and not launch_error and not termination and audit_ok and object_pin else "FAILURE"
    row={"module":source["module"],"source":source["pin"],"prior_status":source["prior_status"],"status":status,
         "compiler_invocations":1,"consumed":consumed,"command":command,"cwd":str(work),"lean_path":env["LEAN_PATH"],
         "started_utc":started_utc,"elapsed_seconds":elapsed,"returncode":rc,"termination":termination,"launch_error":launch_error,
         "stdout":pin(out_bytes),"stderr":pin(err_bytes),"expected_prints":source["prints"],"printed_axioms":audits,
         "print_names_exact":names_exact,"standard_axioms_only":audit_ok,"object":object_pin,"object_path":str(obj) if object_pin else None,
         "adoptable_object":status=="PASS","limits":config["limits"],"old_source_replays":0,"original_endpoint_requests":0}
    if status=="PASS":
        os.chmod(obj,0o444)
        compressed=gzip.compress(obj.read_bytes(),mtime=0)
        (evidence/"OBJECT.olean.gz").write_bytes(compressed)
        row["compressed"]=pin(compressed);row["compressed_path"]=str(evidence/"OBJECT.olean.gz")
        passed.add(source["module"])
    result_pin=dump(evidence/"RESULT.json",row,True)
    row["result_pin"]=result_pin;results.append(row)
    print(json.dumps({"module":source["module"],"status":status,"elapsed_seconds":elapsed,"returncode":rc,"result":result_pin,"stdout":pin(out_bytes),"object":object_pin,"print_count":len(audits)}),flush=True)
imported_exact(hydration["installed"])
imported_exact(local_imports)
result={"schema":"p196-local-remaining-boundaries-result-v1","status":"PASS" if len(passed)==2 else "MIXED_OR_FAILURE",
        "config":pin(config_bytes),"batch_consumed":batch_pin,"hydration":pin(hydration_bytes),"toolchain":pin(toolchain_bytes),
        "executable":EXPECTED_LEAN,"results":results,"pass_count":len(passed),"failure_count":sum(x["status"]=="FAILURE" for x in results),
        "blocked_count":sum(x["status"]=="BLOCKED_NOT_INVOKED" for x in results),"compiler_invocations":sum(x["compiler_invocations"] for x in results),
        "old_source_replays":0,"original_endpoint_requests":0,"elapsed_seconds":time.monotonic()-batch_started}
result_pin=dump(ATTEMPT/"RESULT.json",result,True)
print(json.dumps({"status":result["status"],"result":result_pin,"passes":result["pass_count"],"failures":result["failure_count"],"blocked":result["blocked_count"]}),flush=True)
