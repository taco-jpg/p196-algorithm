#!/usr/bin/env python3
"""One diagnostic compile of unaccepted Incoming20. No theorem acceptance."""
from pathlib import Path
import hashlib, importlib.util, json, os, resource, signal, subprocess, sys, time
DIAG_HERE=Path(__file__).resolve().parent
DIAG_PACKET=DIAG_HERE.parent.parent
BASE_CONTROLLER=DIAG_PACKET/"prepare_head312_fourth_gate.py"
assert hashlib.sha256(BASE_CONTROLLER.read_bytes()).hexdigest()=="b3a17b33244477103342d5f0d1b714db1ba4293341b4e12b6c1a8aabd6009b6c"
_spec=importlib.util.spec_from_file_location("r95_unchanged_original_gate",BASE_CONTROLLER)
_gate=importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_gate)
for _name in (
    "ROOT","HERE","TEMP","WORK","CONTEXT","EVIDENCE","SCOPE","INTAKE","CLOSURE","PROJECT","LEGACY",
    "FOUNDATION","PREFIX","EXPECTED_OLD_MODULES","ADAPTER_SHA","ADAPTER_BYTES","ALLOWED","FLAGS","CAP","BUDGET","PROVIDER_SHA",
    "restore_original_imports","check","sha","put","record","git","module_path","observed_axioms","relative","is_hex",
    "width21_adapter","provider_module","file_binding","digest"):
    globals()[_name]=getattr(_gate,_name)
DIAG_PREFIX="research/checkpoints/serotine95-head312-fourth-incoming4-gate/diagnostics/incoming-memory"
DIAG_WORKFLOW=".github/workflows/research-serotine95-incoming-memory-diagnostic.yml"
DIAG_BRANCH="research/serotine95-incoming-memory-diagnostic-20261224"
RESTORATION_SNAPSHOT="e8c20e06314f8f7f57bef37c2780e56ac5868f1e"
DIAG_SCOPE=DIAG_HERE/"DIAGNOSTIC_SCOPE.json"
MARKER=Path("/tmp/p196-r95-incoming-memory-last-declaration.txt")
TARGET="P196.Actual196NongrowthAdjacency.OuterSevenFourNineNineNineSixthProfile"
SOURCE_ROLES={"driver":"diagnose_memory.py","instrumented_source":"Incoming20MemoryDiagnostic.lean.txt",
    "marker_manifest":"INSTRUMENTATION.json","workflow":"workflow.yml.txt"}

def ensure_commit(commit):
    assert is_hex(commit,40)
    exists=subprocess.run(["git","-C",str(ROOT),"cat-file","-e",commit+"^{commit}"],
        stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
    if not exists:subprocess.run(["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit],check=True)

def diagnostic_preflight():
    config=json.loads(DIAG_SCOPE.read_text())
    assert config["schema"]=="p196-incoming20-memory-diagnostic-scope-v1" and config["status"]=="FROZEN"
    assert config["native_process_limit"]==1 and config["accepted_proof_reexecutions"]==0 and config["theorem_acceptance"] is False
    assert config["cpu_count"]==1 and config["memory_bytes"]==CAP and config["wall_seconds"]==BUDGET
    assert config["restoration_snapshot"]==RESTORATION_SNAPSHOT and config["branch"]==DIAG_BRANCH and config["target_module"]==TARGET
    assert os.environ.get("GITHUB_ACTIONS")=="true" and os.environ.get("GITHUB_REPOSITORY")=="taco-jpg/p196-algorithm"
    assert os.environ.get("GITHUB_EVENT_NAME")=="push" and os.environ.get("GITHUB_REF")=="refs/heads/"+DIAG_BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT")=="1" and os.environ.get("GITHUB_SHA")==git("rev-parse","HEAD").decode().strip()
    assert "LEAN4CHECKER" not in os.environ
    source=config["source_commit"];base=config["activation_base"];scope=json.loads(SCOPE.read_text())
    commits={RESTORATION_SNAPSHOT,source,base,scope["source_commit"],scope["activation_base"]}
    for target in scope["targets"]:commits.update((target["source_origin_commit"],target["audit_origin_commit"],target["original_source_review"]["commit"]))
    reviews=[config["root_review"],config["independent_review"]]
    commits.update(item["commit"] for item in reviews)
    for commit in sorted(commits):ensure_commit(commit)
    assert git("merge-base","--is-ancestor",base,"HEAD")==b"" and git("merge-base","--is-ancestor",RESTORATION_SNAPSHOT,"HEAD")==b""
    changed=git("diff","--name-only",RESTORATION_SNAPSHOT,"HEAD").decode().splitlines()
    assert all(p.startswith(DIAG_PREFIX+"/") or p==DIAG_WORKFLOW for p in changed)
    assert set(git("diff","--name-only",base,"HEAD").decode().splitlines())=={DIAG_PREFIX+"/DIAGNOSTIC_SCOPE.json",DIAG_WORKFLOW}
    assert git("diff","--exit-code",RESTORATION_SNAPSHOT,"--","lean","tools")==b""
    assert git("ls-files","--others","--exclude-standard","--","lean","tools")==b""
    original_config=json.loads(git("show",source+":"+DIAG_PREFIX+"/DIAGNOSTIC_SCOPE.json"))
    freeze={"status","source_commit","activation_base","root_review","independent_review"}
    assert {k:v for k,v in config.items() if k not in freeze}=={k:v for k,v in original_config.items() if k not in freeze}
    for role,name in SOURCE_ROLES.items():
        raw=(DIAG_HERE/name).read_bytes();pin=config["inputs"][role]
        assert len(raw)==pin["bytes"] and sha(raw)==pin["sha256"]
        assert git("rev-parse","HEAD:"+DIAG_PREFIX+"/"+name).decode().strip()==pin["git_blob"]
        assert git("show",source+":"+DIAG_PREFIX+"/"+name)==raw
    assert (ROOT/DIAG_WORKFLOW).read_bytes()==(DIAG_HERE/"workflow.yml.txt").read_bytes()
    allowed={Path(DIAG_WORKFLOW).name,"research-serotine95-metadata.yml"}
    assert all(p.name in allowed for p in (ROOT/".github/workflows").glob("research-serotine95-*.yml"))
    for item in reviews:
        origin=item["commit"]+":"+str(relative(item["path"]));raw=git("show",origin)
        assert len(raw)==item["bytes"] and sha(raw)==item["sha256"] and git("rev-parse",origin).decode().strip()==item["git_blob"]
        reviewed=json.loads(raw)
        assert reviewed["schema"]=="p196-incoming20-memory-diagnostic-control-review-v1"
        assert reviewed["status"]=="DIAGNOSTIC_CONTROL_PASS" and reviewed["reviewed_commit"]==source and reviewed["blockers"]==[]
        for key in ("source_bytes_preserved","native_actions_at_most_one","accepted_proof_reexecution_zero","no_theorem_acceptance","original_restoration_body_preserved"):
            assert reviewed[key] is True
        assert reviewed["inputs"]==config["inputs"]
        assert reviewed["cpu_count"]==1 and reviewed["memory_bytes"]==CAP and reviewed["wall_seconds"]==BUDGET
    assert git("show",RESTORATION_SNAPSHOT+":"+str(BASE_CONTROLLER.relative_to(ROOT)))==BASE_CONTROLLER.read_bytes()
    for name in _gate.EXECUTABLE_INPUT_FILES:
        assert git("show",RESTORATION_SNAPSHOT+":"+_gate.SOURCE_PACKET+"/"+name)==(HERE/name).read_bytes()
    for name,pin in _gate.INPUT_PINS.items():check(HERE/name,pin["sha256"],pin["bytes"])
    check(HERE/"original_provider.py",_gate.PROVIDER_SHA,21943)
    check(CLOSURE,_gate.CLOSURE_SHA,4268)
    check(HERE/"restore_existing_head312_imports.py",ADAPTER_SHA,ADAPTER_BYTES)
    assert [t["module"] for t in scope["targets"]]==_gate.EXPECTED_MODULES
    assert scope["old_module_count"]==15 and scope["targets"][0]["module"]==TARGET
    for target in scope["targets"]:
        for role in ("source","audit"):
            raw=(ROOT/target[role+"_path"]).read_bytes()
            assert len(raw)==target[role+"_bytes"] and sha(raw)==target[role+"_sha256"]
            assert git("show",target[role+"_origin_commit"]+":"+target[role+"_origin_path"])==raw
    width21_adapter().validated_specs(scope)
    manifest=json.loads((DIAG_HERE/"INSTRUMENTATION.json").read_text())
    instrumented=(DIAG_HERE/"Incoming20MemoryDiagnostic.lean.txt").read_bytes()
    assert manifest["marker_path"]==str(MARKER) and manifest["declaration_count"]==114 and manifest["marker_count"]==115
    assert manifest["proof_or_type_edits"]==0 and manifest["compiler_options_changed"] is False
    assert len(instrumented)==manifest["instrumented"]["bytes"] and sha(instrumented)==manifest["instrumented"]["sha256"]
    inverse=instrumented
    for patch in reversed(manifest["insertions"]):
        offset=patch["offset_utf8"];value=patch["text"].encode()
        assert inverse[offset:offset+len(value)]==value
        inverse=inverse[:offset]+inverse[offset+len(value):]
    original=(ROOT/scope["targets"][0]["source_path"]).read_bytes()
    assert inverse==original and sha(original)==manifest["source_origin"]["sha256"]
    record("diagnostic/preflight.json",{"status":"PASS","head":git("rev-parse","HEAD").decode().strip(),
        "source_commit":source,"restoration_snapshot":RESTORATION_SNAPSHOT,"diagnostic_scope_sha256":digest(DIAG_SCOPE),
        "source_inverse_exact":True,"native_process_limit":1,"theorem_acceptance":False,"accepted_proof_reexecutions":0,"changed_paths":changed})
    for name in SOURCE_ROLES.values():put(EVIDENCE/"diagnostic/inputs"/name,(DIAG_HERE/name).read_bytes())
    put(EVIDENCE/"diagnostic/inputs/DIAGNOSTIC_SCOPE.json",DIAG_SCOPE.read_bytes())
    return scope

def diagnostic_restore():
    scope=diagnostic_preflight()
    closure=json.loads(CLOSURE.read_text())
    intake=json.loads(INTAKE.read_text())
    project=json.loads(PROJECT.read_text())
    legacy=json.loads(LEGACY.read_text())
    WORK.mkdir(exist_ok=False)
    CONTEXT.mkdir()
    old=restore_original_imports(closure,intake)
    assert set(old)=={FOUNDATION,PREFIX}
    check(HERE/"restore_existing_head312_imports.py",ADAPTER_SHA,ADAPTER_BYTES)
    spec=importlib.util.spec_from_file_location("r95_existing_head312_imports",
        HERE/"restore_existing_head312_imports.py")
    adapter=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(adapter)
    base_project=json.loads((HERE/"continuation/BASE_PROJECT_CLOSURE.json").read_text())
    extra=adapter.restore(HERE,CONTEXT,EVIDENCE,base_project,legacy,{
        "sha":sha,"check":check,"put":put,"git":git,"module_path":module_path,
        "observed_axioms":observed_axioms,"allowed":ALLOWED,"root":ROOT})
    assert not (set(old)&set(extra)) and set(extra)==set(EXPECTED_OLD_MODULES[2:7])
    old.update(extra)
    assert set(old)==set(EXPECTED_OLD_MODULES[:7])
    record("original-five-additional-imports.json",{
        "status":"REUSED_FIVE_ORIGINAL_INPUT_OBJECTS","generated_restoration_receipt":True,
        "selected_modules":EXPECTED_OLD_MODULES[2:7],"project_closure_sha256":digest(PROJECT),
        "legacy_imports_sha256":digest(LEGACY),"adapter_sha256":ADAPTER_SHA,
        "provenance":{m:extra[m]["restoration_provenance"] for m in EXPECTED_OLD_MODULES[2:7]},
        "original_receipts_preserved_byte_for_byte":True,"new_compilations":0,"new_replays":0,
        "new_mathematical_credit":0,"original_trace_provenance_retained":True,
        "context_trace_written":False,"ledger_written":False})
    continuation_path=HERE/"continuation/restore_original_continuation.py"
    continuation_spec=importlib.util.spec_from_file_location("r95_head74_original_continuation",continuation_path)
    continuation=importlib.util.module_from_spec(continuation_spec)
    continuation_spec.loader.exec_module(continuation)
    contract=json.loads((HERE/"continuation/ORIGINAL_CONTINUATION.json").read_text())
    original_targets=json.loads((HERE/"continuation/ORIGINAL_TARGETS.json").read_text())
    progress=json.loads((HERE/"continuation/ORIGINAL_PROGRESS_BINDING.json").read_text())
    composite_spec=json.loads((HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json").read_text())
    additions,head74=continuation.restore_composite(HERE,CONTEXT,EVIDENCE,closure,old,contract,original_targets,progress,composite_spec,{
        "sha":sha,"check":check,"put":put,"git":git,"module_path":module_path,
        "observed_axioms":observed_axioms,"record":record,"relative":relative,"is_hex":is_hex,
        "allowed":ALLOWED,"flags":FLAGS,"cap":CAP,"budget":BUDGET,"root":ROOT})
    assert set(additions)==set(EXPECTED_OLD_MODULES[7:10])
    assert set(old)==set(EXPECTED_OLD_MODULES[:10])
    assert head74["module"]==EXPECTED_OLD_MODULES[9]
    assert head74["status"]=="RESTORED_ORIGINAL_COMPOSITE_ACCEPTED_MODULE"
    assert head74["source"]=={"bytes":old[head74["module"]]["source_bytes"],"sha256":old[head74["module"]]["source_sha256"]}
    width21=width21_adapter()
    five=width21.restore(HERE,CONTEXT,EVIDENCE,closure,old,scope)
    assert set(five)==set(EXPECTED_OLD_MODULES[10:])
    assert set(old)==set(EXPECTED_OLD_MODULES)
    provider=provider_module()
    config={"archives":closure["providers"],"runtime":closure["runtime"]}
    assert set(config["archives"])=={"runtime"}
    token=os.environ.get("GITHUB_TOKEN","")
    assert token, "read-only repository/artifact token is required"
    inputs=provider.Inputs(config,ROOT,WORK/"inputs",token)
    complete=False
    try:
        runtime_root=provider.restore_runtime(inputs,WORK)
        toolchain={}
        for role,item in closure["toolchain"].items():
            path=runtime_root/relative(closure["runtime"][role+"_path"])
            check(path,item["sha256"])
            toolchain[role]={"path":str(path),"sha256":item["sha256"]}
        standard=[]
        for item in closure["standard_imports"]:
            path=runtime_root/"runtime/toolchain/lib/lean"/module_path(item["module"],".olean")
            check(path,item["sha256"])
            standard.append({"module":item["module"],"path":str(path),"sha256":item["sha256"]})
        put(EVIDENCE/"runtime_manifest.original.json",(WORK/"runtime_manifest.json").read_bytes())
        dependencies={}
        for module,item in old.items():
            source=CONTEXT/module_path(module,".lean")
            obj=CONTEXT/module_path(module,".olean")
            dependencies[module]={"source":file_binding(source),"object":file_binding(obj),
                "source_relative_path":str(source.relative_to(CONTEXT)),
                "object_relative_path":str(obj.relative_to(CONTEXT))}
            assert dependencies[module]["source"]["sha256"]==item["source_sha256"]
            assert dependencies[module]["object"]["sha256"]==item["object_sha256"]
        assert len(dependencies)==15 and set(dependencies)==set(EXPECTED_OLD_MODULES)
        for index,target in enumerate(scope["targets"],1):
            source=CONTEXT/module_path(target["module"],".lean")
            put(source,(ROOT/target["source_path"]).read_bytes());source.chmod(0o444)
            assert not source.with_suffix(".olean").exists()
            put(EVIDENCE/"target-sources"/(str(module_path(target["module"],".lean"))+".txt"),source.read_bytes())
            audit_name="ImportedAudit"+str(index)+".lean"
            put(CONTEXT/audit_name,(ROOT/target["audit_path"]).read_bytes())
            put(EVIDENCE/(audit_name+".txt"),(ROOT/target["audit_path"]).read_bytes())
        assert not list(CONTEXT.rglob("*.trace"))
        assert not list(CONTEXT.rglob("kernel-replay-ok.json"))
        assert head74["original_checker_sha256"]==toolchain["checker"]["sha256"]
        record("dependency-context.json",{
            "status":"RESTORED_ORIGINAL_ACCEPTED_CONTEXT","mode":"standalone",
            "head":git("rev-parse","HEAD").decode().strip(),"scope_sha256":digest(SCOPE),
            "closure_sha256":digest(CLOSURE),"intake_sha256":digest(INTAKE),
            "project_closure_sha256":digest(PROJECT),"legacy_imports_sha256":digest(LEGACY),
            "adapter_sha256":ADAPTER_SHA,"original_input_provenance":project["old_modules"],
            "dependencies":dependencies,"toolchain":toolchain,"standard_imports":standard,
            "checker_source_commit":closure["runtime"]["checker_commit"],
            "old_module_count":15,"old_builds":0,"old_replays":0,"new_tool_builds":0,
            "source_object_files":30,"partial_object_count":0,
            "original_composite":head74,"old_composite_module_count":1,"partial_source_object_files":0,
            "head74_composite_binding_sha256":digest(HERE/"continuation/HEAD74_COMPOSITE_INTAKE.json"),
            "continuation_adapter_sha256":digest(continuation_path),
            "width21_additional_adapter_sha256":digest(HERE/"restore_width21_original_inputs.py"),
            "width21_original_inputs_sha256":digest(HERE/"WIDTH21_ORIGINAL_INPUTS.json"),
            "cuts_intake_sha256":digest(HERE/"CUTS_INTAKE.json"),
            "original_continuation_sha256":digest(HERE/"continuation/ORIGINAL_CONTINUATION.json"),"lake_trace_synthesized":False,"ledger_written":False})
        complete=True
    finally:
        record("provider-downloads.json",{"complete":complete,"records":inputs.records,
            "original_provider_sha256":PROVIDER_SHA,"new_native_processes":0})


def process_status(pid):
    try:
        rows=Path("/proc")/str(pid)/"status"
        return {line.split(":",1)[0]:line.split(":",1)[1].strip()
            for line in rows.read_text().splitlines() if line.startswith(("VmPeak:","VmSize:","VmHWM:","VmRSS:","Threads:"))}
    except FileNotFoundError:return {}

def diagnostic_execute():
    scope=diagnostic_preflight();_gate.native_limits()
    bound=json.loads((EVIDENCE/"dependency-context.json").read_text())
    assert bound["head"]==git("rev-parse","HEAD").decode().strip()
    assert bound["status"]=="RESTORED_ORIGINAL_ACCEPTED_CONTEXT" and bound["old_module_count"]==15 and len(bound["dependencies"])==15
    for entry in bound["dependencies"].values():
        for role in ("source","object"):check(CONTEXT/relative(entry[role+"_relative_path"]),entry[role]["sha256"],entry[role]["bytes"])
    for item in bound["toolchain"].values():check(item["path"],item["sha256"])
    for item in bound["standard_imports"]:check(item["path"],item["sha256"])
    original_sources={t["module"]:digest(CONTEXT/module_path(t["module"],".lean")) for t in scope["targets"]}
    assert all(not (CONTEXT/module_path(t["module"],".olean")).exists() for t in scope["targets"])
    assert not MARKER.exists(),"unexpected preexisting diagnostic marker"
    source=CONTEXT/"Incoming20MemoryDiagnostic.lean";output=CONTEXT/"Incoming20MemoryDiagnostic.olean"
    put(source,(DIAG_HERE/"Incoming20MemoryDiagnostic.lean.txt").read_bytes());assert not output.exists()
    log=EVIDENCE/"diagnostic/compiler.log";log.parent.mkdir(parents=True,exist_ok=True)
    lean=bound["toolchain"]["lean"]["path"]
    env={"LEAN_PATH":str(CONTEXT),"LEAN_SYSROOT":str(Path(lean).parent.parent),
         "PATH":str(Path(lean).parent)+os.pathsep+os.defpath,"LC_ALL":"C","LEAN_NUM_THREADS":"1",
         "KERNEL_REPLAY_JOBS":"1","KERNEL_REPLAY_BATCH_SIZE":"1","TMPDIR":str(TEMP)}
    if os.environ.get("RUNNER_TRACKING_ID"):env["RUNNER_TRACKING_ID"]=os.environ["RUNNER_TRACKING_ID"]
    command=[lean,*FLAGS,"-o",output.name,source.name]
    record("diagnostic/started.json",{"head":git("rev-parse","HEAD").decode().strip(),"command":command,"native_process_count":1,
        "source_sha256":digest(source),"cpu_affinity":sorted(os.sched_getaffinity(0)),"memory_limit":CAP,"wall_limit":BUDGET,
        "theorem_acceptance":False,"accepted_proof_reexecutions":0})
    started=time.monotonic();samples=[];last=None;events=[];timed=False;interrupted=False;process=None;failure=None;previous={}
    def kill_group():
        if process is not None and process.poll() is None:
            try:os.killpg(process.pid,signal.SIGKILL)
            except ProcessLookupError:pass
    def interrupt(signum,frame):
        nonlocal interrupted
        interrupted=True;kill_group()
        raise RuntimeError("diagnostic interrupted by signal "+str(signum))
    try:
        with log.open("xb") as stream:
            process=subprocess.Popen(command,cwd=CONTEXT,env=env,stdout=stream,stderr=subprocess.STDOUT,
                start_new_session=True,preexec_fn=_gate.child_limits)
            previous={sig:signal.getsignal(sig) for sig in (signal.SIGTERM,signal.SIGINT)}
            for sig in previous:signal.signal(sig,interrupt)
            while process.poll() is None:
                elapsed=time.monotonic()-started;marker=MARKER.read_text() if MARKER.exists() else None
                sample={"seconds":elapsed,"marker":marker,"memory":process_status(process.pid)};samples.append(sample)
                if marker!=last:
                    events.append(sample);last=marker
                    print("R95_INCOMING_DIAGNOSTIC_PROGRESS "+json.dumps(sample),flush=True)
                if elapsed>=BUDGET:
                    timed=True;kill_group();break
                time.sleep(1)
            process.wait()
    except BaseException as error:
        failure=type(error).__name__+": "+str(error)
        raise
    finally:
        kill_group()
        if process is not None:process.wait()
        for sig,handler in previous.items():signal.signal(sig,handler)
        final_marker=MARKER.read_text() if MARKER.exists() else None
        if MARKER.exists():put(EVIDENCE/"diagnostic/last-declaration.txt",MARKER.read_bytes())
        source_unchanged=original_sources=={t["module"]:digest(CONTEXT/module_path(t["module"],".lean")) for t in scope["targets"]}
        old_unchanged=all(file_binding(CONTEXT/relative(entry[role+"_relative_path"]))==entry[role]
            for entry in bound["dependencies"].values() for role in ("source","object"))
        target_objects_absent=all(not (CONTEXT/module_path(t["module"],".olean")).exists() for t in scope["targets"])
        receipt={"status":"DIAGNOSTIC_COMPILE_FINISHED" if process is not None and process.returncode==0 else "DIAGNOSTIC_COMPILE_FAILED",
            "head":git("rev-parse","HEAD").decode().strip(),"returncode":process.returncode if process else None,
            "timed_out":timed,"interrupted":interrupted,"failure":failure,"elapsed_seconds":time.monotonic()-started,"last_declaration":final_marker,
            "original_sources_unchanged":source_unchanged,"old_objects_unchanged":old_unchanged,
            "original_target_objects_absent":target_objects_absent,"diagnostic_object":file_binding(output) if output.exists() else None,
            "native_process_count":1 if process is not None else 0,"official_replay_count":0,"imported_audit_count":0,
            "accepted_module_count":0,"accepted_endpoint_count":0,"theorem_acceptance":False,"accepted_proof_reexecutions":0,
            "compiler_log":file_binding(log) if log.exists() else None,"samples":samples,"declaration_events":events}
        record("diagnostic/RESULT.json",receipt)
        print("R95_INCOMING_DIAGNOSTIC_RESULT "+json.dumps(receipt),flush=True)
        if log.exists():print(log.read_text(errors="replace"),flush=True)
        assert source_unchanged and old_unchanged and target_objects_absent
    assert process.returncode==0 and not timed,"diagnostic compiler failure preserved; no theorem accepted"

def diagnostic_collect():
    if MARKER.exists():put(EVIDENCE/"diagnostic/last-declaration.txt",MARKER.read_bytes())
    for name in SOURCE_ROLES.values():
        if (DIAG_HERE/name).exists():put(EVIDENCE/"diagnostic/inputs"/name,(DIAG_HERE/name).read_bytes())
    put(EVIDENCE/"diagnostic/inputs/DIAGNOSTIC_SCOPE.json",DIAG_SCOPE.read_bytes())
    _gate.collect()

def diagnostic_main():
    commands={"preflight":diagnostic_preflight,"prepare":diagnostic_restore,"execute":diagnostic_execute,"collect":diagnostic_collect}
    assert len(sys.argv)==2 and sys.argv[1] in commands
    try:commands[sys.argv[1]]()
    except BaseException as error:
        record("diagnostic/phase-"+sys.argv[1]+"-failure.json",{"status":"FAILED","phase":sys.argv[1],
            "error":type(error).__name__+": "+str(error),"head":git("rev-parse","HEAD").decode().strip(),
            "theorem_acceptance":False,"accepted_module_count":0,"accepted_endpoint_count":0})
        raise
if __name__=="__main__":
    diagnostic_main()
