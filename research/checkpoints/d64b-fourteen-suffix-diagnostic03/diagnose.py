"""One source-bound declaration diagnostic; no theorem-acceptance claim."""
from pathlib import Path
import hashlib,json,os,resource,selectors,signal,subprocess,sys,time,traceback

ROOT=Path.cwd()
HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"d64b-fourteen-suffix-diagnostic03"
OUT.mkdir(parents=True,exist_ok=True)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def gb(b):
    return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()

def git(*args):
    return subprocess.run(["git",*args],cwd=ROOT,check=True,capture_output=True,text=True).stdout.strip()

def bind(path,row):
    b=Path(path).read_bytes()
    assert len(b)==row["bytes"] and sha(b)==row["sha256"] and gb(b)==row["git_blob"],str(path)
    return b

def write_json(path,value,exclusive=False):
    raw=(json.dumps(value,indent=2)+"\n").encode()
    tmp=path if exclusive else path.with_suffix(path.suffix+".tmp")
    with tmp.open("xb" if exclusive else "wb") as f:
        assert f.write(raw)==len(raw)
        f.flush();os.fsync(f.fileno())
    if not exclusive: os.replace(tmp,path)

def row(path):
    p=Path(path)
    if not p.is_file(): return {"present":False}
    h=hashlib.sha256();size=0
    with p.open("rb") as f:
        while True:
            b=f.read(1024*1024)
            if not b: break
            h.update(b);size+=len(b)
    return {"present":True,"bytes":size,"sha256":h.hexdigest()}

def objects(modules):
    out={}
    for n in modules:
        p=ROOT/"lean/.lake/build/lib/lean"/n.replace(".","/")
        out[n]={ext:row(Path(str(p)+ext)) for ext in (".olean",".ilean",".trace")}
    return out

def limits():
    resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))

if any((OUT/p).exists() for p in ["once.lock","intent.json","execution.json"]):
    raise SystemExit("Existing diagnostic evidence forbids a second invocation.")
with (OUT/"once.lock").open("xb") as f:
    f.write(b"one diagnostic only\n");f.flush();os.fsync(f.fileno())

record={"schema":"p196-fourteen-suffix-instrumented-diagnostic-execution-v1",
        "status":"SETUP_INCOMPLETE","P196_status":"UNRESOLVED",
        "compiler_start_attempts":0,"target_compiler_invocations":0,
        "dependency_build_invocations":0,"official_replay_invocations":0,
        "transition_evaluations":0,"original_queries":0,
        "canonical_gate_claimed":False,"cache_saved":False,"markers_seen":[]}
workflow_exit=1
child=None
marker_log=None
marker_expected=[]

def collect_marker_stream():
    if marker_log is None:return
    with marker_log.open("rb") as stream:
        raw=stream.read()
        end=raw.rfind(b"\n")+1
        lines=raw[:end].decode("utf-8").splitlines()
        assert lines==marker_expected[:len(lines)],"unexpected declaration marker order"
        if lines!=record["markers_seen"]:
            os.fsync(stream.fileno())
            record["markers_seen"]=lines
            if lines:record["last_marker"]=lines[-1]
            record["marker_file"]=row(marker_log)
            write_json(OUT/"execution.json",record)

try:
    mp=HERE/"manifest.json";raw=mp.read_bytes()
    assert sha(raw)==os.environ["EXPECTED_MANIFEST_SHA256"],"manifest"
    m=json.loads(raw)
    assert os.environ["GITHUB_EVENT_NAME"]=="push"
    assert os.environ["GITHUB_REF_NAME"]==m["branch"]
    assert os.environ["GITHUB_RUN_ATTEMPT"]=="1","automatic rerun forbidden"
    head=git("rev-parse","HEAD")
    assert head==os.environ["GITHUB_SHA"]
    assert git("rev-list","--parents","-n","1","HEAD").split()==[head,m["failed_source_commit"]]
    assert git("rev-parse",m["failed_source_commit"]+"^{tree}")==m["failed_source_tree"]
    actual=git("diff","--name-status",m["failed_source_commit"],"HEAD").splitlines()
    expected=[status+"\t"+path for path,status in sorted(m["expected_delta"].items())]
    assert actual==expected,actual
    assert not git("status","--porcelain","--untracked-files=no"),"tracked checkout mutation"
    assert sha(Path(__file__).read_bytes())==m["driver_sha256"]
    canonical_raw=bind(ROOT/m["canonical_manifest"]["path"],m["canonical_manifest"])
    old=json.loads(canonical_raw)
    assert old["base_commit"]==m["canonical_base"] and len(old["modules"])==84
    for n,r in old["modules"].items():
        bind(ROOT/r["path"],r)
    for name,expected in old["unchanged_tools_git_blobs"].items():
        assert gb((ROOT/"tools"/name).read_bytes())==expected,name
    for name,expected in old["unchanged_lean_inputs_git_blobs"].items():
        assert gb((ROOT/"lean"/name).read_bytes())==expected,name
    for path,r in old["registry_fragments"].items():
        assert sha((ROOT/path).read_bytes())==r["sha256"],path
    for r in m["parent_workflows"]:
        assert git("rev-parse",m["failed_source_commit"]+":"+r["path"])==r["git_blob"],r["path"]
        if r["path"]!=m["replaced_workflow_path"]: bind(ROOT/r["path"],r)
    assert (ROOT/"lean/lean-toolchain").read_text().strip()==m["toolchain"]
    src=bind(ROOT/m["source"]["path"],m["source"])
    assert old["modules"][m["target"]]["sha256"]==m["source"]["sha256"]
    assert old["modules"][m["target"]]["imports"]==m["target_imports"]
    seen=set()
    def visit(n):
        if n in seen:return
        seen.add(n)
        for dep in old["modules"][n]["imports"]:
            if dep in old["modules"]:visit(dep)
    visit(m["target"])
    dependencies=sorted(seen-{m["target"]})
    assert len(seen)==82 and dependencies==m["dependency_modules"]
    imraw=bind(ROOT/m["instrumentation"]["path"],m["instrumentation"])
    im=json.loads(imraw)
    marked=bind(ROOT/m["instrumented_source"]["path"],m["instrumented_source"])
    assert im["original"]==m["source"] and im["instrumented"]==m["instrumented_source"]
    assert im["diagnostic_import"]["module"]=="Lean.Elab.Command"
    import_block=im["diagnostic_import"]["block"].encode()
    assert marked.count(import_block)==1
    restored=marked.replace(import_block,b"",1)
    for item in im["markers"]:
        b=item["block"].encode()
        assert restored.count(b)==1,item["label"]
        restored=restored.replace(b,b"",1)
    assert restored==src and len(im["markers"])==46 and len(im["declarations"])==23
    bind(ROOT/m["prior_source_inspection"]["path"],m["prior_source_inspection"])
    bind(ROOT/m["marker_API_review"]["path"],m["marker_API_review"])
    bind(ROOT/m["marker_template"]["path"],m["marker_template"])
    assert im["marker_template"]==m["marker_template"]
    for path,pin in m["preserved_failure_files"].items():bind(ROOT/path,pin)
    assert m["marker_environment_variable"]=="D64B_DECL_MARKER_PATH"
    assert os.environ["CACHE_EXACT_HIT"]=="true","exact source-run cache required"
    assert os.environ["CACHE_MATCHED_KEY"]==m["cache_key"],"cache key"
    before=objects(dependencies)
    assert all(v[".olean"]["present"] and v[".trace"]["present"] for v in before.values()),"missing dependency object/trace; no rebuild permitted"
    version=subprocess.run(["elan","run",m["toolchain"],"lean","--version"],check=True,capture_output=True,text=True).stdout
    assert "version 4.19.0" in version and "6caaee842e94" in version
    for path,name in [(ROOT/m["source"]["path"],"original_FourteenSuffix.lean.txt"),(ROOT/m["instrumented_source"]["path"],"instrumented_FourteenSuffix.lean.txt"),(mp,"manifest.json"),(Path(__file__),"diagnose.py.txt"),(ROOT/m["instrumentation"]["path"],"instrumentation.json"),(ROOT/m["prior_source_inspection"]["path"],"prior_source_inspection.json"),(ROOT/m["canonical_manifest"]["path"],"canonical_manifest.json"),(ROOT/m["replaced_workflow_path"],"workflow.yml"),(ROOT/m["marker_API_review"]["path"],"marker_API_review.json"),(ROOT/m["marker_template"]["path"],"marker_template.lean.txt")]:
        with (OUT/name).open("xb") as f:
            f.write(path.read_bytes());f.flush();os.fsync(f.fileno())
    instrument_root=OUT/"instrumented"
    target=instrument_root/"P196/N228ClosingPrefix17415/FourteenSuffix.lean"
    target.parent.mkdir(parents=True,exist_ok=True)
    with target.open("xb") as f:
        f.write(marked);f.flush();os.fsync(f.fileno())
    target_out=OUT/"target";target_out.mkdir()
    marker_log=OUT/"declaration_markers.log"
    with marker_log.open("xb") as stream:stream.flush();os.fsync(stream.fileno())
    marker_expected=[item["label"] for item in im["markers"]]
    command=["elan","run",m["toolchain"],"lake","env","lean",str(target),"-R",str(instrument_root),"-o",str(target_out/"FourteenSuffix.olean"),"-i",str(target_out/"FourteenSuffix.ilean"),"--json"]
    intent={"status":"DIAGNOSTIC_INTENT","commit":head,"sole_parent":m["failed_source_commit"],
            "run_id":os.environ["GITHUB_RUN_ID"],"attempt":1,"source":m["source"],
            "instrumented_source":m["instrumented_source"],"manifest_sha256":sha(raw),
            "driver_sha256":m["driver_sha256"],"cache_key":m["cache_key"],
            "dependency_objects":before,"command":command,"compiler_version":version,
            "marker_file":str(marker_log),"marker_environment_variable":m["marker_environment_variable"],
            "marker_API_review_sha256":m["marker_API_review"]["sha256"],
            "limits":{"address_space_bytes":8*1024**3,"cpu_seconds":1200,"wall_seconds":1800,"threads":1},
            "official_replays":0,"original_queries":0,"canonical_gate_claimed":False}
    write_json(OUT/"intent.json",intent,exclusive=True)
    record.update(status="INTENT_SAVED",intent_sha256=sha((OUT/"intent.json").read_bytes()),intent=intent)
    record["compiler_start_attempts"]=1
    write_json(OUT/"execution.json",record)
    env=dict(os.environ);env["LEAN_NUM_THREADS"]="1";env.pop("LEAN_PATH",None)
    env[m["marker_environment_variable"]]=str(marker_log)
    started=time.monotonic();timed_out=False;linebuf=b""
    with (OUT/"full_output.log").open("xb") as log:
        child=subprocess.Popen(command,cwd=ROOT/"lean",env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,bufsize=0,start_new_session=True,preexec_fn=limits)
        record.update(status="DIAGNOSTIC_RUNNING",target_compiler_invocations=1,pid=child.pid)
        write_json(OUT/"execution.json",record)
        selector=selectors.DefaultSelector();selector.register(child.stdout,selectors.EVENT_READ)
        os.set_blocking(child.stdout.fileno(),False)
        killed_at=None
        while selector.get_map():
            now=time.monotonic()
            collect_marker_stream()
            if not timed_out and now-started>=1800:
                timed_out=True;killed_at=now
                try:os.killpg(child.pid,signal.SIGKILL)
                except ProcessLookupError:pass
            if timed_out and now-killed_at>15:
                raise RuntimeError("stdout pipe did not close after bounded process-group kill")
            for key,_ in selector.select(timeout=0.2):
                try:data=os.read(key.fd,65536)
                except BlockingIOError:continue
                if not data:
                    selector.unregister(key.fileobj);continue
                log.write(data);log.flush();os.fsync(log.fileno())
                sys.stdout.buffer.write(data);sys.stdout.buffer.flush()
                collect_marker_stream()
        selector.close();child.stdout.close()
        actual=child.wait(timeout=10)
        collect_marker_stream()
        log.flush();os.fsync(log.fileno())
    workflow_exit=124 if timed_out else (128-actual if actual<0 else actual)
    record.update(status="DIAGNOSTIC_WALL_LIMIT" if timed_out else "DIAGNOSTIC_COMPLETED",
                  actual_returncode=actual,workflow_exitcode=workflow_exit,timed_out=timed_out,
                  elapsed_seconds=round(time.monotonic()-started,6),full_output=row(OUT/"full_output.log"),
                  target_outputs={p.name:row(p) for p in target_out.iterdir()})
    after=objects(dependencies);record["dependency_objects_after"]=after
    assert after==before,"diagnostic changed dependency objects"
    bind(ROOT/m["source"]["path"],m["source"])
    assert not git("status","--porcelain","--untracked-files=no"),"tracked source mutation"
except BaseException:
    workflow_exit=1
    if child is not None and child.poll() is None:
        try:os.killpg(child.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        try:child.wait(timeout=10)
        except subprocess.TimeoutExpired:pass
    if child is not None:record["actual_returncode"]=child.returncode
    record.update(status="DIAGNOSTIC_SETUP_OR_EXECUTION_ERROR",workflow_exitcode=workflow_exit,error=traceback.format_exc())
finally:
    record["canonical_gate_claimed"]=False
    if marker_log is not None and marker_log.is_file():
        try:collect_marker_stream()
        except BaseException:record["marker_capture_error"]=traceback.format_exc()
        record["marker_file"]=row(marker_log)
    if (OUT/"full_output.log").exists():record["full_output"]=row(OUT/"full_output.log")
    write_json(OUT/"execution.json",record)
    print("D64B_DIAGNOSTIC_EXECUTION_BEGIN",flush=True)
    print((OUT/"execution.json").read_text(),end="",flush=True)
    print("D64B_DIAGNOSTIC_EXECUTION_END",flush=True)
    print("D64B_DIAGNOSTIC_EXECUTION_SHA256="+sha((OUT/"execution.json").read_bytes()),flush=True)
sys.exit(workflow_exit)
