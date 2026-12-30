#!/usr/bin/env python3
"""Local envelope for the unchanged, frozen C371 G7 controller."""
import ast,datetime,hashlib,json,os,pathlib,shutil,subprocess,sys,time,uuid
ROOT=pathlib.Path("/workspace/scratch/p196-root94-c372-gseven-local")
ENVELOPE=pathlib.Path("/workspace/scratch/p196-root94-c372-local-envelope")
RUNTIME=pathlib.Path("/workspace/shared/p196-d13-recovery644/runtime")
SOURCE="992e286b5d891b9d55f23c5c9edc32645f0299aa"
BASE="65c04074009dfc15152cc169b9ed002d34653964"
PACKET="research/checkpoints/serotine94-ten-seventeen-six-20261224/gate-c367-gseven7"
MANIFEST_SHA="34e49d97cdcb0f3b7218c6a7c84e32df5e0283a2048968aeafc3edd7e937785c"
RUNNER_SHA="413cd960c4806c5220f5d548e6f4cd6b403f03257cc5ba16fae37ca0f3c8b36e"
CHECKER_SHA="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
TEMP=ENVELOPE/"attempt2";OUT=TEMP/"r94-evidence"
assert not TEMP.exists(),"Attempt already allocated: preserve it."
TEMP.mkdir();OUT.mkdir()
LOCAL_ID="local-r94-c371-gseven7-"+uuid.uuid4().hex
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def sha(path):
    with path.open("rb") as f:return hashlib.file_digest(f,"sha256").hexdigest()
def save(path,value):path.write_text(json.dumps(value,indent=2,ensure_ascii=False)+"\n")
env=os.environ.copy()
env.update(GITHUB_WORKSPACE=str(ROOT),RUNNER_TEMP=str(TEMP),GITHUB_SHA=SOURCE,BASE_COMMIT=BASE,
 GITHUB_REF_NAME="research/serotine94-ten-seventeen-one-verify-20261224",
 GITHUB_RUN_ID=LOCAL_ID,GITHUB_RUN_ATTEMPT="2",P196_PACKET=PACKET,
 P196_EXPECTED_MANIFEST_SHA256=MANIFEST_SHA,LEAN_SYSROOT=str(RUNTIME/"lean4"),LEAN_NUM_THREADS="1",
 KERNEL_REPLAY_JOBS="1",KERNEL_REPLAY_BATCH_SIZE="1",KERNEL_REPLAY_BUDGET_MIN="19",
 PYTHONDONTWRITEBYTECODE="1",PATH=str(RUNTIME/"lean4/bin")+os.pathsep+os.environ["PATH"],
 LD_LIBRARY_PATH=str(RUNTIME/"lean4/lib/lean")+os.pathsep+str(RUNTIME/"lean4/lib"))
for key in ("LEAN4CHECKER","GITHUB_EVENT_NAME"):env.pop(key,None)
save(OUT/"local-execution-provenance.json",{
 "schema":"R94_C372_G7_LOCAL_EXECUTION_V1","execution_backend":"local","local_execution_id":LOCAL_ID,
 "local_attempt":2,"github_run_id":None,"github_job_id":None,"remote_ref":None,
 "checkout_mode":"detached","source_commit":SOURCE,"comparison_base":BASE,
 "configured_controller_branch_label":env["GITHUB_REF_NAME"],"branch_label_is_only_controller_compatibility":True,
 "manifest_sha256":MANIFEST_SHA,"runner_sha256":RUNNER_SHA,"started_at":utc(),
 "controller_modified":False,"publisher_invoked":False,"accepted_proof_rebuilds":0,
 "accepted_proof_replays":0,"p196":"UNRESOLVED","local_driver_sha256":sha(pathlib.Path(__file__))})
safe_keys=("GITHUB_WORKSPACE","RUNNER_TEMP","GITHUB_SHA","BASE_COMMIT","GITHUB_REF_NAME",
 "GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","P196_PACKET","P196_EXPECTED_MANIFEST_SHA256",
 "LEAN_SYSROOT","LEAN_NUM_THREADS","KERNEL_REPLAY_JOBS","KERNEL_REPLAY_BATCH_SIZE",
 "KERNEL_REPLAY_BUDGET_MIN","PYTHONDONTWRITEBYTECODE","LD_LIBRARY_PATH")
save(TEMP/"local-environment.json",{k:env[k] for k in safe_keys})
stages=[]
def stage(name,command,required=True):
    start=time.monotonic()
    r={"stage":name,"command":command,"started_at":utc(),"source_commit":SOURCE,"local_execution_id":LOCAL_ID}
    save(TEMP/(name+".started.json"),r)
    with (TEMP/(name+".console.log")).open("wb") as log:
        p=subprocess.run(command,cwd=ROOT,env=env,stdout=log,stderr=subprocess.STDOUT)
    r.update(returncode=p.returncode,elapsed_seconds=time.monotonic()-start,completed_at=utc())
    save(TEMP/(name+".process.json"),r);stages.append(r);save(TEMP/"local-stage-outcomes.json",stages)
    print(json.dumps({"stage":name,"returncode":p.returncode,"seconds":r["elapsed_seconds"]}),flush=True)
    if required and p.returncode:raise RuntimeError("Local stage failed: "+name)
    return p.returncode
controller=[sys.executable,"-B",str(ROOT/PACKET/"run_gate.py")]
binding_ok=False;verify_started=False;failure=None
try:
    assert subprocess.check_output(["git","rev-parse","HEAD"],cwd=ROOT,text=True).strip()==SOURCE
    assert subprocess.run(["git","symbolic-ref","-q","HEAD"],cwd=ROOT,capture_output=True).returncode==1
    subprocess.run(["git","cat-file","-e",BASE+"^{commit}"],cwd=ROOT,check=True)
    raw=(ROOT/PACKET/"gate_manifest.json").read_bytes()
    assert hashlib.sha256(raw).hexdigest()==MANIFEST_SHA
    manifest=json.loads(raw);checked=[]
    for row in manifest["files"]:
        rel=pathlib.PurePosixPath(row["path"])
        assert not rel.is_absolute() and all(x not in ("",".","..") for x in row["path"].split("/"))
        path=ROOT/rel
        assert path.is_file() and not path.is_symlink(),row["path"]
        data=path.read_bytes()
        assert len(data)==row["bytes"] and hashlib.sha256(data).hexdigest()==row["sha256"],row["path"]
        assert hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest()==row["blob"],row["path"]
        checked.append({"path":row["path"],"bytes":len(data),"exact":True})
    assert sha(ROOT/PACKET/"run_gate.py")==RUNNER_SHA
    for name in ("run_gate.py","persist.py"):ast.parse((ROOT/PACKET/name).read_text(),filename=name)
    absent=[]
    for row in manifest["targets"]:
        path="lean/"+row["module"].replace(".","/")+".lean"
        p=subprocess.run(["git","cat-file","-e",SOURCE+":"+path],cwd=ROOT,capture_output=True)
        assert p.returncode!=0,"Target already active: "+path
        absent.append(path)
    save(OUT/"local-input-binding.json",{"status":"passed","files":checked,
      "target_source_paths_absent_from_committed_active_tree":absent,"source_commit":SOURCE,
      "manifest_sha256":MANIFEST_SHA,"runner_sha256":RUNNER_SHA})
    binding_ok=True
    print(json.dumps({"stage":"binding","files":len(checked),"status":"passed"}),flush=True)
    stage("preflight",controller+["preflight"])
    fixture=ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/controls/c269-legacy-r1-transport-offline-synthetic-tests.py.txt"
    transport=ROOT/"research/checkpoints/serotine94-ten-seventeen-six-20261224/inputs/c269-legacy-r1-git-blob-transport.py"
    stage("offline-synthetic-transport",[sys.executable,"-B",str(fixture),str(transport)])
    shutil.copy2(TEMP/"offline-synthetic-transport.console.log",OUT/"legacy-r1-transport-synthetic-tests.json")
    stage("restore",controller+["restore"])
    observed=json.loads((ENVELOPE/"runtime644-exact-observation.json").read_text())
    assert observed["all_match"] is True and observed["checked_entries"]==5116
    assert observed["root"]==str(RUNTIME)
    shutil.copy2(ENVELOPE/"runtime644-exact-observation.json",OUT/"runtime-cache-full-observation.json")
    original_manifest=pathlib.Path("/workspace/shared/p196-d13-recovery644/files_manifest.json")
    assert sha(original_manifest)==observed["manifest_sha256"]
    shutil.copy2(original_manifest,OUT/"runtime-cache-original-manifest.json")
    compiler=RUNTIME/"lean4/bin/lean";shared=RUNTIME/"lean4/lib/lean/libleanshared.so"
    runtime_files={"bin/lean":sha(compiler),"lib/lean/libleanshared.so":sha(shared)}
    assert runtime_files["bin/lean"]==manifest["runtime"]["compiler_sha256"]
    assert runtime_files["lib/lean/libleanshared.so"]==manifest["runtime"]["libleanshared_sha256"]
    version=subprocess.check_output([str(compiler),"--version"],env=env,text=True).strip()
    assert version=="Lean (version 4.19.0, x86_64-unknown-linux-gnu, commit 6caaee842e94, Release)"
    save(OUT/"runtime-identity.json",{"files":runtime_files,"version":version})
    dest=ROOT/"lean/.lake/lean4checker"
    assert not dest.exists(),"Fresh cache placement required"
    dest.parent.mkdir(parents=True,exist_ok=True)
    subprocess.run(["cp","-a","--reflink=auto",str(RUNTIME/"checker"),str(dest)],check=True)
    executable=dest/".lake/build/bin/lean4checker"
    assert executable.stat().st_size==154840392 and sha(executable)==CHECKER_SHA
    identity={"executable_bytes":executable.stat().st_size,"executable_sha256":sha(executable),
      "source_commit":"e11f65c651edd58d68ba260015d2bfde5102cd7f","toolchain":"leanprover/lean4:v4.19.0"}
    save(OUT/"official-checker-identity.json",identity)
    save(OUT/"tooling-reuse.json",{"schema":"R94_C372_EXACT_EXISTING_TOOLING_REUSE_V1",
      "execution_backend":"local","download_performed":False,"checker_build_performed":False,
      "checker_original_identity_blob":"f7fb47a5ef1acc3dd90ee5b224c48920edca367b",
      "source_commit_provenance":"Inherited exact accepted identity of this byte-identical official executable.",
      "observed_checker_identity":identity,"runtime_cache":str(RUNTIME),
      "runtime_manifest_sha256":observed["manifest_sha256"],"complete_cache_entry_count":observed["checked_entries"],
      "no_new_download_or_build_logs_claimed":True})
    env["LEAN4CHECKER"]=str(executable)
    with (TEMP/"native-invocation.lock").open("x") as lock:lock.write(LOCAL_ID+"\n")
    verify_started=True
    stage("verify",controller+["verify"],required=False)
except Exception as exc:
    failure={"type":type(exc).__name__,"message":str(exc),"observed_at":utc()}
    save(TEMP/"local-envelope-failure.json",failure)
    print(json.dumps({"failure":failure}),flush=True)
finally:
    if binding_ok:stage("collect",controller+["collect"],required=False)
    outcome={"schema":"R94_C372_G7_LOCAL_OUTCOMES_V1","execution_backend":"local",
      "local_execution_id":LOCAL_ID,"source_commit":SOURCE,"local_attempt":2,
      "github_run_id":None,"github_job_id":None,"remote_ref":None,"binding_passed":binding_ok,
      "verify_invoked":verify_started,"stages":stages,"failure":failure,"completed_at":utc(),
      "batch_acceptance_present":(OUT/"acceptance.json").is_file(),"p196":"UNRESOLVED"}
    save(TEMP/"local-outcomes.json",outcome)
    print(json.dumps({"completed":True,"binding_passed":binding_ok,"verify_invoked":verify_started,
      "batch_acceptance_present":outcome["batch_acceptance_present"],"failure":failure,"evidence":str(OUT)}),flush=True)

