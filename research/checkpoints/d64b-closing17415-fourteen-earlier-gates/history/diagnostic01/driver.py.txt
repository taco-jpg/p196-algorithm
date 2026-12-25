"""One bounded check of the exact failed source; no canonical claim."""
from pathlib import Path
import hashlib,json,os,resource,signal,subprocess,sys,time,traceback
ROOT=Path.cwd(); HERE=Path(__file__).resolve().parent
OUT=Path(os.environ["RUNNER_TEMP"])/"d64b-fourteen-earlier-diagnostic"; OUT.mkdir(parents=True,exist_ok=True)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
def git(*a):
 return subprocess.run(["git",*a],cwd=ROOT,check=True,capture_output=True,text=True).stdout.strip()
def save(p,v):
 with open(p,"xb") as f:
  f.write((json.dumps(v,indent=2)+"\n").encode()); f.flush(); os.fsync(f.fileno())
def caps():
 resource.setrlimit(resource.RLIMIT_AS,(3*1024**3,3*1024**3)); resource.setrlimit(resource.RLIMIT_CPU,(600,600)); resource.setrlimit(resource.RLIMIT_CORE,(0,0))
record={"schema":"p196-single-source-diagnostic-v1","status":"SETUP_INCOMPLETE","compiler_invocations":0,"official_replays":0,"original_queries":0,"canonical_gate_claimed":False}; result=1
try:
 mp=HERE/"manifest.json"; assert sha(mp)==os.environ["EXPECTED_MANIFEST_SHA256"]; m=json.loads(mp.read_text())
 assert os.environ["GITHUB_REF_NAME"]==m["branch"] and os.environ["GITHUB_EVENT_NAME"]=="push" and os.environ["GITHUB_RUN_ATTEMPT"]=="1"
 assert git("rev-parse","HEAD")==os.environ["GITHUB_SHA"] and git("rev-parse","HEAD^")==m["source_commit"]
 assert set(git("diff","--name-only",m["source_commit"],"HEAD").splitlines())==set(m["allowed_added_paths"])
 assert sha(__file__)==m["driver_sha256"]
 src=ROOT/m["source"]["path"]; assert sha(src)==m["source"]["sha256"] and git("hash-object",str(src))==m["source"]["git_blob"]
 assert [x for x in src.read_text().splitlines() if x.startswith("import ")]==["import Lean.Elab.Tactic.Omega"]
 assert (ROOT/"lean/lean-toolchain").read_text().strip()==m["toolchain"]
 version=subprocess.run(["elan","run",m["toolchain"],"lean","--version"],check=True,capture_output=True,text=True).stdout
 assert "version 4.19.0" in version and "6caaee842e94" in version
 for q,n in [(src,"source.lean.txt"),(mp,"manifest.json"),(Path(__file__),"driver.py.txt")]: (OUT/n).write_bytes(q.read_bytes())
 cmd=["elan","run",m["toolchain"],"lean","-o",str(OUT/"EarlierScalars.olean"),str(src)]
 intent={"status":"DIAGNOSTIC_INTENT","source":m["source"],"source_commit":m["source_commit"],"diagnostic_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"attempt":1,"command":cmd,"version":version,"limits":{"address_space_bytes":3*1024**3,"cpu_seconds":600,"wall_seconds":900,"threads":1},"original_queries":0,"official_replays":0}
 save(OUT/"intent.json",intent); record.update(intent=intent)
 env=dict(os.environ); env["LEAN_NUM_THREADS"]="1"; env.pop("LEAN_PATH",None); start=time.monotonic()
 with open(OUT/"full_output.log","xb") as log:
  child=subprocess.Popen(cmd,cwd=ROOT/"lean",env=env,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=caps)
  record["compiler_invocations"]=1
  try: result=child.wait(timeout=900); record["status"]="DIAGNOSTIC_COMPLETED"
  except subprocess.TimeoutExpired:
   os.killpg(child.pid,signal.SIGKILL); child.wait(); result=124; record["status"]="DIAGNOSTIC_WALL_LIMIT"
  log.flush(); os.fsync(log.fileno())
 record.update(actual_returncode=child.returncode,workflow_exitcode=result,returncode=result,elapsed_seconds=time.monotonic()-start,full_output_sha256=sha(OUT/"full_output.log"),full_output_bytes=(OUT/"full_output.log").stat().st_size)
except BaseException: result=1; record.update(status="DIAGNOSTIC_SETUP_OR_EXECUTION_ERROR",error=traceback.format_exc())
finally:
 save(OUT/"execution.json",record)
 if (OUT/"full_output.log").exists(): sys.stdout.write((OUT/"full_output.log").read_text(errors="replace")); sys.stdout.flush()
 print("D64B_DIAGNOSTIC_EXECUTION_BEGIN",flush=True); print((OUT/"execution.json").read_text(),end="",flush=True); print("D64B_DIAGNOSTIC_EXECUTION_END",flush=True); print("D64B_DIAGNOSTIC_EXECUTION_SHA256="+sha(OUT/"execution.json"),flush=True)
sys.exit(result)
