from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
ROOT=Path("/tmp/p196_aaec_packet13_preparation")
INPUT=ROOT/"input01";OUT=ROOT/"model01";V=ROOT/"verification/model01"
PRODUCER=INPUT/"sources/append_packet13.py";CONFIG=INPUT/"input_configuration.json"
REVIEW=Path("/tmp/p196_aaec_repo_audit_packet13/config_review01/source_review.json")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
expected={PRODUCER:"83d57842ef6326c7e19a02dfee2bcfdf00e577e4da8e4df5ed7383f5cba31da1",CONFIG:"91157b90c63eacd80620200bfa787905ec5cbffda2d25b54cb81ae509f6bae94",REVIEW:"d7eb6e17933a32b4f0934dc79627f305a558c317565c2fefb01e886868401c36"}
FREEZE=INPUT/"FREEZE_INPUTS.json"
expected[FREEZE]="f3da998cbcbb224a13914ef5f0b2d69d919eb24d110ee49fd4d3072e40e9eeda"
for p,h in expected.items():assert sha(p)==h
frozen=json.loads(FREEZE.read_bytes())
assert len(frozen["files"])==58 and frozen["config_sha256"]==expected[CONFIG]
def check_frozen():
 for name,pin in frozen["files"].items():
  relative=Path(name);assert not relative.is_absolute() and ".." not in relative.parts
  path=INPUT/relative
  assert path.is_file() and path.stat().st_size==pin["bytes"] and sha(path)==pin["sha256"],name
check_frozen()
assert not OUT.exists() and not V.exists();V.mkdir(parents=True)
receipt=V/"receipt.json";log=V/"producer.log"
r={"status":"ACTIVE_PREPARATION_NO_QUERY","source_sha256":sha(Path(__file__)),"input_pins":{str(p):h for p,h in expected.items()},"native_solver_calls":0,"Lean_builds":0,"limits":{"address_space_bytes":512*1024**2,"cpu_soft":120,"cpu_hard":130,"wall_seconds":180}}
def save():receipt.write_text(json.dumps(r,indent=2,sort_keys=True)+"\n")
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(512*1024**2,512*1024**2));resource.setrlimit(resource.RLIMIT_CPU,(120,130))
 os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
save();start=time.monotonic()
try:
 with log.open("x") as f:
  p=subprocess.run([sys.executable,str(PRODUCER),"--config",str(CONFIG),"--output",str(OUT),"--source-review",str(REVIEW)],stdout=f,stderr=subprocess.STDOUT,preexec_fn=limits,timeout=180,env={**os.environ,"PYTHONDONTWRITEBYTECODE":"1"})
 r.update(native_exit=p.returncode,seconds=time.monotonic()-start,log_sha256=sha(log));save()
 if p.returncode:raise RuntimeError("Producer returned "+str(p.returncode))
 for path,dig in expected.items():assert sha(path)==dig
 check_frozen()
 freeze=json.loads((OUT/"freeze_model.json").read_bytes())
 r.update(status="PREPARED_AWAITING_INDEPENDENT_MODEL_AUDIT",model_sha256=sha(OUT/"model.cnf.gz"),freeze_sha256=sha(OUT/"freeze_model.json"),clauses=freeze["clauses"],added_clauses=freeze["added_clauses"],variables=freeze["variables"],model_bytes=(OUT/"model.cnf.gz").stat().st_size)
 save();print(json.dumps(r,sort_keys=True),flush=True)
except BaseException as e:
 r.update(status="FAILED_PREPARATION_PRESERVED",error_type=type(e).__name__,error=str(e),seconds=time.monotonic()-start)
 if log.exists():r["log_sha256"]=sha(log)
 save();raise
