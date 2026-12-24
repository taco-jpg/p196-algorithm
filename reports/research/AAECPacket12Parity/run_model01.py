from pathlib import Path
import hashlib,json,os,resource,subprocess,sys,time
ROOT=Path("/tmp/p196_aaec_packet12_preparation")
INPUT=ROOT/"input01";OUT=ROOT/"model01";V=ROOT/"verification/model01"
PRODUCER=INPUT/"sources/append_packet12.py";CONFIG=INPUT/"input_configuration.json"
REVIEW=Path("/tmp/p196_aaec_repo_audit_packet12/config_review01/source_review.json")
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
expected={PRODUCER:"adcd04a512627a8ab6280191eb9112eb1c4e87bbfaa7f750cdb794835b485b40",CONFIG:"893cd7930331a794affb12a106c1222ae8ba74e6937ca8ed4d69982fb3495331",REVIEW:"407f2de8543880c3e7bf53e9d379e11b96e5c2a55328d918d4b46c4375ef17a2"}
for p,h in expected.items():assert sha(p)==h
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
 freeze=json.loads((OUT/"freeze_model.json").read_bytes())
 r.update(status="PREPARED_AWAITING_INDEPENDENT_MODEL_AUDIT",model_sha256=sha(OUT/"model.cnf.gz"),freeze_sha256=sha(OUT/"freeze_model.json"),clauses=freeze["clauses"],added_clauses=freeze["added_clauses"],variables=freeze["variables"],model_bytes=(OUT/"model.cnf.gz").stat().st_size)
 save();print(json.dumps(r,sort_keys=True),flush=True)
except BaseException as e:
 r.update(status="FAILED_PREPARATION_PRESERVED",error_type=type(e).__name__,error=str(e),seconds=time.monotonic()-start)
 if log.exists():r["log_sha256"]=sha(log)
 save();raise
