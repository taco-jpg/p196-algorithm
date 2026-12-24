"""Run one frozen proof intake, clause emission, and independent audit."""
from pathlib import Path
import argparse, hashlib, json, os, resource, subprocess, sys, time
sys.dont_write_bytecode = True
parser=argparse.ArgumentParser()
parser.add_argument("--manifest",type=Path,required=True)
parser.add_argument("--expected-manifest-sha256",required=True)
parser.add_argument("--output",type=Path,required=True)
args=parser.parse_args()
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
def write(p,v): p.write_text(json.dumps(v,sort_keys=True,indent=2)+"\n",encoding="utf-8")
for k,n in ((resource.RLIMIT_AS,512*1024**2),(resource.RLIMIT_CPU,120),(resource.RLIMIT_FSIZE,32*1024**2)):
 resource.setrlimit(k,(n,n))
os.sched_setaffinity(0,{min(os.sched_getaffinity(0))})
repo=Path(os.environ["GITHUB_WORKSPACE"]).resolve(strict=True)
manifest=args.manifest.resolve(strict=True)
assert sha(manifest)==args.expected_manifest_sha256
config=json.loads(manifest.read_bytes())
assert config["schema"]=="p196.low9.standalone.execution_manifest.v1"
assert config["parent_commit"]==subprocess.check_output(["git","rev-parse","HEAD^"],cwd=repo,text=True).strip()
assert config["branch"]==os.environ["GITHUB_REF_NAME"]
prefix=(repo/config["prefix"]).resolve(strict=True)
assert prefix.is_relative_to(repo) and prefix.is_dir()
changes=subprocess.check_output(["git","diff","--name-only","HEAD^","HEAD"],cwd=repo,text=True).splitlines()
assert changes and all(p.startswith(config["prefix"]+"/") or p==config["workflow_path"] for p in changes)
assert [x["name"] for x in config["stages"]]==["proof_intake","emit","audit"]
assert config["resource_limits"]=={"address_space_bytes":536870912,"cpu_seconds_per_command":120,
 "wall_seconds_per_command":180,"file_bytes":33554432,"one_cpu":True}
def check_inputs():
 for rel,pin in config["files"].items():
  path=(repo/rel).resolve(strict=True)
  assert path.is_relative_to(repo) and path.is_file()
  assert path.stat().st_size==pin["bytes"] and sha(path)==pin["sha256"],rel
  if path.suffix==".py": compile(path.read_bytes(),str(path),"exec")
check_inputs()
out=args.output.absolute()
assert not out.exists() and not out.is_symlink()
out.mkdir(parents=True)
report={"schema":"p196.low9.standalone.native_execution.v1","status":"running",
 "commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
 "manifest_sha256":sha(manifest),"supervisor_sha256":sha(Path(__file__)),
 "resource_limits":config["resource_limits"],"stages":[],
 "Lean_compiler_calls":0,"Lean_checker_calls":0,"solver_calls":0,
 "full_model_generated":False,"P196_decided":False}
write(out/"EXECUTION.json",report)
try:
 for stage in config["stages"]:
  check_inputs()
  names={"repo":str(repo),"prefix":str(prefix),"out":str(out)}
  command=[part.format_map(names) for part in stage["command"]]
  assert command[0]=="python3"
  script=Path(command[1]).resolve(strict=True)
  assert script.is_relative_to(prefix)
  assert str(script.relative_to(repo)) in config["files"]
  log=out/(stage["name"]+".log")
  began=time.monotonic()
  before=resource.getrusage(resource.RUSAGE_CHILDREN)
  timed_out=False
  with log.open("x",encoding="utf-8") as stream:
   try:
    result=subprocess.run(command,cwd=repo,env=dict(os.environ,PYTHONDONTWRITEBYTECODE="1"),
     stdout=stream,stderr=subprocess.STDOUT,timeout=180)
    code=result.returncode
   except subprocess.TimeoutExpired:
    timed_out=True;code=None
  after=resource.getrusage(resource.RUSAGE_CHILDREN)
  row={"name":stage["name"],"command":command,"native_returncode":code,
   "wall_timeout":timed_out,"elapsed_seconds":time.monotonic()-began,
   "child_cpu_seconds":after.ru_utime+after.ru_stime-before.ru_utime-before.ru_stime,
   "cumulative_child_maxrss_kib":after.ru_maxrss,"log":log.name,"log_sha256":sha(log)}
  report["stages"].append(row)
  write(out/"EXECUTION.json",report)
  print(json.dumps({"stage":stage["name"],"native_returncode":code,"wall_timeout":timed_out}),flush=True)
  if timed_out or code!=0: raise RuntimeError("native data stage failed: "+stage["name"])
  result_path=out/stage["receipt_path"]
  assert result_path.resolve().is_relative_to(out.resolve())
  receipt=json.loads(result_path.read_bytes())
  for key,value in stage["required_receipt_fields"].items():
   assert receipt[key]==value,(stage["name"],key)
  row["receipt_path"]=stage["receipt_path"]
  row["receipt_sha256"]=sha(result_path)
  check_inputs()
  write(out/"EXECUTION.json",report)
 report["status"]="passed"
 report["inputs_unchanged"]=True
 write(out/"EXECUTION.json",report)
 print(json.dumps({"status":"passed","execution_sha256":sha(out/"EXECUTION.json"),
  "native_stages":len(report["stages"]),"solver_calls":0}),flush=True)
except BaseException as error:
 report["status"]="failed"
 report["error_type"]=type(error).__name__
 report["error"]=str(error)[:4000]
 write(out/"EXECUTION.json",report)
 raise
