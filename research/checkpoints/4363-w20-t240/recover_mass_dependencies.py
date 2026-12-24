import os,pathlib,subprocess,time,hashlib,json,resource
p=pathlib.Path(__file__).resolve().parent/"deps"
lean="/workspace/scratch/3bf3583add39/p196_runtime/installed/lean-4.19.0-linux/bin/lean"
checker="/workspace/scratch/3bf3583add39/p196_runtime/installed/bin/lean4checker"
env=os.environ.copy();env["LEAN_NUM_THREADS"]="1";env["PATH"]=str(pathlib.Path(lean).parent)+":"+env["PATH"];env["LEAN_PATH"]=str(p)
def limit():resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
def sha(q):return hashlib.sha256(pathlib.Path(q).read_bytes()).hexdigest()
r={"scope":"Recovery of unchanged established dependencies, not new mathematics","modules":{}}
for m in ["P196.PaperMultiBand.Model","P196.PaperMultiBand.Normalization"]:
 s=m.replace(".","/");v={"source_sha256":sha(p/(s+".lean"))};r["modules"][m]=v
 for mode,cmd in [("compile",[lean,"-o",s+".olean",s+".lean"]),("replay",[checker,m])]:
  start=time.monotonic();log=p/(m+"."+mode+".log")
  with log.open("w") as f:
   try:proc=subprocess.run(cmd,cwd=p,env=env,stdout=f,stderr=subprocess.STDOUT,timeout=1200,preexec_fn=limit);code=proc.returncode
   except subprocess.TimeoutExpired:code="TIMEOUT"
  v[mode]={"exit_code":code,"seconds":time.monotonic()-start,"log_sha256":sha(log)}
  (p/"dependency-recovery.json").write_text(json.dumps(r,indent=2)+"\n");print(m,mode,v[mode],flush=True)
  if code!=0:raise SystemExit(1)
 v["olean_sha256"]=sha(p/(s+".olean"))
(p/"dependency-recovery.json").write_text(json.dumps(r,indent=2)+"\n")
