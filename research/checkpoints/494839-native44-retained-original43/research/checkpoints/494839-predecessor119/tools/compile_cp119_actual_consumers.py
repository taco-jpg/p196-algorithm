#!/usr/bin/env python3
"""Bounded first local verification for three reviewed actual guarded-N12 consumers."""
from pathlib import Path
import datetime, hashlib, json, os, re, resource, signal, subprocess, sys, time
ROOT=Path("/workspace/scratch/494839441414/cp99_root")
LEAN=Path("/workspace/scratch/efe76f9f3d86/manager181/local_runtime_recovery_0412/owned_instance_v2/runtime/toolchain/bin/lean")
PINS={
"Terminal20TwelveZeroEighthProfile":"6d3c98bd6c0a80c94a120dd28075d7fb56b839494addb8b69258fe7880bb224f",
"Terminal45TwelveFourteenFifthProfile":"cdbbaf3a8633b188060e88a1f5b3726199c1a5f00f4bfca6182f93d866995a6e",
"Terminal20TwelveFivePairJunction":"13ed44d9642e525ae862cff33612a0f07b234b1a3b97abdeaf1a8750e7e705a7",
}
def digest(p):
 b=p.read_bytes()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def save(p,v):
 tmp=p.with_suffix(p.suffix+".tmp")
 tmp.write_text(json.dumps(v,indent=2)+"\n");os.replace(tmp,p)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(6*1024**3,6*1024**3))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
name=sys.argv[1]
if name not in PINS: raise SystemExit("Target outside exact reviewed actual-source scope")
source=ROOT/"src/P196/W20ScalarT240"/(name+".lean")
before=digest(source)
if before["sha256"]!=PINS[name]: raise SystemExit("Source pin mismatch")
active=ROOT/"lib/lean/P196/W20ScalarT240"/(name+".olean")
if active.exists(): raise SystemExit("Already has an object; no repeated invocation")
work=Path("/dev/shm/p196_cp119_root_execution_494839")/name/"attempt01"
work.mkdir(parents=True,exist_ok=False)
(work/"SOURCE.lean").write_bytes(source.read_bytes())
log=work/"stdout-stderr.log";obj=work/(name+".olean")
record={"schema":"p196.cp119.new-local-attempt.v1","module":"P196.W20ScalarT240."+name,"status":"STARTED","source":before,"compiler":str(LEAN),"compiler_distribution":"UNAUTHENTICATED_LOCAL_DISTRIBUTION","canonical_accepted":False,"started_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"limits":{"timeout_seconds":1200,"address_space_bytes":6*1024**3,"jobs":1},"original_successful_dependency_compiles":0}
save(work/"EXECUTION.json",record)
env=dict(os.environ);env["LEAN_PATH"]=str(ROOT/"lib/lean")
cmd=[str(LEAN),"--profile","-j","1","-o",str(obj),"P196/W20ScalarT240/"+name+".lean"]
record["command"]=cmd
start=time.monotonic()
with log.open("wb") as out:
 p=subprocess.Popen(cmd,cwd=ROOT/"src",env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limits,start_new_session=True)
 record["pid"]=p.pid;save(work/"EXECUTION.json",record)
 timeout=False
 try: code=p.wait(timeout=1200)
 except subprocess.TimeoutExpired:
  timeout=True;os.killpg(p.pid,signal.SIGKILL);code=p.wait()
record.update({"exit_code":code,"timeout":timeout,"elapsed_seconds":time.monotonic()-start,"max_rss_kib":resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,"source_after":digest(source),"log":digest(log),"ended_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()})
text=log.read_text(errors="replace")
expected=re.findall(r"^#print axioms\s+(\S+)\s*$",source.read_text(),re.M)
found=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
axioms={a.strip() for _,s in found for a in s.split(",") if a.strip()}
matching={a.rsplit(".",1)[-1] for a,_ in found}
record["axiom_check"]={"expected":expected,"found":[a for a,_ in found],"axioms":sorted(axioms),"complete":all(x in matching for x in expected),"allowed":axioms<={"propext","Quot.sound","Classical.choice"}}
record["source_unchanged"]=record["source_after"]==before
if obj.exists(): record["object"]=digest(obj)
ok=(code==0 and not timeout and record["source_unchanged"] and obj.exists() and record["axiom_check"]["complete"] and record["axiom_check"]["allowed"])
record["status"]="LOCAL_COMPILE_PASS_DISTRIBUTION_QUALIFIED" if ok else "FAILED_OR_UNVERIFIED"
if ok:
 active.parent.mkdir(parents=True,exist_ok=True)
 if active.exists(): raise RuntimeError("Concurrent object appeared")
 active.symlink_to(obj)
 record["installed_import"]=str(active)
save(work/"EXECUTION.json",record)
print(json.dumps(record,indent=2),flush=True)
if not ok: print(text[-16000:])
sys.exit(0 if ok else 1)
