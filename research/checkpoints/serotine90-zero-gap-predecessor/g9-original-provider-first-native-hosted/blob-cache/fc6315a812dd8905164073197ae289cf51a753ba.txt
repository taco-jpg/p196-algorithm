#!/usr/bin/env python3
"""Check only a new P196 module; preserve every measured stage and failed attempt."""
import argparse,hashlib,json,os,pathlib,re,resource,signal,subprocess,time
P=pathlib.Path
def ident(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()}
def pin(path,want):
 file=P(path);size=file.stat().st_size;count=0
 sha=hashlib.sha256();git=hashlib.sha1(("blob "+str(size)+"\0").encode())
 with file.open("rb") as stream:
  while True:
   block=stream.read(1048576)
   if not block: break
   count+=len(block);sha.update(block);git.update(block)
 if count!=size: raise RuntimeError("File size changed during identity check "+str(path))
 got={"bytes":count,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
 for k in ("bytes","sha256","git_blob"):
  if got[k]!=want[k]: raise RuntimeError("Identity mismatch "+str(path)+" "+k)
 return got
def write(p,x): P(p).write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
ap=argparse.ArgumentParser();ap.add_argument("--plan",required=True);ap.add_argument("--out",required=True);a=ap.parse_args()
plan=P(a.plan);m=json.loads(plan.read_text());out=P(a.out);out.mkdir(parents=True,exist_ok=False)
root=P(m["lean_root"]);lean=root/"bin/lean";checker=P(m["checker"])
pin(lean,m["runtime"]["lean"]);pin(checker,m["runtime"]["checker"])
context=json.loads(P(m["context_receipt"]).read_text())
pin(m["context_receipt"],m["context_pin"])
protected=[]
for p in context["providers"]:
 for member in p["members"].values():
  path=member["context_path"];identity=member["identity"]
  pin(path,identity);protected.append((path,identity))
for prior in m["accepted_new_modules"]:
 receipt=json.loads(P(prior["receipt_path"]).read_text())
 if receipt["status"]!="PASS": raise RuntimeError("Prior new module not accepted")
 for name in ("source","object","audit"):
  path=receipt[name]["path"];identity=receipt[name]["identity"]
  pin(path,identity);protected.append((path,identity))
src=out/"src";lib=out/"lib";src.mkdir();lib.mkdir()
source=src.joinpath(*m["module"].split(".")).with_suffix(".lean");source.parent.mkdir(parents=True)
source.write_bytes(P(m["source"]["path"]).read_bytes());pin(source,m["source"]["identity"])
audit=out/"Audit.lean";audit.write_bytes(P(m["audit"]["path"]).read_bytes());pin(audit,m["audit"]["identity"])
for p in (source,audit):
 body=p.read_text()
 if re.search(r"\b(sorry|admit|native_decide|axiom)\b",body): raise RuntimeError("Forbidden source token")
imports=re.findall(r"^import\s+(\S+)",source.read_text(),re.M)
if imports!=m["imports"]: raise RuntimeError("Unexpected imports")
available={p["module"] for p in context["providers"]}|{x["module"] for x in m["accepted_new_modules"]}|{"Lean","Std"}
if any(i not in available for i in imports): raise RuntimeError("Missing exact import")
# Lean selects a namespace root before resolving its individual modules.
# Materialize one authenticated symlink overlay, with no raw object copy.
for provider in context["providers"]:
 dest=lib.joinpath(*provider["module"].split(".")).with_suffix(".olean")
 dest.parent.mkdir(parents=True,exist_ok=True)
 dest.symlink_to(P(provider["members"]["object"]["context_path"]).resolve(strict=True))
 pin(dest,provider["members"]["object"]["identity"])
for prior in m["accepted_new_modules"]:
 receipt=json.loads(P(prior["receipt_path"]).read_text())
 dest=lib.joinpath(*prior["module"].split(".")).with_suffix(".olean")
 dest.parent.mkdir(parents=True,exist_ok=True)
 if dest.exists(): raise RuntimeError("Duplicate provider overlay")
 dest.symlink_to(P(receipt["object"]["path"]).resolve(strict=True))
 pin(dest,receipt["object"]["identity"])
obj=lib.joinpath(*m["module"].split(".")).with_suffix(".olean");obj.parent.mkdir(parents=True,exist_ok=True)
result={"schema":"p196.new-module-three-gate.v1","status":"STARTED","module":m["module"],"plan":ident(plan.read_bytes()),"context_receipt":m["context_pin"],"source_commit":m["source_commit"],"source":{"path":str(source),"identity":ident(source.read_bytes())},"audit":{"path":str(audit),"identity":ident(audit.read_bytes())},"stages":[],"accepted_provider_rebuilds":0,"accepted_provider_replays":0,"original_qualifications_retained":True,"new_module_attempt":m["attempt"]}
write(out/"PLAN.json",m);write(out/"RESULT.json",result)
env={k:v for k,v in os.environ.items() if "TOKEN" not in k and k not in ("LEAN_PATH","LEAN_SYSROOT")}
paths=[str(lib)]+[x["lib_path"] for x in m["accepted_new_modules"]]+[context["LEAN_PATH"]]
env.update(LEAN_PATH=str(lib),LEAN_SYSROOT=str(root),LEAN_NUM_THREADS="1",PATH=str(root/"bin")+os.pathsep+env.get("PATH",""))
def unchanged():
 for path,identity in protected: pin(path,identity)
 pin(source,m["source"]["identity"]);pin(audit,m["audit"]["identity"])
def limits():
 resource.setrlimit(resource.RLIMIT_CPU,(180,180));resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
def run(stage,args):
 unchanged();start=time.monotonic();log=out/(stage+".log");row={"stage":stage,"command":list(map(str,args)),"cwd":str(src),"started_unix":time.time(),"cpu_limit_seconds":180,"wall_limit_seconds":210,"address_space_bytes":8589934592,"automatic_retry":False}
 write(out/(stage+".started.json"),row)
 with log.open("wb") as f:
  p=subprocess.Popen(args,cwd=src,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
  try: p.wait(timeout=210)
  except subprocess.TimeoutExpired:
   os.killpg(p.pid,signal.SIGKILL);p.wait();row["timeout"]=True
 row.update(returncode=p.returncode,elapsed_seconds=time.monotonic()-start,finished_unix=time.time(),log={"path":str(log),"identity":ident(log.read_bytes())})
 result["stages"].append(row);write(out/"RESULT.json",result);write(out/(stage+".json"),row)
 print(json.dumps({"stage":stage,"returncode":p.returncode,"elapsed_seconds":row["elapsed_seconds"]}),flush=True)
 unchanged()
 if p.returncode or row.get("timeout"): raise RuntimeError("Failed "+stage)
 return log.read_text()
def axioms(text):
 entries={}
 for n,v in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",text): entries[n]=sorted(x.strip() for x in v.split(",") if x.strip())
 for n in re.findall(r"'([^']+)'\s+does not depend on any axioms",text): entries[n]=[]
 if set(entries)!=set(m["endpoints"]): raise RuntimeError("Missing/unexpected axiom endpoint")
 if any(not set(v)<=set(["propext","Classical.choice","Quot.sound"]) for v in entries.values()): raise RuntimeError("Disallowed axiom")
 return entries
try:
 compilelog=run("compile",[str(lean),"--trust=1","-j1","-DElab.async=false","-DwarningAsError=true","-o",str(obj),str(source.relative_to(src))])
 oid=ident(obj.read_bytes());result["object"]={"path":str(obj),"identity":oid}
 ca=axioms(compilelog);protected.append((str(obj),oid));write(out/"RESULT.json",result)
 run("official-replay",[str(checker),"--verbose",m["module"]])
 auditlog=run("imported-full-audit",[str(lean),"--trust=1","-j1","-DElab.async=false","-DwarningAsError=true",str(audit)])
 aa=axioms(auditlog)
 if ca!=aa: raise RuntimeError("Axioms differ after import")
 unchanged();result["status"]="PASS";result["observed_axioms"]=aa;obj.chmod(0o444)
except BaseException as e:
 result["status"]="FAILED_OR_INTERRUPTED";result["failure"]=type(e).__name__+": "+str(e)
finally:
 result["finished_unix"]=time.time();write(out/"RESULT.json",result)
print(json.dumps({"status":result["status"],"module":m["module"],"stages":len(result["stages"]),"failure":result.get("failure")}),flush=True)
raise SystemExit(0 if result["status"]=="PASS" else 1)
