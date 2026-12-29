import datetime,fcntl,hashlib,json,os,re,resource,subprocess,sys,time
from pathlib import Path
R=Path(__file__).parent
plan=json.loads((R/"INCOMING_PLAN.json").read_text())
root=Path(plan["isolated_root"]); target=plan["target"]; module=target["module"]
out=root/"evidence"/"incoming-first";out.mkdir(parents=True,exist_ok=True)
latch=out/"INVOCATION_LATCH.json"
def atomic(path,data):
 tmp=path.with_suffix(path.suffix+".tmp");tmp.write_text(json.dumps(data,indent=2)+"\n");tmp.replace(path)
if latch.exists():raise RuntimeError("original invocation already reserved")
started=datetime.datetime.now(datetime.timezone.utc).isoformat()
atomic(latch,{"status":"RESERVED","target":module,"source_commit":target["source"]["commit"],"attempt":1,"started_utc":started})
def pin(path):
 b=path.read_bytes();return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
source=root/(module.replace(".","/")+".lean");obj=source.with_suffix(".olean");audit=root/"IncomingImportedAudit.lean"
for role,path in (("source",source),("audit",audit)):
 h=pin(path)
 for k,v in h.items():
  if target[role].get(k) is not None and target[role][k]!=v:raise RuntimeError("target pin changed")
if obj.exists():raise RuntimeError("unexpected target object")
if hashlib.sha256(Path(plan["checker"]).read_bytes()).hexdigest()!=plan["expected_checker_sha256"]:raise RuntimeError("checker changed")
env=dict(os.environ,LEAN_PATH=str(root),LEAN_NUM_THREADS="1")
env["PATH"]=str(Path(plan["toolchain"]).parent)+os.pathsep+env.get("PATH","")
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8*1024**3,8*1024**3))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
 resource.setrlimit(resource.RLIMIT_STACK,(128*1024**2,128*1024**2))
stages=[("compile",[plan["toolchain"],"-j1","-s131072","-DElab.async=false","-DwarningAsError=true","-o",str(obj),str(source)]),("replay",[plan["checker"],module]),("imported-audit",[plan["toolchain"],"-j1","-s131072","-DElab.async=false","-DwarningAsError=true",str(audit)])]
records=[];complete=True;object_pin=None
for name,cmd in stages:
 t=time.monotonic()
 proc=subprocess.Popen(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,preexec_fn=limits)
 try:b,_=proc.communicate(timeout=1200);code=proc.returncode;timed_out=False
 except subprocess.TimeoutExpired:
  proc.kill();b,_=proc.communicate();code=proc.returncode;timed_out=True
 log=out/(name+".original.log");log.write_bytes(b)
 record={"stage":name,"command":cmd,"cwd":str(root),"returncode":code,"timeout":timed_out,"elapsed_seconds":time.monotonic()-t,"original_log":str(log),"log_pin":pin(log)}
 records.append(record);atomic(out/"STAGES.json",records)
 print(json.dumps({"stage":name,"returncode":code,"timeout":timed_out,"bytes":len(b)}),flush=True)
 if code!=0 or timed_out:
  complete=False;break
 if name=="compile":object_pin=pin(obj)
 if object_pin is not None and pin(obj)!=object_pin:raise RuntimeError("same object changed")
inv=json.loads((root/"INCOMING_TYPE_INVENTORY.json").read_text());endpoints=inv["endpoints"]
audits=[]
if complete:
 for name in ("compile","imported-audit"):
  text=(out/(name+".original.log")).read_text()
  for endpoint in endpoints:
   m=re.search("'"+re.escape(endpoint)+r"'\s+depends on axioms:\s*\[([^\]]*)\]",text,re.S)
   if not m:raise RuntimeError("missing axiom receipt "+name+" "+endpoint)
   ax=[x.strip() for x in m.group(1).split(",") if x.strip()]
   if not set(ax)<= {"propext","Classical.choice","Quot.sound"}:raise RuntimeError("unexpected axioms "+repr(ax))
   audits.append({"stage":name,"endpoint":endpoint,"axioms":ax})
  if re.search(r"\bsorryAx\b|\bwarning\b|\berror\b",text):raise RuntimeError("unexpected diagnostic in passed stage")
result={"schema":"p196-root95-local-native-result-v1","status":"COMPILE_REPLAY_AUDIT_PASS" if complete else "NATIVE_FAILED_NO_ACCEPTANCE","module":module,"source_origin":target["source"],"audit_origin":target["audit"],"source_pin":pin(source),"audit_pin":pin(audit),"object_pin":object_pin,"checker_sha256":plan["expected_checker_sha256"],"stages":records,"axiom_audits":audits,"endpoints":endpoints,"provider_count":4,"accepted_proof_rebuilds":0,"accepted_proof_replays":0,"archive_requests":0,"original_endpoint_requests":0,"original196_status":"UNDECIDED","source_independent_review":"PENDING_AT_NATIVE_START"}
atomic(out/"RESULT.json",result)
atomic(latch,{"status":"CLOSED","target":module,"attempt":1,"started_utc":started,"completed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),"stages_executed":len(records),"result_status":result["status"],"source_commit":target["source"]["commit"]})
print(json.dumps({"status":result["status"],"stages":len(records),"audits":len(audits),"object":object_pin}),flush=True)
