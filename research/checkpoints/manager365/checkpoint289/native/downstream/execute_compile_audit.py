#!/usr/bin/env python3
"""Hash-bound downstream compile and unchanged full imported audit; Root owns replay."""
import datetime,hashlib,json,os,pathlib,re,resource,shutil,subprocess,sys,time
BASE=pathlib.Path("/workspace/scratch/da84c8fe8002")
RUN=BASE/"verification/downstream-core-001"
LEAN=BASE/"runtime/lean-4.19.0-linux/bin/lean"
RUNTIME=BASE/"runtime/lean-4.19.0-linux"
CHECKER=BASE/"runtime/lean4checker/.lake/build/bin/lean4checker"
SELECTION_PATH=pathlib.Path(sys.argv[1])
SELECTION=json.loads(SELECTION_PATH.read_text())
ATTEMPT=SELECTION_PATH.parent
PLAN=json.loads((RUN/"PLAN.json").read_text())
PRE=json.loads((RUN/"PREFLIGHT.json").read_text())
REPORT=ATTEMPT/"EXECUTION.json"
assert not REPORT.exists(),"Immutable attempt already has an execution record"
assert PRE["status"]=="ALL_12_PROVIDER_FILES_AND_TARGET_AUDIT_EXACT" and not PRE["standard_mismatch"]
FLAGS=["-j1","-s65536","-DElab.async=false","-DwarningAsError=true","-DautoImplicit=false"]
ALLOWED={"propext","Classical.choice","Quot.sound"}
def ident(path):
 b=path.read_bytes()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def exact(p,i):assert ident(p)==i,(str(p),ident(p),i)
target=PLAN["targets"][0]
assert SELECTION["module"]==target["module"]
source_origin=pathlib.Path(SELECTION["source_path"])
audit=RUN/target["audit"]
exact(source_origin,SELECTION["source_identity"]);exact(audit,target["audit_identity"])
build=json.loads((BASE/"runtime/checker-build.json").read_text())
assert build["returncode"]==0 and ident(CHECKER)["sha256"]==build["binary"]["sha256"]
sources=ATTEMPT/"sources";lib=ATTEMPT/"lib";logs=ATTEMPT/"logs"
for p in [sources,lib,logs]:p.mkdir(parents=True,exist_ok=True)
source=sources/(target["module"].replace(".","/")+".lean")
source.parent.mkdir(parents=True,exist_ok=True)
assert not source.exists() or source.read_bytes()==source_origin.read_bytes()
if not source.exists():source.write_bytes(source_origin.read_bytes())
object_path=lib/(target["module"].replace(".","/")+".olean")
object_path.parent.mkdir(parents=True,exist_ok=True)
assert not object_path.exists(),"No silent object overwrite"
frozen={str(LEAN):ident(LEAN),str(CHECKER):ident(CHECKER),str(source):ident(source),
 str(source_origin):ident(source_origin),str(audit):ident(audit),str(SELECTION_PATH):ident(SELECTION_PATH),
 str(RUN/"PLAN.json"):ident(RUN/"PLAN.json"),str(RUN/"PREFLIGHT.json"):ident(RUN/"PREFLIGHT.json"),
 str(pathlib.Path(__file__)):ident(pathlib.Path(__file__))}
links=[]
for provider in PLAN["providers"]:
 for f in provider["files"]:
  path=RUN/("sources" if f["extension"]=="lean" else "lib")/(provider["module"].replace(".","/")+"."+f["extension"])
  exact(path,f["identity"]);frozen[str(path)]=ident(path)
  if f["extension"]=="olean":
   link=lib/(provider["module"].replace(".","/")+".olean");link.parent.mkdir(parents=True,exist_ok=True)
   assert not link.exists() and not link.is_symlink(),"Fresh attempt expected"
   link.symlink_to(path);exact(link,f["identity"]);frozen[str(link)]=ident(link)
   links.append({"path":str(link),"target":str(path),"identity":ident(link)})
ENV=dict(os.environ,PATH=str(RUNTIME/"bin")+os.pathsep+os.environ.get("PATH",""),
 LEAN_PATH=str(lib)+os.pathsep+str(RUNTIME/"lib/lean"),LEAN_SYSROOT=str(RUNTIME),OMP_NUM_THREADS="1")
state={"schema":"P196_DOWNSTREAM_DELEGATED_COMPILE_AUDIT_V1","status":"RUNNING","started_utc":now(),
 "selection":ident(SELECTION_PATH),"source":SELECTION["source_identity"],"audit":target["audit_identity"],
 "preflight":ident(RUN/"PREFLIGHT.json"),"module":target["module"],"inputs":frozen,"provider_links":links,
 "environment":{"LEAN_PATH":ENV["LEAN_PATH"],"LEAN_SYSROOT":ENV["LEAN_SYSROOT"],"OMP_NUM_THREADS":"1"},
 "flags":FLAGS,"limits":{"stage_seconds":1200,"address_bytes":8589934592,"stack_bytes":67108864,"output_limit_bytes":8388608,"threads":1},
 "stages":[],"provider_compile":0,"provider_replay":0,"official_kernel_replay":"PENDING_ROOT",
 "adoption":"PENDING_ROOT","original_setup_failure":PRE["original_setup_failure"]}
outer_start=time.monotonic()
def save():
 state["updated_utc"]=now();state["elapsed_seconds"]=time.monotonic()-outer_start
 temp=REPORT.with_suffix(".tmp");temp.write_text(json.dumps(state,indent=2)+"\n");temp.replace(REPORT)
def verify():
 for p,i in frozen.items():exact(pathlib.Path(p),i)
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1201))
 os.umask(0o022)
def stage(kind,command):
 verify();order=len(state["stages"])+1;log=logs/f"{order:02d}-{kind}.log"
 row={"order":order,"kind":kind,"command":command,"cwd":str(sources),"log":str(log),"started_utc":now(),"status":"LAUNCH_INTENT"}
 state["stages"].append(row);save();start=time.monotonic();stopped=None
 with log.open("wb") as out:
  proc=subprocess.Popen(command,cwd=sources,env=ENV,stdout=out,stderr=subprocess.STDOUT,preexec_fn=limits)
  row.update(pid=proc.pid,status="RUNNING");save()
  while proc.poll() is None:
   if time.monotonic()-start>1200:stopped="TIMEOUT"
   elif log.stat().st_size>8388608:stopped="OUTPUT_LIMIT"
   if stopped:proc.kill();break
   time.sleep(0.1)
  code=proc.wait()
 row.update(status=stopped or ("PASSED" if code==0 else "FAILED"),returncode=code,
  elapsed_seconds=time.monotonic()-start,finished_utc=now(),log_identity=ident(log))
 verify();save()
 print(json.dumps({k:row[k] for k in ["order","kind","status","returncode","elapsed_seconds"]}),flush=True)
 if row["status"]!="PASSED":
  state["status"]="STOPPED_ON_FIRST_NONPASS";state["final_inputs_unchanged"]=True
  state["observed_products"]=[{"path":str(p),"identity":ident(p)} for p in [object_path,source.with_suffix(".ilean")] if p.exists()]
  save();print(log.read_text(errors="replace"),flush=True);raise SystemExit(1)
 return log.read_text()
def check_axioms(text):
 queries=re.findall(r"^#print\s+axioms\s+(\S+)",audit.read_text(),re.M);found={}
 for m in re.finditer(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text,re.S):
  found[m.group(1)]=[] if m.group(2) is None else [a.strip() for a in m.group(2).split(",") if a.strip()]
 assert len(queries)==10 and set(queries)<=set(found),(queries,found)
 assert all(set(found[q])<=ALLOWED for q in queries),found
 return {"query_count":len(queries),"queries":queries,"observed":{q:found[q] for q in queries},"all_allowed":True}
save()
try:
 stage("strict_compile",[str(LEAN),*FLAGS,"-o",str(object_path),str(source.relative_to(sources))])
 state["object"]={"path":str(object_path),"identity":ident(object_path)}
 frozen[str(object_path)]=ident(object_path);save()
 text=stage("full10_123_audit",[str(LEAN),*FLAGS,str(audit)])
 state["axiom_audit"]=check_axioms(text)
 state["status"]="COMPILE_AND_FULL10_123_AUDIT_PASS_ROOT_REPLAY_PENDING"
 state["final_inputs_unchanged"]=True;state["finished_utc"]=now();verify();save()
 print(json.dumps({"status":state["status"],"object":state["object"],"elapsed_seconds":state["elapsed_seconds"]}),flush=True)
except BaseException as err:
 if state["status"]=="RUNNING":state["status"]="STOPPED_CONTROLLER_ERROR";state["controller_error"]=repr(err);save()
 raise
