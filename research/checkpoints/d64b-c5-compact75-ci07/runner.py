#!/usr/bin/env python3
"""Reuse 110 successful objects; check repaired FromFlat, stable Compact0, unchanged Compact75 and conditional closure."""
from pathlib import Path
import argparse,json,os,resource,signal,subprocess,sys,time
from preflight import CASE,identity,exact,put,prepare,module_path
from collect import collect_once
def limits():
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
 resource.setrlimit(resource.RLIMIT_CORE,(0,0))
def run_once(bundle,work,compiler):
 meta={"event":os.environ.get("GITHUB_EVENT_NAME",""),"repository":os.environ.get("GITHUB_REPOSITORY",""),"ref":os.environ.get("GITHUB_REF",""),"commit":os.environ.get("GITHUB_SHA",""),"run_id":os.environ.get("GITHUB_RUN_ID",""),"run_attempt":os.environ.get("GITHUB_RUN_ATTEMPT",""),"job":os.environ.get("GITHUB_JOB","")}
 p,cache,srcroot,build,run=prepare(bundle,work,compiler,meta)
 assert not build.exists() and not run.exists();run.mkdir();build.mkdir()
 put(run/"invoked.json",{"case_id":CASE,"ci":meta,"input":identity((bundle/"ci_input.json").read_bytes()),"root_release":identity((bundle/"root_ci_release.json").read_bytes()),"runner":identity(Path(__file__).read_bytes()),"compiler_invocations_requested":len(p["fresh_modules"]),"cached_objects":110,"original_operations":0,"queries":0,"retries":0})
 results=[];compiled=0;passed=set(cache);audits_passed=0;endpoints_passed=0;conditional_closure_passed=0
 env={"PATH":str(compiler.parent)+":/usr/bin:/bin","LEAN_PATH":str(build),"LANG":"C.UTF-8","LC_ALL":"C.UTF-8","TZ":"UTC"}
 for index,module in enumerate(p["order"],1):
  row=p["sources"][module];src=srcroot/row["relative_path"];output=build/module_path(module,".olean")
  output.parent.mkdir(parents=True,exist_ok=True);assert not output.exists()
  stem=str(index).zfill(3)+"_"+module
  if module in cache:
   data=Path(cache[module]["path"]).read_bytes();exact(data,cache[module]["pin"])
   with output.open("xb") as f:f.write(data);f.flush();os.fsync(f.fileno())
   record={"module":module,"status":("REUSED_EXACT_ACCEPTED_OBJECT" if row["kind"]=="accepted_dependency" else "REUSED_EXACT_CHECKED_OBJECT"),"source":row["pin"],"output":identity(data),"authority":p["cache_authority"][row["kind"]],"source_compiler_invocations":0}
   put(run/(stem+"_reuse.json"),record);results.append(record)
   print(json.dumps({"module":module,"status":record["status"]}),flush=True);continue
  assert module in p["fresh_modules"] and compiled<p["dispatch_limits"]["compiler_calls"]
  assert all(dep in passed for dep in row["imports"] if dep.startswith("P196.")),("fresh parent not checked",module)
  argv=[str(compiler),"--root="+str(srcroot),"-j","1","-o",str(output),str(src)]
  put(run/(stem+"_dispatch.json"),{"module":module,"argv":argv,"source":row["pin"],"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"retry":False})
  logpath=run/(stem+".log");started=time.monotonic();code=None;timed=False;error=None
  with logpath.open("xb") as log:
   try:
    proc=subprocess.Popen(argv,cwd=srcroot,env=env,stdin=subprocess.DEVNULL,stdout=log,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
    compiled+=1
    try:code=proc.wait(timeout=1200)
    except subprocess.TimeoutExpired:
     timed=True
     try:os.killpg(proc.pid,signal.SIGKILL)
     except ProcessLookupError:pass
     code=proc.wait()
   except BaseException as exc:error=repr(exc)
   log.flush();os.fsync(log.fileno())
  logbytes=logpath.read_bytes()
  record={"module":module,"returncode":code,"wall_timeout":timed,"error":error,"seconds":time.monotonic()-started,"source":row["pin"],"log":identity(logbytes),"output":identity(output.read_bytes()) if output.is_file() else None}
  record["role"]=("KNOWN_SUCCESSFUL_CACHE_RECONSTRUCTION" if module in p["reconstruction_modules"] else "NEW_REVIEWED_SOURCE")
  if module in p["reconstruction_modules"]:
   record["prior_output"]=p["prior_reconstruction_object"]
   record["matches_prior_object"]=(record["output"] is not None and all(record["output"][k]==p["prior_reconstruction_object"][k] for k in ("bytes","sha256","git_blob")))
   record["new_mathematical_credit"]=0
  put(run/(stem+"_raw_result.json"),record);results.append(record);print(json.dumps(record),flush=True)
  if output.is_file():
   preserved=work/"raw_outputs"/module_path(module,".olean");preserved.parent.mkdir(parents=True,exist_ok=True)
   with preserved.open("xb") as copy:copy.write(output.read_bytes());copy.flush();os.fsync(copy.fileno())
  text=logbytes.decode("utf-8",errors="replace")
  import re
  found=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",text)
  axiom_free=re.findall(r"'([^']+)' does not depend on any axioms",text)
  audit_rows=[{"name":n,"axioms":[x.strip() for x in a.split(",") if x.strip()]} for n,a in found]+[{"name":n,"axioms":[]} for n in axiom_free]
  clean=code==0 and not timed and error is None and output.is_file() and "sorryAx" not in text and all(set(x["axioms"])<=set(p["allowed_axioms"]) for x in audit_rows)
  expected=p["module_audits"][module]
  clean=clean and len(audit_rows)==len(expected) and {x["name"] for x in audit_rows}==set(expected) and all(marker in text for marker in p["module_markers"][module])
  put(run/(stem+"_audit.json"),{"module":module,"passed":clean,"audits":audit_rows,"expected_markers":p["module_markers"][module]})
  if not clean:
   put(run/"result.json",{"status":"STOPPED_AT_FIRST_FAILURE","completed_modules":len(results),"compiler_invocations":compiled,"failed_module":module,"results":results,"passed_fresh_audits":audits_passed,"passed_original_Q_endpoints":endpoints_passed,"passed_conditional_closure_endpoints":conditional_closure_passed,"endpoint_bookkeeping_total":endpoints_passed+conditional_closure_passed,"First228_constructions":0,"canonical_acceptance":False,"original_operations":0,"queries":0,"retries":0,"P196_status":"UNRESOLVED"})
   print(text,flush=True);return 1
  passed.add(module);audits_passed+=len(expected);endpoints_passed+=p["module_original_Q_counts"][module];conditional_closure_passed+=p["module_conditional_closure_counts"][module]
 assert compiled==len(p["fresh_modules"]) and audits_passed==p["audit_count"] and endpoints_passed==p["original_Q_endpoint_count"] and conditional_closure_passed==p["conditional_closure_endpoint_count"]
 put(run/"result.json",{"status":"LEAN_CHECKED_COMPACT0_COMPACT75_AND_CONDITIONAL_CLOSURE","completed_modules":len(results),"compiler_invocations":compiled,"cached_dependencies":110,"dependency_builds":0,"known_success_cache_reconstructions":0,"new_mathematical_sources":4,"fresh_modules":p["fresh_modules"],"endpoint_audits":audits_passed,"original_Q_final_endpoints":endpoints_passed,"conditional_closure_endpoints":conditional_closure_passed,"endpoint_bookkeeping_total":endpoints_passed+conditional_closure_passed,"First228_constructions":0,"source":p["sources"][p["leaf"]]["pin"],"results":results,"canonical_acceptance":False,"original_operations":0,"queries":0,"retries":0,"P196_status":"UNRESOLVED"})
 print(json.dumps({"status":"LEAN_CHECKED_COMPACT0_COMPACT75_AND_CONDITIONAL_CLOSURE","modules":len(p["order"]),"compiler_invocations":compiled,"audits":audits_passed,"original_Q_final_endpoints":endpoints_passed,"conditional_closure_endpoints":conditional_closure_passed,"endpoint_bookkeeping_total":endpoints_passed+conditional_closure_passed,"First228_constructions":0,"P196_status":"UNRESOLVED"}),flush=True)
 return 0
def main():
 a=argparse.ArgumentParser();a.add_argument("--bundle",required=True);a.add_argument("--work",required=True);a.add_argument("--compiler",required=True);v=a.parse_args()
 bundle=Path(v.bundle).resolve();work=Path(v.work).resolve();compiler=Path(v.compiler).resolve()
 code=1
 try:code=run_once(bundle,work,compiler)
 except BaseException as exc:
  work.mkdir(parents=True,exist_ok=True)
  if not (work/"runner_exception.json").exists():put(work/"runner_exception.json",{"status":"RUNNER_EXCEPTION","error_type":type(exc).__name__,"error":str(exc),"retries":0,"unchanged_replay":False})
  print("D64B_C5_COMPACT75_CI03_RUNNER_EXCEPTION "+type(exc).__name__,flush=True)
 finally:
  work.mkdir(parents=True,exist_ok=True)
  if not (work/"runner_status.json").exists():put(work/"runner_status.json",{"wrapper_returncode":code,"canonical_acceptance":False,"collection_follows":True})
  try:
   if not collect_once(bundle,work):code=1
  except BaseException as exc:
   if not (work/"evidence"/"collection_failure.json").exists():put(work/"evidence"/"collection_failure.json",{"status":"COLLECTION_FAILED","error_type":type(exc).__name__,"error":str(exc),"compiler_replays":0})
   print("D64B_C5_COMPACT75_CI03_COLLECTION_FAILED "+type(exc).__name__,flush=True);code=1
 return code
if __name__=="__main__":sys.exit(main())
