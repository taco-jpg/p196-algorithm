#!/usr/bin/env python3
"""Root-owned complete audit with exact markers and bounded child-only proc samples; no target compile/replay."""
import argparse,hashlib,json,os,pathlib,re,resource,signal,subprocess,time
P=pathlib.Path
ROOT=P("/workspace/scratch/0650993c5835")
EXPECTED_PLAN={"bytes":34248,"sha256":"2ddda544d3622f8158c562d94fea8d0a5a6bd8acc5504233356045c8e399e966","git_blob":"ec89cd051aebf110e3f3619124f622818c746c94"}
EXPECTED_MARKERS=("#eval (do\n  let diagnosticStream ← IO.getStderr\n  diagnosticStream.putStrLn \"P196_MAIN20_IMPORT_COMMANDS_FINISHED\"\n  diagnosticStream.flush : IO Unit)\n\n","#eval (do\n  let diagnosticStream ← IO.getStderr\n  diagnosticStream.putStrLn \"P196_MAIN20_FULL_EXAMPLE_FINISHED\"\n  diagnosticStream.flush : IO Unit)\n\n","#eval (do\n  let diagnosticStream ← IO.getStderr\n  diagnosticStream.putStrLn \"P196_MAIN20_AXIOM_REQUEST_FINISHED\"\n  diagnosticStream.flush : IO Unit)\n\n",)
EXPECTED_MARKER_LABELS=("P196_MAIN20_IMPORT_COMMANDS_FINISHED","P196_MAIN20_FULL_EXAMPLE_FINISHED","P196_MAIN20_AXIOM_REQUEST_FINISHED",)
EXPECTED_PROCESS_DIAGNOSTICS={"period_seconds":2,"maximum_samples":107,"files":["status","io","stat","wchan"],"per_file_read_limits":{"status":16384,"io":4096,"stat":8192,"wchan":1024},"proc_scope":"Only the one Popen child PID; no environ/cmdline or other PID reads.","stream":"process-samples.jsonl","extra_rusage_fields":["minor_faults","major_faults","block_input_operations","block_output_operations","voluntary_context_switches","involuntary_context_switches"]}
def ident(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(("blob "+str(len(b))+"\0").encode()+b).hexdigest()}
def pin(path,want):
 got=ident(P(path).read_bytes())
 for k in ("bytes","sha256","git_blob"):
  if got[k]!=want[k]: raise RuntimeError("Identity mismatch "+str(path)+" "+k)
 return got
def same_identity(a,b):
 return all(a[k]==b[k] for k in ("bytes","sha256","git_blob"))
def write(p,x): P(p).write_text(json.dumps(x,indent=2,sort_keys=True)+"\n")
def limits():
 resource.setrlimit(resource.RLIMIT_CPU,(180,180));resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
def axioms(text):
 entries={}
 for n,v in re.findall(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]",text): entries[n]=sorted(x.strip() for x in v.split(",") if x.strip())
 for n in re.findall(r"'([^']+)'\s+does not depend on any axioms",text): entries[n]=[]
 if set(entries)!=set(m["endpoints"]): raise RuntimeError("Missing/unexpected axiom endpoint")
 if any(not set(v)<=set(["propext","Classical.choice","Quot.sound"]) for v in entries.values()): raise RuntimeError("Disallowed axiom")
 return entries

def usage():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return {"user_cpu_seconds":r.ru_utime,"system_cpu_seconds":r.ru_stime,"maxrss_kib":r.ru_maxrss,
  "minor_faults":r.ru_minflt,"major_faults":r.ru_majflt,"block_input_operations":r.ru_inblock,
  "block_output_operations":r.ru_oublock,"voluntary_context_switches":r.ru_nvcsw,
  "involuntary_context_switches":r.ru_nivcsw}
def process_sample(child,sink,start,state):
 if state["count"]>=107:return
 row={"sample":state["count"],"pid":child.pid,"elapsed_seconds":time.monotonic()-start,
  "unix":time.time(),"returncode_if_known":child.poll(),"files":{}}
 if row["returncode_if_known"] is None:
  for name,cap in (("status",16384),("io",4096),("stat",8192),("wchan",1024)):
   try:
    with open("/proc/"+str(child.pid)+"/"+name,"rb") as stream:data=stream.read(cap+1)
    row["files"][name]={"text":data[:cap].decode("utf-8",errors="replace"),
     "bytes_retained":min(len(data),cap),"truncated":len(data)>cap,"read_limit":cap}
   except OSError as e:
    row["files"][name]={"error":type(e).__name__+": "+str(e),"read_limit":cap}
 else:row["proc_reads_skipped"]="Child already reaped; never inspect a reused PID."
 sink.write(json.dumps(row,sort_keys=True)+"\n");sink.flush();state["count"]+=1
def monitored_wait(child,command,sink,start,state):
 deadline=start+210.0
 next_sample=time.monotonic()
 while True:
  if child.poll() is not None:
   process_sample(child,sink,start,state)
   return
  now=time.monotonic()
  if now>=deadline:raise subprocess.TimeoutExpired(command,210)
  if now>=next_sample and state["count"]<107:
   process_sample(child,sink,start,state)
   next_sample=time.monotonic()+2.0
  remaining=deadline-time.monotonic()
  if remaining<=0:raise subprocess.TimeoutExpired(command,210)
  until_sample=max(0.001,next_sample-time.monotonic()) if state["count"]<107 else remaining
  try:child.wait(timeout=min(remaining,until_sample))
  except subprocess.TimeoutExpired:continue
ap=argparse.ArgumentParser();ap.add_argument("--plan",required=True);ap.add_argument("--out",required=True);a=ap.parse_args()
plan=P(a.plan);pin(plan,EXPECTED_PLAN);s=json.loads(plan.read_text())
out=P(a.out)
if out!=P(s["expected_out"]):raise RuntimeError("Diagnostic output path drift")
if not out.is_absolute() or not out.parent.resolve(strict=True).is_relative_to(ROOT):raise RuntimeError("Output must be in the owned workspace")
out.mkdir(exist_ok=False)
result={"schema":"p196.new-module-three-gate.v1","resume_schema":"p196.diagnostic-full-audit-only-resume.result.v1","status":"STARTED","module":s["module"],"plan":ident(plan.read_bytes()),"stages":[],"new_native_stages":[],"native_subprocesses":0,"source_compile_invocations":0,"official_replay_invocations":0,"imported_audit_invocations":0,"reused_successful_stages":0,"completed_stage_repeats":0,"accepted_provider_rebuilds":0,"accepted_provider_replays":0,"automatic_retry":False,"original_result":s["original_result"],"original_plan":s["original_plan"],"resume_attempt":s["attempt"],"resume_publication_base":s["publication_base"],"original_written_plan":s["original_written_plan"],"namespace_patch":s["namespace_patch"],"prior_audit_resume":s["prior_resume_result"],"process_diagnostics":s["process_diagnostics"],"diagnostic_markers_only":True}
write(out/"PLAN.json",s);write(out/"RESULT.json",result)
protected={}
def protect(path,want):
 q=P(path).resolve(strict=True)
 if not q.is_relative_to(ROOT) or not q.is_file():raise RuntimeError("Unowned protected input")
 key=str(q)
 if key in protected and protected[key]!=want:raise RuntimeError("Conflicting protected identity")
 pin(q,want);protected[key]=want
def unchanged():
 for path,want in protected.items():pin(path,want)
 pin(plan,EXPECTED_PLAN)
 if P(s["object"]["path"]).stat().st_mode&0o222:raise RuntimeError("Retained target object is no longer readonly")
try:
 pin(s["baseline_driver"]["path"],s["baseline_driver"]["identity"])
 protect(s["baseline_resume_wrapper"]["path"],s["baseline_resume_wrapper"]["identity"])
 if s["process_diagnostics"]!=EXPECTED_PROCESS_DIAGNOSTICS:raise RuntimeError("Process diagnostic scope drift")
 if s["retained_object_policy"]!={"readonly":True,"copies":0,"recompilations":0,"replays":0,"memory_mirrors":0}:raise RuntimeError("Retained object policy drift")
 pin(s["original_result"]["path"],s["original_result"]["identity"])
 pin(s["original_plan"]["path"],s["original_plan"]["identity"])
 original=json.loads(P(s["original_result"]["path"]).read_text());m=json.loads(P(s["original_plan"]["path"]).read_text())
 protect(s["original_written_plan"]["path"],s["original_written_plan"]["identity"])
 if json.loads(P(s["original_written_plan"]["path"]).read_text())!=m:raise RuntimeError("Original written plan differs semantically from original CLI plan")
 if original["plan"]!=s["original_plan"]["identity"] or original["module"]!=s["module"] or m["module"]!=s["module"]:raise RuntimeError("Original plan binding mismatch")
 if original["status"]!="FAILED_OR_INTERRUPTED" or [x["stage"] for x in original["stages"]]!=["compile","official-replay","imported-full-audit"]:raise RuntimeError("Unexpected original stage history")
 stages=original["stages"]
 if any(x["returncode"] or x.get("timeout") for x in stages[:2]):raise RuntimeError("Original compile/replay not successful")
 failure=s["failure_guard"]
 if stages[2]["returncode"]!=failure["returncode"] or bool(stages[2].get("timeout"))!=failure["timeout"]:raise RuntimeError("Original audit failure kind changed")
 if failure["returncode"]!=-9 or not failure["timeout"]:raise RuntimeError("Original measured timeout changed")
 protect(s["prior_resume_result"]["path"],s["prior_resume_result"]["identity"])
 previous=json.loads(P(s["prior_resume_result"]["path"]).read_text())
 if previous["status"]!="FAILED_OR_INTERRUPTED" or previous["module"]!=s["module"]:raise RuntimeError("Prior resume status/module drift")
 if previous["original_result"]!=s["original_result"] or previous["original_plan"]!=s["original_plan"]:raise RuntimeError("Prior resume original bindings drift")
 if previous["source"]!=original["source"] or previous["object"]!=original["object"] or previous["audit"]!=s["original_audit"]:raise RuntimeError("Prior resume retained bytes drift")
 if previous["source_compile_invocations"]!=0 or previous["official_replay_invocations"]!=0 or previous["imported_audit_invocations"]!=1 or previous["reused_successful_stages"]!=2:raise RuntimeError("Prior resume gate scope drift")
 if previous["stages"][:2]!=stages[:2] or len(previous["new_native_stages"])!=1 or previous["new_native_stages"]!=previous["stages"][2:]:raise RuntimeError("Prior resume original successful stages drift")
 prior_timeout=previous["new_native_stages"][0]
 if prior_timeout["stage"]!="imported-full-audit" or prior_timeout["returncode"]!=-9 or not prior_timeout.get("timeout"):raise RuntimeError("Prior resume measured timeout drift")
 if prior_timeout["command"]!=stages[2]["command"] or prior_timeout["cwd"]!=stages[2]["cwd"]:raise RuntimeError("Prior resume exact audit command drift")
 if (prior_timeout["cpu_limit_seconds"],prior_timeout["wall_limit_seconds"],prior_timeout["address_space_bytes"])!=(180,210,8589934592):raise RuntimeError("Prior resume resource drift")
 protect(prior_timeout["log"]["path"],prior_timeout["log"]["identity"])
 result["prior_failed_audit_resumes"]=[{"result":s["prior_resume_result"],"audit_stage":prior_timeout}]
 if s["limits"]!={"cpu_seconds":180,"wall_seconds":210,"address_space_bytes":8589934592}:raise RuntimeError("Resource scope drift")
 for x in stages:
  if (x["cpu_limit_seconds"],x["wall_limit_seconds"],x["address_space_bytes"])!=(180,210,8589934592):raise RuntimeError("Original resource scope drift")
  protect(x["log"]["path"],x["log"]["identity"])
 for kind in ("source","object"):
  if original[kind]!=s[kind]:raise RuntimeError("Original "+kind+" binding changed")
  protect(original[kind]["path"],original[kind]["identity"])
 if original["source"]["identity"]["bytes"]==0 or original["object"]["identity"]["bytes"]==0:raise RuntimeError("Empty retained source/object cannot establish a successful gate")
 if original["audit"]!=s["original_audit"]:raise RuntimeError("Original audit binding changed")
 protect(original["audit"]["path"],original["audit"]["identity"]);protect(s["audit"]["path"],s["audit"]["identity"])
 old_audit=P(original["audit"]["path"]).read_text();new_audit=P(s["audit"]["path"]).read_text()
 if s["namespace_patch"]!={"kind":"EXACT_THREE_DIAGNOSTIC_MARKERS_ONLY","markers":["#eval (do\n  let diagnosticStream ← IO.getStderr\n  diagnosticStream.putStrLn \"P196_MAIN20_IMPORT_COMMANDS_FINISHED\"\n  diagnosticStream.flush : IO Unit)\n\n","#eval (do\n  let diagnosticStream ← IO.getStderr\n  diagnosticStream.putStrLn \"P196_MAIN20_FULL_EXAMPLE_FINISHED\"\n  diagnosticStream.flush : IO Unit)\n\n","#eval (do\n  let diagnosticStream ← IO.getStderr\n  diagnosticStream.putStrLn \"P196_MAIN20_AXIOM_REQUEST_FINISHED\"\n  diagnosticStream.flush : IO Unit)\n\n"],"record":{"bytes":11187,"sha256":"c87f61dcf6b4bee0723ccb79669fb84319f91e640967c39cbed4176b752e46eb","git_blob":"0f653a0dc130f9d1eeccfb162faca534459274aa"}}:raise RuntimeError("Diagnostic marker specification drift")
 if any(new_audit.count(marker)!=1 for marker in EXPECTED_MARKERS):raise RuntimeError("Diagnostic marker multiplicity drift")
 first_newline=old_audit.index("\n")+1;axiom_start=old_audit.rfind("#print axioms ")
 if first_newline<=0 or axiom_start<first_newline:raise RuntimeError("Original audit boundaries changed")
 expected_audit=old_audit[:first_newline]+"\n"+EXPECTED_MARKERS[0]+old_audit[first_newline:axiom_start]+EXPECTED_MARKERS[1]+old_audit[axiom_start:]+"\n"+EXPECTED_MARKERS[2]
 if new_audit!=expected_audit:raise RuntimeError("More than the exact three marker insertions changed")
 stripped=new_audit.replace("\n"+EXPECTED_MARKERS[0],"",1).replace(EXPECTED_MARKERS[1],"",1).replace("\n"+EXPECTED_MARKERS[2],"",1)
 if stripped!=old_audit:raise RuntimeError("Diagnostic audit does not recover complete original bytes")
 result["original_complete_audit_recovered"]=True
 if not same_identity(m["source"]["identity"],original["source"]["identity"]) or not same_identity(m["audit"]["identity"],original["audit"]["identity"]):raise RuntimeError("Original selected source/audit changed")
 pin(m["context_receipt"],m["context_pin"]);context=json.loads(P(m["context_receipt"]).read_text())
 protect(m["context_receipt"],m["context_pin"])
 for provider in context["providers"]:
  for member in provider["members"].values():protect(member["context_path"],member["identity"])
 if [{k:x[k] for k in ("module","lib_path","receipt_path")} for x in s["accepted_provider_receipts"]]!=m["accepted_new_modules"]:raise RuntimeError("Original prior-provider order or paths changed")
 for prior in s["accepted_provider_receipts"]:
  protect(prior["receipt_path"],prior["receipt_identity"]);receipt=json.loads(P(prior["receipt_path"]).read_text())
  if receipt["status"]!="PASS" or receipt["module"]!=prior["module"] or [x["stage"] for x in receipt["stages"]]!=["compile","official-replay","imported-full-audit"] or any(x["returncode"] or x.get("timeout") for x in receipt["stages"]):raise RuntimeError("Prior provider is not completely accepted")
  for kind in ("source","object","audit"):protect(receipt[kind]["path"],receipt[kind]["identity"])
 protect(s["original_result"]["path"],s["original_result"]["identity"]);protect(s["original_plan"]["path"],s["original_plan"]["identity"])
 leanroot=P(m["lean_root"]);lean=leanroot/"bin/lean";checker=P(m["checker"])
 pin(lean,m["runtime"]["lean"]);pin(checker,m["runtime"]["checker"])
 flags=["--trust=0","-j1","-DElab.async=false","-DwarningAsError=true"]
 cwd=P(s["exact_cwd"]);lib=P(s["original_lib"])
 if cwd!=P(s["original_result"]["path"]).parent/"src" or lib!=P(s["original_result"]["path"]).parent/"lib":raise RuntimeError("Original source/lib path drift")
 original_command=[str(lean)]+flags+[original["audit"]["path"]]
 command=[str(lean)]+flags+[s["audit"]["path"]]
 compile_command=[str(lean)]+flags+["-o",original["object"]["path"],str(P(original["source"]["path"]).relative_to(cwd))]
 if stages[0]["command"]!=compile_command or stages[1]["command"]!=[str(checker),"--verbose",m["module"]]:raise RuntimeError("Original successful command scope drift")
 if stages[2]["command"]!=original_command or s["exact_original_audit_command"]!=original_command or s["exact_audit_command"]!=command or any(x["cwd"]!=str(cwd) for x in stages):raise RuntimeError("Original or selected audit command/cwd drift")
 expected_overlay={}
 for provider in context["providers"]:expected_overlay[provider["module"]]=provider["members"]["object"]["identity"]
 for prior in m["accepted_new_modules"]:
  receipt=json.loads(P(prior["receipt_path"]).read_text());expected_overlay[prior["module"]]=receipt["object"]["identity"]
 expected_overlay[m["module"]]=original["object"]["identity"]
 actual_overlay={str(q.relative_to(lib).with_suffix("")).replace(os.sep,".") for q in lib.rglob("*.olean")}
 if actual_overlay!=set(expected_overlay):raise RuntimeError("Original overlay module set drift")
 for module,oid in expected_overlay.items():protect(lib.joinpath(*module.split(".")).with_suffix(".olean"),oid)
 ca=axioms(P(stages[0]["log"]["path"]).read_text())
 result.update(source=original["source"],audit=s["audit"],object=original["object"],source_commit=original.get("source_commit"),context_receipt=original["context_receipt"],stages=stages[:2],reused_successful_stages=2,original_failed_audit=stages[2],original_qualifications_retained=True,protected_raw_members=len(protected))
 write(out/"RESULT.json",result)
 env={k:v for k,v in os.environ.items() if "TOKEN" not in k and k not in ("LEAN_PATH","LEAN_SYSROOT")}
 env.update(LEAN_PATH=str(lib),LEAN_SYSROOT=str(leanroot),LEAN_NUM_THREADS="1",PATH=str(leanroot/"bin")+os.pathsep+env.get("PATH",""))
 unchanged();before=usage();start=time.monotonic();log=out/"imported-full-audit.log"
 process_log=out/"process-samples.jsonl";monitor_state={"count":0}
 row={"stage":"imported-full-audit","command":command,"cwd":str(cwd),"started_unix":time.time(),"cpu_limit_seconds":180,"wall_limit_seconds":210,"address_space_bytes":8589934592,"automatic_retry":False,"rusage_children_before":before,"reused_compile_replay":True}
 write(out/"imported-full-audit.started.json",row)
 interrupted=None
 with log.open("wb") as f,process_log.open("w") as process_stream:
  child=subprocess.Popen(command,cwd=cwd,env=env,stdout=f,stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
  result["native_subprocesses"]=1;result["imported_audit_invocations"]=1;write(out/"RESULT.json",result)
  try:monitored_wait(child,command,process_stream,start,monitor_state)
  except subprocess.TimeoutExpired:
   os.killpg(child.pid,signal.SIGKILL);child.wait();row["timeout"]=True
  except BaseException as e:
   if child.poll() is None:os.killpg(child.pid,signal.SIGKILL)
   child.wait();interrupted=e
 after=usage()
 row.update(returncode=child.returncode,elapsed_seconds=time.monotonic()-start,finished_unix=time.time(),log={"path":str(log),"identity":ident(log.read_bytes())},rusage_children_after=after,rusage_children_delta={k:after[k]-before[k] for k in before},cpu_total_seconds_delta=(after["user_cpu_seconds"]-before["user_cpu_seconds"])+(after["system_cpu_seconds"]-before["system_cpu_seconds"]),maxrss_semantics="Linux RUSAGE_CHILDREN high-water KiB; delta is the increase, not an additive memory integral.")
 observed_markers=[line.strip() for line in log.read_text().splitlines() if line.strip().startswith("P196_MAIN20_")]
 row["diagnostic_marker_progress"]=observed_markers
 row["process_samples"]={"path":str(process_log),"identity":ident(process_log.read_bytes()),"count":monitor_state["count"],"period_seconds":2.0,"maximum_samples":107,"file_read_limits":EXPECTED_PROCESS_DIAGNOSTICS["per_file_read_limits"],"no_other_pid_reads":True}
 result["stages"].append(row);result["new_native_stages"].append(row);write(out/"imported-full-audit.json",row);write(out/"RESULT.json",result)
 print(json.dumps({"stage":"imported-full-audit","returncode":child.returncode,"elapsed_seconds":row["elapsed_seconds"],"rusage_children_delta":row["rusage_children_delta"]}),flush=True)
 unchanged()
 if interrupted is not None:raise interrupted
 if child.returncode or row.get("timeout"):raise RuntimeError("Failed imported-full-audit")
 if observed_markers!=list(EXPECTED_MARKER_LABELS):raise RuntimeError("Missing or out-of-order diagnostic markers")
 aa=axioms(log.read_text())
 if ca!=aa:raise RuntimeError("Axioms differ after import")
 result["observed_axioms"]=aa;result["status"]="PASS";result["new_successful_gates"]=1
except BaseException as e:
 result["status"]="FAILED_OR_INTERRUPTED";result["failure"]=type(e).__name__+": "+str(e)
finally:
 result["finished_unix"]=time.time();write(out/"RESULT.json",result)
print(json.dumps({"status":result["status"],"module":result["module"],"new_native_stages":len(result["new_native_stages"]),"reused_successful_stages":result["reused_successful_stages"],"failure":result.get("failure")}),flush=True)
raise SystemExit(0 if result["status"]=="PASS" else 1)
