from pathlib import Path
import argparse, fcntl, importlib.util, json, math, os, re, time, datetime
def direct_imports(text):
 # Only canonical initial import lines are admitted; comments may precede them.
 pos=0;out=[]
 while True:
  while pos<len(text):
   if text[pos].isspace():pos+=1;continue
   if text.startswith("--",pos):
    end=text.find("\n",pos);pos=len(text) if end<0 else end+1;continue
   if text.startswith("/-",pos):
    pos+=2;depth=1
    while pos<len(text) and depth:
     if text.startswith("/-",pos):depth+=1;pos+=2
     elif text.startswith("-/",pos):depth-=1;pos+=2
     else:pos+=1
    if depth:raise ValueError("Unclosed header comment")
    continue
   break
  if not re.match(r"import\b",text[pos:]):break
  end=text.find("\n",pos)
  if end<0:end=len(text)
  line=text[pos:end]
  match=re.fullmatch(r"import[ \t]+([A-Za-z_][A-Za-z0-9_'.]*(?:[ \t]+[A-Za-z_][A-Za-z0-9_'.]*)*)[ \t]*(?:--[^\n]*)?",line)
  if not match:raise ValueError("Unsupported import header")
  out.extend(match.group(1).split());pos=end
 if not out:raise ValueError("Missing canonical import header")
 return list(dict.fromkeys(out))

def validate_dependency_graph(root,c,providers,g):
 rows=[];queued={};seen_ids=set();baseline={p["module"] for p in providers}
 g.need(isinstance(c["cases"],list) and bool(c["cases"]),"Missing queued cases")
 g.need(len(baseline)==221 and len(providers)==221,"Baseline provider identity")
 for index,x in enumerate(c["cases"]):
  module=x["module"];case_id=x["id"]
  g.need(module not in queued and module not in baseline and case_id not in seen_ids,"Duplicate or accepted queued module")
  g.need(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*",module) is not None,"Unsupported queued module path")
  g.need(re.fullmatch(r"[a-z0-9][a-z0-9-]*",case_id) is not None,"Unsupported case path")
  g.need(x["source_file"]==module+".lean","Queued module/source filename")
  queued[module]={"index":index,"case":x};seen_ids.add(case_id)
 for index,x in enumerate(c["cases"]):
  case=root/"cases"/x["id"];src=case/"sources"/x["source_file"];aud=case/"audits"/x["audit_file"]
  g.need(g.pin(src)==x["source"] and g.pin(aud)==x["audit"],"Queued source/audit binding")
  g.need(json.loads((case/"CASE.json").read_bytes())==x,"Queued CASE/control binding")
  imports=direct_imports(src.read_text(encoding="utf-8"))
  expected=[{"module":m,"source":queued[m]["case"]["source"]} for m in imports if m in queued]
  g.need(isinstance(x.get("requires_cases"),list) and x["requires_cases"]==expected,"Direct queued-import dependency binding")
  g.need(all(queued[d["module"]]["index"]<index for d in expected),"Non-topological queued import")
  rows.append({"id":x["id"],"module":x["module"],"source":x["source"],"audit":x["audit"],"case":g.pin(case/"CASE.json"),"direct_imports":imports,"requires_cases":expected})
 graph={"schema":"root197-native69-dependency-graph-v1","status":"EXACT_DIRECT_IMPORTS_TOPOLOGICAL_NO_CASE_ENTRY","control":g.pin(root/"controls/CONTROL.json"),"baseline_provider_count":len(providers),"cases":rows}
 path=root/"evidence/DEPENDENCY_GRAPH_VALIDATED.json";g.need(not path.exists(),"Existing dependency graph: no automatic reentry");g.save(path,graph)
 return queued,g.pin(path)

def resolve_dependencies(root,x,queued,completed,providers,bound,control_pin,g):
 bindings=[];missing=[]
 for req in x["requires_cases"]:
  parent=queued[req["module"]]["case"];prior=completed.get(req["module"]);result_pin=None
  if prior is not None:
   path=root/"cases"/parent["id"]/"evidence/RESULT.json"
   result_pin=g.pin(path);saved=json.loads(path.read_bytes())
   g.need(result_pin==prior["result_pin"] and saved=={k:v for k,v in prior.items() if k!="result_pin"},"Prior original case result changed")
   g.need(saved["id"]==parent["id"] and saved["module"]==req["module"] and saved["source"]==req["source"],"Prior result/source identity")
   g.need(saved["head"]==bound["head"] and saved["run_id"]==bound["run_id"] and saved["run_attempt"]==1 and saved["control"]==control_pin,"Prior result original-run identity")
  if prior is None or prior["status"]!="PASS_STRICT_REPLAY_FULL_AUDIT":
   missing.append({"module":req["module"],"source":req["source"],"case_id":parent["id"],"parent_status":None if prior is None else prior["status"],"prior_result_pin":result_pin})
   continue
  stages=prior["stages"]
  g.need([r["stage"] for r in stages]==["strict-build","official-same-object-replay","imported-full-type-axiom-audit"] and all(r["status"]=="PASS" and r["exit_code"]==0 for r in stages),"Parent lacks three original PASS stages")
  matches=[p for p in providers if p["module"]==req["module"]]
  g.need(len(matches)==1,"Missing unique dynamic provider");p=matches[0]
  g.need(p.get("accepted_in_this_original_run") is True and p["case_id"]==parent["id"] and p["source"]==req["source"] and p["object"]==prior["object"] and p["prior_result_pin"]==result_pin,"Dynamic provider/result binding")
  source=root/"cases"/parent["id"]/"sources"/parent["source_file"]
  obj=Path(p["path"])
  g.need(g.pin(source)==req["source"] and g.pin(obj)==prior["object"] and obj.stat().st_mode & 0o222==0,"Prior source/object custody")
  bindings.append({"case_id":parent["id"],"module":req["module"],"source":req["source"],"object":prior["object"],"prior_result_pin":result_pin})
 return bindings,missing

def main():
 ap=argparse.ArgumentParser();ap.add_argument("--root",required=True);a=ap.parse_args();root=Path(a.root).resolve();ctl=root/"controls"
 c=json.loads((ctl/"CONTROL.json").read_bytes())
 spec=importlib.util.spec_from_file_location("root197_original_stage_helpers",ctl/"strict_original01.py")
 g=importlib.util.module_from_spec(spec);spec.loader.exec_module(g)
 for name,p in c["files"].items():assert g.pin(ctl/name)==p
 assert g.pin(ctl/"strict_original01.py")=={"git_blob":"1826fa1452d36ae2e4caa6617a5b33d40075b98e","bytes":8958,"sha256":"1f08502e3e106f9387f4c9e773ac7438af59f75add937e2b096ad245aba5b9d3"}
 assert g.LIMITS==c["limits"]=={"cpus":1,"as_bytes":8589934592,"cpu_seconds":15,"wall_seconds":18}
 assert g.STAGE_LIMITS==c["stage_limits"]=={
  "strict-build":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":15,"wall_seconds":18},
  "official-same-object-replay":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":5,"wall_seconds":6},
  "imported-full-type-axiom-audit":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":5,"wall_seconds":6}}
 assert c["completion_reserve_seconds"]==35 and c["case_entry_guard_seconds"]==30 and c["stage_deadline_offset_seconds"]==35
 assert c["case_entry_guard_seconds"]==sum(x["wall_seconds"] for x in c["stage_limits"].values())
 assert c["native_job_timeout_seconds"]==120 and c["native_stage_cutoff_seconds"]==85 and c["native_evidence_reserve_seconds"]==35
 assert c["native_stage_cutoff_seconds"]+c["native_evidence_reserve_seconds"]==c["native_job_timeout_seconds"]
 assert c["native_job_clock_margin_seconds"]==1 and c["native_job_name"]==c["publisher_job_name"]=="native"
 assert len(c["cases"])==2 and c["cases"][0]["module"]=="CompactDonorBZeroActualWindow" and c["cases"][0]["requires_cases"]==[]
 assert c["cases"][1]["module"]=="CompactDonorLow30RightJoin" and c["cases"][1]["requires_cases"]==[]
 lock=(root/"native.lock").open("a");fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
 with (root/"evidence/NATIVE_ENTRY_EXCLUSIVE").open("x") as f:f.write("Original69; no automatic reentry\n")
 bound=json.loads((root/"evidence/preentry/ACTIVATION_BOUND.json").read_bytes());assert bound["status"]=="EXACT_ACTIVATION_BOUND_NO_NATIVE_ENTRY"
 restore=json.loads((root/"evidence/PROVIDERS_RESTORED.json").read_bytes());assert restore["status"]=="EXACT_ACCEPTED_OBJECT_COPY_ONLY" and restore["provider_count"]==221
 rt=json.loads((root/"evidence/RUNTIME_COPY_AUTHORITY.json").read_bytes());assert rt["status"]=="PASSED"
 lean=Path(rt["compiler"]["path"]);checker=Path(rt["checker"]["path"])
 assert g.pin(lean)["sha256"]==c["runtime"]["lean_sha256"] and g.pin(checker)["sha256"]==c["runtime"]["checker_sha256"]
 prior=c["original_budget"];clock_path=root/"evidence/NATIVE_JOB_CLOCK.json";clock=json.loads(clock_path.read_bytes())
 api_path=root/"evidence/NATIVE_JOB_API.json";api_jobs=json.loads(api_path.read_bytes())
 assert clock["schema"]=="root197-native69-job-clock-v1" and clock["status"]=="ACTUAL_NATIVE_JOB_API_START_BOUND"
 assert clock["repository"]==c["repository"] and clock["head"]==bound["head"] and clock["run_id"]==bound["run_id"] and clock["run_attempt"]==1
 assert clock["control"]==g.pin(ctl/"CONTROL.json") and clock["source"]==c["files"]["job_clock.py"] and clock["api"]==g.pin(api_path)
 native_jobs=[j for j in api_jobs["jobs"] if j.get("id")==clock["native_job_id"]]
 assert len(native_jobs)==1 and native_jobs[0]["name"]=="native" and native_jobs[0]["head_sha"]==bound["head"] and native_jobs[0]["run_id"]==bound["run_id"]
 assert native_jobs[0]["started_at"]==clock["native_started_at"] and native_jobs[0]["status"]=="in_progress"
 assert api_jobs["total_count"]==len(api_jobs["jobs"])==1 and clock["authentication"]=="UNAUTHENTICATED_PUBLIC_METADATA"
 start=clock["native_started_monotonic"]
 elapsed_at_sample=(datetime.datetime.fromisoformat(clock["sample_utc"])-datetime.datetime.fromisoformat(clock["native_started_at"].replace("Z","+00:00"))).total_seconds()
 assert clock["job_start_margin_seconds"]==1 and math.isfinite(start) and start>0 and 0<=elapsed_at_sample<120
 assert abs(start-(clock["sample_monotonic"]-elapsed_at_sample-1))<0.00001 and clock["sample_monotonic"]<=time.monotonic()
 assert prior["original_seconds"]==19800 and prior["next_debit_seconds"]==19652 and prior["next_remaining_seconds"]==148
 deadline=start+prior["next_remaining_seconds"];stage_deadline=min(start+c["native_stage_cutoff_seconds"],deadline-c["stage_deadline_offset_seconds"])
 control_pin=g.pin(ctl/"CONTROL.json");completed={}
 providers=[{"module":x["module"],"source":x["source"],"object":x["object"],"path":str(root/"providers/objects"/(x["module"].replace(".","/")+".olean"))} for x in restore["providers"]]
 result={"schema":"root197-remote-native69-result-v1","status":"RUNNING","head":bound["head"],"run_id":bound["run_id"],"run_attempt":1,"control":g.pin(ctl/"CONTROL.json"),"budget_prior":prior,"native_job_clock":g.pin(clock_path),"native_job_api":g.pin(api_path),"native_job_stage_deadline_monotonic":stage_deadline,"cases":[],"provider_compile_calls":0,"provider_replay_calls":0,"P196":"OPEN"}
 def budget():
  elapsed=time.monotonic()-start;debit=math.ceil(prior["next_debit_seconds"]+elapsed)
  return {**prior,"next_debit_seconds":debit,"next_remaining_seconds":19800-debit,"known_measured_subtotal_seconds":prior["known_measured_subtotal_seconds"]+elapsed,"cumulative_actual_elapsed_seconds":None,"previous_run_id":bound["run_id"],"previous_local_case":None,"previous_original_result":None}
 try:
  queued,graph_pin=validate_dependency_graph(root,c,providers,g);result["dependency_graph"]=graph_pin
  for x in c["cases"]:
   case=root/"cases"/x["id"];module=x["module"];g.ROOT=case;records=[]
   src=case/"sources"/x["source_file"];aud=case/"audits"/x["audit_file"]
   assert g.pin(src)==x["source"] and g.pin(aud)==x["audit"]
   assert not (case/"evidence/ENTRY_INTENT.json").exists() and not (case/"evidence/RESULT.json").exists()
   dependency_bindings,missing_requires_cases=resolve_dependencies(root,x,queued,completed,providers,bound,control_pin,g)
   if missing_requires_cases:
    assert not (case/"evidence"/module).exists() and not (case/"objects"/(module+".olean")).exists()
    row={"id":x["id"],"module":module,"source":x["source"],"audit":x["audit"],"case":g.pin(case/"CASE.json"),"head":bound["head"],"run_id":bound["run_id"],"run_attempt":1,"control":control_pin,"status":"UNENTERED_DEPENDENCY","stages":[],"object":None,"entry_intent":None,"native_entry":False,"requires_cases":x["requires_cases"],"dependency_bindings":dependency_bindings,"missing_requires_cases":missing_requires_cases,"provider_count":len(providers),"provider_compile_calls":0,"provider_replay_calls":0,"budget_prior":budget(),"P196":"OPEN"}
    row["budget_after"]=budget();g.save(case/"evidence/RESULT.json",row);row["result_pin"]=g.pin(case/"evidence/RESULT.json")
    completed[module]=row;result["cases"].append(row);g.save(root/"evidence/RESULT.json",{**result,"budget_after":budget()})
    print(json.dumps({"module":module,"status":row["status"],"missing_requires_cases":missing_requires_cases}),flush=True)
    continue
   g.need(deadline-time.monotonic()>=c["completion_reserve_seconds"]+c["case_entry_guard_seconds"],"BUDGET_STOP_BEFORE_NEW_CASE")
   g.need(stage_deadline-time.monotonic()>=c["case_entry_guard_seconds"],"NATIVE_JOB_CUTOFF_BEFORE_NEW_CASE")
   for p in providers:
    source=Path(p["path"]);assert g.pin(source)==p["object"]
    dest=case/"objects"/(p["module"].replace(".","/")+".olean");dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists();os.link(source,dest)
   target=case/"objects"/(module+".olean");assert not target.exists()
   intent={"status":"ENTRY_INTENT_NO_AUTOMATIC_REENTRY","module":module,"case":g.pin(case/"CASE.json"),"source":x["source"],"audit":x["audit"],"providers":providers,"provider_compile_calls":0,"provider_replay_calls":0,"budget":budget(),"control":g.pin(ctl/"CONTROL.json"),"runtime":g.pin(root/"evidence/RUNTIME_COPY_AUTHORITY.json")}
   intent.update(head=bound["head"],run_id=bound["run_id"],run_attempt=1,requires_cases=x["requires_cases"],dependency_bindings=dependency_bindings,dependency_graph=graph_pin)
   g.save(case/"evidence/ENTRY_INTENT.json",intent)
   row={"id":x["id"],"module":module,"source":x["source"],"audit":x["audit"],"case":g.pin(case/"CASE.json"),"status":"NOT_ACCEPTED","stages":records,"provider_count":len(providers),"provider_compile_calls":0,"provider_replay_calls":0,"budget_prior":budget(),"P196":"OPEN"}
   row.update(head=bound["head"],run_id=bound["run_id"],run_attempt=1,control=control_pin,entry_intent=g.pin(case/"evidence/ENTRY_INTENT.json"),requires_cases=x["requires_cases"],dependency_bindings=dependency_bindings,missing_requires_cases=[])
   folder=case/"evidence"/module;env=g.child_env({"lean":{"path":str(lean)}})
   try:
    g.need(stage_deadline-time.monotonic()>=c["case_entry_guard_seconds"],"NATIVE_JOB_CUTOFF_BEFORE_FIRST_STAGE")
    rec=g.stage(folder,"strict-build",[str(lean),"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-DElab.async=false","-o",str(target),module+".lean"],env,stage_deadline);records.append(rec);g.need(rec["status"]=="PASS","Strict compilation failed")
    obj=g.pin(target);row["object"]=obj;g.need("sorryAx" not in (folder/"strict-build.log").read_text(),"Unjustified proof dependency")
    rec=g.stage(folder,"official-same-object-replay",[str(checker),"-v",module],env,stage_deadline);records.append(rec);g.need(rec["status"]=="PASS","Official same-object replay failed");g.need(g.pin(target)==obj,"Object changed")
    rec=g.stage(folder,"imported-full-type-axiom-audit",[str(lean),"-j1","-s131072",str(aud)],env,stage_deadline);records.append(rec);g.need(rec["status"]=="PASS","Full imported audit failed");g.need(g.pin(target)==obj,"Object changed")
    output=(folder/"imported-full-type-axiom-audit.log").read_text();g.need("sorryAx" not in output,"Unjustified proof dependency");found={}
    for name,body in re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",output,re.S):
     names=sorted(z.strip() for z in body.split(",") if z.strip());g.need(set(names)<={"Classical.choice","Quot.sound","propext"},"Unapproved axiom");found[name]=names
    for name in re.findall(r"\'([^\']+)\' does not depend on any axioms",output):
     g.need(name not in found or found[name]==[],"Conflicting axiom reports");found[name]=[]
    for name in x["endpoints"]:g.need(name in found,"Missing endpoint axioms "+name);g.need(name.split(".")[-1] in aud.read_text(),"Missing full type audit")
    row.update(status="PASS_STRICT_REPLAY_FULL_AUDIT",endpoint_axioms={n:found[n] for n in x["endpoints"]});target.chmod(0o444)
   except BaseException as err:
    row.update(status="STOPPED_NO_ACCEPTANCE",error_type=type(err).__name__,error=str(err))
    for name in ("strict-build","official-same-object-replay","imported-full-type-axiom-audit"):
     p=folder/(name+".json")
     if p.exists() and not any(r["stage"]==name for r in records):records.append(json.loads(p.read_bytes()))
   finally:
    row["budget_after"]=budget();g.save(case/"evidence/RESULT.json",row);row["result_pin"]=g.pin(case/"evidence/RESULT.json");result["cases"].append(row)
    completed[module]=row
    g.save(root/"evidence/RESULT.json",{**result,"budget_after":budget()})
   if row["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT":
    providers.append({"module":module,"source":x["source"],"object":row["object"],"path":str(target),"accepted_in_this_original_run":True,"case_id":x["id"],"prior_result_pin":row["result_pin"]})
   print(json.dumps({"module":module,"status":row["status"],"object":row.get("object"),"error":row.get("error")}),flush=True)
   if row["status"]!="PASS_STRICT_REPLAY_FULL_AUDIT":continue
  result["status"]="PASS_ALL_ORIGINAL_CASES" if all(row["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT" for row in result["cases"]) else "COMPLETED_WITH_ORIGINAL_FAILURES"
 except BaseException as err:
  result.update(status="STOPPED_WITH_EXACT_CASE_RESULTS",error_type=type(err).__name__,error=str(err))
 finally:
  result.update(budget_after=budget(),elapsed_from_native_job_start_seconds=time.monotonic()-start)
  g.save(root/"evidence/RESULT.json",result)
 print(json.dumps({"status":result["status"],"accepted":[x["module"] for x in result["cases"] if x["status"]=="PASS_STRICT_REPLAY_FULL_AUDIT"],"budget_remaining":result["budget_after"]["next_remaining_seconds"]}),flush=True)
 if result["status"]!="PASS_ALL_ORIGINAL_CASES":raise SystemExit(1)
if __name__=="__main__":main()
