#!/usr/bin/env python3
"""One import-only proof-display audit of an already kernel-verified Assembly object."""
from pathlib import Path
import argparse,hashlib,json,os,re,resource,signal,subprocess,time

ROOT=Path(os.environ["P196_ROOT"])
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def save(path,data):
    path.parent.mkdir(parents=True,exist_ok=True)
    temp=path.with_suffix(path.suffix+".tmp")
    temp.write_text(json.dumps(data,indent=2,sort_keys=True)+"\n")
    temp.replace(path)
def before_exec():
    os.setsid()
    os.sched_setaffinity(0,{sorted(os.sched_getaffinity(0))[args.cpu_index]})
    resource.setrlimit(resource.RLIMIT_CORE,(0,0))
    resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
    resource.setrlimit(resource.RLIMIT_CPU,(1200,1200))
def run_stage(folder,name,args,cwd,env):
    log=folder/(name+".log")
    record={"stage":name,"argv":args,"cwd":str(cwd),"status":"STARTED",
            "limits":{"cpus":1,"as_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1260}}
    save(folder/(name+".json"),record)
    start=time.monotonic()
    usage0=resource.getrusage(resource.RUSAGE_CHILDREN)
    with log.open("xb") as out:
        proc=subprocess.Popen(args,cwd=cwd,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=before_exec)
        try:
            record["pid"]=proc.pid
            try:
                record["proc_start_ticks"]=int(Path("/proc/"+str(proc.pid)+"/stat").read_text().rsplit(")",1)[1].split()[19])
            except FileNotFoundError:
                record["proc_start_ticks"]=None
            save(folder/(name+".json"),record)
            while True:
                elapsed=time.monotonic()-start
                if elapsed>=1260: raise subprocess.TimeoutExpired(args,1260)
                try:
                    code=proc.wait(timeout=min(10,1260-elapsed))
                    timed=False
                    break
                except subprocess.TimeoutExpired:
                    heartbeat={"pid":proc.pid,"elapsed_seconds":time.monotonic()-start,"terminal":False}
                    try:
                        status=Path("/proc/"+str(proc.pid)+"/status").read_text()
                        heartbeat["memory_status"]=[line for line in status.splitlines() if line.startswith(("VmRSS:","VmHWM:","VmSize:"))]
                    except (FileNotFoundError,ProcessLookupError): pass
                    save(folder/(name+".heartbeat.json"),heartbeat)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid,signal.SIGKILL)
            code=proc.wait()
            timed=True
        except BaseException:
            try: os.killpg(proc.pid,signal.SIGKILL)
            except ProcessLookupError: pass
            proc.wait()
            raise
    usage1=resource.getrusage(resource.RUSAGE_CHILDREN)
    record.update(status="PASS" if code==0 and not timed else "FAILED",exit_code=code,wall_timeout=timed,
                  seconds=time.monotonic()-start,cpu_user_seconds=usage1.ru_utime-usage0.ru_utime,
                  cpu_system_seconds=usage1.ru_stime-usage0.ru_stime,
                  maxrss_kib=usage1.ru_maxrss,log_sha256=sha(log),log_bytes=log.stat().st_size)
    save(folder/(name+".json"),record)
    print(json.dumps({"stage":name,"module":folder.parent.name,**{k:record[k] for k in ["status","exit_code","seconds"]}}),flush=True)
    return record,log
parser=argparse.ArgumentParser()
parser.add_argument("--plan",required=True)
parser.add_argument("--plan-sha256",required=True)
parser.add_argument("--cpu-index",type=int,default=0)
args=parser.parse_args()
plan_path=Path(args.plan)
assert sha(plan_path)==args.plan_sha256
plan=json.loads(plan_path.read_text())
assert plan["execution_mode"]=="ORIGINAL_ASSEMBLY_SAME_OBJECT_IMPORT_ONLY"
assert ROOT==Path("/tmp/p196-root190-assemblydisplay")
assert plan["restored_modules"]==595 and plan["restored_files"]==1190
assert sha(__file__)==plan["import_only_runner"]["sha256"]
spec=plan["display_audit"]
assert spec["module"]=="P196.NeutralNineCap.EightBulkDepthChainProduction.Assembly"
assert spec["endpoint"]=="NeutralNineCap.EightBulkDepthChainProduction.head_rigid_seven_of_complete_ranges"
assert spec["original_source"]["git_blob"]=="27ff5fda821278b5304888e2e4a12c502147bd6e"
assert spec["original_object"]["git_blob"]=="c7ccbf5486da7eff6254de8951c7cf1942b21e47"
assert spec["original_source"]["sha256"]=="c092d45fe80bc3f4af0cdcccb573ddfa35e7c8de9335f99d197910a5c88bfb06"
assert spec["original_object"]["sha256"]=="df7bc0314d6ce0eddbdbf97583303cd457f658cea81224cfeb953e2583464e90"
assert plan["limits"]["proof_threads"]==plan["limits"]["proof_cpus"]==1
assert plan["limits"]["address_space_bytes"]==8589934592
assert plan["limits"]["cpu_seconds"]==1200 and plan["limits"]["wall_seconds"]==1260
restore_plan_path=ROOT/"RESTORE_PLAN.json"
assert sha(restore_plan_path)==plan["restore_plan"]["sha256"]
restore_plan=json.loads(restore_plan_path.read_text())
receipt_path=ROOT/"RESTORE_RECEIPT.json"
restored=json.loads(receipt_path.read_text())
assert restored["status"]=="EXACT_ACCEPTED_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT"
assert restored["module_count"]==595 and restored["file_count"]==1190
assert restored["old_compile"]==restored["old_replay"]==restored["original_artifact_requests"]==0
expected={(f["module"],f["kind"]):f for f in restore_plan["files"]}
assert len(expected)==1190 and len(restored["files"])==1190
assert {(f["module"],f["kind"]) for f in restored["files"]}==set(expected)
for f in restored["files"]:
    d={k:v for k,v in f.items() if k not in ("local","origin")}
    assert d==expected[(f["module"],f["kind"])]
    assert f["local"]==str(ROOT/f["relative"]) and f["origin"]=="PUBLISHED_GIT_BLOB"
    p=Path(f["local"])
    assert p.is_file() and p.stat().st_size==f["bytes"] and sha(p)==f["sha256"]
runtime=json.loads((ROOT/"RUNTIME.json").read_text())
lean=Path(runtime["lean"])
assert lean==ROOT/"toolchain/bin/lean"
assert runtime["lean_sha256"]==plan["runtime"]["lean_sha256"]=="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
assert sha(lean)==runtime["lean_sha256"]
assembly_relative=spec["module"].replace(".","/")
original_source=ROOT/"sources"/(assembly_relative+".lean")
original_object=ROOT/"objects"/(assembly_relative+".olean")
assert original_source.stat().st_size==spec["original_source"]["bytes"] and sha(original_source)==spec["original_source"]["sha256"]
assert original_object.stat().st_size==spec["original_object"]["bytes"] and sha(original_object)==spec["original_object"]["sha256"]
audit=ROOT/"sources"/spec["relative"]
assert audit.is_file() and audit.stat().st_size==spec["source_pin"]["bytes"]
assert sha(audit)==spec["source_pin"]["sha256"]
expected_audit="import "+spec["module"]+"\nset_option pp.proofs true\n#check "+spec["endpoint"]+"\n#print axioms "+spec["endpoint"]+"\n"
assert audit.read_text()==expected_audit
folder=ROOT/"evidence"/"AssemblyProofDisplay"/"importonly01"
folder.mkdir(parents=True,exist_ok=False)
before=sha(original_object)
result={"schema":"p196.original-assembly.proof-display-import.v1","status":"STARTED_DISPLAY_ONLY",
        "module":spec["module"],"endpoint":spec["endpoint"],"original_source":spec["original_source"],
        "original_object":spec["original_object"],"plan_sha256":sha(plan_path),
        "restoration_sha256":sha(receipt_path),"audit_source":spec["source_pin"],
        "original_native_audit":spec["original_native_audit"],"prior_native_outcome":"ORIGINAL_STRICT_SAME_OBJECT_REPLAY_AXIOMS_VERIFIED",
        "accepted_provider_recompilations":0,"Assembly_recompilations":0,"official_kernel_replays":0,"new_mathematical_endpoints":0,
        "new_finite_index_credit":0,"stages":[],"P196":"UNRESOLVED"}
save(folder/"RESULT.json",result)
env=os.environ.copy()
for key in ("GH_TOKEN","GITHUB_TOKEN","ACTIONS_RUNTIME_TOKEN","ACTIONS_ID_TOKEN_REQUEST_TOKEN"):
    env.pop(key,None)
env["LEAN_PATH"]=str(ROOT/"objects")+":"+str(lean.parent.parent/"lib/lean")
env["LEAN_NUM_THREADS"]="1"
env["LEAN_ABORT_ON_PANIC"]="1"
env["PATH"]=str(lean.parent)+os.pathsep+env.get("PATH","")
argv=[str(lean),"-j1","-s131072",str(audit)]
stage,log=run_stage(folder,"expanded-imported-type",argv,ROOT/"sources",env)
result["stages"].append(stage)
result["original_source_unchanged"]=sha(original_source)==spec["original_source"]["sha256"]
result["original_object_unchanged"]=sha(original_object)==before==spec["original_object"]["sha256"]
text=log.read_text()
matches=list(re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",text))
axioms=[]
actual_type=""
if len(matches)==1 and matches[0].group(1)==spec["endpoint"] and not text[matches[0].end():].strip():
    actual_type=text[:matches[0].start()].strip()
    axioms=sorted(x.strip() for x in (matches[0].group(2) or "").split(",") if x.strip())
norm=lambda s:" ".join(s.split())
checks={
 "one_original_import_stage":len(result["stages"])==1 and stage["stage"]=="expanded-imported-type",
 "stage_pass":stage["status"]=="PASS" and stage["exit_code"]==0 and not stage["wall_timeout"],
 "original_source_unchanged":result["original_source_unchanged"],
 "same_original_object_unchanged":result["original_object_unchanged"],
 "only_requested_endpoint":len(matches)==1 and matches[0].group(1)==spec["endpoint"],
 "no_elided_proof_arguments":"⋯" not in actual_type and "…" not in actual_type,
 "full_expanded_type_exact":norm(actual_type)==norm(spec["expected_expanded_type"]),
 "standard_axioms_only":set(axioms)<={"propext","Classical.choice","Quot.sound"} and len(axioms)==len(set(axioms)),
 "no_failed_audit":not re.search(r"\bsorryAx\b|\bofReduceBool\b|\bnative_decide\b|\berror:|INTERNAL PANIC|std::bad_alloc",text),
 "no_compiled_output":not audit.with_suffix(".olean").exists() and not (ROOT/"objects"/spec["relative"].replace(".lean",".olean")).exists()
}
result.update(checks=checks,complete_imported_type=actual_type,expected_complete_type=spec["expected_expanded_type"],endpoint_axioms={spec["endpoint"]:axioms})
result["status"]="PASS_SAME_ORIGINAL_OBJECT_EXPANDED_IMPORTED_TYPE" if all(checks.values()) else "DISPLAY_AUDIT_FAILED_NO_MATHEMATICAL_RECLASSIFICATION"
save(folder/"RESULT.json",result)
print(json.dumps({"status":result["status"],"endpoint":spec["endpoint"],"original_object_unchanged":result["original_object_unchanged"],"new_mathematical_endpoints":0}),flush=True)
if not all(checks.values()): raise SystemExit(1)
