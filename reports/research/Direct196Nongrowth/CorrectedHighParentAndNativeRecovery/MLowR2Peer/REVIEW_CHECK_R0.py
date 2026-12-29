#!/usr/bin/env python3
import ast,decimal,hashlib,json,pathlib,sys,traceback
D=decimal.Decimal
srcpath=pathlib.Path(sys.argv[1]);root=pathlib.Path(sys.argv[2]);data=json.loads(srcpath.read_text())
checks=[]
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(name,ok,detail=None):
 checks.append({"name":name,"pass":bool(ok),"detail":detail})
 if not ok:raise AssertionError(name)
def body(name):return next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name)
def calls(node,name):return [n for n in ast.walk(node)if isinstance(n,ast.Call)and ast.unparse(n.func)==name]
def main():
 global tree
 f=data["files"];code=f["CONTROLLER.py"]["body"];plan=json.loads(f["PLAN.json"]["body"]);old=json.loads(f["history/RESULT.json"]["body"]);act=json.loads(f["ACTIVATION_REQUIRED.json"]["body"])
 for name,item in f.items():check("pin:"+name,pin(item["body"].encode())==item["pin"])
 for name,key in [("COMPLETE.remote.json","complete"),("PLAN.json","plan"),("CONTROLLER.py","controller"),("history/RESULT.json","historical_result")]:
  check("bound:"+key,f[name]["pin"]["git_blob"]==data["assertions"][key])
 tree=ast.parse(code)
 check("controller_ast_parses",isinstance(tree,ast.Module))
 check("disabled_plan",plan["execution_enabled"]is False and plan["status"]=="DISABLED_PENDING_365_ALLOCATION_AND_ROOT_ACTIVATION")
 check("no_ACT",act["execution_enabled"]is False and act["status"]=="NO_ACTIVATION_OR_ALLOCATION_SUPPLIED")
 check("allocation_pending",data["findings"]["unchanged_controls"]["allocation_status"]=="NOT_ALLOCATED")
 check("exact_two_stage_caps",[s["max_seconds"]for s in plan["stages"]]==[240,120])
 check("default_checker_command",plan["stages"][0]["argv"]==[plan["runtime"]["checker"]["path"],"P196.Direct196Nongrowth.M2247LowNParents"])
 check("literal_audit_command",plan["stages"][1]["argv"]==[plan["runtime"]["compiler"]["path"],"-j1","-DautoImplicit=false","-DwarningAsError=true","-DElab.async=false","ImportedAudit.lean"])
 check("audit_second",plan["stages"][1]["index"]==2 and plan["stages"][1]["cwd"].endswith("/audit"))
 check("no_compile_stage",plan["source_compile_allowed"]is False and plan["provider_compile_or_replay_allowed"]is False and all("-o"not in s["argv"]for s in plan["stages"]))
 expected={"oldActiveSeconds":"206.94207718101097","oldCleanupSeconds":"0.008515631008776836","oldRemainingSeconds":"93.05792281898903","requestedAdditionalActiveSeconds":"360","totalPossibleActiveSeconds":"566.94207718101097"}
 for k,v in expected.items():check("ledger:"+k,plan["ledger"][k]==v)
 check("old_allowance_identity",D(plan["ledger"]["oldActiveSeconds"])+D(plan["ledger"]["oldRemainingSeconds"])==D("300"))
 check("new_proposal_only",D(plan["ledger"]["oldActiveSeconds"])+D("360")==D(plan["ledger"]["totalPossibleActiveSeconds"]))
 check("actual_old_result_status",old["status"]=="FAILED_REPLAY_LIMIT")
 check("actual_old_compile_pass",old["stages"][0]["name"]=="compile"and old["stages"][0]["status"]=="PASS")
 check("actual_old_checker_failure",old["stages"][1]["name"]=="same_object_default_kernel_replay"and old["stages"][1]["status"]=="FAIL")
 check("old_audit_unattempted",len(old["stages"])==2)
 check("exact_old_active",str(old["active_seconds"])==expected["oldActiveSeconds"])
 check("exact_old_cleanup",str(old["cleanup_seconds"])==expected["oldCleanupSeconds"])
 check("exact_old_remaining",str(old["remaining_active_seconds"])==expected["oldRemainingSeconds"])
 for k,v in [("source","2684428a88ce6f656b5feffe1e293248c9ac46e2"),("audit","09294fa3a9997498479577e316fc8b98047f9dfc"),("object","6af4d1c4dcc7d19929fa2ab5eab7791399831b31")]:
  check("selected:"+k,plan["selected"][k]["git_blob"]==v)
 check("8GiB_AS",plan["resources"]["address_space_limit_bytes"]==8589934592 and"RLIMIT_AS"in ast.unparse(body("restrict_child")))
 check("one_CPU",plan["resources"]["cpu_count"]==1 and"os.sched_setaffinity"in ast.unparse(body("restrict_child")))
 check("one_Lean_thread",plan["environment"]["LEAN_NUM_THREADS"]=="1")
 gate=ast.unparse(body("audit_gate"))
 check("strict_three_axioms",all(x in gate for x in ["propext","Classical.choice","Quot.sound"])and"axioms <= allowed"in gate)
 check("exact_query_count","len(hits) != 1"in gate and"sorryAx"in gate)
 check("two_exact_endpoints",plan["endpoints"]==["P196.Direct196Nongrowth.M2247LowNParents.m_2247_low_n_ports","P196.Direct196Nongrowth.M2247LowNParents.m_2247_low_n_parents"])
 req=ast.unparse(body("require_activation"));run=ast.unparse(body("run"));cleanup=ast.unparse(body("cleanup"))
 for token in ["'plan_git_blob'","'controller_git_blob'","'historical_result_git_blob'","'additional_active_seconds'","'checker_seconds'","'audit_seconds'","'memory_bytes'","'cpu_count'","'root_activation'","'expiresAt'","'fence'"]:
  check("activation_guard:"+token,token in req)
 check("fresh_scope_and_holder","plan['required_claim_taskId']"in req and"cl.get('agentNumber') != 370"in req)
 check("independent_manager_and_holder","al.get('authority_agent') != 365"in req and"ra.get('holder') != 370"in req)
 check("implicit_replay_block","existing attempt; no implicit rerun"in run)
 check("post_exit_stage_limit","active_ns > cap_ns"in ast.unparse(body("exit_violations")))
 check("post_exit_cumulative_limit","total_ns > additional_ns"in ast.unparse(body("exit_violations")))
 check("stop_first_failure","if violations:\n            break"in run)
 check("no_auto_admission","result['automatic_admission'] = False"in run)
 popens=calls(body("run"),"subprocess.Popen")
 check("one_Popen_site",len(popens)==1)
 check("new_session",any(k.arg=="start_new_session"and isinstance(k.value,ast.Constant)and k.value.value is True for k in popens[0].keywords))
 updates=calls(body("run"),"event.update")
 launch_update=next(n for n in updates if isinstance(n.args[0],ast.Dict)and any(isinstance(k,ast.Constant)and k.value=="pid"for k in n.args[0].keys))
 keys=[k.value for k in launch_update.args[0].keys if isinstance(k,ast.Constant)]
 check("ML01_confirmed_missing_PGID","pid"in keys and"pgid"not in keys and"monotonic_start_ns"in keys)
 waits=calls(body("run"),"proc.wait")
 durable_lines=[n.lineno for n in calls(body("run"),"durable")]
 check("existing_PID_durable_before_wait",any(launch_update.lineno<ln<waits[0].lineno for ln in durable_lines))
 check("ML02_confirmed_poll_condition","proc.poll() is None"in run)
 check("ML02_confirmed_KILL_only_in_timeout","except subprocess.TimeoutExpired:"in cleanup and cleanup.index("except subprocess.TimeoutExpired:")<cleanup.index("signal.SIGKILL"))
 loop=next(n for n in ast.walk(body("run"))if isinstance(n,ast.For)and isinstance(n.target,ast.Name)and n.target.id=="stage")
 reqlines=[n.lineno for n in calls(loop,"require_activation")]
 verlines=[n.lineno for n in calls(loop,"verify")if n.lineno<popens[0].lineno]
 check("ML03_confirmed_hashes_after_last_claim_check",max(reqlines)<max(verlines)<popens[0].lineno)
 check("three_defects_preserved",[x["id"]for x in data["findings"]["findings"]]==["ML01","ML02","ML03"])
 return {"status":"HOLD_THREE_CONCRETE_CONTROLLER_GAPS","static_checks":len(checks),"concrete_defects":3,"native_invocations":0,"controller_imports":0,"controller_executions":0,"process_probes":0,"source_math_comparisons":0}
try:summary=main()
except Exception as e:summary={"status":"REVIEW_CHECKER_FAILURE","error":repr(e),"checks":len(checks),"traceback":traceback.format_exc()}
report={"schema":"p196-support388-mlow-disabled-static-review-r0","summary":summary,"checks":checks,"findings":data["findings"],"input":pin(srcpath.read_bytes()),"checker":pin(pathlib.Path(__file__).read_bytes())}
out=root/"REVIEW_REPORT_R0.json"
if out.exists():raise RuntimeError("No overwritten comparison")
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(summary,indent=2))
sys.exit(0 if summary["status"]=="HOLD_THREE_CONCRETE_CONTROLLER_GAPS"else 1)
