#!/usr/bin/env python3
import ast,hashlib,json,pathlib,sys,traceback
input_path=pathlib.Path(sys.argv[1]);root=pathlib.Path(sys.argv[2]);data=json.loads(input_path.read_text());checks=[]
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(name,ok,detail=None):
 checks.append({"name":name,"pass":bool(ok),"detail":detail})
 if not ok:raise AssertionError(name)
def fn(tree,name):return next(n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name==name)
def calls(node,name):return [n for n in ast.walk(node)if isinstance(n,ast.Call)and ast.unparse(n.func)==name]
def raw_fn(raw,node):return "\n".join(raw.splitlines()[node.lineno-1:node.end_lineno])
def main():
 selected=data["selected"];old=data["original"]
 for n,r in selected.items():check("selected_pin:"+n,pin(r["body"].encode())==r["pin"])
 for n in ["controller","plan","review_report"]:check("original_pin:"+n,pin(old[n]["body"].encode())==old[n]["pin"])
 check("selected_controller_bound",selected["controller"]["pin"]["git_blob"]==data["expected"]["controller"])
 check("selected_plan_bound",selected["plan"]["pin"]["git_blob"]==data["expected"]["plan"])
 check("selected_inverse_bound",selected["change_ledger"]["pin"]["git_blob"]==data["expected"]["ledger"])
 prior=json.loads(old["review_report"]["body"])
 check("original_static70_record",prior["summary"]["static_checks"]==70 and prior["summary"]["status"]=="HOLD_THREE_CONCRETE_CONTROLLER_GAPS"and all(c["pass"]for c in prior["checks"]))
 src=selected["controller"]["body"];original=old["controller"]["body"];ledger=json.loads(selected["change_ledger"]["body"])
 check("five_literal_edits",len(ledger["operations"])==5)
 restored=src
 for i,edit in enumerate(reversed(ledger["operations"])):
  check("inverse_unique_"+str(i),restored.count(edit["after"])==1)
  restored=restored.replace(edit["after"],edit["before"],1)
 check("whole_controller_inverse",restored==original)
 oldplan=json.loads(old["plan"]["body"]);plan=json.loads(selected["plan"]["body"])
 changed=[k for k in sorted(set(oldplan)|set(plan))if oldplan.get(k)!=plan.get(k)]
 check("only_three_plan_keys",changed==["controller","pid_receipt_policy","repair_history"])
 check("selected_controller_PLAN_pin",{k:plan["controller"][k]for k in ["bytes","sha256","git_blob"]}==selected["controller"]["pin"])
 check("old_plan_literal_in_inverse",ledger["old_plan_raw"]==old["plan"]["body"])
 check("disabled_still",plan["execution_enabled"]is False and plan["status"]=="DISABLED_PENDING_365_ALLOCATION_AND_ROOT_ACTIVATION")
 check("ledger_unchanged",plan["ledger"]==oldplan["ledger"])
 check("prospective_not_allocation","No allocation has been granted."in plan["ledger"]["qualification"])
 for k in ["selected","fixtures","history","runtime","environment","resources","stages","endpoints","additional_budget_ns","maximum_cleanup_seconds_per_failure","stop_on_first_failure","source_compile_allowed","provider_compile_or_replay_allowed","activation_policy","required_claim_taskId"]:
  check("unchanged_plan:"+k,plan[k]==oldplan[k])
 check("new_result_root_preserves_old_paths","continuation-checker-audit-r2-prepared-386" in plan["controller"]["path"] and "continuation-checker-audit-prepared-386" in plan["history"]["RESULT.json"]["path"])
 tree=ast.parse(src);ot=ast.parse(original)
 check("selected_AST_parses",isinstance(tree,ast.Module))
 oldf={n.name:n for n in ot.body if isinstance(n,ast.FunctionDef)};newf={n.name:n for n in tree.body if isinstance(n,ast.FunctionDef)}
 check("no_extra_functions",oldf.keys()==newf.keys())
 for name in oldf:
  if name in ["cleanup","run"]:continue
  check("unchanged_function:"+name,raw_fn(src,newf[name])==raw_fn(original,oldf[name]))
 run=newf["run"];clean=newf["cleanup"];runtext=ast.unparse(run)
 popens=calls(run,"subprocess.Popen");check("one_Popen_site_retained",len(popens)==1)
 pop=popens[0]
 check("new_session_retained",any(k.arg=="start_new_session"and isinstance(k.value,ast.Constant)and k.value.value is True for k in pop.keywords))
 updates=calls(run,"event.update")
 receipt=next(n for n in updates if isinstance(n.args[0],ast.Dict)and any(isinstance(k,ast.Constant)and k.value=="pid"for k in n.args[0].keys))
 fields={k.value:ast.unparse(v)for k,v in zip(receipt.args[0].keys,receipt.args[0].values)if isinstance(k,ast.Constant)}
 check("PID_PGID_exact",fields["pid"]=="proc.pid"and fields["pgid"]=="proc.pid")
 check("PGID_derivation_stated",fields["pgid_binding"]=="'Popen(start_new_session=True)'")
 waits=calls(run,"proc.wait")
 durable=[n.lineno for n in calls(run,"durable")]
 check("PGID_durable_before_ordinary_wait",pop.lineno<receipt.lineno<waits[0].lineno and any(receipt.lineno<n<waits[0].lineno for n in durable))
 outer=next(n for n in clean.body if isinstance(n,ast.Try)and n.finalbody)
 finalcalls=[n for s in outer.finalbody for n in ast.walk(s)if isinstance(n,ast.Call)and ast.unparse(n.func)=="os.killpg"]
 check("unconditional_final_SIGKILL",any(ast.unparse(n.args[0])=="pgid"and ast.unparse(n.args[1])=="signal.SIGKILL"for n in finalcalls))
 final_first=outer.finalbody[0]
 check("SIGKILL_not_guarded_by_leader_exit",isinstance(final_first,ast.Try)and any(isinstance(n,ast.Call)and ast.unparse(n.func)=="os.killpg"and ast.unparse(n.args[1])=="signal.SIGKILL"for n in ast.walk(final_first.body[0])))
 check("cleanup_uses_original_PGID","pgid = proc.pid"in ast.unparse(clean))
 check("exception_cleanup_without_poll","proc.poll()"not in runtext and"if proc is not None and (not clean_attempted):"in runtext)
 check("cleanup_deadline5","deadline = start + 5 * NS"in ast.unparse(clean))
 check("cleanup_remaining_wait","deadline - time.monotonic_ns()"in ast.unparse(clean))
 check("cleanup_errors_preserved",all(t in ast.unparse(clean)for t in ["TERM: ","GROUP KILL: ","CLEANUP_DEADLINE_EXHAUSTED_PROCESS_UNRECONCILED","LEADER_TERMINATION_NOT_OBSERVED"]))
 withblock=next(n for n in ast.walk(run)if isinstance(n,ast.With)and any(isinstance(x,ast.Assign)and isinstance(x.value,ast.Call)and ast.unparse(x.value.func)=="subprocess.Popen"for x in n.body))
 pre=list(withblock.body);idx=next(i for i,n in enumerate(pre)if isinstance(n,ast.Assign)and isinstance(n.value,ast.Call)and ast.unparse(n.value.func)=="subprocess.Popen")
 final3=pre[idx-3:idx]
 check("final_activation_hash_immediately_before_launch",isinstance(final3[0],ast.Expr)and ast.unparse(final3[0].value)=="verify(activation_path, activation_pin)")
 check("final_claim_revalidation_immediately_before_launch",isinstance(final3[1],ast.Assign)and ast.unparse(final3[1].value)=="require_activation(activation_path, plan)")
 check("final_claim_room_before_launch",isinstance(final3[2],ast.If)and"math.ceil(cap / 1000000) + 5000"in ast.unparse(final3[2].test)and any(isinstance(n,ast.Raise)for n in final3[2].body))
 verifies=[n for n in calls(run,"verify")if n.lineno<pop.lineno]
 check("final_claim_after_all_prelaunch_hashes",max(n.lineno for n in verifies)<final3[1].lineno<pop.lineno)
 check("active_remaining_accounts_prep_time","cap - (time.monotonic_ns() - start)"in runtext)
 check("postexit_cleanup_limit_retained","if clean > 5 * NS:"in runtext)
 check("strict_two_pass_only","len(result['stages']) == 2 and all((x['status'] == 'PASS' for x in result['stages']))"in runtext)
 check("no_auto_admission_retained","result['automatic_admission'] = False"in runtext)
 check("logs_dir_data_prepared",'(ROOT/"logs").mkdir()'in selected["builder"]["body"])
 br=json.loads(selected["build_report"]["body"])
 check("construction_only",br["prepare_calls"]==0 and br["native_processes_created"]==0 and br["functional_comparisons"]==0)
 check("all_three_findings_resolved",[f["status"]for f in data["manual"]["findings"][:3]]==["RESOLVED"]*3)
 return {"status":"PASS_DISABLED_CONTINUATION_SOURCE_REVIEW","new_focused_checks":len(checks),"manual_findings":len(data["manual"]["findings"]),"original_static_assertions_reused":70,"resolved_defects":["ML01","ML02","ML03"],"remaining_concrete_defects":[],"controller_imports":0,"controller_executions":0,"native_invocations":0,"process_probes":0,"source_math_comparisons":0,"new_allocation":False}
try:summary=main()
except Exception as e:summary={"status":"REVIEW_CHECKER_FAILURE","error":repr(e),"new_checks":len(checks),"traceback":traceback.format_exc()}
report={"schema":"p196-support388-mlow-disabled-focused-review-r2","summary":summary,"input":pin(input_path.read_bytes()),"checker":pin(pathlib.Path(__file__).read_bytes()),"selected":{k:v["pin"]for k,v in data["selected"].items()},"preserved_R0_review":data["original"]["review_report"]["pin"],"checks":checks,"manual":data["manual"]}
out=root/"REVIEW_REPORT_R2.json"
if out.exists():raise RuntimeError("Refuse overwritten review")
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+"\n")
print(json.dumps(summary,indent=2))
sys.exit(0 if summary["status"]=="PASS_DISABLED_CONTINUATION_SOURCE_REVIEW"else 1)
