#!/usr/bin/env python3
"""File-only isolated N1122 repair preparation; no controller/preflight/native execution."""
import hashlib,json,os,shutil
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def pin(path):
 p=Path(path);b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def verify(r):
 z=pin(r["path"])
 if any(z[k]!=r[k] for k in ("bytes","sha256","git_blob")):raise RuntimeError("Changed frozen file "+r["path"])
 return z
def write(p,b):
 p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 if not isinstance(b,bytes):b=(json.dumps(b,indent=2)+"\n").encode()
 with p.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
 return pin(p)
def copy(r,p,ro=False):
 verify(r);p=Path(p);p.parent.mkdir(parents=True,exist_ok=True)
 with Path(r["path"]).open("rb") as a,p.open("xb") as b:shutil.copyfileobj(a,b)
 z=pin(p)
 if any(z[k]!=r[k] for k in ("bytes","sha256","git_blob")):raise RuntimeError("Copy changed bytes")
 if ro:p.chmod(0o444)
 return z
def main():
 x=json.loads((ROOT/"PREPARATION_INPUT.json").read_text());oldroot=Path(x["parent_root"])
 if str(ROOT)!=x["new_root"]:raise RuntimeError("Wrong root")
 for n in ("CONTROLLER.R1.py","PLAN.R1.json","ATTEMPT_STARTED.json","RESULT.json"):
  if os.path.lexists(ROOT/n):raise RuntimeError("Refuse overwrite "+n)
 for r in [x["parent_plan"],x["controller"],x["selected_audit"],x["root_repair_record"],*x["source_peer"].values()]:verify(r)
 for k in ("result","stdout","complete","activation"):verify(x["prior_failed_attempt"][k])
 oldraw=Path(x["parent_plan"]["path"]).read_text();old=json.loads(oldraw);plan=json.loads(oldraw)
 grant=json.loads(x["manager_authorization"]["text"])
 if grant["approved"] is not True or grant["unchanged_controller"]["git_blob"]!=x["controller"]["git_blob"]:raise RuntimeError("Grant mismatch")
 if grant["bounds"]!=old["bounds"]:raise RuntimeError("Grant bound mismatch")
 ctl=copy(x["controller"],ROOT/"CONTROLLER.R1.py")
 src=write(ROOT/"sources/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.lean",x["selected_source"]["text"].encode())
 if src["git_blob"]!=grant["selected_source"]["git_blob"]:raise RuntimeError("Source differs from grant")
 aud=copy(x["selected_audit"],ROOT/"audit/ImportedAudit.lean")
 if aud["git_blob"]!=grant["unchanged_full_audit"]["git_blob"]:raise RuntimeError("Audit differs from grant")
 ga=write(ROOT/"history/MANAGER365_REPAIR_AUTHORIZATION.json",x["manager_authorization"]["text"].encode())
 gr=write(ROOT/"history/MANAGER365_SOURCE_REVIEW.json",x["manager_source_review"]["text"].encode())
 pp=copy(x["parent_plan"],ROOT/"history/FAILED_RECOVERY_PLAN.R1.json")
 deps=[];copies=[]
 for dep in old["dependencies"]:
  d=json.loads(json.dumps(dep))
  for kind in ("source","object"):
   a=dep[kind];p=ROOT/Path(a["path"]).relative_to(oldroot);d[kind]=copy(a,p,kind=="object")
   sa,sb=Path(a["path"]).stat(),p.stat()
   if (sa.st_dev,sa.st_ino)==(sb.st_dev,sb.st_ino):raise RuntimeError("Copy reused old inode")
   if kind=="object" and (sb.st_mode&0o222 or sb.st_nlink!=1):raise RuntimeError("Object not private read-only")
   copies.append({"module":d["module"],"kind":kind,"origin":a,"copy":d[kind],"origin_inode":sa.st_ino,"copy_inode":sb.st_ino,"copy_mode":oct(sb.st_mode&0o777),"copy_nlink":sb.st_nlink})
  deps.append(d)
 def move(v):
  if isinstance(v,str):return str(ROOT)+v[len(str(oldroot)):] if v.startswith(str(oldroot)+"/") else v
  if isinstance(v,list):return [move(y) for y in v]
  if isinstance(v,dict):return {k:move(y) for k,y in v.items()}
  return v
 for p in ("preflight","logs","events","objects/ImportedAudits","objects/P196/Direct196Nongrowth"):(ROOT/p).mkdir(parents=True,exist_ok=True)
 accounting={"schema":"support388-N1122-additive-repair-accounting-v1","original51795":grant["history"]["original51795"],"measured_recovery1":grant["history"]["measured_recovery1"],"new_repair":{"manager_grant":ga,"Root_approval":None,"started":False,"actual_active_seconds":None,"actual_cleanup_seconds":None,"maximum_attempts":1,"active_allowance_seconds":300,"replay_cap_seconds":120,"cleanup_allowance_seconds":5},"aggregate_cost_model":grant["history"]["cost_model"],"legacy_controller_cost_model":"UNKNOWN_OLD_PLUS_MEASURED_NEW","maximum_completed_known_active_plus_new_allowance_seconds":"309.533385599","maximum_completed_known_cleanup_plus_new_allowance_seconds":"5.000594679","combined_family_actual_bound":None,"qualification":"Unchanged R1 reports one invocation. Join its measured repair result to the pinned failed43533 record; neither earlier cost is reset."}
 acc=write(ROOT/"ACCOUNTING_HISTORY.json",accounting)
 updates={"root":str(ROOT),"input":pin(ROOT/"PREPARATION_INPUT.json"),"builder":pin(__file__),"controller":ctl,"selected":{"source":src,"audit":aud},"dependencies":deps,"stages":move(old["stages"]),"new_target_outputs":move(old["new_target_outputs"]),"environment":move(old["environment"]),"additional_allowance_allocated":True,"repair_manager_authorization":ga,"repair_manager_source_review":gr,"repair_current_claim_notice":x["current_claim_notice"],"repair_source_peer":x["source_peer"],"repair_accounting_history":acc,"repair_prior_failed_attempt":x["prior_failed_attempt"],"repair_new_attempt_boundary":"One distinct manager365-authorized repair in this isolated root; prior markers/results are immutable. Root approval and fresh preflight are still mandatory.","repair_control_reuse":{"controller_unchanged":True,"peer_receipt":"88abb84da2ea3db721ae7dc9e27e658bbff86dbf","prior_PLAN":x["parent_plan"]["git_blob"],"rebind_authority":ga["git_blob"],"mock_replays":0}}
 plan.update(updates)
 plan["history"].update({"repair:Root_source_delta":x["root_repair_record"],"repair:peer_report":x["source_peer"]["report"],"repair:peer_binding":x["source_peer"]["binding"],"repair:prior_failed_RESULT":x["prior_failed_attempt"]["result"],"repair:prior_failed_stdout":x["prior_failed_attempt"]["stdout"],"repair:prior_failed_complete":x["prior_failed_attempt"]["complete"],"repair:consumed_ACT":x["prior_failed_attempt"]["activation"],"repair:parent_PLAN":pp,"repair:manager_grant":ga,"repair:manager_source_review":gr,"repair:additive_accounting":acc,"repair:failed_ilean":grant["history"]["measured_recovery1"]["failed_ilean"]})
 allowed=set(updates)|{"history"}
 changed={k for k in old.keys()|plan.keys() if old.get(k)!=plan.get(k)}
 if changed-allowed:raise RuntimeError("Non-data PLAN change")
 if plan["bounds"]!=old["bounds"] or plan["runtime_files"]!=old["runtime_files"] or plan["old_accounting"]!=old["old_accounting"]:raise RuntimeError("Unrelated bound/runtime/unknown cost mutation")
 if plan["execution_authorized"] is not False or plan["final_manager_activation"] is not None:raise RuntimeError("Preparation activated itself")
 for stage in plan["stages"]:
  if not stage["cwd"].startswith(str(ROOT)+"/"):raise RuntimeError("Old stage cwd")
  for p in stage["outputs"]:
   if not p.startswith(str(ROOT)+"/"):raise RuntimeError("Old target output")
 pref=write(ROOT/"PLAN.R1.json",plan)
 changes=[{"field":k,"old_present":k in old,"old":old.get(k),"new":plan.get(k)} for k in sorted(changed)]
 inv=json.loads(json.dumps(plan))
 for c in changes:
  if c["old_present"]:inv[c["field"]]=c["old"]
  else:inv.pop(c["field"])
 if inv!=old:raise RuntimeError("PLAN data inverse failed")
 delta=write(ROOT/"PLAN_DATA_DELTA.json",{"schema":"support388-N1122-repair-PLAN-data-delta-v1","parent":pp,"selected":pref,"changes":changes,"exact_parent_raw":oldraw,"semantic_inverse_equal":True,"controller_byte_changes":0,"root_local_source_edits":0})
 act={"schema":"manager365-N1122-isolated-recovery-final-activation-v1","holder":370,"operator":388,"plan_git_blob":pref["git_blob"],"controller_git_blob":ctl["git_blob"],"source_git_blob":src["git_blob"],"audit_git_blob":aud["git_blob"],"disposition_git_blob":plan["disposition"]["git_blob"],"prelaunch_path":None,"prelaunch_git_blob":None,"manager_activation":{"agent":365,"approved":True,"receipt":ga["git_blob"]},"root_activation":{"holder":370,"approved":None,"receipt":None},"independent_controller_review":{"status":None,"reviewer":386,"receipt":"88abb84da2ea3db721ae7dc9e27e658bbff86dbf","controller_git_blob":ctl["git_blob"],"plan_git_blob":pref["git_blob"],"reuse_authority":ga["git_blob"],"prior_PLAN":x["parent_plan"]["git_blob"],"data_binding_report":None},"bounds":plan["bounds"],"maximum_new_attempts":1,"claim":None,"old_disposition":"ABANDONED_UNOBSERVED_NO_ACCEPTANCE","unknown_old_execution_acknowledged":None,"cost_model":"UNKNOWN_OLD_PLUS_MEASURED_NEW","combined_family_actual_bound":None,"additive_accounting":acc,"status":"DISABLED_TEMPLATE_ROOT_APPROVAL_AND_PREFLIGHT_PENDING"}
 aref=write(ROOT/"ACTIVATION_REQUIRED_TEMPLATE.json",act)
 rep={"schema":"support388-N1122-isolated-repair1-preparation-report-v1","status":"PREPARED_MANAGER_ALLOCATED_ROOT_ACTIVATION_PENDING","controller":ctl,"plan":pref,"source":src,"audit":aud,"delta":delta,"ACT_template":aref,"accounting":acc,"copies":copies,"data_checks":{"controller_exact_R1":ctl["git_blob"]=="0f10c36ce5dc19682f7197d4b94a76bcd667f9de","source_exact_grant":src["git_blob"]==grant["selected_source"]["git_blob"],"audit_unchanged":aud["git_blob"]==x["selected_audit"]["git_blob"],"new_root_cwds_outputs":True,"PLAN_changes_data_only":True,"PLAN_inverse_equal":True,"runtime_bounds_original_unknowns_unchanged":True,"all_targets_absent":all(not os.path.lexists(p) for p in plan["new_target_outputs"]),"fresh_marker_absent":not (ROOT/"ATTEMPT_STARTED.json").exists(),"fresh_result_absent":not (ROOT/"RESULT.json").exists()},"preflight":0,"native":0,"provider_execution":0,"control_mock_replay":0,"old_directory_mutations":0,"Root_approval":None}
 prefReport=write(ROOT/"PREPARATION_REPORT.json",rep)
 print(json.dumps({"controller":ctl,"plan":pref,"report":prefReport,"data_checks":rep["data_checks"],"preflight":0,"native":0}))
if __name__=="__main__":main()
