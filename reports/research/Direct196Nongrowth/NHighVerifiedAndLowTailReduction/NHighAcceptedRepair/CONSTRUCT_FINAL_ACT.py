#!/usr/bin/env python3
"""Data-only ACT construction after genuine approvals and the sole fresh preflight."""
import hashlib,json,math,os,time
from pathlib import Path
ROOT=Path(__file__).resolve().parent
def pin(p):
 p=Path(p);b=p.read_bytes();return {"path":str(p),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def req(x,s):
 if not x:raise RuntimeError(s)
def read(p,sha):
 req(pin(p)["git_blob"]==sha,"Identity mismatch "+str(p));return json.loads(Path(p).read_text())
def put(p,x):
 b=(json.dumps(x,indent=2)+"\n").encode()
 with Path(p).open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
 fd=os.open(ROOT,os.O_RDONLY)
 try:os.fsync(fd)
 finally:os.close(fd)
 return pin(p)
def main():
 x=json.loads((ROOT/"ACT_CONSTRUCTION_INPUT.json").read_text())
 plan=read(ROOT/"PLAN.R1.json","cfb549094dd9180f827de7660316ecaa868dc461")
 grant=read(ROOT/"history/MANAGER365_REPAIR_AUTHORIZATION.json","d1dde7dab774b0e81613ca49b9624593ddd1c5b5")
 approval=read(ROOT/"history/ROOT370_REPAIR_APPROVAL.json","70165e0a70575a81637154409b735817b65c7b5e")
 req(pin(ROOT/"CONTROLLER.R1.py")["git_blob"]=="0f10c36ce5dc19682f7197d4b94a76bcd667f9de","Controller changed")
 req(grant["approved"] is True and approval["status"]=="APPROVED_EXACT_ONE_NEW_REPAIR_ATTEMPT","Approval absent")
 req(grant["bounds"]==plan["bounds"]==approval["bounds"],"Bounds mismatch")
 for k in ("source","audit"):req(pin(plan["selected"][k]["path"])["git_blob"]==approval[k],"Source/audit changed")
 pre=read(x["prelaunch"]["path"],x["prelaunch"]["git_blob"])
 req(pre["status"]=="READY_FOR_EXPLICIT_MANAGER_ACTIVATION","Preflight blocked")
 req(0<=time.time_ns()-pre["created_unix_ns"]<=plan["prelaunch_freshness_ns"],"Preflight expired")
 req(pre["plan"]["git_blob"]==approval["plan"],"Preflight PLAN mismatch")
 req(pre["old_observation"]["decision"]=="UNCHANGED_NONTERMINAL_OBSERVATION_ONLY","Original changed or accepted")
 claim=approval["claim"]
 req(claim["taskId"]==plan["required_claim_taskId"] and claim["agentNumber"]==370 and claim["status"]=="active","Claim mismatch")
 req(claim["expiresAt"]>=time.time_ns()//1000000+305000,"Insufficient lease")
 old=Path("/workspace/scratch/p196-388-N1122-isolated-recovery1-prepared-v115")
 failed=read(old/"RESULT.json","7f225e606c033af519687a1c4b37b622afad10cb")
 req(failed["status"]=="FAILED_NONZERO_OR_UNOBSERVED_EXIT","Failed recovery changed")
 target=old/"objects/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.olean"
 req(not os.path.lexists(target),"Recovered old object: stop for reconciliation")
 ip=old/"objects/P196/Direct196Nongrowth/NOneOneTwoTwoHighParents.ilean"
 req(pin(ip)["git_blob"]=="410beb8d019281759b73c2c7a76a806b0462ba84","Failed partial product changed")
 oldobs={"schema":"support388-N1122-fresh-failed43533-observation-v1","result":pin(old/"RESULT.json"),"status":failed["status"],"olean_exists":False,"partial_ilean":pin(ip),"captured_unix_ns":time.time_ns(),"native":0,"old_directory_mutated":False}
 op=put(ROOT/"FAILED_RECOVERY_FRESH_OBSERVATION.json",oldobs)
 for dep in plan["dependencies"]:
  p=Path(dep["object"]["path"]);st=p.lstat()
  req(not p.is_symlink() and st.st_mode&0o222==0,"Provider object not read-only")
  req(pin(p)["git_blob"]==dep["object"]["git_blob"],"Provider changed")
 req(all(not os.path.lexists(p) for p in plan["new_target_outputs"]),"Fresh output already exists")
 req(not (ROOT/"ATTEMPT_STARTED.json").exists() and not (ROOT/"RESULT.json").exists(),"Attempt already started")
 a={"schema":"manager365-N1122-isolated-recovery-final-activation-v1","holder":370,"operator":388,"plan_git_blob":approval["plan"],"controller_git_blob":approval["controller"],"prelaunch_path":x["prelaunch"]["path"],"prelaunch_git_blob":x["prelaunch"]["git_blob"],"disposition_git_blob":plan["disposition"]["git_blob"],"source_git_blob":approval["source"],"audit_git_blob":approval["audit"],"manager_activation":{"agent":365,"approved":True,"receipt":"d1dde7dab774b0e81613ca49b9624593ddd1c5b5"},"root_activation":{"holder":370,"approved":True,"receipt":"70165e0a70575a81637154409b735817b65c7b5e"},"independent_controller_review":{"status":"PASS","reviewer":386,"receipt":"88abb84da2ea3db721ae7dc9e27e658bbff86dbf","controller_git_blob":approval["controller"],"plan_git_blob":approval["plan"],"authorized_data_rebind":"d1dde7dab774b0e81613ca49b9624593ddd1c5b5","prior_review_plan":"fcd3231c73b69d5deec6f42276483b7aa9e8e164","Root_data_checks":"70165e0a70575a81637154409b735817b65c7b5e"},"bounds":plan["bounds"],"maximum_new_attempts":1,"claim":claim,"old_disposition":"ABANDONED_UNOBSERVED_NO_ACCEPTANCE","unknown_old_execution_acknowledged":True,"cost_model":"UNKNOWN_OLD_PLUS_MEASURED_NEW","combined_family_actual_bound":None,"aggregate_cost_model":"UNKNOWN_ORIGINAL_PLUS_MEASURED_RECOVERY1_PLUS_MEASURED_REPAIR","accounting_history":plan["repair_accounting_history"],"prior_failed_recovery":op,"source_review":"52155edac6a14907d00fc6eb61dec5196745c7a2","constructor":pin(__file__),"constructor_input":pin(ROOT/"ACT_CONSTRUCTION_INPUT.json"),"native_launches_by_constructor":0}
 out=put(ROOT/"FINAL_ACTIVATION.REPAIR1.json",a)
 print(json.dumps({"activation":out,"failed_recovery_observation":op,"native":0}))
if __name__=="__main__":main()
