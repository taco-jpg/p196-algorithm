#!/usr/bin/env python3
"""DATA-only independent review of the failed repaired full32 audit."""
import base64,hashlib,importlib.util,json,pathlib,sys
HERE=pathlib.Path(__file__).resolve().parent
BASE_PIN={"bytes":22167,"sha256":"5658b84ff1538854c0d67a628946463f0c9ad90f02562ef4db356747dbb7958f","git_blob":"96136e4ff5da14e7b4feebde6d1dd3362bab832b"}
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def review(data,input_pin,program_pin):
 p=HERE/"review_original.py";assert pin(p.read_bytes())==BASE_PIN
 spec=importlib.util.spec_from_file_location("frozen_data_checker",p);base=importlib.util.module_from_spec(spec);spec.loader.exec_module(base)
 assert data["collection_status"]=="COMPLETE_ORIGINAL_EVIDENCE"
 static=base.review(dict(data,collection_status="PREPARED_STATIC_ONLY"),input_pin,BASE_PIN,True)
 checks=list(static["checks"])
 def check(label,ok):
  checks.append(dict(id=label,status="PASS" if ok else "FAIL"))
  if not ok:raise ValueError(label)
 files=data["files"]
 def body(name):
  x=data["blobs"][files[name]["git_blob"]]
  return base64.b64decode(x["content"],validate=True) if x["encoding"]=="base64" else x["content"].encode()
 def J(name):return json.loads(body(name))
 def P(name):return {k:files[name][k] for k in ("bytes","sha256","git_blob")}
 a=J("current_activation");old=J("original_activation");orig=J("original_result");cont=J("prior_continuation_result")
 result=J("current_result");record=J("new_audit_record");ep=J("metadata")["endpoints"][0]
 obj=P("target_object");src=P("source");audit=P("repaired_audit");work=old["output"]+"/work"
 check("actual_complete_collection",data["collection_status"]=="COMPLETE_ORIGINAL_EVIDENCE")
 check("failure_schema",result["schema"]=="p196-same-object-original-audit-proof-repair-v1")
 check("failure_status",result["status"]=="FAILED" and result["error"]=="ValueError('audit failed; exact stage receipt and raw log retained')")
 check("single_new_audit",result["new_native_processes"]==1 and result["new_compilations"]==result["new_replays"]==result["old_native"]==0 and result["original_prior_native_processes"]==4)
 check("no_acceptance_or_axioms",result["acceptance_credit"]==0 and result["axioms"] is None)
 check("identity",result["module"]==base.MODULE and result["source_commit"]==orig["source_commit"] and result["continuation_activation_blob"]==files["current_activation"]["git_blob"])
 check("result_pins",result["source_sha256"]==src["sha256"] and result["object_sha256"]==obj["sha256"] and result["object_bytes"]==obj["bytes"] and result["audit_sha256"]==audit["sha256"])
 check("full32_scope",result["full_endpoints"]==1 and ep["argument_count"]==32)
 check("original_prefix_exact",result["stages"]==orig["stages"][:2]+[record])
 check("prior_failures_exact",result["prior_failed_audit"]==orig["stages"][2] and result["prior_failed_continuation"]==a["prior_failed_continuation"])
 check("original_and_repair_descriptors",result["original_result"]==a["original_result"] and result["audit_repair"]==a["repair"])
 check("actual_failed_stage",record["stage"]=="audit" and record["status"]=="FAIL" and record["exit_code"]==-9 and record["seconds"]==1174.4215254949995)
 check("actual_command",record["command"]==[old["compiler"],"-DwarningAsError=true","-j1",a["output"]+"/ImportedAudit.lean"])
 check("environment_and_caps",record["cwd"]==record["LEAN_PATH"]==work and record["LEAN_NUM_THREADS"]=="1" and record["limits"]==base.LIMITS)
 check("same_actual_object",record["input_object_sha256"]==record["object_sha256"]==obj["sha256"] and record["object_bytes"]==obj["bytes"])
 check("source_and_audit",record["source_sha256"]==src["sha256"] and record["audit_source_sha256"]==audit["sha256"])
 check("same_dependency_receipt",record["dependency_reuse_sha256"]==files["original_dependency_reuse"]["sha256"]==files["new_dependency_reuse"]["sha256"])
 check("whole_empty_log",body("new_audit_log")==b"" and pin(body("new_audit_log"))["sha256"]==record["log_sha256"])
 check("three_distinct_failures",[(x["exit_code"],x["seconds"]) for x in [orig["stages"][2],cont["stages"][2],record]]==[(124,1200.1718905340003),(-9,1088.4752718460004),(-9,1174.4215254949995)])
 check("all_failed_logs_preserved",body("original_audit_log")==body("prior_continuation_audit_log")==body("new_audit_log")==b"")
 check("source_option_vs_argv","set_option autoImplicit false" in body("source").decode() and "-DautoImplicit=false" not in record["command"])
 findings=[
 "The repaired full32 audit failed with exit -9 after 1174.4215254949995 seconds; the complete raw log is empty. Cause 和 declaration location are unknown.",
 "The original compile 和 official same-object replay remain PASS; their complete receipts are copied unchanged.",
 "Only one new audit process occurred. New compile, replay 和 old-module native counts are zero.",
 "The original timeout 和 later exit-9 continuation remain distinct immutable failures.",
 "Complete source/object bytes 和 the new audit input/output object pins agree.",
 "The complete32 statement 和 axiom-query suffix are unchanged; the prior806/24/18 source/control authority is reused.",
 "The frozen static checker uses an explicit collection-mode projection only; all complete original bodies 和 pins remain unchanged.",
 "All59 copied dependencies, available original paths, compiler, checker 和 runtime manifest were read 和 hash-checked by the DATA collector.",
 "Historical metadata retains its original audit pin; current repair, activation 和 stage receipt bind the repaired audit.",
 "Resources remain8GiB/1200CPU/1200wall/j1/oneCPU. autoImplicit=false is source-local, without an invented argv flag.",
 "The empty failed audit supplies no full-type kernel success or axiom output.",
 "This failure-custody verdict assigns no admission credit. Reviewer native, provider-original 和 ref actions are zero."
 ]
 failures=[]
 for label,res,rec,log in [("original_audit","original_result",orig["stages"][2],"original_audit_log"),("continuation2","prior_continuation_result",cont["stages"][2],"prior_continuation_audit_log"),("audit_proof_repair1","current_result",record,"new_audit_log")]:
  failures.append(dict(label=label,result=P(res),stage=rec,raw_log=P(log),cause="TIMEOUT_RECEIPT_ONLY" if rec["exit_code"]==124 else "UNKNOWN_EMPTY_LOG"))
 return dict(schema="p196-independent-seven-eleven-repaired-audit-original-failure-review-v1",status="VERIFIED_ORIGINAL_FAILURE_NO_ADMISSION",module=base.MODULE,input=input_pin,program=program_pin,reused_static_checker=BASE_PIN,static_check_count=static["check_count"],static_projection="Only collection_status is projected to PREPARED_STATIC_ONLY; all complete original bodies and pins are unchanged.",source=src,object=obj,original_audit=P("original_audit"),repaired_audit=audit,prior_source_control_review=P("prior_review"),full_endpoint_table=[dict(fully_qualified_name=base.ENDPOINT,argument_count=32,argument_names=base.EXPECTED_ARGS,complete_public_header="theorem "+ep["name"]+ep["source_type"],complete_literal_audit=body("repaired_audit").decode(),kernel_full_type_status="NOT_PASSED",axioms=None)],preserved_successful_stages=orig["stages"][:2],preserved_failures=failures,original_new_native=1,original_new_compilations=0,original_new_replays=0,old_native=0,cumulative_recorded_native_events=5,old_modules=29,old_copy_files=59,closure=30,raw_evidence_inventory=files,actual_dependency_observations=data["actual_dependencies"],actual_runtime_binaries=data["actual_runtime_binaries"],actual_runtime_manifest=data["actual_runtime_manifest"],checks=checks,check_count=len(checks),findings=findings,finding_count=len(findings),reviewer_native_executions=0,provider_original_acquisitions=0,ref_actions=0,acceptance_credit=0)
if __name__=="__main__":
 p=pathlib.Path(sys.argv[1]);b=p.read_bytes()
 print(json.dumps(review(json.loads(b),pin(b),pin(pathlib.Path(__file__).read_bytes())),ensure_ascii=False,indent=2))
