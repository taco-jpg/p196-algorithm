#!/usr/bin/env python3
"""Independent bounded original review: old compile/replay plus one repaired full32 audit."""
import argparse,base64,hashlib,json,pathlib,re,sys
MODULE="P196.Direct196Nongrowth.OneLowTwoBackSevenElevenFiniteCorridor"
ENDPOINT=MODULE+".selected_eight_three_seven_eleven_finite_corridor"
LIMITS=dict(memory_bytes=8589934592,cpu_seconds=1200,wall_seconds=1200)
EXPECTED_ARGS=["e","u","E","L","start","i","selected","he","hu","hEL","heg","heu","hi0","hi","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hPrevious","hMatched","hEight","hFirst","hStart","hBetween","hSelectedL","hExit","hPrefix"]
EXPECTED={
 "prior_review":("991500c690d452e717e3d905b02b5f87809b0407",134786,"47f8290df59bec9cb2c12723ec9906dfe9754dd7f9f442f749fc48de9522103b"),
 "current_activation":("dbbd059a2f39b604e8b425fcd6f97b2791bb8f57",4533,"96b196b1f1df33d40a6e2158affe2a01158ee5f1654aad5c609b0bdbf61f1135"),
 "source":("a5474b898893c78310684edab41a55acb52fa16d",8700,"fa958a875851559a33c0b1c891021051741e4de8179a8c0feb27cd7d96bbf7d0"),
 "target_object":("96b9157e29c4d0cdd19723c207babf64d79f4f4e",364536,"1650dc818b6b157e02622e409ef3c8d5325d4ddcb1cdf9e8a1a8b65f5f6ef675"),
 "original_audit":("a4c978ed28e8c9b18f2ec886a85634b4d4407752",229344,"6138249385e72d47e94a953119b801cc3dcdc0c2f857ceb1fd8b426119fe8c98"),
 "repaired_audit":("a2a338e6450913e0ef8149e78a1ab9b8e75c6ecf",234392,"ac1d2d4db5799e8ea13101c28dd439a16216c4c176f2115bce7ebfe56255557e"),
 "driver":("3a7bbfb7f0b1f8e9e12ed9d557fc9ba649f30b14",9751,"3aad595fdfcdc07a85ac9c91c8c8221c0030b7bf7d715adf74394ec4e0d0617f"),
 "stage_helper":("1168180f307e7f4dd05e81a8a07198923e75fbac",29007,"a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6"),
 "runtime_control":("7fc407c66850c87e064884a8818a0335fde26683",93318,"51ce4bb5866f5cacc566ec3cc913eb29b20f508b216e0f0e8e3d2ac88068654c")
}
def pin(b):
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob=hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest())
def projected(d):return {k:d[k] for k in ["bytes","sha256","git_blob"]}
def review(data,input_pin,program_pin,prepare=False):
 checks=[]
 def check(label,ok,detail=None):
  row=dict(id=label,status="PASS" if ok else "FAIL")
  if detail is not None:row["detail"]=detail
  checks.append(row)
  if not ok:raise ValueError(label)
 files=data["files"];blobs=data["blobs"];raw={}
 check("input_schema",data["schema"]=="p196-seven-eleven-repaired-audit-original-inputs-v1")
 check("reviewer_native_and_mutations_zero",all(data[k]==0 for k in ["new_native_processes","provider_original_acquisitions","ref_mutations"]))
 check("collection_mode",data["collection_status"]==("PREPARED_STATIC_ONLY" if prepare else "COMPLETE_ORIGINAL_EVIDENCE"))
 for name,d in files.items():
  b=blobs[d["git_blob"]];content=base64.b64decode(b["content"],validate=True) if b["encoding"]=="base64" else b["content"].encode()
  check("raw_body_"+name,pin(content)==projected(d),projected(d));raw[name]=content
  if b["encoding"]=="base64":check("canonical_base64_"+name,base64.b64encode(content).decode()==b["content"])
 for name,(git,n,sha) in EXPECTED.items():check("frozen_authority_"+name,projected(files[name])==dict(bytes=n,sha256=sha,git_blob=git))
 J=lambda name:json.loads(raw[name]);T=lambda name:raw[name].decode()
 a=J("current_activation");old=J("original_activation");orig=J("original_result");cont=J("prior_continuation_result");prior=J("prior_review");meta=J("metadata");repair=J("repair");reuse=J("original_dependency_reuse")
 object_pin=projected(files["target_object"]);source_pin=projected(files["source"]);old_audit_pin=projected(files["original_audit"]);audit_pin=projected(files["repaired_audit"])
 check("prior_review_scope",(prior["status"],prior["check_count"],prior["negative_data_case_count"],prior["finding_count"])==("PASS",806,24,18))
 check("prior_full32_authority",prior["module"]==MODULE and prior["endpoint"]==ENDPOINT and prior["argument_count"]==32 and prior["full_endpoint_count"]==1)
 for k,label in [("original_source","source"),("same_original_object","target_object"),("original_audit","original_audit"),("repaired_audit","repaired_audit"),("driver","driver"),("activation","current_activation")]:
  check("prior_binding_"+k,prior[k]==projected(files[label]))
 check("activation_schema",a["schema"]=="p196-same-object-audit-proof-repair-activation-v1")
 check("single_audit_scope",a["scope"]==dict(new_native=1,new_compilations=0,new_replays=0,old_native=0,unchanged_complete_statement=True,audit_proof_only_repair=True))
 check("all_modules_identical",all(x["module"]==MODULE for x in [a,old,orig,cont,prior,meta,repair]))
 check("driver_binding",a["driver_sha256"]==files["driver"]["sha256"])
 for k,label in [("original_result","original_result"),("original_activation","original_activation"),("source","source"),("object","target_object"),("original_audit","original_audit"),("audit","repaired_audit"),("endpoints","metadata"),("original_dependency_reuse","original_dependency_reuse"),("runtime_control","runtime_control"),("repair","repair"),("prior_failed_continuation","prior_continuation_result")]:
  check("activation_descriptor_"+k,projected(a[k])==projected(files[label]) and a[k]["local_path"]==files[label]["local_path"])
 check("old_activation_identity",orig["activation_blob"]==files["original_activation"]["git_blob"] and orig["source_commit"]==old["source_commit"])
 check("old_activation_module_scope",old["scope"]==dict(new_modules=1,full_endpoints=1,max_native=3,old_modules=29,old_native=0,closure=30))
 check("old_runtime_driver",projected(old["driver"])==projected(files["original_driver"]) and old["stage_helper_sha256"]==files["stage_helper"]["sha256"])
 for k,label in [("source","source"),("audit","original_audit"),("endpoints","metadata")]:
  check("old_original_binding_"+k,projected(old[k])==projected(files[label]))
 check("old_source_commit_fixed",old["source_commit"]=="5fdba2a85132a78f4d749603b2239e1fc4bb087a")
 check("original_aggregate_preserved",orig["status"]=="FAILED" and orig["native_processes"]==3 and orig["old_native"]==0 and orig["acceptance_credit"]==0)
 check("original_three_stage_order",[s["stage"] for s in orig["stages"]]==["compile","replay","audit"])
 check("original_two_successes",all(s["status"]=="PASS" and s["exit_code"]==0 for s in orig["stages"][:2]))
 check("original_timeout_preserved",orig["stages"][2]["status"]=="TIMEOUT" and orig["stages"][2]["exit_code"]==124 and orig["stages"][2]["seconds"]==1200.1718905340003)
 check("prior_continuation_status",cont["status"]=="FAILED" and cont["new_native_processes"]==1 and cont["new_compilations"]==cont["new_replays"]==cont["old_native"]==0)
 check("prior_continuation_original_prefix",cont["stages"][:2]==orig["stages"][:2] and cont["prior_failed_audit"]==orig["stages"][2])
 check("prior_continuation_unknown_cause_preserved",cont["stages"][2]["status"]=="FAIL" and cont["stages"][2]["exit_code"]==-9 and cont["stages"][2]["seconds"]==1088.4752718460004)
 check("prior_continuation_activation",cont["continuation_activation_blob"]==files["prior_continuation_activation"]["git_blob"])
 check("prior_continuation_object",cont["source_sha256"]==source_pin["sha256"] and cont["object_sha256"]==object_pin["sha256"] and cont["object_bytes"]==object_pin["bytes"] and cont["audit_sha256"]==old_audit_pin["sha256"])
 for label,record in [(s,orig["stages"][i]) for i,s in enumerate(["compile","replay","audit"])]:
  check("original_receipt_"+label,J("original_"+label+"_record")==record)
  check("original_log_"+label,pin(raw["original_"+label+"_log"])["sha256"]==record["log_sha256"])
 check("prior_continuation_receipt",J("prior_continuation_audit_record")==cont["stages"][2])
 check("prior_continuation_log",pin(raw["prior_continuation_audit_log"])["sha256"]==cont["stages"][2]["log_sha256"])
 check("two_failure_logs_empty",raw["original_audit_log"]==raw["prior_continuation_audit_log"]==b"")
 for installed,original in [("new_installed_audit","repaired_audit"),("new_installed_metadata","metadata"),("new_installed_original_result","original_result"),("new_dependency_reuse","original_dependency_reuse")]:
  check("installed_copy_"+installed,raw[installed]==raw[original])
 check("historical_metadata_preserved",meta["source"]==source_pin and meta["audit"]==old_audit_pin)
 check("metadata_full1",meta["full_endpoint_count"]==1 and len(meta["endpoints"])==1)
 ep=meta["endpoints"][0]
 check("metadata_full32",ep["fully_qualified_name"]==ENDPOINT and ep["argument_count"]==32 and ep["argument_names"]==EXPECTED_ARGS)
 header="theorem "+ep["name"]+ep["source_type"]
 check("complete_source_header",header in T("source"),pin(header.encode()))
 check("complete_literal_example",ep["complete_audit_example"] in T("original_audit"))
 old_head,old_tail=T("original_audit").rsplit(" := by\n",1);new_head,new_tail=T("repaired_audit").rsplit(" := by\n",1)
 old_proof,old_suffix=old_tail.split("\n#print axioms ",1);new_proof,new_suffix=new_tail.split("\n#print axioms ",1)
 check("complete_full32_statement_unchanged",old_head==new_head and "example"+ep["expanded_type"] in new_head,pin(new_head.encode()))
 check("same_axiom_target_suffix",old_suffix==new_suffix and old_suffix.strip()==ENDPOINT,pin(new_suffix.encode()))
 check("repair_inverse_exact",T("repaired_audit").replace(new_proof,old_proof,1)==T("original_audit"))
 check("repair_schema_and_zero_contract_changes",repair["schema"]=="p196-full32-audit-proof-only-normalization-v1" and repair["statement_changes"]==repair["source_changes"]==repair["object_changes"]==0)
 check("repair_full32",repair["argument_count"]==32 and repair["full_endpoint_count"]==1 and repair["whole_inverse_exact"] is True)
 check("repair_proof_bindings",old_proof==repair["original_proof"] and new_proof==repair["repaired_proof"])
 check("repair_60_definitions",len(repair["definition_names"])==60 and repair["definition_names"]==[x["qualified"] for x in repair["definition_sources"]])
 check("prior_60_definition_authority",prior["definition_count"]==60 and prior["definition_provider_count"]==16 and prior["definition_bindings"]==repair["definition_sources"])
 check("proof_only_simpa",new_proof=="  simpa only [\n    "+",\n    ".join(repair["definition_names"])+"] using\n    ("+old_proof.removeprefix("  exact ").strip()+")\n")
 check("source_local_autoimplicit", "set_option autoImplicit false" in T("source"))
 check("all_frozen_record_source_pins",all(s["source_sha256"]==source_pin["sha256"] for s in orig["stages"]+cont["stages"]))
 check("all_frozen_record_objects",all(s["object_sha256"]==object_pin["sha256"] and s["object_bytes"]==object_pin["bytes"] for s in orig["stages"]+cont["stages"]))
 check("actual_old_copy_receipt",reuse["old_native"]==0 and len(reuse["files"])==59)
 actual=data["actual_dependencies"];expected={x["path"]:x for x in old["dependencies"]}
 check("actual_copied_paths",len(actual)==59 and {x["path"] for x in actual}==set(expected)==set(reuse["files"]))
 source_imports={}
 for d in actual:
  name=d["path"];r=reuse["files"][name];e=expected[name]
  check("copied_identity_"+name,d["observed"]==projected(e) and d["observed"]["bytes"]==r["bytes"] and d["observed"]["sha256"]==r["sha256"])
  check("copied_locations_"+name,d["local_path"]==r["destination"] and d["original_local_path"]==r["source"]==e["original_local_path"])
  if d["original_observed"] is not None:check("retained_original_identity_"+name,d["original_observed"]==d["observed"])
  if name.endswith(".lean"):source_imports[name[:-5].replace("/",".")]=d["literal_imports"]
 check("source_object_trace_counts",sum(x["path"].endswith(".lean") for x in actual)==29 and sum(x["path"].endswith(".olean") for x in actual)==29 and sum(x["path"].endswith(".trace") for x in actual)==1)
 source_imports[MODULE]=re.findall(r"^import +(.+)$",T("source"),re.M)
 check("same_30_module_import_graph",source_imports==prior["import_graph"])
 check("closed_runtime_imports",all(q in source_imports or q=="Std" for ds in source_imports.values() for q in ds))
 target=MODULE.replace(".","/")
 check("actual_work_inventory",data["actual_work_inventory"]==sorted(list(expected)+[target+".lean",target+".olean"]))
 control=J("runtime_control");rr=J("runtime_receipt");rm=data["actual_runtime_manifest"]
 check("runtime_receipt_pin",files["runtime_receipt"]["sha256"]==control["runtime"]["export_receipt_sha256"])
 check("runtime_manifest_pin",rm["observed"]["sha256"]==rr["manifest_sha256"]==control["runtime"]["manifest_sha256"])
 check("runtime_toolchain_and_checker",rr["toolchain"]==rm["projection"]["toolchain"]==control["toolchain"]=="leanprover/lean4:v4.19.0" and rr["checker_commit"]==rm["projection"]["checker_commit"]==control["checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f")
 check("runtime_export_zero_proof_credit",rr["status"]=="PASS_TOOL_EXPORT" and rr["p196_compilations"]==rr["p196_replays"]==rr["proof_acceptance_credit"]==0)
 for k,runtime_key in [("compiler","lean_sha256"),("checker","checker_sha256")]:
  observed=data["actual_runtime_binaries"][k]
  check("actual_runtime_"+k,observed["local_path"]==old[k] and observed["sha256"]==rr[runtime_key]==rm["projection"][runtime_key]==control["runtime"][runtime_key],projected(observed))
 work=old["output"]+"/work"
 check("target_paths",a["source"]["local_path"]==work+"/"+target+".lean" and a["object"]["local_path"]==work+"/"+target+".olean")
 check("original_compile_command",orig["stages"][0]["command"]==[old["compiler"],"-DwarningAsError=true","-j1","-o",a["object"]["local_path"],a["source"]["local_path"]])
 check("official_replay_command",orig["stages"][1]["command"]==[old["checker"],MODULE])
 check("same_object_replay_input",orig["stages"][1]["input_object_sha256"]==object_pin["sha256"])
 for i,s in enumerate(orig["stages"]+cont["stages"][2:]):
  check("retained_stage_environment_"+str(i),s["cwd"]==s["LEAN_PATH"]==work and s["LEAN_NUM_THREADS"]=="1" and s["limits"]==LIMITS and s["dependency_reuse_sha256"]==files["original_dependency_reuse"]["sha256"] and s["audit_source_sha256"]==old_audit_pin["sha256"])
 placement=J("new_placement")
 check("actual_cpu_placement",placement==dict(cpu_affinity=[a["cpu"]],one_cpu=True,limits=LIMITS) and a["cpu"]==1)
 if prepare:return dict(schema="p196-seven-eleven-repaired-audit-original-preparation-v1",status="PREPARED_STATIC_CHECKS_ONLY_WAITING_FOR_ACTUAL_RESULT",input=input_pin,program=program_pin,checks=checks,check_count=len(checks),new_native_processes=0,acceptance_credit=0)
 result=J("current_result");audit_record=J("new_audit_record")
 check("completed_result_schema",result["schema"]=="p196-same-object-original-audit-proof-repair-v1")
 check("completed_result_pass",result["status"]=="PASS_COMPOSED_ORIGINAL_AUDIT_PROOF_REPAIR_PENDING_INDEPENDENT_ADMISSION" and result["error"] is None)
 check("new_audit_only_counts",result["new_native_processes"]==1 and result["new_compilations"]==result["new_replays"]==result["old_native"]==0 and result["original_prior_native_processes"]==4 and result["acceptance_credit"]==0)
 check("completed_module_identity",result["module"]==MODULE and result["source_commit"]==orig["source_commit"] and result["continuation_activation_blob"]==files["current_activation"]["git_blob"])
 check("completed_actual_pins",result["source_sha256"]==source_pin["sha256"] and result["object_sha256"]==object_pin["sha256"] and result["object_bytes"]==object_pin["bytes"] and result["audit_sha256"]==audit_pin["sha256"])
 check("completed_full1_32",result["full_endpoints"]==1)
 check("completed_original_prefix_exact",result["stages"][:2]==orig["stages"][:2] and result["stages"]==orig["stages"][:2]+[audit_record])
 check("completed_prior_failures_retained",result["prior_failed_audit"]==orig["stages"][2] and result["prior_failed_continuation"]==a["prior_failed_continuation"])
 check("completed_original_and_repair_descriptors",result["original_result"]==a["original_result"] and result["audit_repair"]==a["repair"])
 check("actual_new_audit_pass",audit_record["stage"]=="audit" and audit_record["status"]=="PASS" and audit_record["exit_code"]==0 and audit_record["seconds"]>=0)
 check("actual_audit_command",audit_record["command"]==[old["compiler"],"-DwarningAsError=true","-j1",a["output"]+"/ImportedAudit.lean"])
 check("actual_audit_environment",audit_record["cwd"]==audit_record["LEAN_PATH"]==work and audit_record["LEAN_NUM_THREADS"]=="1" and audit_record["limits"]==LIMITS)
 check("actual_audit_source_and_object",audit_record["source_sha256"]==source_pin["sha256"] and audit_record["audit_source_sha256"]==audit_pin["sha256"] and audit_record["input_object_sha256"]==audit_record["object_sha256"]==object_pin["sha256"] and audit_record["object_bytes"]==object_pin["bytes"])
 check("actual_audit_copy_receipt",audit_record["dependency_reuse_sha256"]==files["original_dependency_reuse"]["sha256"]==files["new_dependency_reuse"]["sha256"])
 check("actual_complete_audit_log",pin(raw["new_audit_log"])["sha256"]==audit_record["log_sha256"])
 log=T("new_audit_log")
 parsed=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",log)
 check("one_full_name_axiom_output",len(parsed)==1 and parsed[0][0]==ENDPOINT)
 axioms=[x.strip() for x in parsed[0][1].split(",") if x.strip()]
 check("standard_axioms_only",set(axioms)=={"propext","Classical.choice","Quot.sound"} and len(axioms)==3 and result["axioms"]=={ENDPOINT:axioms})
 check("no_failed_audit_diagnostic",not any(s in log for s in ["sorryAx","error:","warning:","unknown constant","declaration uses"]))
 check("source_local_option_vs_argv","-DautoImplicit=false" not in audit_record["command"] and "set_option autoImplicit false" in T("source"))
 findings=[
  "The 806-check/24-negative/18-finding source/control authority is reused byte-exact. No theorem reproof or repeated controller audit was performed.",
  "The original aggregate remains FAILED: its compile 和 official replay passed, followed by the original 1200.1718905340003-second timeout.",
  "The later unchanged audit remains FAIL with exit -9 after 1088.4752718460004 seconds. Both failed audit logs remain empty; no cause is inferred.",
  "The only new native event is the repaired full32 audit. Its complete original receipt/log reports PASS; compilation 和 replay were not repeated.",
  "The target source 和 full original object are unchanged. The original official replay input, every retained stage object hash 和 the new audit input/output agree with the complete object bytes.",
  "The complete 32-argument statement 和 axiom-query suffix are byte-identical to the original. Only the audit proof explicitly unfolds the 60 previously reviewed definitions.",
  "Historical ENDPOINTS retains the original audit pin. The new audit is separately bound by REPAIR, ACTIVATION 和 its actual stage receipt.",
  "The exact 29-source/29-object/Foundation-trace closure was read 和 hash-checked locally. Retained original source locations were also compared when available. Old native count is zero.",
  "The actual copied source import graph matches the prior 30-module authority exactly, with only Std supplied by the pinned runtime.",
  "The actual compiler, official checker 和 runtime-manifest bytes were read 和 hashed. Their pins match the original control/export receipt; runtime binaries were not executed by the reviewer.",
  "Resource limits remain 8 GiB, 1200 CPU seconds, 1200 wall seconds, -j1, LEAN_NUM_THREADS=1, warning-as-error 和 the exact one-CPU placement.",
  "autoImplicit=false is a source-local option. The actual argv is preserved literally without claiming an extra -DautoImplicit=false argument.",
  "The fully qualified endpoint printed exactly propext, Classical.choice 和 Quot.sound. No sorryAx, warning or error diagnostic appears in the successful audit log.",
  "All source witnesses, selected-equality arms 和 complete inherited conclusions remain in the unchanged full32 literal contract.",
  "The executable reviewer consumes frozen data only. No Lean/checker process, provider-original acquisition or ref action was performed.",
  "This independent evidence verdict supplies a composed original admission candidate; Root retains final admission authority."
 ]
 return dict(schema="p196-independent-seven-eleven-repaired-audit-original-review-v1",status="PASS_COMPOSED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL32_REPAIRED_AUDIT_PENDING_ROOT_ADMISSION",input=input_pin,program=program_pin,module=MODULE,prior_source_control_review=projected(files["prior_review"]),source=source_pin,object=object_pin,original_audit=old_audit_pin,repaired_audit=audit_pin,full_endpoint_count=1,argument_count=32,full_endpoint_table=[dict(fully_qualified_name=ENDPOINT,argument_count=32,argument_names=EXPECTED_ARGS,complete_public_header=header,complete_literal_audit=T("repaired_audit"),unchanged_statement=pin(new_head.encode()),unchanged_axiom_suffix=pin(new_suffix.encode()),axioms=axioms)],composed_successful_stages=result["stages"],preserved_failures=[dict(result=projected(files["original_result"]),stage=orig["stages"][2],log=projected(files["original_audit_log"]),cause="TIMEOUT_RECEIPT_ONLY"),dict(result=projected(files["prior_continuation_result"]),stage=cont["stages"][2],log=projected(files["prior_continuation_audit_log"]),cause="UNKNOWN_NO_LOCATION_OR_DIAGNOSTIC")],original_new_native=1,original_new_compilations=0,original_new_replays=0,old_native=0,cumulative_recorded_native_events=5,old_module_count=29,old_copy_file_count=59,closure=30,actual_dependency_observations=actual,actual_runtime_binaries=data["actual_runtime_binaries"],actual_runtime_manifest=data["actual_runtime_manifest"],raw_evidence_inventory=files,checks=checks,check_count=len(checks),findings=findings,finding_count=len(findings),reviewer_native_executions=0,provider_original_acquisitions=0,ref_actions=0,acceptance_credit=0)
def main():
 ap=argparse.ArgumentParser();ap.add_argument("inputs");ap.add_argument("--prepare-only",action="store_true");v=ap.parse_args()
 b=pathlib.Path(v.inputs).read_bytes();data=json.loads(b);program=pathlib.Path(__file__).read_bytes()
 out=review(data,pin(b),pin(program),v.prepare_only)
 sys.stdout.write(json.dumps(out,ensure_ascii=False,indent=2)+"\n")
if __name__=="__main__":main()
