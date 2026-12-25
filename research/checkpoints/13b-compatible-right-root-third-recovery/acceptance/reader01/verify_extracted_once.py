import json,hashlib,os
from pathlib import Path
R=Path("/workspace/scratch/13b237540e65/p196_cap_right_third_intake");O=R/"original"
def digest(b): return hashlib.sha256(b).hexdigest()
def raw(p): return p.read_bytes()
def read(p): return json.loads(raw(p))
def canon(x): return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(",",":"))+"\n"
def new(p,x):
 t=canon(x);b=t.encode()
 with open(p,"xb") as f: f.write(b);f.flush();os.fsync(f.fileno())
 return {"path":p.name,"sha256":digest(b),"bytes":len(b)}
expect=read(R/"EXPECTED_BINDINGS.json");inp=read(O/"inputs.json")
inv=read(R/"MEMBER_INVENTORY.json");mem={x["path"]:x for x in inv["files"] if not x["directory"]}
report=read(O/"verification.json");wrapper=read(O/"wrapper_receipt.json");check=read(O/"input_check.json");launch=read(O/"PUBLISHER_LAUNCH_INTENT.json")
assert inp==read(R/"EXPECTED_INPUT.json")
assert mem["inputs.json"]["sha256"]==expect["inputs_sha256"]==launch["inputs_sha256"]
assert report["source_commit"]==expect["head"]==check["head"]
assert report["base"]==inp["base"]==check["base"]
assert report["status"]=="passed" and report["errors"]==[]
assert wrapper["status"]=="PASS" and wrapper["exit_code"]==0 and wrapper==read(R/"CLOUD_WRAPPER.json")
assert mem["verification.json"]["sha256"]==wrapper["official_report_sha256"]
assert mem["verification.log"]["sha256"]==wrapper["log_sha256"]
assert check["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION" and check["module_count"]==182
assert check["policy_sha256"]==inp["unchanged_policy_sha256"]
assert wrapper["official_verifier_sha256"]==inp["unchanged_policy_sha256"]["tools/verify.py"]==report["verification_script_sha256"]
assert report["verification_support_sha256"]["lean_source.py"]==inp["unchanged_policy_sha256"]["tools/lean_source.py"]
assert all(x["exact"] for x in expect["policy_registry_git_checks"])
assert len(inp["source_closure"])==182
assert set(x for x in mem if x.startswith("source/"))=={"source/"+v["path"] for v in inp["source_closure"].values()}
sources={}
for mod,v in inp["source_closure"].items():
 m=mem["source/"+v["path"]]
 assert m["sha256"]==v["sha256"]==report["source_modules_sha256"][mod]==check["modules"][mod]["sha256"],mod
 sources[mod]={"path":v["path"],"sha256":m["sha256"],"bytes":m["bytes"],"artifact_member":"source/"+v["path"],"original_report_match":True,"original_input_check_match":True}
top_files={};prefix="research/checkpoints/13b-compatible-right-root-third-recovery/"
for p,pin in inp["file_sha256"].items():
 local=p[len(prefix):] if p.startswith(prefix) else None
 if local in mem:
  assert mem[local]["sha256"]==pin,p
  top_files[local]=pin
assert mem["run_verification.py"]["sha256"]==inp["runner_unchanged_sha256"]
assert mem["WORKFLOW.pending.yml"]["sha256"]==inp["workflow_installation"]["pending_sha256"]
assert sorted(report["requested_build_modules"])==sorted(inp["target_modules"])
for ph in ["rules","build","kernel_replay","axioms"]: assert report["phases"][ph]["status"]=="passed",ph
kr=report["phases"]["kernel_replay"]
assert kr["requested_replay_count"]==kr["module_count"]==2 and kr["accepted_unchanged_count"]==0 and kr["incomplete_count"]==0 and kr["errors"]==[]
assert report["phases"]["axioms"]["endpoint_entries_checked"]==4
log=raw(O/"verification.log").decode();assert "ALL CHECKS PASSED" in log and "sorryAx" not in log
objects={}
for mod,v in wrapper["objects"].items():
 member="objects/"+mod.replace(".","/")+".olean";m=mem[member]
 assert v["object_exists"] and v["source_sha256"]==sources[mod]["sha256"]
 assert m["sha256"]==v["object_sha256"] and m["bytes"]==v["object_bytes"]
 assert mod in kr["accepted_module_keys"]
 objects[mod]={**v,"artifact_member":member,"fresh_official_replay_key":kr["accepted_module_keys"][mod]}
parent=read(R/"THIRD_PARENT_MANIFEST.json");third="P196.N228ClosingTail.RootSuffixThird"
assert objects[third]["source_sha256"]==parent["source_sha256"] and objects[third]["object_sha256"]==parent["object_sha256"] and objects[third]["object_bytes"]==parent["object_bytes"] and objects[third]["fresh_official_replay_key"]==parent["replay_key"]
registries={};audits={};allowed={"propext","Classical.choice","Quot.sound"}
for name in ["OriginalRootThirdLast","NeutralNineCompatibleRightRootThird"]:
 p=R/"actual_git"/"lean"/"registry.d"/(name+".json");registry=read(p)[name];pin=inp["file_sha256"]["lean/registry.d/"+name+".json"]
 assert digest(raw(p))==pin
 actual=report["endpoint_audits"][name]
 assert set(actual["requested"])==set(registry["endpoints"])==set(actual["observed_axioms"])
 rows=[]
 for ep in registry["endpoints"]:
  ax=actual["observed_axioms"][ep];assert set(ax)==allowed and len(ax)==3
  rows.append({"endpoint":ep,"module":registry["endpoint_modules"][ep],"axioms":ax,"visible_in_original_gate_log":("'"+ep+"' depends on axioms:") in log,"original_report":True})
 audits[name]=rows;registries[name]={"path":"lean/registry.d/"+name+".json","sha256":pin,"endpoint_count":len(rows),"bytes_origin":"Exact actual source head, not an invented ZIP member"}
assert sum(map(len,audits.values()))==4
job=raw(R/"ORIGINAL_JOB_LOG.txt");job_expected="eafeacaaed669a6a0baf9f6e8181ccb2037b8670c29fe0385ddca6bc6f2b5d61"
if digest(job)!=job_expected:
 assert job.endswith(b"\n") and digest(job[:-1])==job_expected
 (R/"ORIGINAL_JOB_LOG.txt").write_bytes(job[:-1]);job=job[:-1]
assert digest(job)==job_expected
maint=[s for s in job.decode().splitlines() if "can't open file" in s and "audit_checkpoints.py" in s];assert len(maint)==1
steps=read(R/"ORIGINAL_JOB_STEPS.json")["steps"]
assert next(x for x in steps if x["number"]==5)["conclusion"]=="success"
assert next(x for x in steps if x["number"]==7)["conclusion"]=="success"
assert next(x for x in steps if x["number"]==8)["conclusion"]=="failure"
assert all(next(x for x in steps if x["number"]==n)["conclusion"]=="success" for n in [9,10])
common={"run_id":expect["run_id"],"job_id":expect["job_id"],"accepted_source_commit":expect["head"],"artifact_id":expect["artifact_id"]}

bindings={"schema":"p196-original-source-byte-bindings-v1",**common,"source_closure_count":182,"source_closure":sources,"objects":objects,"registries":registries,"policy_registry_git_checks":expect["policy_registry_git_checks"],"original_report_scope":{"selected_verified_sources":182,"report_all_repository_source_count":len(report["source_modules_sha256"]),"unselected_report_sources_not_independently_intaken":True},"input_sha256":mem["inputs.json"]["sha256"]}
bp=new(R/"SOURCE_BINDINGS.json",bindings)
intake={"schema":"p196-right-third-actual-byte-intake-v1","status":"PASS_ACTUAL_ORIGINAL_BYTES",**common,"original_artifact":{"file_id":"file_000000000bfc91f5ba10d7dc6c74a916","file_name":"P196_CompatibleRightRootThird_Original_51733177748.zip","sha256":inv["zip_sha256"],"bytes":inv["zip_bytes"]},"member_count":len(mem),"member_inventory_sha256":digest(raw(R/"MEMBER_INVENTORY.json")),"github_download_count":1,"member_pass_count":1,"all_member_hashes_computed":True,"all_selected_sources_byte_matched":182,"actual_objects_checked":objects,"fresh_official_replays":2,"actual_axiom_inventories":audits,"original_wrapper_sha256":mem["wrapper_receipt.json"]["sha256"],"original_report_sha256":mem["verification.json"]["sha256"],"original_gate_log_sha256":mem["verification.log"]["sha256"],"original_job_log_sha256":job_expected,"source_bindings_sha256":bp["sha256"],"top_level_input_payload_hashes":top_files,"protected_policy_match":True,"registry_bytes_recovered_from_actual_git_head":True,"local_staging_qualification":read(R/"STAGING_QUALIFICATION.json"),"later_maintenance_failure":{"actual_original_line":maint[0],"whole_workflow_pass":False,"official_gate_pass":True,"tooling_pass":True,"preservation_steps_pass":True},"source_functions_executed":0,"compiler_calls":0,"queries":0,"controls":0,"archive_repeated":False}
ip=new(R/"ACTUAL_BYTE_INTAKE.json",intake)
selected={k:report[k] for k in ["schema","status","mode","source_commit","base","toolchain","compiler_version","verification_script_sha256","verification_support_sha256","requested_build_modules","requested_audit_projects","phases","endpoint_audits","errors","allowed_axioms","registry_sha256","source_tree_sha256"]}
selected["source_modules_sha256"]={mod:report["source_modules_sha256"][mod] for mod in sources}
selected["original_report_sha256"]=mem["verification.json"]["sha256"];selected["original_report_bytes"]=mem["verification.json"]["bytes"]
selected["selected_copy_scope"]="182 selected source identities only; entire original report remains untouched in original ZIP and original/verification.json."
sp=new(R/"REPORT_SELECTED.json",selected)
manifest={"schema":"p196-compatible-right-root-third-actual-manifest-v1","status":"STRICT_KERNEL_PASS_ACTUAL_ORIGINAL_BYTE_INTAKE_COMPLETE_PENDING_INDEPENDENT_FINAL_PROMOTION",**common,"source_path":"lean/P196/NeutralNineCap/CompatibleRightRootThird.lean","source_sha256":objects["P196.NeutralNineCap.CompatibleRightRootThird"]["source_sha256"],"target_modules":objects,"source_closure_count":182,"unchanged_actual_accepted_parents":180,"restored_accepted_module_count":1,"new_target_count":1,"fresh_official_replays":2,"registered_endpoint_count":4,"new_endpoint_count":2,"restored_endpoint_count":2,"strict_seconds":wrapper["seconds"],"inputs_sha256":mem["inputs.json"]["sha256"],"actual_byte_intake":ip,"source_bindings":bp,"source_closure":sources,"original_report":{"sha256":mem["verification.json"]["sha256"],"bytes":mem["verification.json"]["bytes"],"selected_summary":sp},"official_phases":report["phases"],"axiom_inventories":audits,"registries":registries,"original_wrapper_sha256":mem["wrapper_receipt.json"]["sha256"],"original_gate_log_sha256":mem["verification.log"]["sha256"],"original_job_log_sha256":job_expected,"protected_policy_sha256":inp["unchanged_policy_sha256"],"runner_sha256":mem["run_verification.py"]["sha256"],"parent_third_acceptance":{"proof_sha256":expect["accepted_third_proof_sha256"],"source_sha256":parent["source_sha256"],"object_sha256":parent["object_sha256"],"replay_key":parent["replay_key"],"same_source_object_replay_identity":True},"source_semantic_peer":inp["source_review"],"prelaunch_peer":{"sha256":"f4ea050da6b69f5df4818869bc2d65d57fd450b57601a126dc3b82c06d19ac88"},"final_upstream_peer":{"commit":launch["final_input_peer_commit"],"sha256":launch["final_input_peer_sha256"]},"scope":expect["semantic_scope"],"whole_workflow_pass":False,"later_maintenance_failure":intake["later_maintenance_failure"],"historical_native_attempt_label":wrapper["native_attempt_status"],"historical_label_scope":"Prepared label copied unchanged by official runner; actual PASS, original objects and replays determine the observed outcome.","new_query":False,"runtime_application":False,"P196_verdict":"UNRESOLVED"}
mp=new(R/"FINAL_MANIFEST.json",manifest)
result={"status":"PASS_ACTUAL_ORIGINAL_BYTES","manifest":mp,"intake":ip,"source_bindings":bp,"selected_report":sp,"members":len(mem),"sources":len(sources),"objects":len(objects),"fresh_replays":2,"inventories":4,"inventory_log_visible":sum(x["visible_in_original_gate_log"] for rows in audits.values() for x in rows),"native_directory":str(R),"source_functions_executed":0,"compiler_calls":0,"queries":0}
new(R/"INTAKE_VALIDATION_COMPLETE.json",result)
print(canon(result),end="")
