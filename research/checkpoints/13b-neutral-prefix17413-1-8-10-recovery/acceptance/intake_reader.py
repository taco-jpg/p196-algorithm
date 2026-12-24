from pathlib import Path
import hashlib,json,zipfile,re
r=Path("/tmp/p196_publication_opening1810_accepted");a=r/"artifact";e=r/"original_evidence"
h=lambda b:hashlib.sha256(b).hexdigest()
read=lambda p:json.loads(p.read_text())
def save(p,x):p.write_text(json.dumps(x,ensure_ascii=False,indent=2)+"\n")
expected=read(e/"expected.json");spec=read(a/"inputs.json");wrap=read(a/"wrapper_receipt.json");rep=read(a/"verification.json");ic=read(a/"input_check.json")
zpath=r/"P196_Neutral_Opening17413_1_8_10_Original_51678375010.zip"
assert zpath.stat().st_size==expected["artifact_bytes"] and h(zpath.read_bytes())==expected["artifact_sha256"]
inventory={}
with zipfile.ZipFile(zpath) as z:
 assert len(z.namelist())==len(set(z.namelist()))==151
 for name in z.namelist():
  data=z.read(name);assert (a/name).read_bytes()==data,name
  inventory[name]={"sha256":h(data),"bytes":len(data)}
save(r/"ACTUAL_MEMBER_CHECKS.json",inventory)
for name,key in [("prelaunch_peer.json","prelaunch_peer_sha256"),("semantic_peer.json","semantic_peer_sha256"),("registry.json","registry_sha256")]:
 assert h((e/name).read_bytes())==expected[key]
assert h((a/"inputs.json").read_bytes())==expected["inputs_sha256"]
assert ic["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION"
assert ic["base"]==spec["base"]==rep["base"]==expected["base"]
assert ic["head"]==rep["source_commit"]==expected["head"]
assert ic["modules"]==spec["source_closure"] and ic["module_count"]==121
assert ic["policy_sha256"]==spec["unchanged_policy_sha256"]==expected["unchanged_policy_sha256"]
assert len(spec["source_closure"])==121
assert {p for p in inventory if p.startswith("source/") and p.endswith(".lean")}=={"source/"+x["path"] for x in spec["source_closure"].values()}
for module,pin in spec["source_closure"].items():
 assert inventory["source/"+pin["path"]]["sha256"]==pin["sha256"],module
 assert rep["source_modules_sha256"][module]==pin["sha256"],module
for name in inventory:
 key="research/checkpoints/13b-neutral-prefix17413-1-8-10-recovery/"+name
 if key in spec["file_sha256"]:assert inventory[name]["sha256"]==spec["file_sha256"][key],name
assert inventory["run_verification.py"]["sha256"]=="e3255cb054c6f8bda4619ef000291220aee969b604cc7f58b9779dd4f7ca40fa"
assert wrap["status"]=="PASS" and wrap["exit_code"]==0
assert wrap["official_report_sha256"]==inventory["verification.json"]["sha256"]
assert wrap["log_sha256"]==inventory["verification.log"]["sha256"]
assert wrap["official_verifier_sha256"]==rep["verification_script_sha256"]==expected["unchanged_policy_sha256"]["tools/verify.py"]
assert rep["verification_support_sha256"]["lean_source.py"]==expected["unchanged_policy_sha256"]["tools/lean_source.py"]
assert rep["toolchain"]=="leanprover/lean4:v4.19.0" and rep["compiler_version"].startswith("Lean (version 4.19.0,")
assert wrap["virtual_memory_limit_bytes"]==8589934592 and wrap["per_process_cpu_limit_seconds"]==1200 and wrap["per_native_process_wall_limit_seconds"]==1210 and wrap["whole_gate_wall_limit_seconds"]==19500 and len(wrap["cpu_affinity"])==1
assert wrap["command"][2:4]==["--changed",spec["base"]]
assert rep["status"]=="passed" and rep["errors"]==[]
assert set(rep["phases"])=={"rules","build","kernel_replay","axioms"}
assert all(p["status"]=="passed" and not p.get("errors") for p in rep["phases"].values())
targets=spec["target_modules"];assert len(targets)==15
assert set(rep["requested_build_modules"])==set(targets)==set(wrap["objects"])
assert {p for p in inventory if p.endswith(".olean")}=={"objects/"+m.replace(".","/")+".olean" for m in targets}
assert rep["phases"]["build"]["returncode"]==0 and rep["phases"]["build"]["selected_module_count"]==15
kr=rep["phases"]["kernel_replay"]
assert kr["requested_replay_count"]==kr["module_count"]==15 and kr["accepted_unchanged_count"]==kr["incomplete_count"]==0
assert set(kr["accepted_module_keys"])==set(targets)
pairs={}
for module,record in wrap["objects"].items():
 name="objects/"+module.replace(".","/")+".olean"
 assert record["object_exists"] and record["object_bytes"]>0
 assert inventory[name]["sha256"]==record["object_sha256"] and inventory[name]["bytes"]==record["object_bytes"]
 assert record["source_sha256"]==spec["source_closure"][module]["sha256"]
 pairs[module]={**record,"replay_key":kr["accepted_module_keys"][module],"header_hex":(a/name).read_bytes()[:16].hex()}
reg=read(e/"registry.json");project="NeutralNineLeftOpening17413OneEightTen"
assert list(reg)==[project] and set(reg[project]["modules"])==set(targets) and rep["requested_audit_projects"]==[project]
aud=rep["endpoint_audits"][project]
assert set(aud["requested"])==set(reg[project]["endpoints"])==set(aud["observed_axioms"]) and len(aud["requested"])==47
assert rep["phases"]["axioms"]["endpoint_entries_checked"]==47
allowed={"propext","Classical.choice","Quot.sound"}
assert set(rep["allowed_axioms"])==allowed and all(set(v)<=allowed for v in aud["observed_axioms"].values())
for endpoint in expected["new_endpoints"]:assert aud["observed_axioms"][endpoint]==["propext","Quot.sound"]
for module,source_hash in expected["new_sources"].items():assert pairs[module]["source_sha256"]==source_hash
raw=(e/"job.log").read_text();clean="\n".join(re.sub(r"^\ufeff?\d{4}-\d\d-\d\dT\S+Z ","",line) for line in raw.split("\n"))
dec=json.JSONDecoder();seen=[]
for m in re.finditer(r"\{",clean):
 try:obj,_=dec.raw_decode(clean[m.start():])
 except json.JSONDecodeError:continue
 if isinstance(obj,dict) and obj.get("official_report_sha256")==wrap["official_report_sha256"] and "objects" in obj:seen.append(obj)
assert len(seen)==1 and seen[0]==wrap
assert (a/"verification.log").read_text() in clean
assert "tools/audit_checkpoints.py': [Errno 2] No such file or directory" in raw
job=expected["jobs"][0];assert job["id"]==expected["job_id"] and job["status"]=="completed" and job["conclusion"]=="failure"
steps={x["name"]:x for x in job["steps"]}
for name in ["Verify exact inputs with unchanged official contribution gate","Run repository tooling regression tests","Preserve exact source, successful or incomplete gate evidence","Preserve authentic build and replay progress"]:
 assert steps[name]["conclusion"]=="success"
assert steps["Run unchanged repository maintenance checks"]["conclusion"]=="failure"
reuse=read(a/"REUSE_INTAKE.json");assert len(reuse["recovered_accepted_sources"])==13
assert set(reuse["new_mathematical_sources"])==set(expected["new_sources"])
assert spec["original174131_and10_selected_for_reverification"] is False
prior_bindings=[]
for entry in reuse["recovered_accepted_sources"]:
 module=entry["module"];actual=pairs[module]
 assert entry["source_sha256"]==actual["source_sha256"]
 if "official_object_identity" in entry:
  prior=entry["official_object_identity"];assert actual["object_sha256"]==prior["sha256"] and actual["object_bytes"]==prior["bytes"]
  assert actual["replay_key"]==entry["official_replay_key"]
  origin=entry["original_record_sha256"]
 else:
  prior=expected["prior_neutral_objects"][module]
  for key in ["source_sha256","object_sha256","object_bytes","replay_key"]:assert actual[key]==prior[key]
  origin=expected["prior_neutral_proof_sha256"]
 prior_bindings.append({"module":module,"source_sha256":actual["source_sha256"],"object_sha256":actual["object_sha256"],"replay_key":actual["replay_key"],"accepted_prior_record_sha256":origin,"unchanged_identity":True})
binding={"status":"PASS_ORIGINAL_JOB_AND_ARTIFACT_AGREE","raw_job_sha256":h((e/"job.log").read_bytes()),"wrapper_sha256":inventory["wrapper_receipt.json"]["sha256"],"original_console_wrapper_exact":True,"complete_original_verification_log_exact":True,"official_step":"success","later_maintenance":"missing tools/audit_checkpoints.py","whole_workflow":"failure"}
save(r/"ORIGINAL_JOB_BINDING.json",binding)
intake={"schema":"p196-neutral-opening1-8-10-actual-byte-intake-v1","status":"PASS_ACTUAL_BYTES_SOURCES_OBJECTS_REPLAY_AND_AXIOMS","artifact_sha256":expected["artifact_sha256"],"artifact_bytes":expected["artifact_bytes"],"members":151,"sources":121,"objects":15,"fresh_replays":15,"accepted_unchanged":0,"incomplete":0,"endpoint_inventories":47,"new_sources":expected["new_sources"],"new_endpoint_axioms":{p:aud["observed_axioms"][p] for p in expected["new_endpoints"]},"recovered_accepted_identities":prior_bindings,"original_job_binding_sha256":h((r/"ORIGINAL_JOB_BINDING.json").read_bytes()),"member_checks_sha256":h((r/"ACTUAL_MEMBER_CHECKS.json").read_bytes()),"reader":"Static original-artifact intake only; no compiler, checker, query or production model invoked.","copied_preparation_labels":"Original pending and no-new-compile labels are preserved historical preparation fields; actual report and wrapper determine this gate result.","original_thin_artifact_limit":reuse["thin_artifact_limit"]}
save(r/"ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-neutral-opening1-8-10-final-manifest-v1","status":"ACTUAL_OFFICIAL_MATH_GATE_AND_LOCAL_BYTE_INTAKE_PASS_PEER_PROMOTION_PENDING","head":expected["head"],"base":spec["base"],"run_id":expected["run_id"],"job_id":expected["job_id"],"seconds":wrap["seconds"],"artifact":{"id":expected["artifact_id"],"file_id":expected["artifact_file_id"],"sha256":expected["artifact_sha256"],"bytes":expected["artifact_bytes"],"members":151},"source_closure":spec["source_closure"],"source_closure_count":121,"new_mathematical_modules":list(expected["new_sources"]),"new_public_endpoints":expected["new_endpoints"],"recovered_accepted_modules":[x["module"] for x in reuse["recovered_accepted_sources"]],"recovered_accepted_identities":prior_bindings,"objects":pairs,"actual_byte_intake_sha256":h((r/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"verification":{"official_report_sha256":inventory["verification.json"]["sha256"],"official_log_sha256":inventory["verification.log"]["sha256"],"wrapper_sha256":inventory["wrapper_receipt.json"]["sha256"],"input_check_sha256":inventory["input_check.json"]["sha256"],"raw_job_sha256":binding["raw_job_sha256"],"original_job_binding_sha256":h((r/"ORIGINAL_JOB_BINDING.json").read_bytes()),"phases":rep["phases"],"observed_axioms":aud["observed_axioms"],"allowed_axioms":rep["allowed_axioms"],"toolchain":rep["toolchain"],"official_verifier_sha256":rep["verification_script_sha256"],"input_sha256":expected["inputs_sha256"],"registry_sha256":expected["registry_sha256"]},"prelaunch_peer_sha256":expected["prelaunch_peer_sha256"],"semantic_peer_sha256":expected["semantic_peer_sha256"],"scope":"Actual neutral LeftCaps228: each independent root0/76/152 excludes [17,4,13,8]++T, [17,4,13,1]++T, and [17,4,13,10]++T for arbitrary finite T. True lap carries, padded nines and full physical cap premise retained. No constant-width, fixed-C, fifth-cell or closing-border premise is added. Internal opening chains use10 or23 edges; no RIGHT or cap-existence theorem is asserted.","original_prerequisite_limit":reuse["thin_artifact_limit"],"later_workflow":{"status":"failure","reason":"Missing tools/audit_checkpoints.py after mathematical gate and tooling regressions passed.","gate_status_separate":True},"actions":{"new_exploratory_query":0,"intake_compiler":0,"intake_checker":0,"production_change":0},"P196_verdict":"UNRESOLVED"}
save(r/"FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":intake["status"],"manifest_sha256":h((r/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":h((r/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"seconds":wrap["seconds"],"members":151,"sources":121,"objects":15,"fresh_replays":15,"audits":47,"new_endpoints":expected["new_endpoints"],"old_identity_matches":len(prior_bindings)}))
