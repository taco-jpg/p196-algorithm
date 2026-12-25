import hashlib,json,pathlib,re,zipfile
ROOT=pathlib.Path("/tmp/p196_publication_compatible_pair_accepted04")
E=json.loads((ROOT/"EXPECTED.json").read_text())
def h(b): return hashlib.sha256(b).hexdigest()
def save(name,value):
 raw=(json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode()
 (ROOT/name).write_bytes(raw)
 return h(raw)
archive=ROOT/E["archive_name"]
rawzip=archive.read_bytes()
assert len(rawzip)==E["archive_bytes"] and h(rawzip)==E["archive_sha256"]
extracted=ROOT/"extracted"; extracted.mkdir(exist_ok=True)
members=[]; payload={}; seen=set()
with zipfile.ZipFile(archive) as z:
 infos=z.infolist(); assert len(infos)==E["member_count"]
 for info in infos:
  name=info.filename; p=pathlib.PurePosixPath(name)
  assert name not in seen and not p.is_absolute() and ".." not in p.parts and "\\" not in name
  seen.add(name); assert not info.is_dir() and info.file_size<=32*1024*1024
  raw=z.read(info); assert len(raw)==info.file_size
  out=extracted/name; out.parent.mkdir(parents=True,exist_ok=True); out.write_bytes(raw)
  assert out.read_bytes()==raw
  payload[name]=raw; members.append({"path":name,"bytes":len(raw),"sha256":h(raw),"extracted_sha256":h(out.read_bytes())})
assert sum(x["bytes"] for x in members)<128*1024*1024
report=json.loads(payload["verification.json"]); wrapper=json.loads(payload["wrapper_receipt.json"])
assert wrapper==E["wrapper"]
assert wrapper["status"]=="PASS" and wrapper["exit_code"]==0
assert wrapper["cpu_affinity"]==[0] and wrapper["virtual_memory_limit_bytes"]==8589934592
assert wrapper["per_process_cpu_limit_seconds"]==1200 and wrapper["per_native_process_wall_limit_seconds"]==1210 and wrapper["whole_gate_wall_limit_seconds"]==19500
assert h(payload["verification.json"])==E["report_sha256"]
assert h(payload["verification.log"])==E["gate_log_sha256"]
assert payload["verification.log"]==(ROOT/"original_gate_from_job.log").read_bytes()
assert h(payload["inputs.json"])==E["inputs_sha256"]
assert h(payload["CANDIDATE_MANIFEST.json"])==E["candidate_manifest_sha256"]
assert h(payload["check_inputs.py"])==E["helper_sha256"]
assert h(payload["WORKFLOW.pending.yml"])==E["workflow_sha256"]
assert h(payload["run_verification.py"])==E["runner_sha256"]
assert h((ROOT/"registry.json").read_bytes())==E["registry_sha256"]
actual_inputs=json.loads(payload["inputs.json"]); input_check=json.loads(payload["input_check.json"])
assert actual_inputs["source_closure"]==E["source_closure"]
assert actual_inputs["unchanged_policy_sha256"]==E["policy_sha256"]
assert input_check["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION"
assert input_check["head"]==E["source_commit"] and input_check["module_count"]==175
assert input_check["modules"]==E["source_closure"] and input_check["policy_sha256"]==E["policy_sha256"]
assert report["status"]=="passed" and report["errors"]==[]
assert report["source_commit"]==E["source_commit"] and report["base"]==E["base"] and report["mode"]=="changed"
assert report["verification_script_sha256"]==E["policy_sha256"]["tools/verify.py"]
assert report["verification_support_sha256"]["lean_source.py"]==E["policy_sha256"]["tools/lean_source.py"]
assert report["toolchain"]=="leanprover/lean4:v4.19.0"
assert set(report["phases"])=={"rules","build","kernel_replay","axioms"}
assert all(v["status"]=="passed" and not v.get("errors",[]) for v in report["phases"].values())
assert report["phases"]["build"]["returncode"]==0 and report["phases"]["build"]["selected_module_count"]==10
kr=report["phases"]["kernel_replay"]
assert kr["module_count"]==10 and kr["requested_replay_count"]==10 and kr["accepted_unchanged_count"]==0 and kr["incomplete_count"]==0 and kr["batch_size"]==1
assert set(report["requested_build_modules"])==set(E["target_modules"])
assert set(kr["accepted_module_keys"])==set(E["target_modules"])
assert all(re.fullmatch("[0-9a-f]{64}",v) for v in kr["accepted_module_keys"].values())
assert report["phases"]["axioms"]["endpoint_entries_checked"]==4
audit=report["endpoint_audits"]["NeutralNineCompatiblePair17413"]
assert set(audit["requested"])==set(E["expected_endpoints"])
assert set(audit["observed_axioms"])==set(E["expected_endpoints"])
assert all(audit["observed_axioms"][k]==E["expected_axioms"] for k in E["expected_endpoints"])
source_checks=[]
for module,pin in E["source_closure"].items():
 path="source/"+pin["path"]; raw=payload[path]
 assert h(raw)==pin["sha256"] and report["source_modules_sha256"][module]==pin["sha256"]
 source_checks.append({"module":module,"path":path,"bytes":len(raw),"sha256":h(raw),"report_match":True})
assert len(source_checks)==175
assert len([p for p in payload if p.startswith("source/")])==175
target_source=payload["source/"+E["source_closure"][E["target_module"]]["path"]]
assert target_source==(ROOT/"AcceptedSource.lean.txt").read_bytes()
objects=[]
for module,pin in wrapper["objects"].items():
 path="objects/"+module.replace(".","/")+".olean"; raw=payload[path]
 assert pin["object_exists"] and len(raw)>0 and len(raw)==pin["object_bytes"] and h(raw)==pin["object_sha256"]
 assert pin["source_sha256"]==E["source_closure"][module]["sha256"]
 objects.append({"module":module,"path":path,"bytes":len(raw),"sha256":h(raw),"header_hex":raw[:16].hex(),"source_sha256":pin["source_sha256"],"fresh_replay_key":kr["accepted_module_keys"][module]})
assert len(objects)==10 and len([p for p in payload if p.startswith("objects/")])==10
assert set(x["module"] for x in objects)==set(E["target_modules"])
job=(ROOT/"original_job.log").read_bytes(); assert h(job)==E["original_job_sha256"]
job_text=job.decode()
maintenance=[x for x in job_text.splitlines() if "audit_checkpoints.py" in x and "can't open file" in x]
assert maintenance
inventories={}
log=payload["verification.log"].decode()
for ep in E["expected_endpoints"]:
 pattern="'"+re.escape(ep)+r"' depends on axioms: \[([^\]]*)\]"
 match=re.search(pattern,log,re.S); assert match
 values=[x.strip() for x in match.group(1).split(",")]
 assert values==E["expected_axioms"]
 inventories[ep]=values
member_sha=save("MEMBER_HASHES.json",{"schema":"p196-original-artifact-member-intake-v1","artifact_sha256":E["archive_sha256"],"member_count":len(members),"members":members})
sources_sha=save("SELECTED_SOURCE_PINS.json",{"source_commit":E["source_commit"],"source_count":175,"sources":source_checks})
projection={"status":report["status"],"source_commit":report["source_commit"],"source_tree_sha256":report["source_tree_sha256"],"base":report["base"],"compiler_version":report["compiler_version"],"toolchain":report["toolchain"],"verification_script_sha256":report["verification_script_sha256"],"verification_support_sha256":report["verification_support_sha256"],"phases":report["phases"],"requested_build_modules":report["requested_build_modules"],"requested_audit_projects":report["requested_audit_projects"],"endpoint_audits":report["endpoint_audits"],"selected_source_modules_sha256":{k:report["source_modules_sha256"][k] for k in E["source_closure"]},"full_original_report_sha256":E["report_sha256"],"full_original_report_bytes":len(payload["verification.json"]),"projection_scope":"Only selected 175-source closure and original verification fields; complete unchanged original report retained in the archive."}
projection_sha=save("SELECTED_ORIGINAL_REPORT.json",projection)
intake={"schema":"p196-original-artifact-byte-intake-v1","status":"PASS_ACTUAL_ORIGINAL_BYTES","artifact_id":E["artifact_id"],"run_id":E["run_id"],"job_id":E["job_id"],"source_commit":E["source_commit"],"archive_path":str(archive),"archive_sha256":E["archive_sha256"],"archive_bytes":len(rawzip),"member_count":len(members),"all_original_and_extracted_bytes_match":True,"member_hashes_sha256":member_sha,"source_count":175,"source_pins_sha256":sources_sha,"target_object_count":10,"objects":objects,"official_fresh_replays":10,"audited_endpoints":4,"original_log_inventories":inventories,"official_report_sha256":E["report_sha256"],"official_report_bytes":len(payload["verification.json"]),"selected_original_report_sha256":projection_sha,"original_wrapper_sha256":h(payload["wrapper_receipt.json"]),"original_gate_log_sha256":E["gate_log_sha256"],"original_job_log_sha256":h(job),"protected_limits_match":True,"policy_input_and_official_verifier_pins_match":True,"reader_sha256":h(pathlib.Path(__file__).read_bytes()),"expected_pins_sha256":h((ROOT/"EXPECTED.json").read_bytes()),"new_compiler_invocations":0,"new_checker_invocations":0,"query_invocations":0,"artifact_downloads_repeated":0,"later_maintenance_error":maintenance}
intake_sha=save("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-compatible-pair17413-acceptance-v1","status":"PASS_ORIGINAL_ARTIFACT_INTAKE_FINAL_SEMANTIC_PEER_PENDING","source_commit":E["source_commit"],"run_id":E["run_id"],"job_id":E["job_id"],"strict_seconds":wrapper["seconds"],"target_module":E["target_module"],"target_source_sha256":E["source_closure"][E["target_module"]]["sha256"],"target_object":next(x for x in objects if x["module"]==E["target_module"]),"inputs_sha256":E["inputs_sha256"],"registry_sha256":E["registry_sha256"],"source_closure":E["source_closure"],"source_count":175,"unchanged_parent_count":174,"recovered_accepted_modules":9,"new_mathematical_modules":1,"target_module_count":10,"official_fresh_replays":10,"endpoint_audits":audit,"protected_phases":report["phases"],"artifact":{"id":E["artifact_id"],"file_id":"file_00000000ad6091f58fc1eef74e17ebba","sha256":E["archive_sha256"],"bytes":E["archive_bytes"],"members":len(members)},"intake_sha256":intake_sha,"member_hashes_sha256":member_sha,"source_pins_sha256":sources_sha,"original_report_sha256":E["report_sha256"],"selected_original_report_sha256":projection_sha,"original_wrapper_sha256":h(payload["wrapper_receipt.json"]),"original_gate_log_sha256":E["gate_log_sha256"],"original_job_log_sha256":h(job),"source_peer_sha256":E["source_peer_sha256"],"repair_peer_sha256":E["repair_peer_sha256"],"final_semantic_peer":None,"history":{"infrastructure_attempt":{"run":51706232876,"attempt":1,"lean_invocations":0,"failure_commit":"b128639c51cea94662714cc1761bf20db6381f02"},"first_lean_failure":{"run":51706232876,"attempt":2,"failure_commit":"54de27af09cdb7c744a353ca7ef2af628c06f154"},"append_repair_failure":{"run":51708758997,"failure_commit":"29501f4fc99d8970be03f70e9bd6857f5e9876e3","artifact_byte_intake_status":"PENDING_HOST_OFFLINE_AT_ORIGINAL_RECORD"}},"later_maintenance_error":maintenance,"scope":"SAME actual LEFT carry and explicit nonempty RIGHT rows at all 228 phases yield original First228 and the compatible root17413 exclusion. No isolated LEFT exclusion, global head17 exclusion, fixed width or cap existence conclusion.","P196_verdict":"UNRESOLVED"}
manifest_sha=save("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS_ACTUAL_ORIGINAL_BYTES","archive_sha256":E["archive_sha256"],"members":len(members),"sources":175,"objects":10,"fresh_replays":10,"audits":4,"intake_sha256":intake_sha,"manifest_sha256":manifest_sha,"selected_report_sha256":projection_sha,"target_object":manifest["target_object"],"original_wrapper_sha256":manifest["original_wrapper_sha256"]}))
