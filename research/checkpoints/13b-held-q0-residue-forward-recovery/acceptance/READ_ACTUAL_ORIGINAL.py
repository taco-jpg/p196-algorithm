import hashlib,json,pathlib,re,zipfile
ROOT=pathlib.Path("/tmp/p196_audit_held_q0_residue_accepted")
E=json.loads((ROOT/"EXPECTED.json").read_text())
def h(b): return hashlib.sha256(b).hexdigest()
def save(name,value):
    raw=(json.dumps(value,indent=2,ensure_ascii=False)+"\n").encode()
    (ROOT/name).write_bytes(raw)
    return h(raw)
archive=ROOT/E["archive_name"]
rawzip=archive.read_bytes()
assert len(rawzip)==E["archive_bytes"] and h(rawzip)==E["archive_sha256"]
extracted=ROOT/"original"; extracted.mkdir(exist_ok=True)
members=[];payload={};seen=set()
with zipfile.ZipFile(archive) as z:
    infos=z.infolist();assert len(infos)==E["member_count"]
    for info in infos:
        name=info.filename;p=pathlib.PurePosixPath(name)
        assert name not in seen and not p.is_absolute() and ".." not in p.parts and "\\" not in name
        seen.add(name);assert not info.is_dir() and info.file_size<=32*1024*1024
        raw=z.read(info);assert len(raw)==info.file_size
        out=extracted/name;out.parent.mkdir(parents=True,exist_ok=True);out.write_bytes(raw)
        installed=out.read_bytes();assert installed==raw
        payload[name]=raw
        members.append({"path":name,"bytes":len(raw),"sha256":h(raw),"extracted_sha256":h(installed)})
assert sum(x["bytes"] for x in members)<128*1024*1024
for name,want in E["top_file_sha256"].items():
    assert h(payload[name])==want,name
report=json.loads(payload["verification.json"]);wrapper=json.loads(payload["wrapper_receipt.json"])
assert wrapper==E["wrapper"]==E["job_wrapper"]
assert wrapper["status"]=="PASS" and wrapper["exit_code"]==0
assert wrapper["cpu_affinity"]==[0] and wrapper["virtual_memory_limit_bytes"]==8589934592
assert wrapper["per_process_cpu_limit_seconds"]==1200 and wrapper["per_native_process_wall_limit_seconds"]==1210 and wrapper["whole_gate_wall_limit_seconds"]==19500
assert h(payload["verification.json"])==E["report_sha256"]==wrapper["official_report_sha256"]
assert h(payload["verification.log"])==E["gate_log_sha256"]==wrapper["log_sha256"]
registry_raw=(ROOT/"registry.json").read_bytes();assert h(registry_raw)==E["registry_sha256"]
registry=json.loads(registry_raw)[E["registry_project"]]
assert set(registry["modules"])==set(E["target_modules"])
assert registry["endpoints"]==E["expected_endpoints"]
actual_inputs=json.loads(payload["inputs.json"]);input_check=json.loads(payload["input_check.json"])
assert actual_inputs["source_closure"]==E["source_closure"]
assert actual_inputs["unchanged_policy_sha256"]==E["policy_sha256"]
assert set(actual_inputs["target_modules"])==set(E["target_modules"])
assert input_check["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION"
assert input_check["head"]==E["source_commit"] and input_check["module_count"]==E["source_count"]
assert input_check["modules"]==E["source_closure"] and input_check["policy_sha256"]==E["policy_sha256"]
assert report["status"]=="passed" and report["errors"]==[]
assert report["source_commit"]==E["source_commit"] and report["base"]==E["base"] and report["mode"]=="changed"
assert report["verification_script_sha256"]==E["policy_sha256"]["tools/verify.py"]==wrapper["official_verifier_sha256"]
assert report["verification_support_sha256"]["lean_source.py"]==E["policy_sha256"]["tools/lean_source.py"]
assert report["toolchain"]=="leanprover/lean4:v4.19.0"
assert set(report["phases"])=={"rules","build","kernel_replay","axioms"}
assert all(v["status"]=="passed" and not v.get("errors",[]) for v in report["phases"].values())
assert report["phases"]["build"]["returncode"]==0 and report["phases"]["build"]["selected_module_count"]==E["target_count"]
kr=report["phases"]["kernel_replay"]
assert kr["module_count"]==E["target_count"] and kr["requested_replay_count"]==E["target_count"]
assert kr["accepted_unchanged_count"]==0 and kr["incomplete_count"]==0 and kr["batch_size"]==1
assert set(report["requested_build_modules"])==set(E["target_modules"])
assert set(kr["accepted_module_keys"])==set(E["target_modules"])
assert all(re.fullmatch("[0-9a-f]{64}",v) for v in kr["accepted_module_keys"].values())
assert report["requested_audit_projects"]==[E["registry_project"]]
assert report["phases"]["axioms"]["endpoint_entries_checked"]==E["endpoint_count"]
audit=report["endpoint_audits"][E["registry_project"]]
assert audit["requested"]==E["expected_endpoints"]
assert audit["observed_axioms"]==E["expected_axioms"]
source_checks=[]
for module,pin in E["source_closure"].items():
    path="source/"+pin["path"];raw=payload[path]
    assert h(raw)==pin["sha256"]==report["source_modules_sha256"][module],module
    source_checks.append({"module":module,"path":path,"bytes":len(raw),"sha256":h(raw),"report_match":True})
assert len(source_checks)==E["source_count"]==len([p for p in payload if p.startswith("source/")])
assert len(E["source_closure"])-len(E["target_modules"])==E["parent_count"]
objects=[]
for module,pin in wrapper["objects"].items():
    path="objects/"+module.replace(".","/")+".olean";raw=payload[path]
    assert pin["object_exists"] and len(raw)>0 and len(raw)==pin["object_bytes"] and h(raw)==pin["object_sha256"]
    assert pin["source_sha256"]==E["source_closure"][module]["sha256"]
    objects.append({"module":module,"path":path,"bytes":len(raw),"sha256":h(raw),"header_hex":raw[:16].hex(),"source_sha256":pin["source_sha256"],"fresh_replay_key":kr["accepted_module_keys"][module]})
assert len(objects)==E["target_count"]==len([p for p in payload if p.startswith("objects/")])
assert set(x["module"] for x in objects)==set(E["target_modules"])
job=(ROOT/"original_evidence/job.log").read_bytes();assert h(job)==E["original_job_sha256"]
job_text=job.decode()
maintenance=[x for x in job_text.splitlines() if "audit_checkpoints.py" in x and "can't open file" in x]
assert len(maintenance)==1
status=json.loads((ROOT/"original_evidence/job_status.json").read_text())
assert status["id"]==E["job_id"] and status["run_id"]==E["run_id"] and status["status"]=="completed"
steps={s["name"]:s["conclusion"] for s in status["steps"]}
assert steps["Verify exact inputs with unchanged official contribution gate"]=="success"
assert steps["Run repository tooling regression tests"]=="success"
assert steps["Run unchanged repository maintenance checks"]=="failure"
assert steps["Preserve exact source, successful or incomplete gate evidence"]=="success"
assert steps["Preserve authentic build and replay progress"]=="success"
visible={};report_only=[];log=payload["verification.log"].decode()
for ep in E["expected_endpoints"]:
    match=re.search("'"+re.escape(ep)+r"' depends on axioms: \[([^\]]*)\]",log,re.S)
    empty="'"+ep+"' does not depend on any axioms" in log
    assert not(match and empty),ep
    if match:
        values=[x.strip() for x in match.group(1).split(",") if x.strip()]
        assert values==E["expected_axioms"][ep],ep
        visible[ep]=values
    elif empty:
        assert E["expected_axioms"][ep]==[],ep
        visible[ep]=[]
    else:
        report_only.append(ep)
assert len(visible)+len(report_only)==E["endpoint_count"]
member_sha=save("MEMBER_HASHES.json",{"schema":"p196-original-artifact-member-intake-v1","artifact_sha256":E["archive_sha256"],"member_count":len(members),"members":members})
sources_sha=save("SELECTED_SOURCE_PINS.json",{"source_commit":E["source_commit"],"source_count":E["source_count"],"sources":source_checks})
projection={k:report[k] for k in ["status","source_commit","source_tree_sha256","base","compiler_version","toolchain","verification_script_sha256","verification_support_sha256","phases","requested_build_modules","requested_audit_projects","endpoint_audits"]}
projection.update({"selected_source_modules_sha256":{k:report["source_modules_sha256"][k] for k in E["source_closure"]},"full_original_report_sha256":E["report_sha256"],"full_original_report_bytes":len(payload["verification.json"]),"projection_scope":"Only the132 selected-source identities and original verification fields; complete original report remains in the original archive and extracted packet."})
projection_sha=save("SELECTED_ORIGINAL_REPORT.json",projection)
intake={"schema":"p196-original-artifact-byte-intake-v1","status":"PASS_ACTUAL_ORIGINAL_BYTES","artifact_id":E["artifact_id"],"run_id":E["run_id"],"job_id":E["job_id"],"source_commit":E["source_commit"],"archive_path":str(archive),"archive_sha256":E["archive_sha256"],"archive_bytes":len(rawzip),"member_count":len(members),"all_original_and_extracted_bytes_match":True,"member_hashes_sha256":member_sha,"source_count":E["source_count"],"source_pins_sha256":sources_sha,"target_object_count":E["target_count"],"objects":objects,"official_fresh_replays":E["target_count"],"audited_endpoints":E["endpoint_count"],"official_report_inventories":audit["observed_axioms"],"original_log_inventories":visible,"original_report_only_inventory_endpoints":report_only,"official_report_sha256":E["report_sha256"],"official_report_bytes":len(payload["verification.json"]),"selected_original_report_sha256":projection_sha,"original_wrapper_sha256":h(payload["wrapper_receipt.json"]),"original_gate_log_sha256":E["gate_log_sha256"],"original_job_log_sha256":h(job),"original_job_status_sha256":h((ROOT/"original_evidence/job_status.json").read_bytes()),"protected_limits_match":True,"policy_input_and_official_verifier_pins_match":True,"reader_sha256":h(pathlib.Path(__file__).read_bytes()),"expected_pins_sha256":h((ROOT/"EXPECTED.json").read_bytes()),"new_compiler_invocations":0,"new_checker_invocations":0,"query_invocations":0,"github_artifact_download_count":1,"artifact_downloads_repeated":0,"full_archive_member_intake_passes":1,"later_maintenance_error":maintenance,"historical_wrapper_label":wrapper["native_attempt_status"],"query_binding":E["query_binding"]}
intake_sha=save("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-held-q0-residue-forward-acceptance-v1","status":"ACTUAL_KERNEL_ORIGINAL_BYTE_INTAKE_PASS_FINAL_SEMANTIC_BINDING_PENDING","source_commit":E["source_commit"],"run_id":E["run_id"],"job_id":E["job_id"],"strict_seconds":wrapper["seconds"],"target_modules":E["target_modules"],"target_objects":objects,"inputs_sha256":E["top_file_sha256"]["inputs.json"],"registry_sha256":E["registry_sha256"],"source_closure":E["source_closure"],"source_count":E["source_count"],"unchanged_parent_count":E["parent_count"],"prior_parent_qualification":E["prior_parent_qualification"],"new_mathematical_modules":E["target_count"],"target_module_count":E["target_count"],"official_fresh_replays":E["target_count"],"endpoint_audits":audit,"protected_phases":report["phases"],"artifact":{"id":E["artifact_id"],"file_id":E["file_id"],"name":E["archive_name"],"sha256":E["archive_sha256"],"bytes":E["archive_bytes"],"members":len(members)},"intake_sha256":intake_sha,"member_hashes_sha256":member_sha,"source_pins_sha256":sources_sha,"original_report_sha256":E["report_sha256"],"original_report_bytes":len(payload["verification.json"]),"selected_original_report_sha256":projection_sha,"original_wrapper_sha256":h(payload["wrapper_receipt.json"]),"original_gate_log_sha256":E["gate_log_sha256"],"original_job_log_sha256":h(job),"source_peer_sha256":E["source_peer_sha256"],"prelaunch_peer_sha256":E["prelaunch_peer_sha256"],"final_semantic_peer":None,"whole_workflow_pass":False,"later_maintenance_error":maintenance,"historical_labels":"Original inputs and wrapper preserve their preparation labels; actual official phases,24 objects and24 fresh replays establish the later successful verification.","scope":E["scope"],"query_binding":E["query_binding"],"P196_verdict":"UNRESOLVED"}
manifest_sha=save("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS_ACTUAL_ORIGINAL_BYTES","archive_sha256":E["archive_sha256"],"members":len(members),"sources":E["source_count"],"objects":E["target_count"],"fresh_replays":E["target_count"],"audits":E["endpoint_count"],"empty_inventories":sum(not v for v in audit["observed_axioms"].values()),"visible_log_inventories":len(visible),"report_only_inventories":len(report_only),"intake_sha256":intake_sha,"manifest_sha256":manifest_sha,"selected_report_sha256":projection_sha,"seconds":wrapper["seconds"]}))
