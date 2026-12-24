import json,pathlib,hashlib,zipfile
R=pathlib.Path("/tmp/p196_publication_174135_boundary_accepted")
E=json.loads((R/"EXPECTED_BINDINGS.json").read_text())
def h(b): return hashlib.sha256(b).hexdigest()
def jt(x): return json.dumps(x,ensure_ascii=False,indent=2)+"\n"
zp=R/"P196_Neutral174135Boundary_Original_51683389923.zip"
assert h(zp.read_bytes())==E["artifact_sha256"] and zp.stat().st_size==E["artifact_bytes"]
z=zipfile.ZipFile(zp)
assert len(z.namelist())==len(set(z.namelist()))==E["members"]
members=[]
for name in z.namelist():
    b=z.read(name)
    assert (R/"extracted"/name).read_bytes()==b
    members.append({"path":name,"bytes":len(b),"sha256":h(b)})
inputs=json.loads(z.read("inputs.json"))
assert h(z.read("inputs.json"))==E["input_sha256"]
report=json.loads(z.read("verification.json"))
wrapper=json.loads(z.read("wrapper_receipt.json"))
ic=json.loads(z.read("input_check.json"))
watch=json.loads(z.read("native_process_watchdog.json"))
assert report["source_commit"]==E["head"] and report["base"]==E["base"]
assert report["status"]=="passed" and not report["errors"]
assert set(report["phases"])=={"rules","build","kernel_replay","axioms"}
assert all(v["status"]=="passed" for v in report["phases"].values())
assert wrapper["status"]=="PASS" and wrapper["exit_code"]==0
assert wrapper["official_report_sha256"]==h(z.read("verification.json"))
assert wrapper["log_sha256"]==h(z.read("verification.log"))
assert wrapper["official_verifier_sha256"]==E["policy_sha256"]["tools/verify.py"]
assert report["verification_script_sha256"]==E["policy_sha256"]["tools/verify.py"]
assert report["verification_support_sha256"]["lean_source.py"]==E["policy_sha256"]["tools/lean_source.py"]
assert ic["head"]==E["head"] and ic["base"]==E["base"] and ic["module_count"]==126
assert ic["policy_sha256"]==inputs["unchanged_policy_sha256"]==E["policy_sha256"]
assert ic["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION"
assert watch["exceeded"] is None and watch["observation_error"] is None
assert wrapper["cpu_affinity"]==[0]
assert wrapper["virtual_memory_limit_bytes"]==8589934592
assert wrapper["per_process_cpu_limit_seconds"]==1200
assert wrapper["per_native_process_wall_limit_seconds"]==1210
assert wrapper["whole_gate_wall_limit_seconds"]==19500
closure=inputs["source_closure"]
assert len(closure)==126
sources={}
for module,pin in closure.items():
    options=["sources/"+pin["path"],"sources/"+pin["path"].removeprefix("lean/"),"source/"+pin["path"],"source/"+pin["path"].removeprefix("lean/")]
    found=[x for x in options if x in z.namelist()]
    assert len(found)==1, module+" source path"
    data=z.read(found[0])
    assert h(data)==pin["sha256"]==report["source_modules_sha256"][module],module+" actual source"
    sources[module]={"path":pin["path"],"artifact_path":found[0],"bytes":len(data),"sha256":h(data)}
assert sum(n.startswith(("sources/","source/")) for n in z.namelist())==126
for name,expected in [("check_inputs.py","c2bbd103306da9bc9df65db5196de895d37e8b409d1526afac2a05d3c85a8e56"),("run_verification.py","e3255cb054c6f8bda4619ef000291220aee969b604cc7f58b9779dd4f7ca40fa"),("WORKFLOW.pending.yml","9ea0b81fd453419519fed4dad8b821be9f89db9d6079937ea9a50cc8a08ffc72")]:
    assert h(z.read(name))==expected,name+" exact helper"
targets=set(inputs["target_modules"])
assert targets==set(E["target_sources"])==set(report["requested_build_modules"])==set(wrapper["objects"])
replay=report["phases"]["kernel_replay"]
assert replay["requested_replay_count"]==replay["module_count"]==2
assert replay["accepted_unchanged_count"]==replay["incomplete_count"]==0
assert set(replay["accepted_module_keys"])==targets and not replay["errors"]
objects={}
for module,obj in wrapper["objects"].items():
    name="objects/"+module.replace(".","/")+".olean"
    data=z.read(name)
    assert len(data)>0 and len(data)==obj["object_bytes"] and h(data)==obj["object_sha256"]
    assert obj["object_exists"] and obj["source_sha256"]==E["target_sources"][module]==sources[module]["sha256"]
    objects[module]={**obj,"artifact_path":name,"official_replay_key":replay["accepted_module_keys"][module]}
regdata=(R/"NeutralNinePrefix174135Boundary.json").read_bytes()
assert h(regdata)==E["registry_sha256"]
reg=json.loads(regdata)["NeutralNinePrefix174135Boundary"]
audit=report["endpoint_audits"]["NeutralNinePrefix174135Boundary"]
assert set(reg["modules"])==targets
assert set(reg["endpoints"])==set(audit["requested"])==set(audit["observed_axioms"])
assert report["phases"]["axioms"]["endpoint_entries_checked"]==4
assert set(report["allowed_axioms"])=={"propext","Classical.choice","Quot.sound"}
for endpoint,ax in audit["observed_axioms"].items():
    expected={"propext","Quot.sound"}
    if "fifth_" in endpoint: expected.add("Classical.choice")
    assert set(ax)==expected,endpoint
job=(R/"job.log").read_bytes()
assert h(job)==E["job_log_sha256"]
jobtext=job.decode("utf-8")
assert E["artifact_sha256"] in jobtext and wrapper["official_report_sha256"] in jobtext
assert "can't open file" in jobtext and "tools/audit_checkpoints.py" in jobtext
payload_sha={n:h(z.read(n)) for n in ["inputs.json","input_check.json","verification.json","verification.log","wrapper_receipt.json","native_process_watchdog.json","check_inputs.py","run_verification.py","WORKFLOW.pending.yml"]}
intake={
 "schema":"p196-neutral174135-boundary-actual-byte-intake-v1",
 "status":"PASS_ORIGINAL_ARTIFACT_BYTES_SOURCE_OBJECT_REPLAY_AXIOM_BINDING",
 "artifact_id":E["artifact_id"],"artifact_file_id":E["artifact_file_id"],
 "zip_sha256":E["artifact_sha256"],"zip_bytes":E["artifact_bytes"],
 "original_members_verified":len(members),"extracted_payloads_exact":True,
 "source_closure_verified":126,"unchanged_parent_pins":124,
 "selected_objects":objects,"phases":report["phases"],
 "endpoint_axioms":audit["observed_axioms"],"payload_sha256":payload_sha,
 "job_log_sha256":h(job),"job_log_bytes":len(job),
 "resources":{"cpu_affinity":[0],"virtual_memory_limit_bytes":8589934592,"per_process_cpu_seconds":1200,"per_native_wall_seconds":1210,"whole_gate_wall_seconds":19500,"watchdog_exceeded":None,"watchdog_observation_error":None},
 "scope":{"new_mathematical_modules":1,"exact_accepted_recovery_modules":1,"new_endpoints":2,"w_equals_three_is_excluded":False,"P196_verdict":"UNRESOLVED"},
 "reader_history":{"initial_reader":"ReaderHistory/intake01.py","initial_failure":"ReaderHistory/intake01_failure.json","correction":"Bind the exact unchanged input helper status INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION; the original reader incorrectly expected a PASS prefix. No gate/source/report/bytes changed."},
 "operations":{"artifact_downloads":1,"compiler_or_checker_runs_by_intake":0,"query_or_model_or_controls":0,"reconstructed_missing_bytes":False},
 "later_workflow_failure":"Missing tools/audit_checkpoints.py after official mathematical verification and tooling success.",
 "inherited_native_attempt_status":{"raw":wrapper["native_attempt_status"],"meaning":"Immutable prelaunch preparation label; it does not override the observed375.15229757-second actual strict PASS and fresh replay."}
}
(R/"MEMBER_SHA256.json").write_text(jt(members),encoding="utf-8")
(R/"SOURCE_BINDINGS.json").write_text(jt(sources),encoding="utf-8")
(R/"ACTUAL_BYTE_INTAKE.json").write_text(jt(intake),encoding="utf-8")
manifest={
 "schema":"p196-neutral174135-boundary-actual-acceptance-v1",
 "status":"PASS_ACTUAL_OFFICIAL_GATE_SOURCE_OBJECT_BYTES_REPLAY_AXIOMS",
 "repository":"taco-jpg/p196-algorithm","accepted_head":E["head"],"base":E["base"],
 "run_id":E["run_id"],"job_id":E["job_id"],"strict_seconds":wrapper["seconds"],
 "workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success",
 "later_maintenance_failure":"tools/audit_checkpoints.py missing; catalog/reference checks completed successfully.",
 "artifact":{"id":E["artifact_id"],"file_id":E["artifact_file_id"],"filename":zp.name,"sha256":h(zp.read_bytes()),"bytes":zp.stat().st_size,"members":len(members)},
 "sources":sources,"objects":objects,"requested_modules":report["requested_build_modules"],
 "phases":report["phases"],"endpoint_axioms":audit["observed_axioms"],
 "official_report":{"sha256":payload_sha["verification.json"],"bytes":len(z.read("verification.json")),"path":"verification.json"},
 "official_log":{"sha256":payload_sha["verification.log"],"bytes":len(z.read("verification.log")),"path":"verification.log"},
 "wrapper":{"sha256":payload_sha["wrapper_receipt.json"],"bytes":len(z.read("wrapper_receipt.json")),"path":"wrapper_receipt.json"},
 "job_log":{"sha256":h(job),"bytes":len(job),"path":"job.log"},
 "input_sha256":E["input_sha256"],"registry_sha256":E["registry_sha256"],
 "verifier_sha256":wrapper["official_verifier_sha256"],"toolchain":report["toolchain"],"compiler_version":report["compiler_version"],
 "source_peer":E["semantic_peer"],"prelaunch_peer":E["prelaunch_peer"],
 "intake":{"sha256":h((R/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"path":"ACTUAL_BYTE_INTAKE.json"},
 "member_inventory":{"sha256":h((R/"MEMBER_SHA256.json").read_bytes()),"path":"MEMBER_SHA256.json"},
 "source_inventory":{"sha256":h((R/"SOURCE_BINDINGS.json").read_bytes()),"path":"SOURCE_BINDINGS.json"},
 "mathematical_scope":{"premise":"Actual LeftCaps228; independent lap root k:Fin3; P(76*k.val)=[17,4,13,5,w]++T; arbitrary finite tail and width.",
 "new_consequences":["w=9 or w<=3","w=3 after accepted low and nine exclusions"],
 "actual_incoming_edges":"neutral74/75, including226->227->0 at the first root; both true actual carries retained.",
 "no_extra_premises":["RIGHT","fixed carry","odd carry preservation","external First228 closing-border hypothesis"],
 "full_prefix_or_fifth3_exclusion":False,"cap_existence_or_global_P196_result":False},
 "historical_nine_limit":"The old manifest's missing detailed object/inventory evidence remains historical. This newly selected exact recovered9 source now has actual present object bytes, a fresh official replay and two detailed official inventories.",
 "native_attempt_label":intake["inherited_native_attempt_status"],
 "P196_verdict":"UNRESOLVED"}
(R/"FINAL_MANIFEST.json").write_text(jt(manifest),encoding="utf-8")
summary={"manifest_sha256":h((R/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":h((R/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"member_inventory_sha256":h((R/"MEMBER_SHA256.json").read_bytes()),"source_inventory_sha256":h((R/"SOURCE_BINDINGS.json").read_bytes()),"report_sha256":payload_sha["verification.json"],"wrapper_sha256":payload_sha["wrapper_receipt.json"],"official_log_sha256":payload_sha["verification.log"],"objects":objects,"strict_seconds":wrapper["seconds"],"phases":report["phases"],"endpoint_axioms":audit["observed_axioms"]}
(R/"ACCEPTANCE_SUMMARY.json").write_text(jt(summary),encoding="utf-8")
print(json.dumps(summary,ensure_ascii=False))
