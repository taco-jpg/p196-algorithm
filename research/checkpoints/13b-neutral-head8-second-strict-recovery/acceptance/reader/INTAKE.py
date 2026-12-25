import json,sys,pathlib,zipfile,hashlib,re
cfg=json.loads(pathlib.Path("/tmp/p196_publication_head8_accepted/INTAKE_CONFIG.json").read_text())
root=pathlib.Path("/tmp/p196_publication_head8_accepted")
zp=root/"P196_NeutralHead8_Original_51697985326.zip"
H=lambda b:hashlib.sha256(b).hexdigest()
zb=zp.read_bytes();assert len(zb)==1177528 and H(zb)=="e56c79f4d1c21f00f40a6283c54af083a2644ad867206a5a454c6bcaea2b8d27"
z=zipfile.ZipFile(zp);assert z.testzip() is None
names=z.namelist();assert len(names)==149 and len(set(names))==149
out=root/"extracted";out.mkdir(exist_ok=True)
members={}
for n in names:
 q=pathlib.PurePosixPath(n);assert not q.is_absolute() and ".." not in q.parts
 b=z.read(n);p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 assert H(p.read_bytes())==H(b)
 members[n]={"sha256":H(b),"bytes":len(b)}
R=lambda n:json.loads(z.read(n))
r=R("verification.json");w=R("wrapper_receipt.json");i=R("inputs.json");c=R("input_check.json")
head="518360813b50a7798eb4cd385e2db4ea9fe504d0";target="P196.NeutralNineLeftOpening.Prefix8SecondStrict"
assert r["source_commit"]==head and r["status"]=="passed" and not r["errors"]
assert w["status"]=="PASS" and w["exit_code"]==0
assert members["inputs.json"]["sha256"]=="05cd273b5a6c8a1a3284ef0ec3810c766edd3d097fbc1dba218f310a3c8d112e"
assert r["requested_build_modules"]==[target] and i["target_modules"]==[target]
assert c["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION" and c["head"]==head
assert i["source_closure"]==c["modules"] and len(i["source_closure"])==129 and c["module_count"]==129
sources={}
for m,v in i["source_closure"].items():
 b=z.read("source/"+v["path"]);h=H(b)
 assert h==v["sha256"]==r["source_modules_sha256"][m]
 sources[m]={"path":v["path"],"sha256":h,"bytes":len(b)}
assert len(cfg["accepted_parent_closure"])==128
for m,v in cfg["accepted_parent_closure"].items():
 assert i["source_closure"][m]==v
assert set(i["source_closure"])-set(cfg["accepted_parent_closure"])=={target}
assert i["unchanged_policy_sha256"]==c["policy_sha256"]==cfg["policy_pins"]
assert w["official_verifier_sha256"]==r["verification_script_sha256"]==cfg["policy_pins"]["tools/verify.py"]
assert H(cfg["registry_text"].encode())==cfg["registry_sha256"]
(root/"SELECTED_REGISTRY.json").write_text(cfg["registry_text"],encoding="utf-8")
assert H(z.read("inputs.json"))==cfg["expected_input_sha256"]
assert w["official_report_sha256"]==members["verification.json"]["sha256"]
assert w["log_sha256"]==members["verification.log"]["sha256"]
assert [w[k] for k in ["virtual_memory_limit_bytes","per_process_cpu_limit_seconds","per_native_process_wall_limit_seconds","whole_gate_wall_limit_seconds"]]==[8589934592,1200,1210,19500]
assert len(w["cpu_affinity"])==1
for k in ["rules","build","kernel_replay","axioms"]:assert r["phases"][k]["status"]=="passed"
kr=r["phases"]["kernel_replay"]
assert kr["requested_replay_count"]==1 and kr["accepted_unchanged_count"]==0 and kr["incomplete_count"]==0
assert set(kr["accepted_module_keys"])=={target}
objects={}
for m,v in w["objects"].items():
 op="objects/"+m.replace(".","/")+".olean";b=z.read(op)
 assert v["object_exists"] and len(b)>0 and len(b)==v["object_bytes"] and H(b)==v["object_sha256"]
 assert v["source_sha256"]==sources[m]["sha256"]
 objects[m]={**v,"artifact_path":op,"replay_key":kr["accepted_module_keys"][m]}
assert set(objects)=={target}
assert sources[target]["sha256"]=="9ff25964fae36e7266f1093d2ceca7b7ac4c1f8e7e19a49ef8c934b2f034137f"
assert objects[target]["object_sha256"]=="ae93e0caefb312473d9af0d367a14ae06582028d83e59ea430f0171b08229e25"
a=r["endpoint_audits"]["NeutralNineHead8SecondStrict"]
assert len(a["requested"])==2 and set(a["requested"])==set(a["observed_axioms"])==set(cfg["endpoints"])
log=z.read("verification.log").decode();job=(root/"job.log").read_text()
allowed={"propext","Quot.sound","Classical.choice"}
for endpoint,axioms in a["observed_axioms"].items():
 assert set(axioms)<=allowed
 mt=re.search(re.escape("'"+endpoint+"' depends on axioms:")+r"\s*\[([^\]]*)\]",log)
 assert mt and [s.strip() for s in mt.group(1).split(",")]==axioms
assert "ALL CHECKS PASSED (changed files only" in log
assert "[kernel replay] 1/1 re-checked" in log and "[axioms] 2 endpoints checked" in log
assert "can't open file" in job and "tools/audit_checkpoints.py" in job
assert H(zb) in job and "17812943731" in job

assert z.read("source/"+sources[target]["path"])==cfg["expected_source"].encode()
for n in ["check_inputs.py","run_verification.py","WORKFLOW.pending.yml"]:
 full="research/checkpoints/13b-neutral-head8-second-strict-recovery/"+n
 assert members[n]["sha256"]==i["file_sha256"][full]
dump=lambda p,v:(root/p).write_text(json.dumps(v,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
dump("MEMBER_SHA256.json",members);dump("SOURCE_BINDINGS.json",sources)
intake={"schema":"p196-neutral-head8-second-strict-actual-byte-intake-v1","status":"PASS","original_zip":{"sha256":H(zb),"bytes":len(zb),"members":len(names)},"member_bytes_verified":149,"source_closure_verified":129,"accepted_parent_pins_unchanged":128,"nonempty_objects_verified":1,"official_fresh_kernel_replays":1,"actual_endpoint_inventories_verified":2,"both_inventories_visible_in_original_log":True,"input_checker_status":c["status"],"report_source_index_scope":"All 129 selected import-closure identities matched; the wider repository source index was not claimed as downloaded.","protected_policy_pins_bound_to_original_input_report":c["policy_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"original_artifact_download_count":1,"compiler_or_query_repeated":False,"existing_cloud_file_recovered_after_host_loss":True,"original_GitHub_artifact_downloads":1,"existing_cloud_file_materializations":2,"prior_full_intake_executions":0,"whole_workflow_status":"failure","later_failure":"Missing tools/audit_checkpoints.py after successful official gate and tooling checks.","native_attempt_label_scope":"Prelaunch status retained verbatim; actual PASS is the original wrapper, report, object, replay and audit evidence."}
dump("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-neutral-head8-second-strict-final-manifest-v1","status":"STRICT_MATH_AND_ACTUAL_BYTE_INTAKE_PASS","repository":"taco-jpg/p196-algorithm","accepted_head":head,"base":r["base"],"run_id":51697985326,"job_id":159812265091,"strict_seconds":w["seconds"],"workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success","later_maintenance_failure":"Missing tools/audit_checkpoints.py; no effect on the previously successful mathematical gate.","artifact":{"id":17812943731,"file_id":"file_000000006d8891f89c25666dc64994b5","file_name":zp.name,"sha256":H(zb),"bytes":len(zb),"member_count":len(names)},"sources":sources,"objects":objects,"requested_modules":r["requested_build_modules"],"phases":r["phases"],"endpoint_axioms":a["observed_axioms"],"official_report":members["verification.json"],"official_log":members["verification.log"],"wrapper":members["wrapper_receipt.json"],"job_log":{"sha256":H((root/"job.log").read_bytes()),"bytes":(root/"job.log").stat().st_size},"input_sha256":members["inputs.json"]["sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"verifier_sha256":r["verification_script_sha256"],"toolchain":r["toolchain"],"compiler_version":r["compiler_version"],"source_peer":"74649a3e7890d3d63be535ba35325724b8bd99221a0d986a394c2e39d214435d","prelaunch_peer":"de82f758ebfa4e8ce89e76d47cba4ee7e5f3de10bcdbf12b185fdcb2843a74b9","upstream_boundary_manifest":"40734cac07c8040694fa36eca8228f5ba5225fadc0c1cbbbbdf37e672b050e94","upstream_boundary_proof":"2ca285bcc1fc490d6294ea486e44a1fb3f2f7903944a50eb6a691d0ca869da17","intake":{"sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes())},"member_inventory":{"sha256":H((root/"MEMBER_SHA256.json").read_bytes())},"source_inventory":{"sha256":H((root/"SOURCE_BINDINGS.json").read_bytes())},"mathematical_scope":{"hypothesis":"LeftCaps228 P","independent_roots":[0,76,152],"root":"P (76*k.val) = [17,4,13,2*v,w] ++ T","parameter_bounds":"2 <= v <= 9","necessary_conclusion":"2*v <= w + 4","width":"arbitrary","tail":"arbitrary","actual_carries":"The cap consumer instantiates both frames with actual leftCarry; the same source prefix and reverse suffix inlet, sixth padded target cell, and actual 226 -> 227 -> 0 closing pair are retained.","fixed_C_or_RIGHT_premise":False,"new_query":False,"runtime_activation":False},"prior_failure":None,"native_attempt_label":w["native_attempt_status"],"P196_verdict":"UNRESOLVED"}
assert H(job.encode())==cfg["expected_job_sha256"]
assert members["verification.json"]["sha256"]=="bcee15cf57a4b5e0de4f9c5c0252c2ade8213d7eb7a007780987a42ee3028610"
assert members["verification.log"]["sha256"]=="28249eb531fd7aa97e7c87b8f34e78f24022f10d69124bedd3ac077df9f0550e"
assert objects[target]["object_bytes"]==1730592
assert objects[target]["replay_key"]=="93fa3a09851d24f25de7205326d5cfd2fec31e3fc518d94d494369f14e3628a6"
del manifest["upstream_boundary_manifest"];del manifest["upstream_boundary_proof"]
manifest["upstream_strict_even_manifest"]="302f82de467f7236f405bf5b0b1707bb419536801be60fd497bb5a1f1e96240e"
manifest["upstream_strict_even_proof"]="4cb565b9e69fade3526020b69a2d04ecf3c7ce661132c8d524a7573e73e98590"
manifest["mathematical_scope"]=json.loads("{\"hypothesis\":\"LeftCaps228 P\",\"independent_roots\":[0,76,152],\"root\":\"P (76*k.val)=8::y::T\",\"necessary_conclusion\":\"5 <= y\",\"width\":\"arbitrary under displayed prefix\",\"tail\":\"arbitrary finite T including empty\",\"actual_carries\":\"Both actual phase74/75 forward carries, same incoming prefix and zero-latch suffix, and actual226->227->0 retained.\",\"fixed_C_or_RIGHT_premise\":false,\"new_query\":false,\"runtime_activation\":false}")

manifest["prior_failure"]={"run_id":51696376544,"source_sha256":"1299475b954e455b43777972872c8f982b5ef14f18a456fc22759a4d0c830b86","history_commit":"858efbe1bc52fe3dc5ac9166dbe534ea83a360c7","object_present":False,"replay_reached":False,"accepted":False}
manifest["final_upstream_peer"]="a47fe96bd703b2401de08c18fbe0c9dfec5d74b1219aa7b5b0b39b2b170c5d89"
manifest["repair_peer"]="de82f758ebfa4e8ce89e76d47cba4ee7e5f3de10bcdbf12b185fdcb2843a74b9"
dump("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS","directory":str(root),"manifest_sha256":H((root/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"members":149,"source_pins":129,"objects":objects,"strict_seconds":w["seconds"],"axioms":a["observed_axioms"]}))
