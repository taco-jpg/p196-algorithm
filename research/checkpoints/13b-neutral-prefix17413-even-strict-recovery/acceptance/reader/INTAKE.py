import json,sys,pathlib,zipfile,hashlib,re
cfg=json.loads(pathlib.Path("/tmp/p196_publication_17413_even_strict_accepted/INTAKE_CONFIG.json").read_text())
root=pathlib.Path("/tmp/p196_publication_17413_even_strict_accepted")
zp=root/"P196_NeutralEvenFourthStrict_Original_51694199887.zip"
H=lambda b:hashlib.sha256(b).hexdigest()
zb=zp.read_bytes();assert len(zb)==1196802 and H(zb)=="1181327feec4fdedee3c2c72cf5cfa6fec4c0605b8b311678e26ebb8a73aa9f6"
z=zipfile.ZipFile(zp);assert z.testzip() is None
names=z.namelist();assert len(names)==148 and len(set(names))==148
out=root/"extracted";out.mkdir(exist_ok=True)
members={}
for n in names:
 q=pathlib.PurePosixPath(n);assert not q.is_absolute() and ".." not in q.parts
 b=z.read(n);p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 assert H(p.read_bytes())==H(b)
 members[n]={"sha256":H(b),"bytes":len(b)}
R=lambda n:json.loads(z.read(n))
r=R("verification.json");w=R("wrapper_receipt.json");i=R("inputs.json");c=R("input_check.json")
head="76da0887bd8878728251c3dac5412ad06250bcce";target="P196.NeutralNineLeftOpening.Prefix17413EvenStrict"
assert r["source_commit"]==head and r["status"]=="passed" and not r["errors"]
assert w["status"]=="PASS" and w["exit_code"]==0
assert members["inputs.json"]["sha256"]=="02840141b3972e22ea68c0088c080502bf274086f6cd0053c5c1cb9a4de39363"
assert r["requested_build_modules"]==[target] and i["target_modules"]==[target]
assert c["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION" and c["head"]==head
assert i["source_closure"]==c["modules"] and len(i["source_closure"])==128 and c["module_count"]==128
sources={}
for m,v in i["source_closure"].items():
 b=z.read("source/"+v["path"]);h=H(b)
 assert h==v["sha256"]==r["source_modules_sha256"][m]
 sources[m]={"path":v["path"],"sha256":h,"bytes":len(b)}
assert len(cfg["accepted_parent_closure"])==127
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
assert sources[target]["sha256"]=="d386be018e2eef4a1d948af9c83c0db7476851444db4740e6bc02e19b881f906"
assert objects[target]["object_sha256"]=="31419d1886a04f71145d6c40a50e7e99ee010742228caa049ea640209fbc5c30"
a=r["endpoint_audits"]["NeutralNinePrefix17413EvenStrict"]
assert len(a["requested"])==3 and set(a["requested"])==set(a["observed_axioms"])==set(cfg["endpoints"])
log=z.read("verification.log").decode();job=(root/"job.log").read_text()
allowed={"propext","Quot.sound","Classical.choice"}
for endpoint,axioms in a["observed_axioms"].items():
 assert set(axioms)<=allowed
 mt=re.search(re.escape("'"+endpoint+"' depends on axioms:")+r"\s*\[([^\]]*)\]",log)
 assert mt and [s.strip() for s in mt.group(1).split(",")]==axioms
assert "ALL CHECKS PASSED (changed files only" in log
assert "[kernel replay] 1/1 re-checked" in log and "[axioms] 3 endpoints checked" in log
assert "can't open file" in job and "tools/audit_checkpoints.py" in job
assert H(zb) in job and "17812726012" in job

assert z.read("source/"+sources[target]["path"])==cfg["expected_source"].encode()
for n in ["check_inputs.py","run_verification.py","WORKFLOW.pending.yml","REPAIR02_DELTA.json"]:
 full="research/checkpoints/13b-neutral-prefix17413-even-strict-recovery/"+n
 assert members[n]["sha256"]==i["file_sha256"][full]
dump=lambda p,v:(root/p).write_text(json.dumps(v,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
dump("MEMBER_SHA256.json",members);dump("SOURCE_BINDINGS.json",sources)
intake={"schema":"p196-neutral17413-even-strict-actual-byte-intake-v1","status":"PASS","original_zip":{"sha256":H(zb),"bytes":len(zb),"members":len(names)},"member_bytes_verified":148,"source_closure_verified":128,"accepted_parent_pins_unchanged":127,"nonempty_objects_verified":1,"official_fresh_kernel_replays":1,"actual_endpoint_inventories_verified":3,"all_three_inventories_visible_in_original_log":True,"input_checker_status":c["status"],"report_source_index_scope":"All 128 selected import-closure identities matched; the wider repository source index was not claimed as downloaded.","protected_policy_pins_bound_to_original_input_report":c["policy_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"original_artifact_download_count":1,"compiler_or_query_repeated":False,"whole_workflow_status":"failure","later_failure":"Missing tools/audit_checkpoints.py after successful official gate and tooling checks.","native_attempt_label_scope":"Prelaunch status retained verbatim; actual PASS is the original wrapper, report, object, replay and audit evidence."}
dump("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-neutral17413-even-strict-final-manifest-v1","status":"STRICT_MATH_AND_ACTUAL_BYTE_INTAKE_PASS","repository":"taco-jpg/p196-algorithm","accepted_head":head,"base":r["base"],"run_id":51694199887,"job_id":159799783705,"strict_seconds":w["seconds"],"workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success","later_maintenance_failure":"Missing tools/audit_checkpoints.py; no effect on the previously successful mathematical gate.","artifact":{"id":17812726012,"file_id":"file_000000004a4491f5bab3bae90c234e8a","file_name":zp.name,"sha256":H(zb),"bytes":len(zb),"member_count":len(names)},"sources":sources,"objects":objects,"requested_modules":r["requested_build_modules"],"phases":r["phases"],"endpoint_axioms":a["observed_axioms"],"official_report":members["verification.json"],"official_log":members["verification.log"],"wrapper":members["wrapper_receipt.json"],"job_log":{"sha256":H((root/"job.log").read_bytes()),"bytes":(root/"job.log").stat().st_size},"input_sha256":members["inputs.json"]["sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"verifier_sha256":r["verification_script_sha256"],"toolchain":r["toolchain"],"compiler_version":r["compiler_version"],"source_peer":"ebf89c597021b5cdf5795c76ebd120aa5c96fcc9a1b9ab12e38911ec4ad607b0","prelaunch_peer":"96d9a2d894fab15cf96a0f74afda28b64e90a0e1fe3013011af2454c7584ec1c","upstream_boundary_manifest":"40734cac07c8040694fa36eca8228f5ba5225fadc0c1cbbbbdf37e672b050e94","upstream_boundary_proof":"2ca285bcc1fc490d6294ea486e44a1fb3f2f7903944a50eb6a691d0ca869da17","intake":{"sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes())},"member_inventory":{"sha256":H((root/"MEMBER_SHA256.json").read_bytes())},"source_inventory":{"sha256":H((root/"SOURCE_BINDINGS.json").read_bytes())},"mathematical_scope":{"hypothesis":"LeftCaps228 P","independent_roots":[0,76,152],"root":"P (76*k.val) = [17,4,13,2*v,w] ++ T","parameter_bounds":"2 <= v <= 9","necessary_conclusion":"2*v < w + 4","width":"arbitrary","tail":"arbitrary","actual_carries":"The cap consumer instantiates both frames with actual leftCarry; the same source prefix and reverse suffix inlet, sixth padded target cell, and actual 226 -> 227 -> 0 closing pair are retained.","fixed_C_or_RIGHT_premise":False,"new_query":False,"runtime_activation":False},"prior_failure":None,"native_attempt_label":w["native_attempt_status"],"P196_verdict":"UNRESOLVED"}
assert H(job.encode())==cfg["expected_job_sha256"]=="2f2d306d16516be6e431a3416789d46d82be69ceb913b3f7ac674106591332e2"
assert objects[target]["object_bytes"]==1811896
assert objects[target]["replay_key"]=="4ff0a85718c2064ac0305d320858117ca5734879733db4e63a7f6e325e671c06"
assert members["verification.json"]["sha256"]=="695fc9d28568d916037342c81a1a74380fc1e0335df6efdfa97486742f2ea1f3"
assert members["verification.log"]["sha256"]=="79bfb01843d1054cec37578be03311c48f8af128de3576a67e865d5efe09c54b"
del manifest["upstream_boundary_manifest"];del manifest["upstream_boundary_proof"]
manifest["upstream_even_next_manifest"]="f390a9b9b4df2612054c62d4ddf2555b25e23bd98907ae261240725b25cee862"
manifest["upstream_even_next_proof"]="34581627894e59b2179d62ea577d72ded90d53831d72d94bf4e19d3193470a37"
manifest["repair02_peer"]="b171a0d53535a585add6a881fe1d03d096f08ec7307d0112c99d45c37f25cc41"
manifest["prior_failure"]=cfg["prior_failure"]
manifest["proof_only_source_repair"]=cfg["proof_only_source_repair"]
manifest["proof_only_source_repair"]["bounded_peer_pending"]=False
manifest["proof_only_source_repair"]["status"]="EXACT_SOURCE_REPAIR_PEER_AND_ACTUAL_GATE_PASS"
manifest["mathematical_scope"]["additional_endpoint"]="Complementary actual zero-latch impossibility with forward inlets 1/0 and both true reverse suffix exits 0."
manifest["mathematical_scope"]["tail"]="arbitrary, including empty T"

dump("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS","directory":str(root),"manifest_sha256":H((root/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"members":148,"source_pins":128,"objects":objects,"strict_seconds":w["seconds"],"axioms":a["observed_axioms"]}))
