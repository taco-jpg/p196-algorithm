import json,sys,pathlib,zipfile,hashlib,re
cfg=json.loads(pathlib.Path("/tmp/p196_publication_17413_odd_nine_source_accepted/INTAKE_CONFIG.json").read_text())
root=pathlib.Path("/tmp/p196_publication_17413_odd_nine_source_accepted")
zp=root/"P196_NeutralOddNineSource_Original_51694669380.zip"
H=lambda b:hashlib.sha256(b).hexdigest()
zb=zp.read_bytes();assert len(zb)==791261 and H(zb)=="c99569639360b7ceb5423476048beefb70d45e2abb5ed9e0999aaf9f8095719b"
z=zipfile.ZipFile(zp);assert z.testzip() is None
names=z.namelist();assert len(names)==146 and len(set(names))==146
out=root/"extracted";out.mkdir(exist_ok=True)
members={}
for n in names:
 q=pathlib.PurePosixPath(n);assert not q.is_absolute() and ".." not in q.parts
 b=z.read(n);p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 assert H(p.read_bytes())==H(b)
 members[n]={"sha256":H(b),"bytes":len(b)}
R=lambda n:json.loads(z.read(n))
r=R("verification.json");w=R("wrapper_receipt.json");i=R("inputs.json");c=R("input_check.json")
head="81695f60777cc765066c64de350868291e739475";target="P196.NeutralNineLeftOpening.Prefix17413OddNineSource"
assert r["source_commit"]==head and r["status"]=="passed" and not r["errors"]
assert w["status"]=="PASS" and w["exit_code"]==0
assert members["inputs.json"]["sha256"]=="8211b950f91099e1dd00b6ab9509f34e9e048f87286c83a59d8399cd20d1e472"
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
assert sources[target]["sha256"]=="15e2b4c242126bdbf9a9e2d9fca567b4ecfe5342ac2bd2c5131f53e798c9ea4c"
assert objects[target]["object_sha256"]=="d92c31acd23235df92d465951c8123103c0e610052f52dfb6f0b12c42e560b69"
a=r["endpoint_audits"]["NeutralNinePrefix17413OddNineSource"]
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
assert H(zb) in job and "17812656883" in job

assert z.read("source/"+sources[target]["path"])==cfg["expected_source"].encode()
for n in ["check_inputs.py","run_verification.py","WORKFLOW.pending.yml"]:
 full="research/checkpoints/13b-neutral-prefix17413-odd-nine-source-recovery/"+n
 assert members[n]["sha256"]==i["file_sha256"][full]
dump=lambda p,v:(root/p).write_text(json.dumps(v,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
dump("MEMBER_SHA256.json",members);dump("SOURCE_BINDINGS.json",sources)
intake={"schema":"p196-neutral17413-odd-nine-source-actual-byte-intake-v1","status":"PASS","original_zip":{"sha256":H(zb),"bytes":len(zb),"members":len(names)},"member_bytes_verified":146,"source_closure_verified":129,"accepted_parent_pins_unchanged":128,"nonempty_objects_verified":1,"official_fresh_kernel_replays":1,"actual_endpoint_inventories_verified":2,"both_inventories_visible_in_original_log":True,"input_checker_status":c["status"],"report_source_index_scope":"All 129 selected import-closure identities matched; the wider repository source index was not claimed as downloaded.","protected_policy_pins_bound_to_original_input_report":c["policy_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"original_artifact_download_count":1,"compiler_or_query_repeated":False,"whole_workflow_status":"failure","later_failure":"Missing tools/audit_checkpoints.py after successful official gate and tooling checks.","native_attempt_label_scope":"Prelaunch status retained verbatim; actual PASS is the original wrapper, report, object, replay and audit evidence."}
dump("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-neutral17413-odd-nine-source-final-manifest-v1","status":"STRICT_MATH_AND_ACTUAL_BYTE_INTAKE_PASS","repository":"taco-jpg/p196-algorithm","accepted_head":head,"base":r["base"],"run_id":51694669380,"job_id":159801301187,"strict_seconds":w["seconds"],"workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success","later_maintenance_failure":"Missing tools/audit_checkpoints.py; no effect on the previously successful mathematical gate.","artifact":{"id":17812656883,"file_id":"file_00000000085c922fbd821e0dd4f1e426","file_name":zp.name,"sha256":H(zb),"bytes":len(zb),"member_count":len(names)},"sources":sources,"objects":objects,"requested_modules":r["requested_build_modules"],"phases":r["phases"],"endpoint_axioms":a["observed_axioms"],"official_report":members["verification.json"],"official_log":members["verification.log"],"wrapper":members["wrapper_receipt.json"],"job_log":{"sha256":H((root/"job.log").read_bytes()),"bytes":(root/"job.log").stat().st_size},"input_sha256":members["inputs.json"]["sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"verifier_sha256":r["verification_script_sha256"],"toolchain":r["toolchain"],"compiler_version":r["compiler_version"],"source_peer":"b8a03e0189f6e1b68ed2f9f0a5068a532d9a6be84789f43d4c8597f6f9e01145","prelaunch_peer":"24794c4ee3216aa866cf70fd7127bb8f53fa65b2179e45a8f22e3a217b03d4f4","upstream_boundary_manifest":"40734cac07c8040694fa36eca8228f5ba5225fadc0c1cbbbbdf37e672b050e94","upstream_boundary_proof":"2ca285bcc1fc490d6294ea486e44a1fb3f2f7903944a50eb6a691d0ca869da17","intake":{"sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes())},"member_inventory":{"sha256":H((root/"MEMBER_SHA256.json").read_bytes())},"source_inventory":{"sha256":H((root/"SOURCE_BINDINGS.json").read_bytes())},"mathematical_scope":{"hypothesis":"LeftCaps228 P","independent_roots":[0,76,152],"root":"P (76*k.val) = [17,4,13,2*v,w] ++ T","parameter_bounds":"2 <= v <= 9","necessary_conclusion":"2*v <= w + 4","width":"arbitrary","tail":"arbitrary","actual_carries":"The cap consumer instantiates both frames with actual leftCarry; the same source prefix and reverse suffix inlet, sixth padded target cell, and actual 226 -> 227 -> 0 closing pair are retained.","fixed_C_or_RIGHT_premise":False,"new_query":False,"runtime_activation":False},"prior_failure":None,"native_attempt_label":w["native_attempt_status"],"P196_verdict":"UNRESOLVED"}
assert H(job.encode())==cfg["expected_job_sha256"]
assert members["verification.json"]["sha256"]=="b4367c049e01ae3ccdfa4139093067a5b69504ff4f51458e5fdcd44c4737956a"
assert members["verification.log"]["sha256"]=="76baff6ccecd45a3dc10fa9a5a4264aa9cfe0c80d3045b167350f6545344410c"
assert objects[target]["object_bytes"]==609632
assert objects[target]["replay_key"]=="32b60f9622b40e78ea51a848e936a14ad289c0e09fa8e70d6475d89a77e5ae51"
del manifest["upstream_boundary_manifest"];del manifest["upstream_boundary_proof"]
manifest["upstream_odd_strict_manifest"]="b085ce23d0da685aca3716cb9a466d8b913a6582a90a02157a47a53ed3a5e85d"
manifest["upstream_odd_strict_proof"]="46a7a8769fe5b755b50f670075a87b059190a40d11f141f50290bf7188435bf6"
manifest["mathematical_scope"]={"hypothesis":"LeftCaps228 P","independent_roots":[0,76,152],"root":"P (76*k.val) = [17,4,13,2*v+1,9] ++ T","parameter_bounds":"2 <= v <= 8","necessary_conclusion":"For s=(76*k.val+226)%228, the same actual incoming padded word P(s+1)++[9,9] equals [6,8,12,6,v,f]++F, with bounded F, exitCarry F.reverse (1-leftCarry (P(s+1)) (s+1))=1, and f=9 or (f=14 and 6<=v).","width":"arbitrary","tail":"arbitrary, including empty T","actual_carries":"Both actual phase74/75 forward carries, the same incoming suffix and its true reverse exit, and 226 -> 227 -> 0 are retained.","fifth_nine_exclusion":False,"fixed_C_or_RIGHT_premise":False,"new_query":False,"runtime_activation":False}

dump("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS","directory":str(root),"manifest_sha256":H((root/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"members":146,"source_pins":129,"objects":objects,"strict_seconds":w["seconds"],"axioms":a["observed_axioms"]}))
