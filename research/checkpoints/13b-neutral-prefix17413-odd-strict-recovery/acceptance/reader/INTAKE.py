import json,sys,pathlib,zipfile,hashlib,re
cfg=json.load(sys.stdin)
root=pathlib.Path("/tmp/p196_publication_17413_odd_strict_accepted")
zp=root/"P196_NeutralOddFourthStrict_Original_51690101845.zip"
H=lambda b:hashlib.sha256(b).hexdigest()
zb=zp.read_bytes();assert len(zb)==1007758 and H(zb)=="91e8c418bb4a5ef746e08cbb40119408fab213ec07f3e2dd93aeb523d6489d98"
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
head="853aad1b9ada604393093683564659eb3f3caa34";target="P196.NeutralNineLeftOpening.Prefix17413OddStrict"
assert r["source_commit"]==head and r["status"]=="passed" and not r["errors"]
assert w["status"]=="PASS" and w["exit_code"]==0
assert members["inputs.json"]["sha256"]=="f15331c1656b9334c3549f8fa66f5ffe8ebfa2f3a0312a064658075593bdf68f"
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
assert z.read("inputs.json")==cfg["expected_input_text"].encode()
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
assert sources[target]["sha256"]=="5449e2791944e3f00dd56a548812f3db4c59bf87e92d4097861314a692ae6bb3"
assert objects[target]["object_sha256"]=="192379a07dcaf1bebefbc6d7178e6f81b6c5cbcc2bebc23fb752ae67710c8f43"
a=r["endpoint_audits"]["NeutralNinePrefix17413OddStrict"]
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
assert H(zb) in job and "17809773355" in job

assert z.read("source/"+sources[target]["path"])==cfg["expected_source"].encode()
for n in ["check_inputs.py","run_verification.py","WORKFLOW.pending.yml"]:
 full="research/checkpoints/13b-neutral-prefix17413-odd-strict-recovery/"+n
 assert members[n]["sha256"]==i["file_sha256"][full]
dump=lambda p,v:(root/p).write_text(json.dumps(v,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
dump("MEMBER_SHA256.json",members);dump("SOURCE_BINDINGS.json",sources)
intake={"schema":"p196-neutral17413-odd-strict-actual-byte-intake-v1","status":"PASS","original_zip":{"sha256":H(zb),"bytes":len(zb),"members":len(names)},"member_bytes_verified":148,"source_closure_verified":128,"accepted_parent_pins_unchanged":127,"nonempty_objects_verified":1,"official_fresh_kernel_replays":1,"actual_endpoint_inventories_verified":2,"both_inventories_visible_in_original_log":True,"input_checker_status":c["status"],"report_source_index_scope":"All 128 selected import-closure identities matched; the wider repository source index was not claimed as downloaded.","protected_policy_pins_bound_to_original_input_report":c["policy_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"original_artifact_download_count":1,"compiler_or_query_repeated":False,"whole_workflow_status":"failure","later_failure":"Missing tools/audit_checkpoints.py after successful official gate and tooling checks.","native_attempt_label_scope":"Prelaunch status retained verbatim; actual PASS is the original wrapper, report, object, replay and audit evidence."}
dump("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-neutral17413-odd-strict-final-manifest-v1","status":"STRICT_MATH_AND_ACTUAL_BYTE_INTAKE_PASS","repository":"taco-jpg/p196-algorithm","accepted_head":head,"base":r["base"],"run_id":51690101845,"job_id":159786174846,"strict_seconds":w["seconds"],"workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success","later_maintenance_failure":"Missing tools/audit_checkpoints.py; no effect on the previously successful mathematical gate.","artifact":{"id":17809773355,"file_id":"file_0000000052b091fba9a2d2ae0484a138","file_name":zp.name,"sha256":H(zb),"bytes":len(zb),"member_count":len(names)},"sources":sources,"objects":objects,"requested_modules":r["requested_build_modules"],"phases":r["phases"],"endpoint_axioms":a["observed_axioms"],"official_report":members["verification.json"],"official_log":members["verification.log"],"wrapper":members["wrapper_receipt.json"],"job_log":{"sha256":H((root/"job.log").read_bytes()),"bytes":(root/"job.log").stat().st_size},"input_sha256":members["inputs.json"]["sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"verifier_sha256":r["verification_script_sha256"],"toolchain":r["toolchain"],"compiler_version":r["compiler_version"],"source_peer":"e446fc4f04e0c4e06057de301b9422be19fe8ea4c497bebeaba44eba64e3649d","prelaunch_peer":"910cbcbbaac3fab9d9662c4224e5d173bcdbd23b007a5a384cef9ba3908ca51b","final_upstream_peer":"eba8a659142c3304d2757c9d9bb1632c49a09af3a582b4f7868b374d94a4b327","upstream_three_manifest":"6f6a874a367f329a7323250e9195f1abe8eaad3375ba376b85f9a1113e9ae14c","upstream_three_proof":"c111b379f6649d234baa1e04329c4b6421025db4621ebdcbd804f7611fdb70f7","intake":{"sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes())},"member_inventory":{"sha256":H((root/"MEMBER_SHA256.json").read_bytes())},"source_inventory":{"sha256":H((root/"SOURCE_BINDINGS.json").read_bytes())},"mathematical_scope":{"hypothesis":"LeftCaps228 P","independent_roots":[0,76,152],"root":"P (76*k.val) = [17,4,13,2*v+1,w] ++ T","parameter_bounds":"2 <= v <= 8","necessary_conclusion":"w = 9 or w + 2 < 2*v + 1","width":"arbitrary","tail":"arbitrary","actual_carries":"both actual forward carries and actual incoming closing edges retained, including 226 -> 227 -> 0","fixed_C_or_RIGHT_premise":False,"new_query":False,"runtime_activation":False},"prior_failure":None,"native_attempt_label":w["native_attempt_status"],"P196_verdict":"UNRESOLVED"}
dump("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS","directory":str(root),"manifest_sha256":H((root/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"members":148,"source_pins":128,"objects":objects,"strict_seconds":w["seconds"],"axioms":a["observed_axioms"]}))
