import json,sys,pathlib,zipfile,hashlib,re
cfg=json.load(sys.stdin)
root=pathlib.Path("/tmp/p196_publication_174135_three_accepted")
zp=root/"P196_Neutral174135Three_Original_51688305970.zip"
H=lambda b:hashlib.sha256(b).hexdigest()
zb=zp.read_bytes();assert len(zb)==990063 and H(zb)=="8e3356ff4690fa56dc53a37460c8a8db10e0b374fa79d5e4f9857fa7edf29e2d"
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
head="b68df8de92c98a608fa574e47db6ea0ba94e7436";target="P196.NeutralNineLeftOpening.Prefix174135Three"
assert r["source_commit"]==head and r["status"]=="passed" and not r["errors"]
assert w["status"]=="PASS" and w["exit_code"]==0
assert members["inputs.json"]["sha256"]=="9dadde4d931e592f5df973e6c1c6039aab22a445b347f02cca5ffd1916f9c48d"
assert r["requested_build_modules"]==[target] and i["target_modules"]==[target]
assert c["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION" and c["head"]==head
assert i["source_closure"]==c["modules"] and len(i["source_closure"])==127 and c["module_count"]==127
sources={}
for m,v in i["source_closure"].items():
 b=z.read("source/"+v["path"]);h=H(b)
 assert h==v["sha256"]==r["source_modules_sha256"][m]
 sources[m]={"path":v["path"],"sha256":h,"bytes":len(b)}
assert len(cfg["accepted_parent_closure"])==126
for m,v in cfg["accepted_parent_closure"].items():
 assert i["source_closure"][m]==v
assert set(i["source_closure"])-set(cfg["accepted_parent_closure"])=={target}
assert i["unchanged_policy_sha256"]==c["policy_sha256"]==cfg["policy_pins"]
assert w["official_verifier_sha256"]==r["verification_script_sha256"]==cfg["policy_pins"]["tools/verify.py"]
assert r["registry_sha256"]==cfg["registry_sha256"]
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
assert sources[target]["sha256"]=="c9ce6781f58e0c4f2a5b20f649504861d1f978796daa07368ba84043f6ce66ed"
assert objects[target]["object_sha256"]=="4f540b5ffc629401e0940d70cca583f4f6e675edd1a5e85dbc64d0d2a2f74017"
a=r["endpoint_audits"]["NeutralNinePrefix174135Three"]
assert len(a["requested"])==5 and set(a["requested"])==set(a["observed_axioms"])==set(cfg["endpoints"])
log=z.read("verification.log").decode();job=(root/"job.log").read_text()
allowed={"propext","Quot.sound","Classical.choice"}
for endpoint,axioms in a["observed_axioms"].items():
 assert set(axioms)<=allowed
 mt=re.search(re.escape("'"+endpoint+"' depends on axioms:")+r"\s*\[([^\]]*)\]",log)
 assert mt and [s.strip() for s in mt.group(1).split(",")]==axioms
assert "ALL CHECKS PASSED (changed files only" in log
assert "[kernel replay] 1/1 re-checked" in log and "[axioms] 5 endpoints checked" in log
assert "can't open file" in job and "tools/audit_checkpoints.py" in job
assert H(zb) in job and "17810625639" in job
dump=lambda p,v:(root/p).write_text(json.dumps(v,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
dump("MEMBER_SHA256.json",members);dump("SOURCE_BINDINGS.json",sources)
intake={"schema":"p196-neutral174135-three-actual-byte-intake-v1","status":"PASS","original_zip":{"sha256":H(zb),"bytes":len(zb),"members":len(names)},"member_bytes_verified":146,"source_closure_verified":127,"accepted_parent_pins_unchanged":126,"nonempty_objects_verified":1,"official_fresh_kernel_replays":1,"actual_endpoint_inventories_verified":5,"all_five_inventories_visible_in_original_log":True,"input_checker_status":c["status"],"report_source_index_scope":"All 127 selected import-closure identities matched; the wider repository source index was not claimed as downloaded.","protected_policy_pins_bound_to_original_input_report":c["policy_sha256"],"original_artifact_download_count":1,"compiler_or_query_repeated":False,"whole_workflow_status":"failure","later_failure":"Missing tools/audit_checkpoints.py after successful official gate and tooling checks.","native_attempt_label_scope":"Prelaunch status retained verbatim; actual PASS is the original wrapper, report, object, replay and audit evidence."}
dump("ACTUAL_BYTE_INTAKE.json",intake)
manifest={"schema":"p196-neutral174135-three-final-manifest-v1","status":"STRICT_MATH_AND_ACTUAL_BYTE_INTAKE_PASS","repository":"taco-jpg/p196-algorithm","accepted_head":head,"base":r["base"],"run_id":51688305970,"job_id":159780245181,"strict_seconds":w["seconds"],"workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success","later_maintenance_failure":"Missing tools/audit_checkpoints.py; no effect on the previously successful mathematical gate.","artifact":{"id":17810625639,"file_id":"file_000000003cfc91f5a427058c612a9006","file_name":zp.name,"sha256":H(zb),"bytes":len(zb),"member_count":len(names)},"sources":sources,"objects":objects,"requested_modules":r["requested_build_modules"],"phases":r["phases"],"endpoint_axioms":a["observed_axioms"],"official_report":members["verification.json"],"official_log":members["verification.log"],"wrapper":members["wrapper_receipt.json"],"job_log":{"sha256":H((root/"job.log").read_bytes()),"bytes":(root/"job.log").stat().st_size},"input_sha256":members["inputs.json"]["sha256"],"registry_sha256":r["registry_sha256"],"verifier_sha256":r["verification_script_sha256"],"toolchain":r["toolchain"],"compiler_version":r["compiler_version"],"source_peer":"7d8133ee54e341fd773c7cdca1123b63f1f679a694b83e50548b1a2c2ed5244b","repair02_peer":"938ce7900ff404c3aa814c6c0ae9a3653d4904f424e5a3c78718f34ea318b1f9","upstream_boundary_manifest":"40734cac07c8040694fa36eca8228f5ba5225fadc0c1cbbbbdf37e672b050e94","intake":{"sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes())},"member_inventory":{"sha256":H((root/"MEMBER_SHA256.json").read_bytes())},"source_inventory":{"sha256":H((root/"SOURCE_BINDINGS.json").read_bytes())},"mathematical_scope":{"hypothesis":"LeftCaps228 P","independent_roots":[0,76,152],"excludes":"P (76*k.val) = [17,4,13,5] ++ T for every k : Fin 3 and arbitrary tail T","width":"arbitrary; explicit width-four padding case retained","actual_carries":"both actual forward carries and actual incoming closing edges retained","fixed_C_or_RIGHT_premise":False,"new_query":False,"runtime_activation":False},"prior_failure":{"run_id":51686319781,"head":"76f096f6fb244d0f3f014a6f8f505987d107f752","failure_commit":"46e31916ec986fd92c2c65d260e7f3de6de1b127","source_sha256":"c193a27b1d9c49a6c97d7d5811f0fa4e77e5b308e4b5da1d216584eead808ce3","status":"ordinary conditional-list elaboration failure; no accepted object/replay","original_zip_sha256":"216dbcefb73c991f8034daefed103f6d8988db2e340a54c52b2d597da2bb797a"},"native_attempt_label":w["native_attempt_status"],"P196_verdict":"UNRESOLVED"}
dump("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS","directory":str(root),"manifest_sha256":H((root/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"members":146,"source_pins":127,"objects":objects,"strict_seconds":w["seconds"],"axioms":a["observed_axioms"]}))
