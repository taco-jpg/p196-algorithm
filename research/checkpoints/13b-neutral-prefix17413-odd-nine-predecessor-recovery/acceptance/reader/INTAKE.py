import json,pathlib,zipfile,hashlib,re
root=pathlib.Path("/tmp/p196_publication_odd_nine_predecessor_accepted")
cfg=json.loads((root/"INTAKE_CONFIG.json").read_text())
H=lambda b:hashlib.sha256(b).hexdigest()
dump=lambda n,v:(root/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+"\n",encoding="utf-8")
zp=root/cfg["artifact"]["file_name"];zb=zp.read_bytes()
assert len(zb)==cfg["artifact"]["bytes"] and H(zb)==cfg["artifact"]["sha256"]
z=zipfile.ZipFile(zp);assert z.testzip() is None
names=z.namelist();assert len(names)==len(set(names))==cfg["artifact"]["members"]
out=root/"extracted";out.mkdir(exist_ok=True);members={}
for n in names:
 q=pathlib.PurePosixPath(n);assert not q.is_absolute() and ".." not in q.parts
 b=z.read(n);p=out/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
 assert H(p.read_bytes())==H(b)
 members[n]={"sha256":H(b),"bytes":len(b)}
R=lambda n:json.loads(z.read(n))
r=R("verification.json");w=R("wrapper_receipt.json");i=R("inputs.json");c=R("input_check.json")
m=cfg["module"];head=cfg["accepted_head"];count=cfg["closure_count"]
assert r["source_commit"]==head and r["base"]==cfg["base"] and r["status"]=="passed" and not r["errors"]
assert w["status"]=="PASS" and w["exit_code"]==0
assert r["requested_build_modules"]==i["target_modules"]==[m]
assert c["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION" and c["head"]==head
assert i["source_closure"]==c["modules"] and len(i["source_closure"])==c["module_count"]==count
assert members["inputs.json"]["sha256"]==cfg["input_sha256"]
assert len(cfg["accepted_parent_closure"])==count-1
for n,v in cfg["accepted_parent_closure"].items():assert i["source_closure"][n]==v
assert set(i["source_closure"])-set(cfg["accepted_parent_closure"])=={m}
sources={}
for n,v in i["source_closure"].items():
 b=z.read("source/"+v["path"]);h=H(b)
 assert h==v["sha256"]==r["source_modules_sha256"][n]
 sources[n]={"path":v["path"],"sha256":h,"bytes":len(b)}
assert sources[m]["sha256"]==cfg["source_sha256"]
assert z.read("source/"+cfg["source_path"])==cfg["expected_source"].encode()
assert i["unchanged_policy_sha256"]==c["policy_sha256"]==cfg["policy_pins"]
assert w["official_verifier_sha256"]==r["verification_script_sha256"]==cfg["policy_pins"]["tools/verify.py"]
assert H(cfg["registry_text"].encode())==cfg["registry_sha256"]==i["file_sha256"][cfg["registry_path"]]
(root/"SELECTED_REGISTRY.json").write_text(cfg["registry_text"])
for n in ["check_inputs.py","run_verification.py","WORKFLOW.pending.yml"]:
 assert members[n]["sha256"]==i["file_sha256"][cfg["recovery_directory"]+n]
assert w["official_report_sha256"]==members["verification.json"]["sha256"]==cfg["report_sha256"]
assert w["log_sha256"]==members["verification.log"]["sha256"]==cfg["log_sha256"]
assert len(w["cpu_affinity"])==1
assert [w[k] for k in ["virtual_memory_limit_bytes","per_process_cpu_limit_seconds","per_native_process_wall_limit_seconds","whole_gate_wall_limit_seconds"]]==[8589934592,1200,1210,19500]
for p in ["rules","build","kernel_replay","axioms"]:assert r["phases"][p]["status"]=="passed"
kr=r["phases"]["kernel_replay"]
assert kr["requested_replay_count"]==1 and kr["accepted_unchanged_count"]==0 and kr["incomplete_count"]==0
assert kr["accepted_module_keys"]=={m:cfg["replay_key"]}
assert set(w["objects"])=={m};obj=w["objects"][m];op="objects/"+m.replace(".","/")+".olean";ob=z.read(op)
assert obj["object_exists"] and len(ob)>0 and len(ob)==obj["object_bytes"]==cfg["object_bytes"]
assert H(ob)==obj["object_sha256"]==cfg["object_sha256"] and obj["source_sha256"]==cfg["source_sha256"]
objects={m:{**obj,"artifact_path":op,"replay_key":cfg["replay_key"]}}
audit=r["endpoint_audits"][cfg["registry_project"]]
assert set(audit["requested"])==set(audit["observed_axioms"])==set(cfg["endpoints"])
assert len(audit["requested"])==2
log=z.read("verification.log").decode();job=(root/"job.log").read_text()
for endpoint,axs in audit["observed_axioms"].items():
 assert set(axs)<={"propext","Classical.choice","Quot.sound"}
 match=re.search(re.escape("'"+endpoint+"' depends on axioms:")+r"\s*\[([^\]]*)\]",log)
 assert match and [x.strip() for x in match.group(1).split(",")]==axs
assert "ALL CHECKS PASSED (changed files only" in log and "[kernel replay] 1/1 re-checked" in log and "[axioms] 2 endpoints checked" in log
assert H(job.encode())==cfg["job_sha256"] and cfg["artifact"]["sha256"] in job and str(cfg["artifact"]["id"]) in job
assert "there will be "+str(cfg["artifact"]["members"])+" files uploaded" in job
assert "can't open file" in job and "tools/audit_checkpoints.py" in job
dump("MEMBER_SHA256.json",members);dump("SOURCE_BINDINGS.json",sources)
intake={"schema":"p196-odd-nine-predecessor-original-byte-intake-v1","status":"PASS","original_zip":cfg["artifact"],"member_bytes_verified":len(names),"source_closure_verified":count,"accepted_parent_pins_unchanged":count-1,"nonempty_objects_verified":1,"official_fresh_kernel_replays":1,"actual_endpoint_inventories_verified":2,"both_inventories_visible_in_original_log":True,"input_checker_status":c["status"],"protected_policy_pins":cfg["policy_pins"],"selected_registry_sha256":cfg["registry_sha256"],"report_scope":"Only the selected130 import identities are claimed as downloaded source bytes. The complete original report remains in the original ZIP.","original_GitHub_download_count":1,"compiler_or_query_repeated":False,"whole_workflow_status":"failure","later_failure":"Missing tools/audit_checkpoints.py after successful official verification and tooling."}
dump("ACTUAL_BYTE_INTAKE.json",intake)
keep=["status","base","source_commit","requested_build_modules","errors","toolchain","compiler_version","verification_script_sha256","registry_sha256","phases"]
selected={k:r[k] for k in keep};selected["endpoint_audits"]={cfg["registry_project"]:audit};selected["source_modules_sha256"]={n:r["source_modules_sha256"][n] for n in i["source_closure"]}
selected["ORIGINAL_REPORT"]={**members["verification.json"],"full_report_retained_in_original_zip":True,"full_repository_source_index_entries":len(r["source_modules_sha256"]),"projection_scope":"Only the selected module,130 import identities,four phases,two endpoint inventories."}
dump("REPORT_SELECTED.json",selected)
manifest={"schema":"p196-odd-nine-predecessor-final-manifest-v1","status":"STRICT_MATH_AND_ACTUAL_BYTE_INTAKE_PASS","repository":"taco-jpg/p196-algorithm","accepted_head":head,"base":r["base"],"run_id":cfg["run_id"],"job_id":cfg["job_id"],"strict_seconds":w["seconds"],"workflow_conclusion":"failure","official_verification_step":"success","tooling_step":"success","later_maintenance_failure":"Missing tools/audit_checkpoints.py; separate from the successful mathematical gate.","artifact":{**cfg["artifact"],"member_count":len(names)},"sources":sources,"objects":objects,"requested_modules":[m],"phases":r["phases"],"endpoint_axioms":audit["observed_axioms"],"official_report":members["verification.json"],"official_log":members["verification.log"],"wrapper":members["wrapper_receipt.json"],"job_log":{"sha256":H(job.encode()),"bytes":len(job.encode())},"input_sha256":members["inputs.json"]["sha256"],"aggregate_registry_report_sha256":r["registry_sha256"],"selected_registry_file_sha256":cfg["registry_sha256"],"verifier_sha256":r["verification_script_sha256"],"toolchain":r["toolchain"],"compiler_version":r["compiler_version"],"source_peer":cfg["source_peer"],"prelaunch_peer":cfg["prelaunch_peer"],"upstream_proof":cfg["upstream_proof"],"intake":{"sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes())},"member_inventory":{"sha256":H((root/"MEMBER_SHA256.json").read_bytes())},"source_inventory":{"sha256":H((root/"SOURCE_BINDINGS.json").read_bytes())},"report_selected_sha256":H((root/"REPORT_SELECTED.json").read_bytes()),"mathematical_scope":cfg["scope"],"native_attempt_label":w["native_attempt_status"],"prior_failure":None,"P196_verdict":"UNRESOLVED"}
dump("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":"PASS","manifest_sha256":H((root/"FINAL_MANIFEST.json").read_bytes()),"intake_sha256":H((root/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"members":len(names),"sources":count,"objects":objects,"seconds":w["seconds"],"axioms":audit["observed_axioms"]}))
