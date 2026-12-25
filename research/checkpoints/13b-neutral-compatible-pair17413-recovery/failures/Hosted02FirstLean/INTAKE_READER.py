import json,sys,pathlib,hashlib,zipfile,stat
c=json.load(sys.stdin); root=pathlib.Path(c["root"]); owned=root/"owned"; extracted=root/"original"; owned.mkdir(exist_ok=True); extracted.mkdir(exist_ok=True)
H=lambda b:hashlib.sha256(b).hexdigest()
p=pathlib.Path(c["archive"]); assert p.stat().st_size==c["archive_bytes"]; assert H(p.read_bytes())==c["archive_sha256"]
members={}; contents={}
with zipfile.ZipFile(p) as z:
 infos=z.infolist(); assert len(infos)==c["member_count"]; assert len({i.filename for i in infos})==len(infos)
 for i in infos:
  r=pathlib.PurePosixPath(i.filename); assert not r.is_absolute() and ".." not in r.parts and not i.is_dir(); assert not stat.S_ISLNK(i.external_attr>>16)
  b=z.read(i); contents[i.filename]=b; members[i.filename]={"sha256":H(b),"bytes":len(b)}
  dest=extracted.joinpath(*r.parts); dest.parent.mkdir(parents=True,exist_ok=True); dest.write_bytes(b); assert H(dest.read_bytes())==H(b)
for name,key in [("verification.json","report_sha256"),("verification.log","log_sha256"),("wrapper_receipt.json","wrapper_sha256"),("inputs.json","inputs_sha256")]:
 assert members[name]["sha256"]==c[key],(name,members[name]["sha256"],c[key])
sources={}
for module,pin in c["closure"].items():
 name="source/"+pin["path"]; assert members[name]["sha256"]==pin["sha256"],module
 sources[module]={"path":pin["path"],"sha256":members[name]["sha256"],"bytes":members[name]["bytes"]}
wrapper=json.loads(contents["wrapper_receipt.json"]); report=json.loads(contents["verification.json"])
assert wrapper["status"]=="NOT_ACCEPTED" and wrapper["exit_code"]==1
assert wrapper["objects"][c["target"]]["object_exists"] is False
assert sum(name.endswith(".olean") for name in members)==9
for m,x in wrapper["objects"].items():
 if x["object_exists"]:
  n="objects/"+m.replace(".","/")+".olean"
  assert members[n]["sha256"]==x["object_sha256"] and members[n]["bytes"]==x["object_bytes"]
log=contents["verification.log"].decode(); assert "CompatiblePair17413.lean:45:2: unsolved goals" in log and "error: Lean exited with code 1" in log
receipt={"schema":"p196.failed-gate-original-byte-intake.v1","status":"PASS_FAILED_ORIGINAL_BYTE_INTAKE_NOT_MATHEMATICAL_ACCEPTANCE","run_id":c["run_id"],"job_id":c["job_id"],"artifact_id":c["artifact_id"],"source_commit":c["source_commit"],"archive_sha256":c["archive_sha256"],"archive_bytes":p.stat().st_size,"member_count":len(members),"source_count":len(sources),"target":c["target"],"target_source":sources[c["target"]],"target_object_exists":False,"fresh_replay_accepted":False,"observed_target_process_exit_code":1,"failure_location":"CompatiblePair17413.lean:45:2","existing_dependency_objects_without_new_complete_gate_acceptance":9,"failure_cause":"Literal list-append goal left unsolved in private collar split; no target object or replay.","wrapper":wrapper,"report_sha256":members["verification.json"]["sha256"],"log_sha256":members["verification.log"]["sha256"],"wrapper_sha256":members["wrapper_receipt.json"]["sha256"],"all_archive_and_extracted_hashes_match":True,"all_declared_source_pins_match":True,"compiler_invocations_in_intake":0,"checker_invocations_in_intake":0,"transition_evaluations_in_intake":0,"original_queries_in_intake":0}
for name,x in [("ACTUAL_FAILED_BYTE_INTAKE.json",receipt),("MEMBER_HASHES.json",members),("SOURCE_HASHES.json",sources),("INTAKE_CONFIG.json",c)]:
 b=(json.dumps(x,ensure_ascii=False,indent=2)+"\n").encode(); (owned/name).write_bytes(b)
print(json.dumps({"receipt_sha256":H((owned/"ACTUAL_FAILED_BYTE_INTAKE.json").read_bytes()),"members":len(members),"sources":len(sources),"target_object_exists":False,"report_keys":list(report),"phases":report.get("phases"),"errors":report.get("errors")},ensure_ascii=False))
