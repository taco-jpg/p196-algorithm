
import pathlib,hashlib,json,tarfile,io
root=pathlib.Path("/tmp/p196_semantic_fourth_cache_51647422286")
h=lambda b:hashlib.sha256(b).hexdigest()
read=lambda n:(root/n).read_bytes()
m=json.loads(read("extraction.json")); b=json.loads(read("binding.json")); hit=json.loads(read("cache-status.json"))
receipt_raw=read("original-verification.json"); receipt=json.loads(receipt_raw)
assert m["status"]=="ORIGINAL_CACHE_OUTPUTS_RECOVERED"
assert m["source_commit"]=="ea260a2412f0c3f4a9020ee1436dffc15879547c"
assert m["extraction_workflow_source"]=="f900e5749cd6e0aba38e1f34936fe3a3fb3d20a1" and m["extraction_run_id"]==51647422286
assert m["original_run_id"]==51629654292 and m["original_job_id"]==159585542209
assert m["original_run_conclusion"]=="failure" and m["original_mathematical_receipt_status"]=="passed"
assert h(receipt_raw)=="b67531c32e47f48ea14b3c87f3f6d8ae6489f7e1341d2cd46553564412c5eabb"
assert receipt["status"]=="passed" and receipt["errors"]==[] and receipt["source_commit"]==m["source_commit"]
assert hit["cache_hit"]=="true" and hit["primary_key"]==hit["matched_key"]==m["cache_key"]
assert m["compiler_checker_verifier_invocations"]==[]
for k in ["c_outputs_generated_during_extraction","cache_files_modified","cache_saved","ledger_entries_synthesized","new_mathematical_acceptance_claimed"]: assert m[k] is False
original_run=json.loads(read("original-run.json")); original_job=json.loads(read("original-job.json"))
assert original_run["id"]==51629654292 and original_run["head_sha"]==m["source_commit"] and original_run["conclusion"]=="failure"
assert original_job["id"]==159585542209 and original_job["run_id"]==51629654292 and original_job["head_sha"]==m["source_commit"] and original_job["conclusion"]=="failure"
steps={s["number"]:s for s in original_job["steps"]}
assert all(steps[i]["conclusion"]=="success" for i in [6,7,8,15])
archive=read("recovered-original-cache-outputs.tar.gz")
assert len(archive)==m["archive"]["bytes"] and h(archive)==m["archive"]["sha256"]
with tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") as t:
 infos=t.getmembers()
 assert len(infos)==len({i.name for i in infos})==len(m["files"])
 assert all(i.isfile() and not i.issym() and not i.islnk() and not pathlib.PurePosixPath(i.name).is_absolute() and ".." not in pathlib.PurePosixPath(i.name).parts for i in infos)
 members={i.name:t.extractfile(i).read() for i in infos}
assert set(members)=={r["path"] for r in m["files"]}
for r in m["files"]: assert len(members[r["path"]])==r["bytes"] and h(members[r["path"]])==r["sha256"]
for n in ["original-verification.json","binding.json","cache-status.json"]: assert members["evidence/"+n]==read(n)
ledger_raw=members["lean/.lake/kernel-replay-ok.json"]; ledger=json.loads(ledger_raw)
assert h(ledger_raw)==m["actual_ledger"]["sha256"] and len(ledger_raw)==m["actual_ledger"]["bytes"]
assert m["actual_ledger"]["inserted_or_modified"] is False
keys={"P196.W20ScalarT240.OuterFourth53Finite":"17cbee37368dc3a857bba207038e26722989d69cbe969cc6cbe19272837b320b","P196.W20ScalarT240.OuterFourth53":"165a1d01cf8c6b359fbadca903833a224ba90c168f13e1edd723f2e6519ddd74"}
for module,key in keys.items():
 stem="lean/.lake/build/lib/lean/"+module.replace(".","/")
 assert ledger[module]==key==m["objects"][module]["actual_object_key"]
 assert h(b["toolchain"].encode()+members[stem+".olean"]+members[stem+".trace"])==key
 source="lean/"+module.replace(".","/")+".lean"
 assert h(members[source])==receipt["source_modules_sha256"][module]
 c=m["generated_c_outputs"][module]
 assert c["present"] is True and len(members[c["path"]])==c["bytes"] and h(members[c["path"]])==c["sha256"]
 (root/(module.rsplit(".",1)[1]+".c")).write_bytes(members[c["path"]])
(root/"kernel-replay-ok.json").write_bytes(ledger_raw)
summary={"status":"AUTHENTICATED_ACTUAL_ORIGINAL_CACHE_RECOVERY","artifact":{"id":17793123032,"bytes":976351,"sha256":h(read("original-fourth53-cache-51647422286-1.zip"))},"archive":m["archive"],"member_count":len(members),"generated_c_outputs":m["generated_c_outputs"],"actual_ledger":{"bytes":len(ledger_raw),"sha256":h(ledger_raw),"entries":len(ledger),"selected":{k:ledger[k] for k in keys}},"all_archive_member_hashes_verified":True,"actual_object_keys_recomputed":True,"original_receipt_bytes_unchanged":True,"no_compiler_checker_or_verifier_rerun":True,"source":m["source_commit"],"extraction_source":m["extraction_workflow_source"],"extraction_run":m["extraction_run_id"]}
(root/"LOCAL_AUTHENTICATION.json").write_text(json.dumps(summary,indent=2)+"\n")
print(json.dumps({"authentication":summary,"extraction":m,"binding":b,"cache_status":hit},indent=2))
