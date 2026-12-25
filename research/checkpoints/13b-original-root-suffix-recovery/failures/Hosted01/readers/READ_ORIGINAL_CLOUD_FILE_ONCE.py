import json,hashlib,io,zipfile,urllib.request,stat,sys
from pathlib import Path,PurePosixPath
s=json.loads(sys.stdin.read());base=Path("/tmp/p196_publication_original_root_suffix_failed01");base.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
archive=base/s["file_name"]
if archive.exists():raw=archive.read_bytes()
else:
    with urllib.request.urlopen(s["url"],timeout=60) as response:raw=response.read(s["archive_bytes"]+1)
    assert len(raw)==s["archive_bytes"] and sha(raw)==s["archive_sha256"]
    archive.write_bytes(raw)
assert len(raw)==s["archive_bytes"] and sha(raw)==s["archive_sha256"]
assert not (base/"ACTUAL_BYTE_INTAKE.json").exists(),"completed intake must not repeat"
original=base/"original";original.mkdir(exist_ok=True);members=[]
with zipfile.ZipFile(io.BytesIO(raw)) as z:
    infos=z.infolist();assert len(infos)==90 and len({i.filename for i in infos})==90
    assert sum(i.file_size for i in infos)<20000000
    for info in infos:
        name=PurePosixPath(info.filename)
        assert not name.is_absolute() and ".." not in name.parts and not stat.S_ISLNK(info.external_attr>>16) and not info.is_dir()
        data=z.read(info);dest=original/Path(*name.parts);dest.parent.mkdir(parents=True,exist_ok=True);dest.write_bytes(data)
        members.append({"path":info.filename,"bytes":len(data),"sha256":sha(data)})
(base/"MEMBER_SHA256.json").write_text(json.dumps(members,indent=2)+"\n")
report_raw=(original/"verification.json").read_bytes();log_raw=(original/"verification.log").read_bytes();wr=(original/"wrapper_receipt.json").read_bytes()
report=json.loads(report_raw);wrapper=json.loads(wr);ic=json.loads((original/"input_check.json").read_bytes())
assert sha(report_raw)==s["wrapper"]["official_report_sha256"] and sha(log_raw)==s["wrapper"]["log_sha256"]
assert wrapper==s["wrapper"] and sha(wr)==s["wrapper_projection_sha256"]
assert sha((original/"inputs.json").read_bytes())==s["input_sha256"]
assert ic["module_count"]==75 and ic["head"]==s["head"]
sources=[]
for module,p in s["source_closure"].items():
    data=(original/"source"/p["path"]).read_bytes()
    assert sha(data)==p["sha256"] and ic["modules"][module]["sha256"]==p["sha256"],module
    sources.append({"module":module,"path":p["path"],"sha256":p["sha256"],"bytes":len(data)})
assert wrapper["status"]=="NOT_ACCEPTED" and wrapper["exit_code"]==1
assert wrapper["objects"]["P196.N228ClosingTail.RootSuffix"]["object_exists"] is False
assert not any(x["path"].startswith("objects/") for x in members)
assert report["status"]!="passed" and report["phases"]["rules"]["status"]=="passed" and report["phases"]["build"]["status"]!="passed"
assert len(wrapper["cpu_affinity"])==1 and wrapper["virtual_memory_limit_bytes"]==8589934592 and wrapper["per_process_cpu_limit_seconds"]==1200
assert wrapper["per_native_process_wall_limit_seconds"]==1210 and wrapper["whole_gate_wall_limit_seconds"]==19500
rec={"schema":"p196-root-suffix-original-failed-artifact-intake-v1","status":"COMPLETE_ORIGINAL_BYTES_BOUND_NOT_ACCEPTED","source_commit":s["head"],"run_id":51722130930,"job_id":159891064235,"artifact_id":17824070748,"file_id":s["file_id"],"archive_name":s["file_name"],"archive_sha256":s["archive_sha256"],"archive_bytes":len(raw),"member_count":90,"member_inventory_sha256":sha((base/"MEMBER_SHA256.json").read_bytes()),"source_count":len(sources),"selected_sources":sources,"new_object_exists":False,"official_report_sha256":sha(report_raw),"official_report_bytes":len(report_raw),"original_log_sha256":sha(log_raw),"original_wrapper_sha256":sha(wr),"input_check_sha256":sha((original/"input_check.json").read_bytes()),"seconds":wrapper["seconds"],"phases":report["phases"],"target_replay_and_audit":"UNREACHED","diagnostic_scope":"Original bounded verifier diagnostic. Printed sorryAx after failed elaboration is not a successful audit.","artifact_download_count":1,"archive_pass_count":1,"compiler_repetitions":0,"query_runs":0,"P196_verdict":"UNRESOLVED"}
(base/"ACTUAL_BYTE_INTAKE.json").write_text(json.dumps(rec,indent=2,ensure_ascii=False)+"\n")
(base/"SOURCE_BINDINGS.json").write_text(json.dumps(sources,indent=2)+"\n")
print(json.dumps({"status":rec["status"],"path":str(base),"member_count":90,"source_count":len(sources),"intake_sha256":sha((base/"ACTUAL_BYTE_INTAKE.json").read_bytes()),"report_keys":list(report),"phases":report["phases"],"wrapper":wrapper}))
