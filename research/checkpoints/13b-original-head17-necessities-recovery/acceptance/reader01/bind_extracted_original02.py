#!/usr/bin/env python3
"""Data-only binding of extracted original Head17 bytes; never opens the ZIP."""
import hashlib, json, os, re
from pathlib import Path
ROOT=Path("/tmp/p196_audit_head17_repair03_accepted")
ORIGINAL=ROOT/"original"
EVIDENCE=ROOT/"original_evidence"
OUT=ROOT/"acceptance"
OUT.mkdir(exist_ok=True)
HEAD="da69bf9d4dafb10594e1198c75ba2134a1caab51"
RUN=51734819444
JOB=159931915017
PROJECT="OriginalHead17Necessities"
TARGETS=["P196.N228ClosingHead17.Second","P196.N228ClosingHead17.OddSecondThird"]
def sha(b): return hashlib.sha256(b).hexdigest()
def read(p): return json.loads(p.read_bytes())
def jb(x): return (json.dumps(x,ensure_ascii=False,indent=2)+"\n").encode()
def save(name,value,raw=False):
    b=value if raw else jb(value)
    p=OUT/name
    with p.open("xb") as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes()==b
    return {"path":name,"sha256":sha(b),"bytes":len(b)}
inventory=read(ROOT/"MEMBER_INVENTORY.json")
receipt=read(ROOT/"ORIGINAL_MEMBER_PASS_COMPLETED.json")
assert receipt["status"]=="COMPLETED_ONE_ORIGINAL_MEMBER_PASS"
assert inventory["member_count"]==len(inventory["files"])==96
members={v["path"]:v for v in inventory["files"]}
assert len(members)==96
ib=(ORIGINAL/"inputs.json").read_bytes()
assert ib==(EVIDENCE/"inputs.json").read_bytes()
assert sha(ib)=="502c54fd224225392d72109f1a0ec830375bccfeeac1d6267a27016735913f88"
inputs=json.loads(ib)
rb=(ORIGINAL/"verification.json").read_bytes()
report=json.loads(rb)
wb=(ORIGINAL/"wrapper_receipt.json").read_bytes()
wrapper=json.loads(wb)
lb=(ORIGINAL/"verification.log").read_bytes()
log=lb.decode()
check=read(ORIGINAL/"input_check.json")
regb=(EVIDENCE/"OriginalHead17Necessities_registry.json").read_bytes()
reg=json.loads(regb)[PROJECT]
assert sha(regb)==inputs["file_sha256"]["lean/registry.d/OriginalHead17Necessities.json"]
assert report["source_commit"]==check["head"]==HEAD
assert report["status"]=="passed" and report["errors"]==[]
assert all(p["status"]=="passed" for p in report["phases"].values())
assert wrapper["status"]=="PASS" and wrapper["exit_code"]==0
assert wrapper["official_report_sha256"]==sha(rb) and wrapper["log_sha256"]==sha(lb)
assert set(inputs["target_modules"])==set(report["requested_build_modules"])==set(TARGETS)
assert report["requested_audit_projects"]==[PROJECT]
assert report["phases"]["build"]["selected_module_count"]==2
replay=report["phases"]["kernel_replay"]
assert replay["module_count"]==replay["requested_replay_count"]==2
assert replay["accepted_unchanged_count"]==0
assert report["phases"]["axioms"]["endpoint_entries_checked"]==7
assert check["status"]=="INPUT_HASH_CHECK_PASS_NOT_PROOF_VERIFICATION"
assert check["policy_sha256"]==inputs["unchanged_policy_sha256"]
assert wrapper["official_verifier_sha256"]==inputs["unchanged_policy_sha256"]["tools/verify.py"]
assert wrapper["cpu_affinity"]==[0]
assert wrapper["virtual_memory_limit_bytes"]==8589934592
assert wrapper["per_process_cpu_limit_seconds"]==1200
assert wrapper["per_native_process_wall_limit_seconds"]==1210
assert wrapper["whole_gate_wall_limit_seconds"]==19500
assert sha((ORIGINAL/"run_verification.py").read_bytes())==inputs["runner_unchanged_sha256"]
bindings={}
for mod,pin in inputs["source_closure"].items():
    member="source/"+pin["path"]
    item=members[member]
    raw=(ORIGINAL/member).read_bytes()
    assert sha(raw)==pin["sha256"]==item["sha256"],mod
    assert len(raw)==item["bytes"]
    assert report["source_modules_sha256"][mod]==pin["sha256"]
    assert check["modules"][mod]["sha256"]==pin["sha256"]
    bindings[mod]={"path":pin["path"],"artifact_member":member,"sha256":pin["sha256"],
                  "bytes":len(raw),"unchanged_accepted_parent":mod not in TARGETS,
                  "original_report_match":True,"original_input_check_match":True}
assert len(bindings)==78 and sum(x["unchanged_accepted_parent"] for x in bindings.values())==76
assert sum(p.endswith(".lean") for p in members)==78
objects={}
for mod in TARGETS:
    actual=wrapper["objects"][mod]
    member="objects/"+mod.replace(".","/")+".olean"
    item=members[member]
    assert actual["object_exists"] is True
    assert item["bytes"]==actual["object_bytes"] and item["bytes"]>0
    assert item["sha256"]==actual["object_sha256"]
    assert actual["source_sha256"]==bindings[mod]["sha256"]
    key=replay["accepted_module_keys"][mod]
    assert isinstance(key,str) and len(key)==64
    objects[mod]=dict(actual,artifact_member=member,fresh_replay_key=key)
assert sum(p.endswith(".olean") for p in members)==2
audit=report["endpoint_audits"][PROJECT]
assert sorted(audit["requested"])==sorted(reg["endpoints"])
assert len(audit["requested"])==7
inventories={}
for endpoint in reg["endpoints"]:
    actual=audit["observed_axioms"][endpoint]
    assert actual==["propext","Classical.choice","Quot.sound"]
    match=re.search(re.escape("'"+endpoint+"' depends on axioms:")+r"\s*\[([^\]]*)\]",log)
    if match: assert [x.strip() for x in match.group(1).split(",") if x.strip()]==actual
    inventories[endpoint]={"module":reg["endpoint_modules"][endpoint],"axioms":actual,
                          "original_report_match":True,"original_gate_log_visible":match is not None}
job=(EVIDENCE/"ORIGINAL_JOB_LOG.txt").read_bytes()
steps={x["name"]:x["conclusion"] for x in read(EVIDENCE/"JOB_STEPS.json")["steps"]}
assert steps["Verify exact inputs with unchanged official contribution gate"]=="success"
assert steps["Run repository tooling regression tests"]=="success"
assert steps["Run unchanged repository maintenance checks"]=="failure"
assert steps["Preserve exact source, successful or incomplete gate evidence"]=="success"
assert steps["Preserve authentic build and replay progress"]=="success"
maintenance=[s for s in job.decode().splitlines() if "audit_checkpoints.py" in s and "No such file or directory" in s]
assert len(maintenance)==1
artifact=read(EVIDENCE/"ARTIFACT_LIST.json")["artifacts"][0]
assert artifact["id"]==17828842347 and artifact["workflow_run"]["head_sha"]==HEAD
assert artifact["digest"]=="sha256:"+inventory["archive_sha256"]
assert artifact["size_in_bytes"]==inventory["archive_bytes"]
selected=dict(report)
selected["source_modules_sha256"]={m:report["source_modules_sha256"][m] for m in bindings}
selected["projection_scope"]={"selected_source_count":78,
    "full_original_report_source_count":len(report["source_modules_sha256"]),
    "original_report_sha256":sha(rb),"original_report_bytes":len(rb),
    "complete_original_report_preserved":"original/verification.json and unchanged original ZIP"}
files=[save("SOURCE_BINDINGS.json",bindings),save("REPORT_SELECTED.json",selected),
       save("AXIOM_INVENTORIES.json",inventories)]
for name in ["wrapper_receipt.json","verification.log","inputs.json","input_check.json"]:
    files.append(save(name,(ORIGINAL/name).read_bytes(),raw=True))
files.append(save("OriginalHead17Necessities_registry.json",regb,raw=True))
for mod in TARGETS:
    files.append(save(mod.split(".")[-1]+".lean.txt",(ORIGINAL/bindings[mod]["artifact_member"]).read_bytes(),raw=True))
for name in ["ORIGINAL_JOB_LOG.txt","JOB_STEPS.json","ARTIFACT_LIST.json","cap_search_repair03_review.json"]:
    files.append(save(name,(EVIDENCE/name).read_bytes(),raw=True))
for name in ["MEMBER_INVENTORY.json","ORIGINAL_MEMBER_PASS_COMPLETED.json"]:
    files.append(save(name,(ROOT/name).read_bytes(),raw=True))
intake={"schema":"p196-head17-repair03-actual-byte-intake-v1",
 "status":"PASS_COMPLETE_ORIGINAL_BYTES_SOURCE_OBJECT_REPLAY_AXIOMS",
 "run_id":RUN,"job_id":JOB,"head":HEAD,
 "artifact":{"artifact_id":artifact["id"],"cloud_file_id":"file_00000000f6c091f59b15f0ad29ab26b0",
             "file_name":"P196_OriginalHead17Necessities_Repair03_51734819444.zip",
             "sha256":inventory["archive_sha256"],"bytes":inventory["archive_bytes"],
             "member_count":96,"github_downloads":1,"native_deliveries":1,"member_passes":1},
 "source_count":78,"unchanged_parent_count":76,"objects":objects,
 "fresh_official_replay_count":2,"axiom_inventories":inventories,"strict_seconds":wrapper["seconds"],
 "original_report_sha256":sha(rb),"original_report_bytes":len(rb),
 "original_gate_log_sha256":sha(lb),"original_wrapper_sha256":sha(wb),"original_job_log_sha256":sha(job),
 "historical_native_attempt_label":wrapper["native_attempt_status"],
 "historical_label_scope":"Preexecution label is preserved. The actual original report, wrapper PASS, objects and replay records establish the completed gate.",
 "later_maintenance_failure":maintenance[0],"whole_workflow_pass":False,
 "source_functions":0,"compiler":0,"replay":0,"query":0,"controls":0,"P196_verdict":"UNRESOLVED"}
files.append(save("ACTUAL_BYTE_INTAKE.json",intake))
manifest={"schema":"p196-head17-repair03-final-original-manifest-v1",
 "status":"ACTUAL_BYTE_INTAKE_PASS_INDEPENDENT_FINAL_SEMANTIC_PENDING",
 "source_commit":HEAD,"run_id":RUN,"job_id":JOB,"source_closure_count":78,"unchanged_parent_count":76,
 "new_targets":2,"registered_audits":7,"target_modules":objects,"official_phases":report["phases"],
 "axiom_inventories":inventories,"strict_seconds":wrapper["seconds"],
 "inputs_sha256":sha(ib),"registry_sha256":sha(regb),"artifact":intake["artifact"],
 "original_report":selected["projection_scope"],"actual_byte_intake_sha256":sha(jb(intake)),
 "prior_semantic_peer_sha256":"4f387dc96fe2fa55d717da07d30e730af93849dd612f535f36792a78b8d6793b",
 "previous_failed_history":"ae7015925b94f61c9d590e652feb256f801a54ed",
 "source_repair_commit":"05454fd8758809acff6af3354e9a3ca7b4bbc2e0",
 "protected_policy_sha256":inputs["unchanged_policy_sha256"],"runner_sha256":inputs["runner_unchanged_sha256"],
 "scope":reg["scope"],"no_new_query":True,"runtime_application":False,"whole_workflow_pass":False,
 "later_maintenance_failure":maintenance[0],"historical_native_attempt_label":wrapper["native_attempt_status"],
 "P196_verdict":"UNRESOLVED","files":files}
mr=save("FINAL_MANIFEST.json",manifest)
print(json.dumps({"status":intake["status"],"manifest":mr,"intake_sha256":sha(jb(intake)),
 "sources":78,"parents":76,"objects":objects,"inventories":inventories,
 "strict_seconds":wrapper["seconds"],"members":96,"files_written":len(files)+1,"original_archive_passes":1}))
