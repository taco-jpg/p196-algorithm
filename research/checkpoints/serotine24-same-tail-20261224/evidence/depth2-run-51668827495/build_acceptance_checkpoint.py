#!/usr/bin/env python3
"""Package exact completed evidence and the accepted pair; no native verification."""
from pathlib import Path
import hashlib,json,zipfile
BASE=Path(__file__).resolve().parent; SNAP=BASE/"snapshot"
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def record(p):
    p=Path(p);return {"path":str(p.relative_to(BASE)),"bytes":p.stat().st_size,"sha256":sha(p)}
def save(p,b):
    if p.exists():assert p.read_bytes()==b, str(p)
    else:p.write_bytes(b)
a=read(SNAP/"gate/hosted_full_gate_acceptance.json")
rootreview=BASE/"root_actual_acceptance_review.json"; protocol=BASE/"actual_protocol_review.json"
assert a["status"]=="FULL_GATE_PASS"
assert sha(rootreview)=="ea8f136ed474bc413a6dcb88b0aa5b2237805fad6b686d84d163b4ac17f72e01"
assert sha(protocol)=="f0c12710c7090594e367d28c8edf419206885ed04cea860b8070bf809acd0649"
module="P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion"
source=SNAP/("new-module/"+module+".lean.txt");obj=SNAP/("new-module/"+module+".olean")
assert sha(source)==a["source_sha256"] and sha(obj)==a["object_sha256"]
assert sha(BASE/"original-final.zip")=="b27a0a72e739f5e7529b8d9362ee8ff37b684cd37f0c1a068d8f1f37c610bae2"
intake={"schema":"p196-width2-actual-inlet-accepted-intake-v1","status":"PASS_PRIOR_ACCEPTED_MODULE","module":a["module"],"source":record(source),"object":record(obj),"source_sha256":a["source_sha256"],"object_sha256":a["object_sha256"],"source_carrier_member":"accepted/"+module+".lean","object_carrier_member":"accepted/"+module+".olean","source_original":"/workspace/scratch/ee28969dc423/evidence/depth2_repair_gate/overlay/"+module+".lean","object_original":"/workspace/scratch/ee28969dc423/evidence/depth2_repair_gate/overlay/"+module+".olean","acceptance":record(SNAP/"gate/hosted_full_gate_acceptance.json"),"root_full_artifact_source_review":record(rootreview),"independent_protocol_review":record(protocol),"artifact_manifest":record(SNAP/"artifact_manifest.json"),"artifact_intake":record(BASE/"artifact_intake.json"),"raw_original_archive":record(BASE/"original-final.zip"),"original_to_snapshot_locator":"snapshot/artifact_manifest.json: files[].original -> files[].snapshot; all references are SHA-bound","run_id":51668827495,"job_id":159715849823,"artifact_id":17802227615,"head":a["github_sha"],"controller_sha256":a["controller_sha256"],"host_manifest_sha256":a["host_manifest_sha256"],"input_snapshot_sha256":a["input_snapshot_sha256"],"accepted_old_pairs":103,"actual_input_files":298,"strict_compile_stages":1,"same_object_replay_stages":1,"imported_audit_groups":11,"imported_endpoint_count":31,"endpoints":a["endpoints"],"limits":a["limits"],"receipt_references":a["receipts"],"old_rebuilds":0,"old_replays":0,"intake_new_proof_processes":0,"p196_status":"UNRESOLVED","statement_scope":"No23-edge original Step path at phases0..22 on the same bounded complete two-cell free rows with actual physical high inlets. No arbitrary-width or P196 resolution claim.","failed_source_history":{"source_sha256":"703ea3e02342a4e087a239ea399114dbd6af7e37f710334a549b8a980fd45d7f","run_id":51663436079,"checkpoint_commit":"33b9e3866cd5dd547f30250c77dee3aaecc031c3","repair":"One deprecated alias List.length_eq_zero changed to List.length_eq_zero_iff;31 statements and24 domains retained."}}
save(BASE/"accepted_intake.json",(json.dumps(intake,indent=2,sort_keys=True)+"\n").encode())
files={}
for name in ["original-final.zip","artifact_intake.json","intake_artifact.py","root_actual_acceptance_review.json","root_actual_acceptance_review.py","audit_actual_protocol.py","actual_protocol_review.json","actual_job.log","actual_job_metadata.json","accepted_intake.json","build_acceptance_checkpoint.py"]:
    files[name]=(BASE/name).read_bytes()
parent=BASE.parent/"depth2_repair_hosted"
for name in ["actual_activation_receipt.json","packet_publication_receipt.json"]:
    files["history/"+name]=(parent/name).read_bytes()
files["accepted/"+module+".lean"]=source.read_bytes()
files["accepted/"+module+".olean"]=obj.read_bytes()
archive=BASE/"verified_acceptance_carrier.zip"
temporary=BASE/"verified_acceptance_carrier.zip.part"
with zipfile.ZipFile(temporary,"w",compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
    for name,b in sorted(files.items()):
        info=zipfile.ZipInfo(name,(1980,1,1,0,0,0));info.compress_type=zipfile.ZIP_DEFLATED;info.external_attr=0o100644<<16
        z.writestr(info,b,compress_type=zipfile.ZIP_DEFLATED,compresslevel=9)
if archive.exists():
    assert archive.read_bytes()==temporary.read_bytes()
    temporary.unlink()
else:temporary.replace(archive)
with zipfile.ZipFile(archive) as z:
    assert set(z.namelist())==set(files)
    for name,b in files.items():assert z.read(name)==b
checkpoint={"schema":"p196-width2-accepted-evidence-checkpoint-v1","status":"FULL_GATE_PASS_EXACT_EVIDENCE_PRESERVED","parent_commit":a["github_sha"],"carrier":record(archive),"carrier_members":[{"path":n,"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()} for n,b in sorted(files.items())],"raw_archive":record(BASE/"original-final.zip"),"raw_archive_members":243,"accepted_intake":record(BASE/"accepted_intake.json"),"source":record(source),"object":record(obj),"acceptance":record(SNAP/"gate/hosted_full_gate_acceptance.json"),"root_review":record(rootreview),"protocol_review":record(protocol),"graph_queries":0,"new_proof_processes_for_packaging":0,"old_rebuilds":0,"old_replays":0,"p196_status":"UNRESOLVED"}
save(BASE/"checkpoint_manifest.json",(json.dumps(checkpoint,indent=2,sort_keys=True)+"\n").encode())
print(json.dumps({"status":checkpoint["status"],"carrier":checkpoint["carrier"],"members":len(files),"accepted_intake":checkpoint["accepted_intake"],"checkpoint_sha256":sha(BASE/"checkpoint_manifest.json")}))
