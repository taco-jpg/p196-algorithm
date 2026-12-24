#!/usr/bin/env python3
"""Copy-only deterministic transport of one already accepted target."""
from pathlib import Path
import gzip,hashlib,io,json,tarfile
ROOT=Path(__file__).resolve().parent
BASE=ROOT/"intake"
receipt=json.loads((BASE/"intake_receipt.json").read_text())
assert receipt["native_acceptance"] and receipt["status"]=="ORIGINAL_PRIOR11_FOUR_ENDPOINTS_ACCEPTED"
module="P196.Actual196NongrowthAdjacency.PriorElevenDivisibleFirstHitCounterexample"
accepted=receipt["accepted_targets"][module]
observed=json.loads((BASE/"observed_members.json").read_text())
stem=module.replace(".","/")
mapping={
 stem+".lean":accepted["source_member"],
 stem+".olean":accepted["object_member"],
 "audits/PriorElevenDivisibleFirstHitCounterexample.lean":accepted["audit_member"],
 "proof/result.json":"proof/result.json",
 "runtime/runtime-receipt.json":"runtime/runtime-receipt.json",
}
for stage in ("compile","replay","audit"):
 name=module.rsplit(".",1)[1]+"-"+stage+".log"
 mapping["proof/"+name]="proof/"+name
payload={};files={}
for name,original in mapping.items():
 raw=(BASE/"original"/original).read_bytes()
 pin={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}
 assert pin==observed[original]
 payload[name]=raw
 files[name]={**pin,"original_member":original,
              "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
manifest={
 "schema":"p196-copy-only-accepted-dependency-v1",
 "status":"COPY_ONLY_TRANSPORT_OF_ORIGINAL_ACCEPTED_OBJECT",
 "module":module,"source_commit":receipt["source_commit"],
 "workflow_run":receipt["workflow_run"],"workflow_job":receipt["workflow_job"],
 "artifact_id":receipt["artifact_id"],"original_archive_sha256":receipt["archive_sha256"],
 "original_archive_bytes":receipt["archive_bytes"],
 "original_primary_result":files["proof/result.json"],
 "source_sha256":accepted["source_sha256"],"object_sha256":accepted["object_sha256"],
 "object_bytes":accepted["object_bytes"],"audit_source_sha256":accepted["audit_source_sha256"],
 "axioms":accepted["axioms"],"passive_imports":receipt["passive_imports"],
 "compiler_invocations":0,"checker_invocations":0,"proof_replays":0,"files":files}
manifest_bytes=(json.dumps(manifest,indent=2,sort_keys=True)+"\n").encode()
payload["manifest.json"]=manifest_bytes
tarbytes=io.BytesIO()
with tarfile.open(fileobj=tarbytes,mode="w",format=tarfile.PAX_FORMAT) as archive:
 for name,raw in sorted(payload.items()):
  info=tarfile.TarInfo(name);info.size=len(raw);info.mtime=0
  info.uid=info.gid=0;info.uname=info.gname="";info.mode=0o444
  archive.addfile(info,io.BytesIO(raw))
destination=ROOT/"new-divisible-accepted-dependency.tar.gz"
with destination.open("xb") as stream:
 with gzip.GzipFile(filename="",fileobj=stream,mode="wb",mtime=0,compresslevel=9) as compressor:
  compressor.write(tarbytes.getvalue())
raw=destination.read_bytes()
identity={"path":str(destination),"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
 "git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
 "manifest_sha256":hashlib.sha256(manifest_bytes).hexdigest(),"members":files,
 "proof_actions":0,"source_commit":receipt["source_commit"],"workflow_run":receipt["workflow_run"]}
(ROOT/"dependency_transport_manifest.json").write_bytes(manifest_bytes)
(ROOT/"dependency_transport_receipt.json").write_text(json.dumps(identity,indent=2,sort_keys=True)+"\n")
print(json.dumps(identity))
