#!/usr/bin/env python3
"""Exact custody construction only. Does not execute Lean or source proofs."""
import base64,gzip,hashlib,io,json,pathlib,tarfile
root=pathlib.Path(__file__).resolve().parent
d=json.loads((root/"CUSTODY_INPUT.json").read_text())
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_identity":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
members=[]
for f in d["files"]:
    b=(root/f["path"]).read_bytes();p=pin(b)
    assert p["git_blob_identity"]==f["expected_git"],f["path"]
    members.append({"path":f["path"],"kind":f["kind"],**p})
for name in ["GRAPH_R2.json","CUSTODY_INPUT.json","QUALIFICATIONS.md","BUILD_CUSTODY.py","DECODE.py"]:
    members.append({"path":name,"kind":"custody-metadata",**pin((root/name).read_bytes())})
members.sort(key=lambda x:x["path"])
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode="w",format=tarfile.PAX_FORMAT) as tf:
    for p in members:
        b=(root/p["path"]).read_bytes();t=tarfile.TarInfo(p["path"]);t.size=len(b);t.mode=0o644;t.mtime=0;t.uid=0;t.gid=0
        tf.addfile(t,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),mtime=0)
(root/"custody.tar.gz").write_bytes(archive)
encoded=base64.b64encode(archive);parts=[]
for i,off in enumerate(range(0,len(encoded),120000),1):
    name=f"parts/ARCHIVE.{i:02}.b64";p=root/name;p.parent.mkdir(exist_ok=True)
    b=encoded[off:off+120000]
    with p.open("xb") as f:f.write(b)
    parts.append({"path":name,**pin(b)})
manifest={"schema":"direct386-jk-r2-portable-custody-v1","archive":{"path":"custody.tar.gz",**pin(archive),"standalone_git_creation_claim":False},"members":members,"encoded_parts":parts,"native_execution":0,"source_proof_comparisons_replayed":0}
with (root/"CUSTODY_MANIFEST.json").open("x") as f:f.write(json.dumps(manifest,indent=2)+"\n")
report={"status":"EXACT_BYTE_CUSTODY_CONSTRUCTED","members":len(members),"literal_source_and_audit_copies":len(d["files"]),"archive":manifest["archive"],"parts":parts,"native_execution":0,"proof_changes":0}
with (root/"CUSTODY_REPORT.json").open("x") as f:f.write(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
