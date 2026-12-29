#!/usr/bin/env python3
"""Portable preparation custody only. No compiler/checker subprocess is created."""
import base64,gzip,hashlib,io,json,pathlib,tarfile
R=pathlib.Path(__file__).resolve().parent
p=json.loads((R/"PLAN.json").read_text())
assert p["execution_enabled"] is False
assert not (R/"RESULT.json").exists() and not (R/"NATIVE_ATTEMPT_STARTED.json").exists()
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_identity":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
files=["INPUT.json","CONTROLLER.py","PLAN.json","PREPARATION.json","ACTIVATION_REQUIRED.json","VALIDATE_PREPARATION.py","STATIC_VALIDATION.json","construction-history/CONTROLLER.R0.py","construction-history/HISTORY.json","README.md","PACKAGE.py","DECODE.py"]
files += ["history/"+n for n in ["RESULT.json","PLAN.json","INPUT.json","RUN.py"]]
for f in p["fixtures"]:
    if f["role"] in ["selected-source","selected-audit","selected-olean","selected-ilean","accepted-source"]:
        rel=str(pathlib.Path(f["local"]["path"]).relative_to(R))
        b=(R/rel).read_bytes();h=pin(b)
        assert h["git_blob_identity"]==f["local"]["git_blob"]
        files.append(rel)
old=json.loads((R/"history/RESULT.json").read_text())
for s in old["stages"]:
    for k in ["stdout","stderr"]:
        rec=s[k];b=pathlib.Path(rec["path"]).read_bytes()
        assert pin(b)["git_blob_identity"]==rec["git_blob"]
        rel="history/logs/"+str(s["index"])+"-"+s["name"]+"."+k
        dst=R/rel;dst.parent.mkdir(exist_ok=True)
        with dst.open("xb") as out:out.write(b)
        files.append(rel)
members=[{"path":name,**pin((R/name).read_bytes())} for name in sorted(set(files))]
buf=io.BytesIO()
with tarfile.open(fileobj=buf,mode="w",format=tarfile.PAX_FORMAT) as tf:
    for rec in members:
        b=(R/rec["path"]).read_bytes();ti=tarfile.TarInfo(rec["path"]);ti.size=len(b);ti.mode=0o644;ti.mtime=0;ti.uid=0;ti.gid=0
        tf.addfile(ti,io.BytesIO(b))
archive=gzip.compress(buf.getvalue(),mtime=0)
(R/"preparation.tar.gz").write_bytes(archive)
encoded=base64.b64encode(archive);parts=[]
for i,off in enumerate(range(0,len(encoded),120000),1):
    name=f"parts/ARCHIVE.{i:02}.b64";dest=R/name;dest.parent.mkdir(exist_ok=True)
    b=encoded[off:off+120000]
    with dest.open("xb") as out:out.write(b)
    parts.append({"path":name,**pin(b)})
manifest={"schema":"mlow-disabled-continuation-portable-custody-v1","status":"DISABLED_PENDING_ALLOCATION_AND_ACTIVATION","members":members,"encoded_parts":parts,
 "archive":{"path":"preparation.tar.gz",**pin(archive),"standalone_git_creation_claim":False},
 "selected_object":p["selected"]["object"],
 "accepted_dependency_objects_omitted_from_archive":{"reason":"existing immutable portable authority reused without duplicating binaries","complete":"a8a95bb529f8345c0f9a080a9029c03afeb6a95b","fixtures":[f for f in p["fixtures"] if f["role"]=="accepted-object"]},
 "runtime_not_duplicated":p["runtime"],"native_processes_created":0,"ledger":p["ledger"]}
with (R/"CUSTODY_MANIFEST.json").open("x") as out:out.write(json.dumps(manifest,indent=2)+"\n")
report={"status":manifest["status"],"members":len(members),"parts":parts,"archive":manifest["archive"],"native_processes_created":0,"old_result":"c6ad4d24cae65bb11048e2af679df51001ed1c38","new_result_exists":(R/"RESULT.json").exists()}
with (R/"PACKAGE_REPORT.json").open("x") as out:out.write(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
