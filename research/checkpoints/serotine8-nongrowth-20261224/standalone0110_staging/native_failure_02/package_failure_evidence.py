#!/usr/bin/env python3
"""Portable original failure evidence; no compilation or replay."""
import gzip,hashlib,io,json,tarfile,zipfile
from pathlib import Path
def identity(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def blob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def jsonbytes(v):return (json.dumps(v,sort_keys=True,indent=2)+"\n").encode()
p=Path(__file__).resolve().parent
original=p/"original_artifact.zip";raw=original.read_bytes()
assert identity(raw)=={"bytes":24952635,"sha256":"11b04c6ad455ad8b2132f564452bc93fca8fc547f3e349409242903a01b18296"}
archive_identity={"artifact_id":17803408747,"run_id":51675272368,"source_commit":"66f011358f31ea2e2963ffc50b1230de900d7fa5",**identity(raw)}
entries={};members=[]
with zipfile.ZipFile(original) as z:
 for info in z.infolist():
  b=z.read(info.filename)
  members.append({"path":info.filename,**identity(b),"zip_crc32":format(info.CRC,"08x"),"zip_compressed_bytes":info.compress_size,"zip_compression":info.compress_type})
  name=info.filename;base="_temp/r8-0110-run/"
  if name.startswith(base+"evidence/") or name.startswith(base+"targets/") or name.startswith(base+"work/new_sources/") or name.startswith("_temp/r8-0110-preflight/") or name=="_temp/r8-runtime-hydration.json":
   entries[name]=b
assert len(members)==221
control=json.loads(entries["_temp/r8-0110-run/evidence/control.json"])
result=json.loads(entries["_temp/r8-0110-run/evidence/result.json"])
assert result["native_processes"]==1 and result["completed"]==[] and result["old_compiles"]==result["old_replays"]==0
sources=[]
for target in control["targets"]:
 name="_temp/r8-0110-run/work/new_sources/"+target["module"].replace(".","/")+".lean"
 b=entries[name];assert identity(b)=={k:target[k] for k in ("bytes","sha256")}
 sources.append({"module":target["module"],"archive_member":name,**identity(b),"verification_status":"No target completed strict compilation or replay in this failed run"})
original_manifest={"schema":"original0110-original-failed-zip-member-manifest-v1","original_archive":archive_identity,
 "manifest_origin":"Computed by reading every member of the untouched original downloaded ZIP; not a native verification receipt.",
 "archive_member_count":len(members),"archive_members":members}
(p/"original_zip_manifest.json").write_bytes(jsonbytes(original_manifest))
refs={"schema":"original0110-original-dependency-references-v1",
 "origin_control_sha256":identity(entries["_temp/r8-0110-run/evidence/control.json"])["sha256"],
 "original_dependency_count":78,"original_dependency_archives":control["original_archives"],
 "original_runtime":control["runtime"],"original_runtime_hydration":control["runtime_hydration"],
 "qualification":"Original dependency objects retain their existing proof credit. This portable failure archive contains no old object copies or runtime binaries."}
(p/"original_dependency_references.json").write_bytes(jsonbytes(refs))
(p/"original_artifact_identity.json").write_bytes(jsonbytes(archive_identity))
for name in ["artifact_intake.json","original_zip_manifest.json","original_dependency_references.json","original_artifact_identity.json"]:
 entries["intake/"+name]=(p/name).read_bytes()
manifest={"schema":"original0110-portable-failure-evidence-v1","status":"FAILED_FIRST_NEW_COMPILE_NO_COHORT_ACCEPTANCE",
 "original_archive":archive_identity,"portable_archive_is_not_original_zip":True,
 "actual_raw_receipt_source_members":len(entries)-4,"new_sources":sources,"new_targets_compiled":0,"new_targets_replayed":0,
 "actual_native_processes":1,"old_compiles":0,"old_replays":0,"native_processes_this_packaging":0,
 "source_changes_this_packaging":0,"all_original_receipt_bytes_preserved":True,
 "qualification":"The sorryAx print belongs to the rejected compilation diagnostic; no endpoint is established by this run.",
 "archive_members":[{"path":n,**identity(b)} for n,b in sorted(entries.items())]}
entries["portable_evidence_manifest.json"]=jsonbytes(manifest)
path=p/"portable_failure_evidence.tar.gz"
with path.open("wb") as stream:
 with gzip.GzipFile(filename="",mode="wb",compresslevel=9,mtime=0,fileobj=stream) as gz:
  with tarfile.open(fileobj=gz,mode="w|",format=tarfile.USTAR_FORMAT) as tar:
   for name,data in sorted(entries.items()):
    t=tarfile.TarInfo(name);t.size=len(data);t.mtime=t.uid=t.gid=0;t.uname=t.gname="";t.mode=0o644;t.type=tarfile.REGTYPE;tar.addfile(t,io.BytesIO(data))
data=path.read_bytes();external={**manifest,"portable_archive":{**identity(data),"git_blob":blob(data)},
 "files":{"portable_failure_evidence.tar.gz":identity(data)},
 "archive_members":[{"path":n,**identity(b)} for n,b in sorted(entries.items())]}
(p/"portable_failure_evidence_manifest.json").write_bytes(jsonbytes(external))
with tarfile.open(path,"r:gz") as tar:
 assert sorted(t.name for t in tar)==sorted(entries)
 for t in tar:
  assert tar.extractfile(t).read()==entries[t.name]
print(json.dumps({"status":external["status"],"original_archive":archive_identity,"portable_archive":external["portable_archive"],"portable_members":len(entries),"original_zip_members":len(members),"new_sources":len(sources)}))
