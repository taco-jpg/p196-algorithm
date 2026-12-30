#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,tarfile,io
ROOT=Path("/workspace/scratch/p196-root94-c374-residual2-native")
OUT=ROOT/"export";OUT.mkdir(exist_ok=False)
PREFIX="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c374-residual2-original"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(name,value):
    p=OUT/name;p.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");return p
previous=json.loads(Path("/workspace/scratch/p196-root94-c373-residual5-native/export/complete-index.json").read_text())
previous_by={r["path"]:r for r in previous["files"]}
intake=json.loads((ROOT/"attempt1/selected-dependency-intake.json").read_text())
old={}
for r in intake["bindings"]:
 for key,ext,directory in [("source",".lean","sources"),("object",".olean","objects")]:
    name="attempt1/target-work/"+directory+"/"+r["module"].replace(".","/")+ext
    old[name]=r[key]
assert len(old)==198
allfiles=[];included=[];reused=[]
for p in sorted(ROOT.rglob("*")):
 if not p.is_file() or OUT in p.parents or "__pycache__" in p.parts:continue
 assert not p.is_symlink();rel=p.relative_to(ROOT).as_posix();data=p.read_bytes();identity=pin(data);row={"path":rel,**identity}
 if rel in old:
    expected=old[rel];prev=previous_by[rel]
    assert all(identity[k]==expected[k] for k in ("bytes","sha256"))
    assert all(identity[k]==prev[k] for k in identity)
    if prev["custody"]=="EXACT_EXISTING_C372_ARCHIVE_MEMBER":
      row.update(custody="EXACT_EXISTING_C372_ARCHIVE_MEMBER",previous_commit=prev["previous_commit"],previous_member=prev["previous_member"])
    else:
      row.update(custody="EXACT_EXISTING_C373_RAW_FILE",previous_commit="f6e52b587d8a4a13fa66034c7db7182c40b0e587",previous_path="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c373-residual5-original/readable/"+rel)
    reused.append(row)
 else:row["custody"]="NEW_ORIGINAL_BYTES_INCLUDED";included.append(row)
 allfiles.append(row)
assert len(reused)==198
ledger=json.loads((ROOT/"attempt1/dependency-scheduler.json").read_text())
assert ledger["status"]=="PASSED_ALL_TARGETS" and len(ledger["accepted_modules"])==2
assert json.loads((ROOT/"attempt1/import-postcheck.json").read_text())["status"]=="passed"
index={"schema":"R94_C374_COMPLETE_RESIDUAL2_ORIGINAL_INDEX_V1","source_commit":"f6e52b587d8a4a13fa66034c7db7182c40b0e587","run_id":ledger["run_id"],"files":allfiles,"file_count":len(allfiles),"new_original_count":len(included),"existing_original_source_object_files":198,"old_pair_count":99,"prior_complete_index":{"commit":"f6e52b587d8a4a13fa66034c7db7182c40b0e587","path":"research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c373-residual5-original/readable/export/complete-index.json","blob":"e4fdeb06951591972227fffa92ec59c5ea318b07"},"mathematical_bytes_missing":0,"native_accepted":ledger["accepted_modules"],"accepted_provider_rebuilds":0,"accepted_provider_replays":0,"wrapper_materialization":"Actual executed wrapper has exactly one final LF beyond published template; complete AST equality and source-mount failures are preserved in actual-wrapper-materialization-qualification.json.","p196":"UNRESOLVED"}
ip=write("complete-index.json",index)
archive=OUT/"complete-new-original-evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tar:
 for row in included:
    data=(ROOT/row["path"]).read_bytes();info=tarfile.TarInfo(row["path"]);info.size=len(data);info.mtime=0;info.mode=0o644;tar.addfile(info,io.BytesIO(data))
 data=ip.read_bytes();info=tarfile.TarInfo("COMPLETE_INDEX.json");info.size=len(data);info.mtime=0;info.mode=0o644;tar.addfile(info,io.BytesIO(data))
parts=[];data=archive.read_bytes()
for i in range(0,len(data),1024*1024):
 p=OUT/(archive.name+".part-"+str(i//(1024*1024)).zfill(4));p.write_bytes(data[i:i+1024*1024]);parts.append({"local_path":str(p),"path":PREFIX+"/"+p.name,**pin(p.read_bytes())})
manifest=write("archive-parts.json",{"schema":"R94_C374_NEW_ORIGINAL_ARCHIVE_PARTS_V1","archive":pin(data),"parts":parts,"member_count":len(included)+1,"existing_originals_referenced":198})
plan=list(parts)
for row in included:
 p=ROOT/row["path"];plan.append({"local_path":str(p),"path":PREFIX+"/readable/"+row["path"],**pin(p.read_bytes())})
for p in (ip,manifest):plan.append({"local_path":str(p),"path":PREFIX+"/readable/export/"+p.name,**pin(p.read_bytes())})
write("upload-plan.json",plan)
write("selected-acceptances.json",[json.loads((ROOT/"attempt1"/("acceptance-"+m.split(".")[-1]+".json")).read_text()) for m in ledger["accepted_modules"]])
print(json.dumps({"files":len(allfiles),"included":len(included),"reference_only_originals":len(reused),"archive":pin(data),"parts":len(parts),"uploads":len(plan),"upload_bytes":sum(r["bytes"] for r in plan)},indent=2))

