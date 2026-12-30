#!/usr/bin/env python3
from pathlib import Path
import hashlib,json,tarfile,io
ROOT=Path("/workspace/scratch/p196-root94-c373-residual5-native")
OUT=ROOT/"export";OUT.mkdir(exist_ok=False)
PREFIX="research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c373-residual5-original"
PREV=Path("/workspace/scratch/p196-root94-c372-local-envelope/export")
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write(name,value):
    p=OUT/name;p.write_text(json.dumps(value,indent=2,sort_keys=True)+"\n");return p
intake=json.loads((ROOT/"attempt1/selected-dependency-intake.json").read_text())
prior_index=json.loads((PREV/"complete-index.json").read_text())
prior_by_path={r["path"]:r for r in prior_index["files"]}
oldfiles={}
for r in intake["bindings"]:
    for key,ext,dirname in [("source",".lean","sources"),("object",".olean","objects")]:
        path="attempt1/target-work/"+dirname+"/"+r["module"].replace(".","/")+ext
        prev="attempt3/r94-evidence/target-work/"+dirname+"/"+r["module"].replace(".","/")+ext
        oldfiles[path]=(prev,r[key])
assert len(oldfiles)==194
allfiles=[];included=[];reused=[]
candidates=[p for p in ROOT.rglob("*") if p.is_file() and OUT not in p.parents and "__pycache__" not in p.parts]
for p in sorted(candidates):
    assert not p.is_symlink()
    rel=p.relative_to(ROOT).as_posix();b=p.read_bytes();identity=pin(b)
    row={"path":rel,**identity}
    if rel in oldfiles:
        prev,expected=oldfiles[rel]
        assert all(identity[k]==expected[k] for k in ("bytes","sha256"))
        prior=prior_by_path[prev];assert all(identity[k]==prior[k] for k in identity)
        row.update(custody="EXACT_EXISTING_C372_ARCHIVE_MEMBER",previous_commit="9ea1ee48e31fcc9cebce8c7048123db94bed82b8",previous_member=prev)
        reused.append(row)
    else:row["custody"]="NEW_ORIGINAL_BYTES_INCLUDED";included.append(row)
    allfiles.append(row)
assert len(reused)==194
ledger=json.loads((ROOT/"attempt1/dependency-scheduler.json").read_text())
assert ledger["status"]=="FAILED_WITH_PARTIAL_ACCEPTANCE" and len(ledger["accepted_modules"])==2
assert json.loads((ROOT/"attempt1/import-postcheck.json").read_text())["status"]=="passed"
index={"schema":"R94_C373_COMPLETE_RESIDUAL5_ORIGINAL_INDEX_V1","source_commit":"9ea1ee48e31fcc9cebce8c7048123db94bed82b8","run_id":ledger["run_id"],"files":allfiles,"file_count":len(allfiles),"new_original_count":len(included),"existing_original_source_object_files":194,"old_pair_count":97,"existing_original_archive":{"commit":"9ea1ee48e31fcc9cebce8c7048123db94bed82b8","prefix":"research/checkpoints/serotine94-ten-seventeen-six-20261224/evidence/c372-gseven7-local-original","archive_bytes":24755933,"archive_sha256":"0011295c931b6ad4c57f261bff6fc7fe7437c751f3cf728e66f52c8ddfd1320e","parts_manifest":"readable/export/archive-parts-1m.json","complete_index":"readable/export/complete-index.json"},"mathematical_bytes_missing":0,"native_accepted":ledger["accepted_modules"],"native_failed":ledger["failed_modules"],"native_skipped":ledger["skipped_modules"],"accepted_provider_rebuilds":0,"accepted_provider_replays":0,"p196":"UNRESOLVED"}
ip=write("complete-index.json",index)
archive=OUT/"complete-new-original-evidence.tar.gz"
with tarfile.open(archive,"w:gz") as tar:
    for row in included:
        data=(ROOT/row["path"]).read_bytes()
        info=tarfile.TarInfo(row["path"]);info.size=len(data);info.mtime=0;info.mode=0o644
        tar.addfile(info,io.BytesIO(data))
    data=ip.read_bytes();info=tarfile.TarInfo("COMPLETE_INDEX.json");info.size=len(data);info.mtime=0;info.mode=0o644;tar.addfile(info,io.BytesIO(data))
parts=[];raw=archive.read_bytes()
for i in range(0,len(raw),1024*1024):
    p=OUT/(archive.name+".part-"+str(i//(1024*1024)).zfill(4));p.write_bytes(raw[i:i+1024*1024])
    parts.append({"local_path":str(p),"path":PREFIX+"/"+p.name,**pin(p.read_bytes())})
manifest=write("archive-parts.json",{"schema":"R94_C373_NEW_ORIGINAL_ARCHIVE_PARTS_V1","archive":pin(raw),"parts":parts,"member_count":len(included)+1,"existing_originals_referenced":194})
plan=list(parts)
for row in included:
    p=ROOT/row["path"];plan.append({"local_path":str(p),"path":PREFIX+"/readable/"+row["path"],**pin(p.read_bytes())})
for p in (ip,manifest):
    plan.append({"local_path":str(p),"path":PREFIX+"/readable/export/"+p.name,**pin(p.read_bytes())})
write("upload-plan.json",plan)
write("selected-acceptances.json",[json.loads((ROOT/"attempt1"/("acceptance-"+m.split(".")[-1]+".json")).read_text()) for m in ledger["accepted_modules"]])
print(json.dumps({"files":len(allfiles),"included":len(included),"reference_only_originals":len(reused),"archive":pin(raw),"parts":len(parts),"uploads":len(plan),"upload_bytes":sum(r["bytes"] for r in plan)},indent=2))

