#!/usr/bin/env python3
"""Restore the original 84 accepted objects from retained immutable archive parts."""
import hashlib, io, json, os, pathlib, stat, time, zipfile
ROOT = pathlib.Path("/workspace/scratch/efe76f9f3d86/original12_preparation")
PLAN = ROOT / "AVAILABLE84_FIXED_RESTORE_PLAN.json"
PART_ROOT = ROOT / "repository/research/checkpoints/manager85-wide-b-core-verification/hosted-c3-prefix-f1/exact000-83-1-2/attempt2/original519545/collected"
OUT = ROOT / "available84_restore_v1"
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def checked(b, rec):
    assert len(b)==rec["bytes"], ("bytes", rec)
    assert sha(b)==rec["sha256"], ("sha256", rec)
    if rec.get("git_blob"): assert git(b)==rec["git_blob"], ("git",rec)
def main():
    started=time.monotonic()
    p=json.loads(PLAN.read_text())
    OUT.mkdir(parents=True,exist_ok=False)
    part_rows=[]; parts=[]
    for index, rec in enumerate(p["archive"]["parts"]):
        assert rec["part_index"]==index
        file=PART_ROOT/rec["label"]
        assert file.is_file() and not file.is_symlink()
        b=file.read_bytes();checked(b,rec);parts.append(b)
        part_rows.append({"path":str(file),"bytes":len(b),"sha256":sha(b),"git_blob":git(b)})
    raw=b"".join(parts)
    assert len(raw)==p["archive"]["archive_bytes"] and sha(raw)==p["archive"]["archive_sha256"]
    selected=p["selected_files"]; assert len(selected)==170
    objects=[]; sources=[]; other=[]
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names=z.namelist(); assert len(names)==len(set(names))
        for rec in selected:
            name=rec["archive_member"]; info=z.getinfo(name); b=z.read(name); checked(b,rec)
            assert f"{info.CRC:08x}"==rec["crc32"]
            role=rec["role"]
            row={"module":rec.get("module"),"role":role,"archive_member":name,
                 "bytes":len(b),"sha256":sha(b),"git_blob":git(b),"crc32":f"{info.CRC:08x}"}
            if role in ("original83_source","same_target_source"):
                dest=ROOT/rec["destination"]; assert dest.is_file() and not dest.is_symlink()
                assert dest.read_bytes()==b, ("selected_source_differs",str(dest))
                row.update(path=str(dest),action="MATCHED_ALREADY_STAGED_SELECTED_SOURCE_NO_WRITE")
                sources.append(row)
            elif role in ("original83_object","same_target_object"):
                dest=ROOT/rec["destination"]; dest.parent.mkdir(parents=True,exist_ok=True)
                assert not dest.exists() and not dest.is_symlink(), ("unexpected_existing_object",str(dest))
                with dest.open("xb") as f: f.write(b)
                os.chmod(dest,rec["mode"])
                assert dest.read_bytes()==b
                row.update(path=str(dest),mode=stat.S_IMODE(dest.stat().st_mode),
                           action="RESTORED_ORIGINAL_ACCEPTED_OBJECT_NO_REBUILD")
                objects.append(row)
            else:
                dest=OUT/("original-full-audit.lean" if role=="unchanged_full_imported_audit" else "original-input-context.json")
                with dest.open("xb") as f:f.write(b)
                assert dest.read_bytes()==b
                row.update(path=str(dest),action="PRESERVED_ORIGINAL_EVIDENCE_DATA")
                other.append(row)
    assert len(objects)==84 and len(sources)==84 and len(other)==2
    result={"schema":"manager257-current-available84-restoration-v1",
            "status":"PASS_DATA_ONLY_CURRENT_84_SOURCE_OBJECT_MATCHES",
            "fresh_host_materialization":True,"old_host_continuity":False,
            "archive":{"bytes":len(raw),"sha256":sha(raw),"parts":part_rows},
            "source_matches":sources,"restored_objects":objects,"original_evidence":other,
            "source_bytes":sum(x["bytes"] for x in sources),
            "object_bytes":sum(x["bytes"] for x in objects),
            "source_byte_changes":0,"native_calls":0,"original_provider_calls":0,
            "rebuilds":0,"replays":0,"current_execution_authority":None,
            "elapsed_seconds":time.monotonic()-started}
    data=json.dumps(result,indent=2,sort_keys=True)+"\n"
    (OUT/"CURRENT_AVAILABLE84_RESTORATION.json").write_text(data)
    print(json.dumps({k:result[k] for k in ["schema","status","source_bytes","object_bytes","native_calls","original_provider_calls","elapsed_seconds"]}))
if __name__=="__main__": main()

