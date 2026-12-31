"""Lossless copy-only custody of the actual E1 object; no Lean or provider action."""
import base64,hashlib,json,os,stat,zlib
from pathlib import Path
W=Path("/workspace/scratch/5c8c105226cc/local_firstentry_e1_v3")
E=W/"contexts/a0/evidence"
MODULE="P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn"
SOURCE="e1b0000cbe677da2b3cf47d6563ce20d5a7b899b"
OUT=Path("/workspace/scratch/5c8c105226cc/e1_actual_object_custody")
def need(c,m):
    if not c:raise RuntimeError(m)
def pin(b):
    return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
            "git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def read(p):
    s=p.lstat();need(stat.S_ISREG(s.st_mode) and not p.is_symlink(),"Not an original regular file")
    b=p.read_bytes();t=p.lstat()
    need((s.st_size,s.st_ino,s.st_mtime_ns)==(t.st_size,t.st_ino,t.st_mtime_ns),"Original changed")
    return b
def enc(x):return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def save(name,b):
    p=OUT/name
    with p.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
    need(read(p)==b,"Copy changed");return pin(b)
rraw=read(E/"LEAN_VERIFICATION.json");fraw=read(E/"COMPLETION.json")
R=json.loads(rraw);F=json.loads(fraw)
need(F["accepted"] is True and F["source"]==SOURCE and F["module"]==MODULE and
     F["status"]==R["status"]=="PASS_LOCAL_ALL_FOUR_GATES" and F["result"]==pin(rraw),
     "Wrong actual four-gate outcome")
need([x["kind"] for x in R["stages"]]==["compile","default_replay","imported_axiom_audit","full_literal_audit"]
     and all(x["status"]=="PASS" for x in R["stages"]),"Missing actual gate")
need(R["canonical_pool_admission"] is False and len(R["generated_objects_preserved"])==1,
     "Wrong actual scope")
row=R["generated_objects_preserved"][0]
p=E/row["path"]
need(row["module"]==MODULE and row["component_accepted"] is True and
     p==E/"objects"/Path(*MODULE.split(".")).with_suffix(".olean"),"Wrong target object")
b=read(p);rp=pin(b)
need(rp=={"bytes":row["bytes"],"sha256":row["sha256"],"git_blob":row["logical_git_blob"]},
     "Original result/object identity mismatch")
work=W/"contexts/a0/work/objects"/Path(*MODULE.split(".")).with_suffix(".olean")
need(pin(read(work))==rp,"Same original work object changed")
entry_path=Path(R["source_consumption"]["path"]);entry=read(entry_path)
need(pin(entry)==F["source_consumption"]==R["source_consumption"]["pin"],"Original source entry changed")
need(json.loads(entry)["source"]==SOURCE,"Source entry mismatch")
compressed=zlib.compress(b,9);need(zlib.decompress(compressed)==b,"Compression round trip failed")
carrier=enc({"schema":"p196.lossless-original-olean-carrier.v1","module":MODULE,"source":SOURCE,
             "raw":rp,"raw_permissions":stat.S_IMODE(p.stat().st_mode),"codec":"zlib-base64",
             "compressed":{"bytes":len(compressed),"sha256":hashlib.sha256(compressed).hexdigest()},
             "data":base64.b64encode(compressed).decode("ascii"),
             "original_result":pin(rraw),"original_completion":pin(fraw),
             "original_source_entry":pin(entry),"canonical_pool_admission":False})
OUT.mkdir(parents=True,exist_ok=False)
cp=save("TARGET_OBJECT.zlib.base64.json",carrier)
receipt={"schema":"p196.fresh-e1.actual-object-custody.v1","status":"PASS_LOSSLESS_ORIGINAL_OBJECT_CUSTODY",
         "module":MODULE,"source":SOURCE,"actual_original_session":9910,
         "original_outcome":pin(rraw),"original_completion":pin(fraw),"original_source_entry":pin(entry),
         "raw":rp,"carrier":cp,"carrier_path":"TARGET_OBJECT.zlib.base64.json",
         "original_evidence_path":str(p),"same_original_work_path":str(work),
         "same_object_equality":True,"compression_round_trip":True,
         "actual_gate_statuses":[x["status"] for x in R["stages"]],
         "raw_git_id_kind":"LOGICAL_GIT_ID_OF_ORIGINAL_BYTES_NOT_A_CLAIM_OF_RAW_GIT_PUBLICATION",
         "local_four_gate_verification":True,"canonical_pool_admission":False,
         "custody_actions":{"target_object_reads":2,"provider_object_reads":0,"native_invocations":0,
                           "provider_builds":0,"provider_replays":0},
         "qualification":"Copy-only custody of Root's original9910 successful attempt. The three earlier failed source versions are not replayed or relabeled. Original raw bytes remain available locally and losslessly in the separately identified carrier."}
receipt["qualification"]=receipt["qualification"].replace("three earlier failed source versions","two earlier failed source versions")
rr=enc(receipt);rpin=save("RAW_OBJECT_CUSTODY.json",rr)
print(json.dumps({"raw":rp,"carrier":cp,"custody":rpin,"output":str(OUT)},sort_keys=True))
