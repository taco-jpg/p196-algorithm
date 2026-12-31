"""Copy only the actual locally verified f894 pair for future consumers."""
from pathlib import Path
import hashlib,json,os,stat
B=Path("/workspace/scratch/5c8c105226cc/fresh_restore/local_verified_f894")
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def stable(p):
 s=p.lstat();assert stat.S_ISREG(s.st_mode) and not p.is_symlink()
 b=p.read_bytes();t=p.lstat();assert (s.st_size,s.st_ino,s.st_mtime_ns)==(t.st_size,t.st_ino,t.st_mtime_ns)
 return b
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
 p.chmod(0o444);assert stable(p)==b
rb=stable(B/"authority/PROVIDER.json");ab=stable(B/"authority/ACCEPTANCE.json")
assert pin(rb)["git_blob"]=="7fb8acf71309a8896c369c599b4617529e292a73"
assert pin(ab)["git_blob"]=="21e7269bc9890503a2465f47e42df9a5e2106d0b"
R=json.loads(rb);A=json.loads(ab)
assert R["module"]==A["module"]=="P196.Direct196Overflow.BFiveNineTenFifteenFourSixth"
assert R["source"]==A["source"] and R["object"]==A["object"]
assert R["authority"]["original_acceptance_record"]==A and A["canonical_pool_admission"] is False
assert A["status"]=="LEAN_VERIFIED_LOCAL_FOUR_GATES" and R["status"]=="LOCAL_FOUR_GATE_VERIFIED"
assert [x["kind"] for x in A["ordered_original_stages"]]==["compile","default_replay","imported_axiom_audit","full_literal_audit"]
assert all(x["status"]=="PASS" and x["returncode"]==0 for x in A["ordered_original_stages"])
module=Path(*R["module"].split("."))
pairs=[("source",Path(R["observed_original_source_path"]),B/"sources"/module.with_suffix(".lean")),
       ("object",Path(R["object_transport"]["observed_original_path"]),B/"lib"/module.with_suffix(".olean"))]
copied=[]
for kind,original,dest in pairs:
 b=stable(original);assert pin(b)==R[kind];put(dest,b)
 copied.append({"kind":kind,"original_path":str(original),"destination_path":str(dest),"pin":pin(b),"mode":stat.S_IMODE(dest.stat().st_mode),"copy_equal":True})
receipt={"schema":"p196.f894.actual-local-provider-copy.v1","status":"PASS_COPY_ONLY_LOCAL_FOUR_GATE_PROVIDER_REUSE_READY","module":R["module"],"provider_row":pin(rb),"component_authority":pin(ab),"copied":copied,"original_stage_reexecution":0,"native_actions":0,"provider_builds":0,"provider_replays":0,"canonical_pool_admission":False,"historical124_cache_modified":False,"qualification":"One original already verified source/object pair copied exactly into an isolated local supplier cache. This does not prepare or invoke a consumer and does not modify the historical124 provider table."}
out=(json.dumps(receipt,indent=2)+"\n").encode();put(B/"COPY_RECEIPT.json",out)
print(json.dumps({"receipt":pin(out),"copied":copied,"native_actions":0}))
