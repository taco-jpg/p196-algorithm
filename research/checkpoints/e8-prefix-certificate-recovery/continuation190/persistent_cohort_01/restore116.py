from pathlib import Path
import hashlib,json,os,subprocess,time
R=Path("/workspace/scratch/e8e69f9d0f3e/p196-native-root190")
P=json.loads((R/"RESTORE_PLAN.json").read_text())
repo="/workspace/scratch/b18db2e8ff6b/repo"
D=Path("/tmp/p196-root190-restoration-git-objects");D.mkdir(exist_ok=True)
E=os.environ.copy();E["GIT_OBJECT_DIRECTORY"]=str(D);E["GIT_ALTERNATE_OBJECT_DIRECTORIES"]=repo+"/.git/objects"
def h(b):return hashlib.sha256(b).hexdigest()
def g(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def save(o):
 t=R/"RESTORE_RECEIPT.tmp";t.write_text(json.dumps(o,indent=2)+"\n");t.replace(R/"RESTORE_RECEIPT.json")
for k in ["lean","checker"]:assert h(Path(P["runtime"][k]).read_bytes())==P["runtime"][k+"_sha256"]
assert len(P["files"])==232
O={"schema":"p196.root190.persistent116-restoration.v1","status":"RESTORING","plan_sha256":h((R/"RESTORE_PLAN.json").read_bytes()),"files":[],"old_compile":0,"old_replay":0,"original_artifact_requests":0}
start=time.monotonic();save(O)
for i,f in enumerate(P["files"]):
 d=R/f["relative"]
 if d.exists():b=d.read_bytes();origin="EXISTING_EXACT_PERSISTENT_FILE"
 else:
  p=subprocess.run(["git","-C",repo,"cat-file","blob",f["git_blob"]],env=E,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=180)
  if p.returncode:raise RuntimeError("Git blob read failed "+f["git_blob"]+" exit "+str(p.returncode))
  b=p.stdout;origin="PUBLISHED_GIT_BLOB"
 assert len(b)==f["bytes"] and h(b)==f["sha256"] and g(b)==f["git_blob"]
 if not d.exists():
  d.parent.mkdir(parents=True,exist_ok=True);t=d.with_suffix(d.suffix+".restoretmp");t.write_bytes(b);t.replace(d)
 O["files"].append({**f,"local":str(d),"origin":origin});O["seconds"]=time.monotonic()-start;save(O)
 if (i+1)%20==0 or i+1==232:print(json.dumps({"restored":i+1,"total":232,"seconds":O["seconds"]}),flush=True)
O.update(status="EXACT116_SOURCE_OBJECT_PAIRS_RESTORED_NO_OLD_PROOF_REPEAT",module_count=116,file_count=232,total_bytes=sum(f["bytes"] for f in P["files"]));save(O)
print(json.dumps({k:O[k] for k in ["status","module_count","file_count","total_bytes","seconds"]}),flush=True)
