import base64,hashlib,json,pathlib,os
ROOT=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/attempt2")
def pin_bytes(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def pin(path):
 p=pathlib.Path(path);return {"path":str(p),**pin_bytes(p.read_bytes())}
def write_new(path,data):
 p=pathlib.Path(path);p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(data);f.flush();os.fsync(f.fileno())
 return pin(p)
result=json.loads((ROOT/"RESULT.json").read_text())
if result["status"]=="RUNNING":raise RuntimeError("Native result is not terminal")
out=ROOT/"archive";out.mkdir(exist_ok=False)
fixed=["INPUT.json","RUN.py","PLAN.json","MATERIALIZATION.json","NATIVE_ATTEMPT_STARTED.json","RESULT.json"]
text_files=[{"relative":n,**pin(ROOT/n)} for n in fixed]
for p in sorted((ROOT/"logs").glob("*")):text_files.append({"relative":str(p.relative_to(ROOT)),**pin(p)})
objects=[]
for kind,meta in result.get("outputs",{}).items():
 p=pathlib.Path(meta["path"]);actual=pin(p)
 if any(actual[k]!=meta[k] for k in ("bytes","sha256","git_blob")):raise RuntimeError("Output custody mismatch "+kind)
 raw=p.read_bytes();parts=[]
 for ix,start in enumerate(range(0,len(raw),131072)):
  chunk=raw[start:start+131072];enc=base64.b64encode(chunk)
  if len(enc)>196608:raise RuntimeError("Encoded part exceeds bound")
  part=out/"objects"/kind/("%04d.base64.txt"%ix);saved=write_new(part,enc)
  parts.append({"index":ix,"raw_offset":start,"raw":pin_bytes(chunk),"encoded":saved,"encoding":"base64"})
 if b"".join(base64.b64decode(pathlib.Path(x["encoded"]["path"]).read_bytes(),validate=True) for x in parts)!=raw:raise RuntimeError("Object reconstruction mismatch")
 objects.append({"kind":kind,"original":actual,"parts":parts,"complete_reconstruction_verified":True})
manifest={"schema":"support388-NOPQ-native-local-archive-v1","holder":370,"operator":388,"root":str(ROOT),"native_status":result["status"],"claim":result["claim"],"module":result["module"],"text_files":text_files,"objects":objects,"encoded_part_limit_bytes":196608,"raw_part_bytes":131072,"accepted_dependency_objects_recompiled":False,"scope":"exact NOPQ full15+full16 target, selected attempt2; failed attempt1 separately retained","admission_decision_owner":365,"registry_mutation":False}
mp=out/"LOCAL_ARCHIVE.json";m=write_new(mp,(json.dumps(manifest,indent=2,ensure_ascii=False)+"\n").encode())
print(json.dumps({"status":"ARCHIVED_TERMINAL_RESULT","manifest":m,"native_status":result["status"],"text_files":len(text_files),"objects":[{"kind":x["kind"],"bytes":x["original"]["bytes"],"parts":len(x["parts"])} for x in objects]},indent=2))
