import base64,hashlib,json,pathlib,os
ROOT=pathlib.Path("/workspace/scratch/p196-388-H-finite-native-v110")
def pin_bytes(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def write_batch(encoded):
 rows=json.loads(base64.b64decode(encoded,validate=True));out=[]
 for row in rows:
  relative=pathlib.Path(row["path"])
  if relative.is_absolute() or ".." in relative.parts:raise RuntimeError("Invalid capsule path")
  p=ROOT/relative;raw=row["raw"].encode();actual=pin_bytes(raw)
  if actual!=row["pin"]:raise RuntimeError("Input pin mismatch "+str(relative))
  p.parent.mkdir(parents=True,exist_ok=True)
  if p.exists():
   if p.read_bytes()!=raw:raise RuntimeError("Existing file differs "+str(relative))
   mode="EXACT_EXISTING"
  else:
   with p.open("xb") as f:f.write(raw);f.flush();os.fsync(f.fileno())
   mode="WRITTEN"
  if pin_bytes(p.read_bytes())!=actual:raise RuntimeError("Local write mismatch")
  out.append({"path":str(relative),"mode":mode,**actual})
 print(json.dumps({"status":"LOCAL_CAPSULE_BATCH_EXACT","files":out},indent=2))
