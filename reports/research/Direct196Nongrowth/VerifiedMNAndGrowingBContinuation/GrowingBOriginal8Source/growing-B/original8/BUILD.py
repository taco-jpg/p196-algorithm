import pathlib,json,hashlib
B=pathlib.Path("/workspace/scratch/p196-388-NOPQ-compatibility-native-v111/growing-B/original8")
v=json.loads((B/"INPUT.json").read_text())
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+bytes([0])+b).hexdigest()}
out={}
for k,name in [("source","SOURCE.lean"),("audit","AUDIT.lean")]:
 raw=v[k].encode();assert pin(raw)==v[k+"_pin"]
 with (B/name).open("xb") as f:f.write(raw)
 out[k]={"path":str(B/name),**pin(raw)}
with (B/"BUILD_RESULT.json").open("x") as f:json.dump({"status":"ONE_BUILD_SOURCE_ONLY","outputs":out,"native":0},f,ensure_ascii=False,indent=2);f.write(chr(10))
print(json.dumps(out,ensure_ascii=False))
