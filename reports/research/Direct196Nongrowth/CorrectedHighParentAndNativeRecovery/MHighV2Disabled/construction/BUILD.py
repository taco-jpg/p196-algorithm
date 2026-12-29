import json,sys,hashlib
from pathlib import Path
d=json.loads(Path(sys.argv[1]).read_text())
raw=d["base_controller"]
for op in d["ops"]:
 assert raw.count(op["from"])==1,op["id"]
 raw=raw.replace(op["from"],op["to"],1)
back=raw
for op in reversed(d["ops"]):
 assert back.count(op["to"])==1,op["id"]
 back=back.replace(op["to"],op["from"],1)
assert back==d["base_controller"]
out=Path(sys.argv[2]);out.mkdir(parents=True,exist_ok=True)
p=out/"AUDIT_ONLY_V2.py"
if p.exists():assert p.read_text()==raw
else:p.write_text(raw)
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
print(json.dumps({"status":"EXACT_PATCH_AND_INVERSE","controller":pin(raw.encode()),"operations":len(d["ops"]),"inverse_exact":True,"native_calls":0}))
