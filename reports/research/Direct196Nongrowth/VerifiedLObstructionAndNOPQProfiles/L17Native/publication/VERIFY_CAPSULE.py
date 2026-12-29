import json,hashlib,sys
from pathlib import Path
root=Path(sys.argv[1]).resolve()
data=json.loads((root/"VERIFY_CAPSULE_INPUT.json").read_text())
members=[]
for e in data["files"]:
 p=Path(e["local_file"]);b=p.read_bytes()
 actual={"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
 for k,v in actual.items():assert v==e[k],(str(p),k,v,e[k])
 assert e["full_readback"] is True and e["genuine_read"] is True
 members.append({**e,"local_whole_read":True,"local_verified_by":387})
record={"schema":"p196-387-L44817-capsule-custody-v1","holder":370,"operator":387,"status":"ALL_EXACT_LOCAL_AND_REMOTE_BODIES_VERIFIED","member_count":len(members),"members":members,"native_calls":0,"remote_calls_by_local_verifier":0,"all_members_remote_whole_read":True}
p=root/"CUSTODY.json";raw=json.dumps(record,indent=2)+"\n"
with p.open("x") as f:f.write(raw)
print(raw,end="")
