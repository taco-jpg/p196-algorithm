import base64,hashlib,json
from pathlib import Path
R=Path(__file__).resolve().parent
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
x=json.loads((R/"OBJECT_ARCHIVE_INPUT.json").read_text())
rp=x["result"];rb=Path(rp["path"]).read_bytes()
assert all(pin(rb)[k]==rp[k] for k in ("bytes","sha256","git_blob"))
out=R/"object-parts";out.mkdir(exist_ok=False);objects=[];parts=[]
for i,obj in enumerate(x["products"]):
 p=Path(obj["path"]);b=p.read_bytes();assert all(pin(b)[k]==obj[k] for k in ("bytes","sha256","git_blob"))
 pp=[]
 for j,offset in enumerate(range(0,len(b),x["raw_chunk_bytes"])):
  raw=b[offset:offset+x["raw_chunk_bytes"]];enc=base64.b64encode(raw);assert len(enc)<=x["max_encoded_part_bytes"]
  name=f"{i:02d}-{p.name}.{j:04d}.b64";f=out/name
  with f.open("xb") as s:s.write(enc)
  rec={"name":"object-parts/"+name,"path":str(f),"raw_offset":offset,"raw_bytes":len(raw),**pin(enc)}
  pp.append(rec);parts.append(rec)
 assert b"".join(base64.b64decode(Path(z["path"]).read_bytes(),validate=True) for z in pp)==b
 st=p.stat()
 objects.append({"native_product":obj,"inode":st.st_ino,"device":st.st_dev,"nlink":st.st_nlink,"raw_blob_storage":"COMPUTED_IDENTITY_ONLY; bounded encoded parts are published separately","parts":pp,"exact_inverse":True})
m={"schema":"support388-N1122-repair-bounded-object-archive-v1","result":rp,"objects":objects,"part_count":len(parts),"maximum_encoded_bytes":max(z["bytes"] for z in parts),"native":0,"proof_replay":0}
b=(json.dumps(m,indent=2)+"\n").encode()
with (R/"OBJECT_ARCHIVE.json").open("xb") as f:f.write(b)
print(json.dumps({"archive":pin(b),"parts":len(parts),"objects":len(objects),"maximum_encoded_bytes":m["maximum_encoded_bytes"]}))
