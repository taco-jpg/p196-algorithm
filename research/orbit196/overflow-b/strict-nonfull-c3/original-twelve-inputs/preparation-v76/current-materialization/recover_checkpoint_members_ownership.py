import base64,hashlib,json,subprocess,time
from pathlib import Path
B=Path("/workspace/scratch/efe76f9f3d86/original12_preparation");O=B/"v76_custody_inputs"
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def verify(b,p):
 a=pin(b);assert all(a[k]==p[k] for k in a if k in p),(a,p);return a
def save(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b
 else:
  with p.open("xb") as f:f.write(b)
  assert p.read_bytes()==b;p.chmod(0o444)
def journal(r):
 with (O/"ACTUAL_GIT_STAGING_JOURNAL.jsonl").open("a") as f:f.write(json.dumps(r,sort_keys=True)+"\n")
parts=[];bundles={}
for label in ["runtime27","selected120"]:
 I=json.loads((O/(label+"_index.json")).read_text());chunks=[];byte_offset=0;char_offset=0
 for i,p in enumerate(I["parts"]):
  assert p.get("index",p.get("sequence"))==i
  dest=O/(label+"_parts")/f"part{i:02d}.json";t=time.time()
  if dest.exists():b=dest.read_bytes();origin="EXISTING_STAGED_PART"
  else:
   r=subprocess.run(["git","-C",str(B/"repository"),"cat-file","blob",p["git_blob"]],capture_output=True)
   assert r.returncode==0,r.stderr;b=r.stdout;origin="EXACT_RETAINED_GIT_BLOB"
  a=verify(b,p);s=b.decode("utf-8");characters=len(s.encode("utf-16-le"))//2
  if "offset" in p:assert p["offset"]==byte_offset
  if "character_offset" in p:assert p["character_offset"]==char_offset and p["character_length"]==characters
  save(dest,b);byte_offset+=len(b);char_offset+=characters;chunks.append(b)
  row={"kind":"immutable_part","label":label,"index":i,**a,"path":str(dest),"source":origin,"start_unix":t,"end_unix":time.time(),"full_literal_readback":True};parts.append(row);journal(row)
  print(json.dumps({"part":label,"index":i,"bytes":len(b)}),flush=True)
 raw=b"".join(chunks);whole=verify(raw,I["whole"]);path=O/(label+"_complete_custody.json");save(path,raw)
 doc=json.loads(raw);bundles[label]=(doc,I["members"],I["member_count"],whole,path)
for label,index_label in [("runtime_review","runtime_review_index"),("inactive_hosted","inactive_hosted_index"),("r88","r88_capsule_addendum")]:
 path=O/({"runtime_review":"runtime_review.json","inactive_hosted":"inactive_hosted_custody.json","r88":"r88_capsule_custody.json"}[label])
 doc=json.loads(path.read_bytes())
 if label=="runtime_review":
  ix=json.loads((O/(index_label+".json")).read_text());expect=ix["own_custody"]["members"];count=12
 elif label=="inactive_hosted":
  ix=json.loads((O/(index_label+".json")).read_text());expect=ix["members"];count=18
 else:expect=None;count=35
 bundles[label]=(doc,expect,count,None,path)
members=[];bundle_records=[]
for label,(doc,expect,count,whole,path) in bundles.items():
 fs=doc["files"];assert isinstance(fs,list) and len(fs)==count
 expected={x["path"]:x for x in expect} if expect is not None else {x["path"]:x for x in fs}
 assert len(expected)==count and {f["path"] for f in fs}==set(expected)
 for f in fs:
  if isinstance(f.get("utf8"),str):b=f["utf8"].encode("utf-8")
  elif isinstance(f.get("content"),str) and f.get("encoding","utf-8").lower()!="base64":b=f["content"].encode("utf-8")
  elif isinstance(f.get("base64"),str):b=base64.b64decode(f["base64"],validate=True)
  elif f.get("encoding")=="base64" and isinstance(f.get("content"),str):b=base64.b64decode(f["content"],validate=True)
  else:raise ValueError({"missing_literal_body":f["path"],"keys":list(f)})
  a=verify(b,f);assert all(a[k]==expected[f["path"]][k] for k in a if k in expected[f["path"]])
  rel=Path(f["path"]);assert not rel.is_absolute() and ".." not in rel.parts
  dest=O/"members"/label/rel;save(dest,b)
  members.append({"bundle":label,"original_member":f["path"],**a,"path":str(dest)})
 bundle_records.append({"label":label,"members":count,"whole":whole,"source_path":str(path)})
 print(json.dumps({"bundle":label,"verified_members":count}),flush=True)
result={"schema":"manager320-v76-complete-retained-custody-staging-v1","status":"EXACT_METADATA_SOURCE_AND_RESULT_BYTES_STAGED_NO_REEXECUTION","top_level_manifest":str(B/"V76_CUSTODY_INPUT_PINS.json"),"top_level_receipt":str(O/"ACTUAL_TOP_LEVEL_STAGING_RECEIPT.json"),"parts":parts,"part_count":len(parts),"bundles":bundle_records,"members":members,"member_count":len(members),"reviewer_invocations":0,"restorer_invocations":0,"native_calls":0,"provider_original_requests":0,"authority_inherited":False}
(O/"ACTUAL_COMPLETE_STAGING_RECEIPT.json").write_text(json.dumps(result,sort_keys=True,indent=2)+"\n")
print(json.dumps({"complete":True,"parts":len(parts),"members":len(members),"receipt":str(O/"ACTUAL_COMPLETE_STAGING_RECEIPT.json")}),flush=True)
