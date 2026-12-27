from pathlib import Path
import json,hashlib
ROOT=Path("/workspace/scratch/ffba608bf883/ffba_recovery91/original614_one_pair_provider")
def jt(x):return json.dumps(x,ensure_ascii=False,indent=2)+"\n"
def pin(b):
 if isinstance(b,str):b=b.encode()
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob_computed":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
skip={"MANIFEST.json","LOCAL_BINDING.json","COMPLETE_AUTHOR_MAP.json","FRESH_READBACK.json"}
files={str(p.relative_to(ROOT)):p.read_text() for p in sorted(ROOT.rglob("*")) if p.is_file() and p.name not in skip}
assert pin(files["copy_original614_pair.py"])["sha256"]=="9dc4bff4f75122f3e29ad1e3398977984a4f83edb4df557fa89e1a37139dcc0b"
assert pin(files["copy614_spec.json"])["sha256"]=="1d1652cc18c91759feb2764600606e0f7ff0e964a978fd1ba58665a274cca8ad"
validation=json.loads(files["author_packet/author_validation.json"])
assert validation["status"]=="PASS" and validation["checks"]==165 and all(x["pass"] for x in validation["results"])
manifest={"schema":"p196-original614-one-pair-author-manifest/v1","file_count":len(files),"total_bytes":sum(len(v.encode()) for v in files.values()),"files":[{"path":k,**pin(v)} for k,v in files.items()]}
mt=jt(manifest);(ROOT/"MANIFEST.json").write_text(mt);files["MANIFEST.json"]=mt
binding={"schema":"p196-original614-one-pair-local-binding/v1","status":"STATIC_AUTHOR_PACKET_EXACT_INDEPENDENT_PEER_PENDING","authority":{"accepted_count":648,"ordinal":614},"source":pin(files["copy_original614_pair.py"]),"spec":pin(files["copy614_spec.json"]),"selection":{"pairs":1,"members":2,"bytes":404337},"file_count":len(files),"total_bytes":sum(len(v.encode()) for v in files.values()),"files":[{"path":k,**pin(v)} for k,v in sorted(files.items())],"source_executed":False,"provider_or_original_actions":False,"remote_publication_claim":False}
bt=jt(binding);(ROOT/"LOCAL_BINDING.json").write_text(bt);files["LOCAL_BINDING.json"]=bt
mapping={"schema":"p196-original614-one-pair-complete-author-map/v1","status":"INACTIVE_STATIC_AUTHOR_REVIEW_COMPLETE_INDEPENDENT_REVIEW_PENDING","source":pin(files["copy_original614_pair.py"]),"spec":pin(files["copy614_spec.json"]),"binding":pin(bt),"file_count":len(files),"total_bytes":sum(len(v.encode()) for v in files.values()),"files":files}
text=jt(mapping);(ROOT/"COMPLETE_AUTHOR_MAP.json").write_text(text)
for k,v in files.items():assert (ROOT/k).read_text()==v
assert (ROOT/"COMPLETE_AUTHOR_MAP.json").read_text()==text
readback={"schema":"p196-original614-one-pair-author-full-readback/v1","status":"PASS_ALL_COMPLETE_LOCAL_BYTES_EXACT","file_count":len(files),"total_bytes":mapping["total_bytes"],"source":pin(files["copy_original614_pair.py"]),"spec":pin(files["copy614_spec.json"]),"manifest":pin(mt),"binding":pin(bt),"map":pin(text),"author_static_checks":165,"whole_delta_hunks":35,"literal_utilities":8,"independent_peer":"PENDING","execution":{"provider":0,"payload":0,"archive":0,"original_log":0,"runtime":0,"lean":0,"checker":0,"ref":0,"workflow":0}}
rt=jt(readback);(ROOT/"FRESH_READBACK.json").write_text(rt);assert (ROOT/"FRESH_READBACK.json").read_text()==rt
print(rt)
