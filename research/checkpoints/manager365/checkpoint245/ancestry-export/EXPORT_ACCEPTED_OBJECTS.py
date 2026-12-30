import base64, hashlib, json, os, pathlib, time, zipfile, zlib
ROOT=pathlib.Path(__file__).resolve().parent
I=json.loads((ROOT/"EXPORT_INPUT.json").read_text())
started=time.monotonic()
def ident(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def check(b,e):
 a=ident(b)
 for k in ["bytes","sha256","git_blob"]: assert a[k]==e[k],(k,a,e)
 return a
def at(x,path):
 for p in path: x=x[p]
 return x
def write(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists(): assert p.read_bytes()==b
 else:
  with p.open("xb") as f: f.write(b); f.flush(); os.fsync(f.fileno())
 assert p.read_bytes()==b
 return ident(b)
carrier=(ROOT/"PreviousImageOriginalCarrier.json").read_bytes()
check(carrier,I["previous_original_carrier"])
outer=json.loads(carrier)
products=[]
for route in I["previous_routes"]:
 r=route["original_route"]; o=outer
 for step in r["json_container_steps"]:
  text=at(o,step["path"]); check(text.encode(),step["parse_utf8_json_as"]); o=json.loads(text)
 p=at(o,r["product_record_path"]); text=p[r["payload_field"]]
 check(text.encode(),r["encoded_body_text_identity"])
 d=zlib.decompressobj(); b=d.decompress(base64.b64decode(text,validate=True))+d.flush()
 assert d.eof and not d.unused_data
 check(b,r["required_after_decode"])
 products.append((route["module"],route["extension"],b,route))
zip_path=pathlib.Path(I["original_zip_path"]); zb=zip_path.read_bytes()
check(zb,I["bridge_route"]["original_route"]["archive"])
with zipfile.ZipFile(zip_path) as z:
 b=z.read(I["bridge_route"]["original_route"]["member"])
 check(b,I["bridge_route"]["expected"])
 products.append((I["bridge_route"]["module"],"olean",b,I["bridge_route"]))
 fb=z.read("lean/P196/Foundations/LychrelDigitSums.olean")
 check(fb,I["foundation_expected"])
 foundation_path=ROOT.parent/"order/providers/P196/Foundations/LychrelDigitSums.olean"
 write(foundation_path,fb)
exports=[]
for module,ext,b,route in products:
 object_path=ROOT/"objects"/pathlib.Path(*module.split(".")).with_suffix("."+ext)
 write(object_path,b)
 parts=[]
 chunk_size=393216
 for index,offset in enumerate(range(0,len(b),chunk_size)):
  chunk=b[offset:offset+chunk_size]; encoded=base64.b64encode(chunk)
  name=module.split(".")[-1]+"."+ext+".part"+str(index+1).zfill(2)+".base64"
  p=ROOT/"parts"/name; write(p,encoded)
  assert base64.b64decode(p.read_bytes(),validate=True)==chunk
  parts.append({"order":index+1,"relative_path":"parts/"+name,"encoding":"base64","encoded":ident(encoded),"decoded":ident(chunk),"raw_offset":offset})
 assert b"".join(base64.b64decode((ROOT/p["relative_path"]).read_bytes(),validate=True) for p in parts)==b
 exports.append({"module":module,"extension":ext,"raw":ident(b),"parts":parts,"decoder":"Decode each part as base64, concatenate decoded bytes in order, verify full raw identity before use.","original_route":route,"object_path":str(object_path)})
result={"schema":"root832-ancestry245-two-accepted-olean-portable-exports-v1","status":"PASS_EXACT_EXISTING_BYTES_NO_NATIVE",
 "input":ident((ROOT/"EXPORT_INPUT.json").read_bytes()),"exports":exports,"requested_olean_count":2,"auxiliary_ilean_count":1,
 "foundation_reused_from_same_already_captured_archive":{"path":str(foundation_path),"identity":ident(fb),"source":I["foundation_source"],"original_archive":I["bridge_route"]["original_route"]["archive"],"admission_reused":I["foundation_admission_reused"]},
 "original_zip":ident(zb),"library_file_id":I["library_file_id"],"new_GitHub_acquisitions":0,
 "source_edits":0,"native_calls":0,"provider_compiles":0,"provider_replays":0,"data_seconds":time.monotonic()-started}
text=json.dumps(result,indent=2)+"\n";write(ROOT/"EXPORT_RESULT.json",text.encode())
print(json.dumps({"status":result["status"],"exports":len(exports),"parts":sum(len(e["parts"]) for e in exports),"foundation_identity":ident(fb),"result":ident(text.encode()),"data_seconds":result["data_seconds"]}))
