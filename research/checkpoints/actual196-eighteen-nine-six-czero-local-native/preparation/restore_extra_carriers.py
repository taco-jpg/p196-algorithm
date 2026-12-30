import base64,gzip,hashlib,io,json,pathlib
root=pathlib.Path(__file__).resolve().parent
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
specs=json.loads((root/"EXTRA_ACCEPTED_PROVIDERS.json").read_text());rows=[]
for s in specs:
 carrier=(root/"carriers"/(s["object"]["git_blob"]+".gz.b64")).read_bytes()
 assert pin(carrier)==s["carrier"]
 source=(root/"incoming"/s["source"]["git_blob"]).read_bytes()
 assert pin(source)==s["source"]
 compressed=base64.b64decode(carrier,validate=False)
 with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as stream:
  raw=stream.read(s["object"]["bytes"]+1)
  assert len(raw)==s["object"]["bytes"] and stream.read(1)==b""
 assert pin(raw)==s["object"]
 target=root/"incoming"/(s["object"]["git_blob"]+".b64")
 with target.open("xb") as out:out.write(base64.b64encode(raw)+b"\n")
 rows.append({"module":s["module"],"source":pin(source),"raw":pin(raw),"carrier":pin(carrier),"compressed":pin(compressed),"derived_raw_base64":pin(target.read_bytes()),"original_provider_builds":0,"original_provider_replays":0})
result={"schema":"p196-czero-local-pinned-extra-restoration-v1","status":"ALL_TEN_EXISTING_ACCEPTED_OBJECTS_RESTORED_EXACT","records":rows,"native_calls":0,"runtime_downloads":0,"original_artifact_requests":0}
(root/"EXTRA_RESTORATION_RECEIPT.json").write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"source_object_roles":2*len(rows),"raw_object_bytes":sum(r["raw"]["bytes"] for r in rows),"native_calls":0}))
