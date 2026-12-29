import base64,hashlib,json,pathlib,sys,zlib
d=json.loads(pathlib.Path(sys.argv[1]).read_text());p=pathlib.Path(d["object"]["path"]);b=p.read_bytes()
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
assert all(pin(b)[k]==d["object"][k] for k in ("bytes","sha256","git_blob"))
assert not pathlib.Path(d["absent_olean"]).exists()
encoded=base64.b64encode(zlib.compress(b,9)).decode()
assert zlib.decompress(base64.b64decode(encoded))==b
out={"schema":"p196-FAILED_COMPILE-partial-diagnostic-ilean","status":"PARTIAL_DIAGNOSTIC_NOT_ACCEPTED","source":d["source"],"audit":d["audit"],"failed_result":d["failed_result"],"raw_object":d["object"],"raw_git_blob_status":"RAW_BINARY_IDENTITY_NOT_SEPARATELY_CREATED","encoding":"base64(zlib)","data":encoded,"native_calls":0}
raw=json.dumps(out,indent=2)+"\n";assert len(raw.encode())<=196608
q=pathlib.Path(sys.argv[2]);q.parent.mkdir(parents=True,exist_ok=True)
if q.exists():assert q.read_text()==raw
else:q.write_text(raw)
print(json.dumps({"status":out["status"],"encoded":pin(raw.encode()),"raw":pin(b),"native_calls":0}))
