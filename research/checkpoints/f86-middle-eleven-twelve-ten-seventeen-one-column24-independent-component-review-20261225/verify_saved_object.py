import gzip, hashlib, json, pathlib, stat, sys
source_root=pathlib.Path(sys.argv[1])
out=pathlib.Path(sys.argv[2])
def fp(data):
 return {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),"git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),"mode":"100644"}
carrier=source_root/"SeventeenOneColumn24Scalar.olean.gz"
obj=source_root/"SeventeenOneColumn24Scalar.olean"
expected_gz={"bytes":1076975,"sha256":"387f7fc1f5ef9ed31d97c9ebdc2daf44a389325b453393859f721632b5f28150","git_blob_sha1":"87f65317b8ea2ba9f949bac77d90435554acf6ab","mode":"100644"}
expected_obj={"bytes":3271608,"sha256":"0c346c569bfb5724caaffd4ddf55f5a97c1258ebdf464bc8246c451748825307","git_blob_sha1":"5652ddd39435783535670a159eb9e9742072b96a","mode":"100644"}
for p in [carrier,obj]:
 st=p.lstat()
 assert stat.S_ISREG(st.st_mode) and stat.S_IMODE(st.st_mode)==0o644, str(p)
gz=carrier.read_bytes()
assert fp(gz)==expected_gz
raw=gzip.decompress(gz)
assert fp(raw)==expected_obj
assert raw==obj.read_bytes()
report={"schema":"P196.Audit.SeventeenOne.SavedCarrierData.v1","status":"PASS_SAVED_CARRIER_AND_RAW_OBJECT_IDENTITY","compressed":fp(gz),"raw":fp(raw),"local_raw_object_bytes_exact":True,"regular_files":True,"permission_modes":{"carrier":"0644","raw":"0644"},"gzip_crc_and_size_validated_by":"Python gzip.decompress","input_source":"Existing saved carrier whose complete Git base64 body was independently hash-verified","execution":{"gzip_data_decompression":1,"lean":0,"official_replay":0,"imported_audit":0,"project_controller":0,"compact_decoder":0,"original_provider":0},"qualification":"DATA-only reconstruction of the immutable saved object, not execution or native admission."}
out.parent.mkdir(parents=True,exist_ok=True)
assert not out.exists()
out.write_text(json.dumps(report,indent=2)+"\n")
print(json.dumps(report))
