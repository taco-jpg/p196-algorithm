import base64, hashlib, json, pathlib, resource, zlib
resource.setrlimit(resource.RLIMIT_CPU, (30, 30))
resource.setrlimit(resource.RLIMIT_AS, (536870912, 536870912))
root = pathlib.Path("/tmp/p196_d13_monitor02_original_byte_intake")
input_path = root / "input.json"
raw_input = input_path.read_bytes()
a = json.loads(raw_input)
with (root / "DECODE_CONSUMED.json").open("x") as guard:
    json.dump({"status":"CONSUMED_BEFORE_DECODE","invocations":1,"input_sha256":hashlib.sha256(raw_input).hexdigest(),"original_guard":a["guard"]}, guard, sort_keys=True)
s = a["sidecar"]
enc = a["encoded_raw"].encode("utf-8")
assert len(enc) == a["encoded"]["bytes"] == s["base64_bytes"]
assert hashlib.sha256(enc).hexdigest() == a["encoded"]["sha256"] == s["base64_sha256"]
assert 0 < s["object_bytes"] <= 33554432
compressed = base64.b64decode(b"".join(enc.split()), validate=True)
assert len(compressed) == s["gzip_bytes"]
assert hashlib.sha256(compressed).hexdigest() == s["gzip_sha256"]
decoder = zlib.decompressobj(31)
obj = decoder.decompress(compressed, s["object_bytes"] + 1)
assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
assert len(obj) == s["object_bytes"] == s["roundtrip_bytes"]
assert hashlib.sha256(obj).hexdigest() == s["object_sha256"] == s["roundtrip_sha256"]
(root / "FiniteTenRowGapMonitor.olean").write_bytes(obj)
result = {"schema":"p196.original-new-object-byte-intake.v1","status":"PASS","run_id":a["run_id"],"receipt_commit":a["receipt_commit"],"module":s["module"],"encoded_blob":a["encoded"]["blob"],"encoded_sha256":s["base64_sha256"],"encoded_bytes":len(enc),"gzip_sha256":s["gzip_sha256"],"gzip_bytes":len(compressed),"object_sha256":hashlib.sha256(obj).hexdigest(),"object_bytes":len(obj),"input_sha256":hashlib.sha256(raw_input).hexdigest(),"decoder_sha256":hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),"guard":a["guard"],"new_objects_decoded":1,"old_objects_decoded":0,"compiler_calls":0,"replay_calls":0,"query_calls":0,"original_master_status":"failed","accepted_target_index":0,"failed_target_index":1,"unstarted_target_indices":[2,3]}
out = json.dumps(result, indent=2, sort_keys=True) + "\n"
(root / "BYTE_INTAKE.json").write_text(out)
print(out, end="")
