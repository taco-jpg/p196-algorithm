import base64, hashlib, json, pathlib, zlib, datetime
root = pathlib.Path("/tmp/p196_d13_monitors_repair_51712827098_byte_intake")
input_raw = (root / "INPUT.json").read_bytes()
config = json.loads(input_raw)
guard_path = root / "DECODE_GUARD.json"
with guard_path.open("x") as out:
    json.dump({"status":"STARTED","invocations":1,"run_id":config["run_id"]}, out)
def digest(data):
    return hashlib.sha256(data).hexdigest()
rows = []
try:
    for entry in config["entries"]:
        expected = entry["publication"]
        encoded = (root / entry["encoded_file"]).read_bytes()
        assert len(encoded) == expected["base64_bytes"]
        assert digest(encoded) == expected["base64_sha256"]
        compressed = base64.b64decode(b"".join(encoded.split()), validate=True)
        assert len(compressed) == expected["gzip_bytes"]
        assert digest(compressed) == expected["gzip_sha256"]
        assert compressed[:2] == b"\x1f\x8b" and compressed[4:8] == b"\0\0\0\0"
        assert 0 < expected["object_bytes"] <= 32 * 1024 * 1024
        decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
        obj = decoder.decompress(compressed, expected["object_bytes"] + 1)
        assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
        assert len(obj) == expected["object_bytes"]
        assert digest(obj) == expected["object_sha256"]
        source = (root / entry["source_file"]).read_bytes()
        assert len(source) == expected["source_bytes"]
        assert digest(source) == expected["source_sha256"]
        with (root / entry["object_file"]).open("xb") as out:
            out.write(obj)
        rows.append({"module":entry["module"],"source_sha256":digest(source),"source_bytes":len(source),"encoded_sha256":digest(encoded),"encoded_bytes":len(encoded),"gzip_sha256":digest(compressed),"gzip_bytes":len(compressed),"object_sha256":digest(obj),"object_bytes":len(obj),"original_encoded_blob":entry["encoded_binding"]["blob"],"source_file":str(root / entry["source_file"]),"object_file":str(root / entry["object_file"]),"pass":True})
    receipt = {"schema":"p196-original-published-object-byte-intake.v1","status":"PASS","run_id":config["run_id"],"source_commit":config["source_commit"],"receipt_commit":config["receipt_commit"],"input_sha256":digest(input_raw),"entries":rows,"invocations":1,"compiler_invocations":0,"checker_invocations":0,"dependency_decodes":0,"query_invocations":0,"completed_utc":datetime.datetime.now(datetime.timezone.utc).isoformat()}
    receipt_raw = (json.dumps(receipt, indent=2) + "\n").encode()
    with (root / "BYTE_INTAKE.json").open("xb") as out:
        out.write(receipt_raw)
    guard_path.write_text(json.dumps({"status":"PASS","invocations":1,"receipt_sha256":digest(receipt_raw)}, indent=2) + "\n")
    print(json.dumps({"status":"PASS","receipt_sha256":digest(receipt_raw),"receipt_bytes":len(receipt_raw),"entries":rows}))
except BaseException as exc:
    guard_path.write_text(json.dumps({"status":"FAILED","invocations":1,"error":repr(exc)}, indent=2) + "\n")
    raise
