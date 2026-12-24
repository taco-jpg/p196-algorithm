#!/usr/bin/env python3
"""Decode one already-accepted object and check every original byte binding."""
from pathlib import Path
import base64, gzip, hashlib, io, json, sys
root = Path("/tmp/p196_d13_ninth_intake51681989551")
plan = json.loads((root / "INPUT.json").read_text())
e = plan["expected"]
sha = lambda b: hashlib.sha256(b).hexdigest()
encoded = b"".join((root / ("encoded.part" + str(i))).read_bytes() for i in range(3))
assert len(encoded) == plan["encoded"]["bytes"] == e["base64_bytes"]
assert sha(encoded) == plan["encoded"]["sha256"] == e["base64_sha256"]
compressed = base64.b64decode(b"".join(encoded.split()), validate=True)
assert len(compressed) == e["gzip_bytes"] and sha(compressed) == e["gzip_sha256"]
assert compressed[:2] == b"\x1f\x8b" and compressed[4:8] == b"\0\0\0\0"
assert 0 < e["object_bytes"] <= plan["object_limit_bytes"]
with gzip.GzipFile(fileobj=io.BytesIO(compressed)) as z:
    obj = z.read(e["object_bytes"] + 1)
assert len(obj) == e["object_bytes"] == e["roundtrip_bytes"]
assert sha(obj) == e["object_sha256"] == e["roundtrip_sha256"]
assert base64.b64decode(base64.b64encode(compressed), validate=True) == compressed
def preserve(name, body):
    path = root / name
    if path.exists():
        assert path.read_bytes() == body, "Existing owned output differs: " + name
    else:
        with path.open("xb") as f:
            f.write(body)
    return str(path)
object_path = preserve(plan["module"] + ".olean", obj)
gzip_path = preserve(plan["module"] + ".olean.gz", compressed)
encoded_path = preserve(plan["module"] + ".olean.gz.b64", encoded)
receipt = {"schema":"p196-finite-ninth-object-byte-intake-v1","status":"EXACT_ACCEPTED_OBJECT_BYTES_DECODED",
"module":plan["module"],"source_commit":plan["source_commit"],"receipt_commit":plan["receipt_commit"],
"encoded_git_blob":plan["encoded"]["blob"],"encoded_sha256":sha(encoded),"encoded_bytes":len(encoded),
"gzip_sha256":sha(compressed),"gzip_bytes":len(compressed),"gzip_mtime_zero":True,
"object_sha256":sha(obj),"object_bytes":len(obj),"original_object_path":e["original_object_path"],
"restored_object_path":object_path,"restored_gzip_path":gzip_path,"restored_encoded_path":encoded_path,
"bound_original_selector":e["selector"],"input_sha256":sha((root/"INPUT.json").read_bytes()),
"decoder_sha256":sha(Path(__file__).read_bytes()),"python":sys.version,
"compiler_invoked":False,"checker_invoked":False,"graph_query_invoked":False,
"new_mathematical_credit":False}
body=(json.dumps(receipt,indent=2)+"\n").encode()
receipt_path=preserve("BYTE_INTAKE.json",body)
print(json.dumps({"receipt_path":receipt_path,"receipt_sha256":sha(body),"receipt_bytes":len(body),"receipt":receipt}))
