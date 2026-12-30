#!/usr/bin/env python3
"""Restore original checked antecedent artifacts without native execution."""
from pathlib import Path
import gzip, hashlib, json, sys

root = Path(__file__).resolve().parent
dest = Path(sys.argv[1]).resolve()
report = json.loads((root / "ANTECEDENT_RESULT.json").read_text())

def checked(body, digest):
    if hashlib.sha256(body).hexdigest() != digest:
        raise SystemExit("Artifact hash mismatch")
    return body

def put(relative, body):
    path = dest / relative
    if path.exists() and path.read_bytes() != body:
        raise SystemExit("Refusing to replace different bytes: " + str(path))
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(body)

for key in ["raw", "actual196"]:
    row = report[key]
    source = row["source"]
    audit = row["audit"]
    obj = row["object"]
    source_path = Path(source["path"])
    packed_path = source_path.with_suffix(".olean.gz")
    packed = checked((root / packed_path).read_bytes(), obj["gzip_sha256"])
    emitted = checked(gzip.decompress(packed), obj["object_sha256"])
    put(source_path, checked((root / source_path).read_bytes(), source["sha256"]))
    put(source_path.with_suffix(".olean"), emitted)
    put(Path(audit["path"]), checked((root / audit["path"]).read_bytes(), audit["sha256"]))
print("Original source/object/audit triples restored; no native execution.")
