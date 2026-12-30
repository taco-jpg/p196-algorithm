#!/usr/bin/env python3
"""Restore exact checked artifacts into an existing accepted import root."""
from pathlib import Path
import gzip,hashlib,json,sys
root=Path(__file__).resolve().parent
dest=Path(sys.argv[1]).resolve()
manifest=json.loads((root/"MANIFEST.json").read_text())
def checked(body,digest):
    if hashlib.sha256(body).hexdigest()!=digest:
        raise SystemExit("Artifact hash mismatch")
    return body
def put(relative,body):
    path=dest/relative
    if path.exists() and path.read_bytes()!=body:
        raise SystemExit("Refusing to replace different bytes: "+str(path))
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_bytes(body)
for dep in manifest["accepted_dependencies"]:
    checked((dest/dep["module_path"]).read_bytes(),dep["sha256"])
for item in manifest["files"]:
    put(Path(item["path"]),checked((root/item["path"]).read_bytes(),item["sha256"]))
item=manifest["object"]
packed=checked((root/item["path"]).read_bytes(),item["sha256"])
put(Path(item["restored_path"]),checked(gzip.decompress(packed),item["original_sha256"]))
print("Exact source/object/audit and evidence restored; no native execution.")
