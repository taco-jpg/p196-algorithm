#!/usr/bin/env python3
"""Reconstruct an exact raw increment from its public lossless transport."""
from pathlib import Path, PurePosixPath
import gzip, hashlib, json, sys
assert len(sys.argv) in (2, 3)
manifest = Path(sys.argv[1]).resolve()
m = json.loads(manifest.read_bytes())
assert m["schema"] == "p196.lossless-increment-gzip-chunks.v1"
def sha(b): return hashlib.sha256(b).hexdigest()
parts = []
for item in m["chunks"]:
    rel = PurePosixPath(item["path"])
    assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in item["path"]
    assert rel.as_posix() == item["path"]
    b = manifest.parent.joinpath(*rel.parts).read_bytes()
    assert len(b) == item["bytes"] and sha(b) == item["sha256"]
    parts.append(b)
packed = b"".join(parts)
assert len(packed) == m["compressed_bytes"] and sha(packed) == m["compressed_sha256"]
raw = gzip.decompress(packed)
assert len(raw) == m["original_bytes"] and sha(raw) == m["original_sha256"]
name = PurePosixPath(m["original_name"])
assert len(name.parts) == 1 and name.name not in ("", ".", "..")
destination = Path(sys.argv[2]) if len(sys.argv) == 3 else manifest.parent / name.name
assert not destination.exists() and not destination.is_symlink()
with destination.open("xb") as f:
    f.write(raw)
assert destination.read_bytes() == raw
print(json.dumps({"path":str(destination),"bytes":len(raw),"sha256":sha(raw)}))
