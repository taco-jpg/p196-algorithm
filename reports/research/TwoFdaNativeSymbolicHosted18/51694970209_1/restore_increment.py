"""Restore the unchanged Hosted18 increment from verified public chunks."""
from pathlib import Path
import gzip
import hashlib
import json

root = Path(__file__).resolve().parent
manifest = json.loads((root / "evidence_chunks/manifest.json").read_text())
sha = lambda b: hashlib.sha256(b).hexdigest()
parts = []
for index, item in enumerate(manifest["chunks"]):
    assert item["index"] == index
    data = (root / "evidence_chunks" / item["file_name"]).read_bytes()
    assert len(data) == item["bytes"], item["file_name"]
    assert sha(data) == item["sha256"], item["file_name"]
    parts.append(data)
compressed = b"".join(parts)
assert len(compressed) == manifest["gzip_bytes"]
assert sha(compressed) == manifest["gzip_sha256"]
data = gzip.decompress(compressed)
assert len(data) == manifest["raw_bytes"]
assert sha(data) == manifest["raw_sha256"]
target = root / manifest["raw_file"]
if target.exists():
    assert target.read_bytes() == data, "Existing file differs; refusing overwrite."
else:
    target.write_bytes(data)
print(json.dumps({"path": str(target), "bytes": len(data), "sha256": sha(data)}))

