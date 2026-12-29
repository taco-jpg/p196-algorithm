#!/usr/bin/env python3
"""Assemble the preserved saved57 graph from its exact ordered parts."""
from pathlib import Path
import hashlib
import json

output_root = Path(__file__).resolve().parent
root = output_root.parent / "root303-native730-accepted917-20261223"
manifest = json.loads((root / "SAVED57_TRANSPORT.json").read_text(encoding="utf-8"))
chunks = []
position = 0
for part in manifest["ordered_parts"]:
    data = (root / "saved57_parts" / f"part{part['index']:03d}.txt").read_bytes()
    assert part["start"] == position
    assert len(data) == part["bytes"] == part["end"] - part["start"]
    assert hashlib.sha256(data).hexdigest() == part["sha256"]
    assert hashlib.sha1(b"blob " + str(len(data)).encode() + bytes([0]) + data).hexdigest() == part["git_blob"]
    position = part["end"]
    chunks.append(data)
raw = b"".join(chunks)
expected = manifest["complete"]
assert len(raw) == expected["bytes"]
assert hashlib.sha256(raw).hexdigest() == expected["sha256"]
assert hashlib.sha1(b"blob " + str(len(raw)).encode() + bytes([0]) + raw).hexdigest() == expected["git_blob"]
json.loads(raw)
output = output_root / "SAVED57_GRAPH.json"
output.write_bytes(raw)
print(f"Wrote {output.name}: {len(raw)} exact bytes")
