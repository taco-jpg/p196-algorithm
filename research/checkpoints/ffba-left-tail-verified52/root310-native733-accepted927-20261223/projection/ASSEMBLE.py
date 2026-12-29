#!/usr/bin/env python3
"""Reassemble the complete contextual graph from immutable ordered parts; no mathematical recomputation."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
manifest = json.loads((root / "TRANSPORT.json").read_text(encoding="utf-8"))
expected = manifest["complete"]
sha256 = hashlib.sha256()
git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + bytes([0]))
output = root / "CONTEXTUAL_GRAPH.json"
count = 0
with output.open("xb") as target:
    for index, part in enumerate(manifest["parts"]):
        if part["index"] != index or part["start"] != count:
            raise ValueError("Non-contiguous original part sequence")
        raw = (root / "parts" / ("part%03d.txt" % index)).read_bytes()
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + bytes([0]) + raw).hexdigest()
        if len(raw) != part["bytes"] or hashlib.sha256(raw).hexdigest() != part["sha256"] or blob != part["git_blob"]:
            raise ValueError("Part identity mismatch")
        target.write(raw)
        sha256.update(raw)
        git.update(raw)
        count += len(raw)
        if part["end"] != count:
            raise ValueError("Part boundary mismatch")
if count != expected["bytes"] or sha256.hexdigest() != expected["sha256"] or git.hexdigest() != expected["git_blob"]:
    raise ValueError("Complete original output identity mismatch")
print(json.dumps({"path": str(output), **expected, "mathematical_body_invocations": 0}, sort_keys=True))
