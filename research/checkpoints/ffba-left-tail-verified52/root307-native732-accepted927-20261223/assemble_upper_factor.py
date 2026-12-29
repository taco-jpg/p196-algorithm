#!/usr/bin/env python3
"""Assemble the preserved upper-factor result from its exact ordered parts."""
from pathlib import Path
import hashlib
import json

root = Path(__file__).resolve().parent
manifest = json.loads((root / "UPPER_FACTOR_TRANSPORT.json").read_text(encoding="utf-8"))
expected = manifest["complete"]
parts = manifest["parts"]
sha256 = hashlib.sha256()
git = hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + bytes([0]))
temporary = root / "UPPER_FACTOR_RESULT.assembling"
position = 0
with temporary.open("wb") as output:
    for index, part in enumerate(parts):
        assert part["index"] == index
        data = (root / "upper_factor_parts" / f"part{index:03d}.txt").read_bytes()
        assert part["start"] == position
        assert len(data) == part["bytes"] == part["end"] - part["start"]
        assert hashlib.sha256(data).hexdigest() == part["sha256"]
        assert hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + bytes([0]) + data).hexdigest() == part["git_blob"]
        output.write(data)
        sha256.update(data)
        git.update(data)
        position = part["end"]
assert position == expected["bytes"]
assert sha256.hexdigest() == expected["sha256"]
assert git.hexdigest() == expected["git_blob"]
with temporary.open("r", encoding="utf-8") as input_file:
    json.load(input_file)
output = root / "UPPER_FACTOR_RESULT.json"
temporary.replace(output)
print(f"Wrote {output.name}: {position} exact bytes")
