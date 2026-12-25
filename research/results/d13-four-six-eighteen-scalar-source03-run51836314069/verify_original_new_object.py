#!/usr/bin/env python3
"""Verify one originally published new object; no Lean import or proof execution."""
import base64
import hashlib
import json
from pathlib import Path
import zlib

ROOT = Path("/workspace/scratch/d13-local-recovery/frontier/scalar18_source03_intake")
INPUT = ROOT / "INPUT.json"
TERMINAL = ROOT / "BYTE_TERMINAL.json"

def digest(data):
    return hashlib.sha256(data).hexdigest()

def main():
    if TERMINAL.exists():
        print(TERMINAL.read_text(), end="")
        return
    payload = json.loads(INPUT.read_text())
    spec = payload["metadata"]
    assert spec["module"] == "P196.UniformSixRelaxationProbe.EvenFourSixEighteenRules"
    assert 0 < spec["object_bytes"] <= 33554432
    raw = payload["encoded_text"].encode("ascii")
    assert len(raw) == spec["base64_bytes"] and digest(raw) == spec["base64_sha256"]
    started = {"status": "CONSUMED_ONCE", "module": spec["module"], "decode_attempts": 1,
               "original_run": 51836314069, "original_receipt": "9e58358f5b7f866835e00013515987a36b01b2e0"}
    with (ROOT / "BYTE_STARTED.json").open("x") as f:
        f.write(json.dumps(started, sort_keys=True, indent=2) + "\n")
    encoded_path = ROOT / "EvenFourSixEighteenRules.olean.gz.b64"
    with encoded_path.open("xb") as f:
        f.write(raw)
    compressed = base64.b64decode(b"".join(raw.splitlines()), validate=True)
    assert len(compressed) == spec["gzip_bytes"] and digest(compressed) == spec["gzip_sha256"]
    assert compressed[:3] == bytes([31, 139, 8]) and compressed[4:8] == bytes(4)
    gzip_path = ROOT / "EvenFourSixEighteenRules.olean.gz"
    with gzip_path.open("xb") as f:
        f.write(compressed)
    decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
    obj = decoder.decompress(compressed, spec["object_bytes"] + 1)
    assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
    assert len(obj) == spec["object_bytes"] and digest(obj) == spec["object_sha256"]
    object_path = ROOT / "EvenFourSixEighteenRules.olean"
    with object_path.open("xb") as f:
        f.write(obj)
    result = {"status": "ORIGINAL_NEW_OBJECT_BYTES_PASS", "module": spec["module"],
              "original_run": 51836314069, "original_job": 160256528936,
              "original_receipt": "9e58358f5b7f866835e00013515987a36b01b2e0",
              "source_sha256": spec["source_sha256"], "source_bytes": spec["source_bytes"],
              "encoded": {"sha256": digest(raw), "bytes": len(raw), "path": str(encoded_path)},
              "gzip": {"sha256": digest(compressed), "bytes": len(compressed), "path": str(gzip_path)},
              "object": {"sha256": digest(obj), "bytes": len(obj), "path": str(object_path)},
              "decode_attempts": 1, "old_object_decodes": 0, "proof_calls": 0, "query_calls": 0}
    temporary = ROOT / "BYTE_TERMINAL.tmp"
    with temporary.open("x") as f:
        f.write(json.dumps(result, sort_keys=True, indent=2) + "\n")
    temporary.replace(TERMINAL)
    print(TERMINAL.read_text(), end="")

if __name__ == "__main__":
    main()
