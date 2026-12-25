#!/usr/bin/env python3
"""One-time verification of six newly produced original objects; no Lean execution."""
import base64
import hashlib
import json
from pathlib import Path
import zlib

ROOT = Path("/dev/shm/d13-frontier-native04-run51841373731")
INPUT = ROOT / "INPUT.json"
INTENT = ROOT / "BYTE_DECODE_INTENT.json"
TERMINAL = ROOT / "BYTE_TERMINAL.json"
EXPECTED = {
    "P196.UniformSixRelaxationProbe.EvenFourSixEighteenLowSixOneCountermodel": (
        "dbefd94d3a8d57ccfc279b900fcc6ecbf94b1b0b94d4f9cd20d9181b887a7d38", 329032),
    "P196.UniformSixRelaxationProbe.EvenFourSixEighteenExclusion": (
        "4f32b65cf37aef8603bbdd250297e0c1de7074cd424912f288653d8597c62c67", 3815024),
    "P196.UniformSixRelaxationProbe.EvenFourSixEighteenPhysical": (
        "9a44ec3f24a69458c5c1ba7fde25f3f604cf6157b3d5dce2e3f023d366f82933", 372816),
    "P196.UniformSixRelaxationProbe.FiniteFourSixEighteenMonitor": (
        "ac1137ddb67c07f59cce4e9eec4be1d31c15440a715794e6a2ba29664c737630", 666592),
    "P196.UniformSixRelaxationProbe.FinitePhysicalFourSixEighteenMonitor": (
        "1a60f95d281337a5230237380acac7c76d99d18db2f996b17808e6a42bfc3b1b", 224064),
    "P196.UniformSixRelaxationProbe.FiniteEncodedFourSixEighteenMonitor": (
        "cb3fc233abba3469b0ff53f4bb678751ed488cefe7648a7f80f51579fcf20d42", 136360),
}

def digest(data):
    return hashlib.sha256(data).hexdigest()

def write_json(path, value):
    with path.open("x", encoding="utf-8") as f:
        f.write(json.dumps(value, sort_keys=True, indent=2) + "\n")

def main():
    if TERMINAL.exists():
        print(TERMINAL.read_text(), end="")
        return
    intent = json.loads(INTENT.read_text())
    data = INPUT.read_bytes()
    assert digest(data) == intent["input"]["sha256"]
    assert len(data) == intent["input"]["bytes"]
    assert digest(Path(__file__).read_bytes()) == intent["decoder"]["sha256"]
    payload = json.loads(data)
    original = payload["original"]
    assert original["run_id"] == 51841373731
    assert original["job_id"] == 160272715276
    assert original["receipt_commit"] == "1052665de46f8e2c05839e5a077862d86cdc848d"
    assert [v["metadata"]["module"] for v in payload["targets"]] == list(EXPECTED)
    write_json(ROOT / "BYTE_STARTED.json", {
        "status": "CONSUMED_ONCE", "original": original,
        "new_objects": list(EXPECTED), "per_object_decode_limit": 1,
        "old_object_decodes": 0, "proof_calls": 0})
    results = []
    for entry in payload["targets"]:
        spec = entry["metadata"]
        mod = spec["module"]
        assert (spec["object_sha256"], spec["object_bytes"]) == EXPECTED[mod]
        assert 0 < spec["object_bytes"] <= 33554432
        assert 0 < spec["gzip_bytes"] <= 33554432
        assert spec["encoding"] == "gzip-mtime0-base64-lines"
        raw = entry["encoded_text"].encode("ascii")
        assert len(raw) == spec["base64_bytes"]
        assert digest(raw) == spec["base64_sha256"]
        assert entry["encoded_pin"]["sha256"] == spec["base64_sha256"]
        assert entry["encoded_pin"]["bytes"] == spec["base64_bytes"]
        stem = mod.rsplit(".", 1)[-1]
        write_json(ROOT / (stem + ".BYTE_STARTED.json"), {
            "status": "CONSUMED_ONCE", "module": mod, "decode_attempts": 1,
            "original_run": original["run_id"], "original_receipt": original["receipt_commit"]})
        encoded_path = ROOT / (stem + ".olean.gz.b64")
        with encoded_path.open("xb") as f:
            f.write(raw)
        compressed = base64.b64decode(b"".join(raw.splitlines()), validate=True)
        assert len(compressed) == spec["gzip_bytes"]
        assert digest(compressed) == spec["gzip_sha256"]
        assert compressed[:3] == bytes([31, 139, 8])
        assert compressed[4:8] == bytes(4)
        gzip_path = ROOT / (stem + ".olean.gz")
        with gzip_path.open("xb") as f:
            f.write(compressed)
        decoder = zlib.decompressobj(16 + zlib.MAX_WBITS)
        obj = decoder.decompress(compressed, spec["object_bytes"] + 1)
        assert decoder.eof and not decoder.unused_data and not decoder.unconsumed_tail
        assert len(obj) == spec["object_bytes"]
        assert digest(obj) == spec["object_sha256"]
        object_path = ROOT / (stem + ".olean")
        with object_path.open("xb") as f:
            f.write(obj)
        result = {
            "status": "ORIGINAL_NEW_OBJECT_BYTES_PASS", "module": mod,
            "source_sha256": spec["source_sha256"], "source_bytes": spec["source_bytes"],
            "original": original, "encoded_original_pin": entry["encoded_pin"],
            "encoded": {"sha256": digest(raw), "bytes": len(raw), "path": str(encoded_path)},
            "gzip": {"sha256": digest(compressed), "bytes": len(compressed), "path": str(gzip_path)},
            "object": {"sha256": digest(obj), "bytes": len(obj), "path": str(object_path)},
            "decode_attempts": 1, "old_object_decodes": 0, "proof_calls": 0, "query_calls": 0}
        write_json(ROOT / (stem + ".BYTE_TERMINAL.json"), result)
        results.append(result)
    result = {
        "schema": "p196.original-new-object-byte-intake.v1",
        "status": "ALL_ORIGINAL_NEW_OBJECT_BYTES_PASS",
        "original": original, "targets": results, "new_object_decodes": 6,
        "old_object_decodes": 0, "proof_calls": 0, "query_calls": 0,
        "input_sha256": digest(data), "intent_sha256": digest(INTENT.read_bytes()),
        "decoder_sha256": digest(Path(__file__).read_bytes())}
    temporary = ROOT / "BYTE_TERMINAL.tmp"
    write_json(temporary, result)
    temporary.replace(TERMINAL)
    print(TERMINAL.read_text(), end="")

if __name__ == "__main__":
    main()
