#!/usr/bin/env python3
"""Recover the literal original checkout-failure ZIP; never extract or execute it."""
import argparse
import base64
import hashlib
import json
from pathlib import Path

MANIFEST_SHA256 = "a61d588206518949b1eb7c6d4424003704f750db431e9af2e1badb97a4655063"
ORIGINAL_SHA256 = "ab2c431af973a7d3d181092f6b4590053d8d1351215172de9741032170279ffa"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}


def restore(directory, output):
    directory, output = Path(directory), Path(output)
    require(not output.exists() and not output.is_symlink(), "output already exists")
    manifest_path = directory / "ARCHIVE.json"
    require(manifest_path.is_file() and not manifest_path.is_symlink(), "ordinary manifest required")
    require(manifest_path.stat().st_size == 2227, "exact manifest size")
    raw = manifest_path.read_bytes()
    require(len(raw) == 2227 and hashlib.sha256(raw).hexdigest() == MANIFEST_SHA256, "exact manifest bytes")
    manifest = json.loads(raw)
    result = bytearray()
    for index, part in enumerate(manifest["parts"]):
        name = "archive-part-%03d.base64" % index
        require(part["index"] == index and part["path"] == name, "exact part order")
        path = directory / name
        require(path.is_file() and not path.is_symlink(), "ordinary carrier required")
        require(path.stat().st_size == part["carrier"]["bytes"] <= 400001, "exact bounded carrier size")
        carrier = path.read_bytes()
        require(pin(carrier) == part["carrier"], "whole carrier identity")
        require(carrier.endswith(b"\n") and b"\n" not in carrier[:-1], "one final LF")
        decoded = base64.b64decode(carrier[:-1], validate=True)
        require(base64.b64encode(decoded) + b"\n" == carrier, "canonical base64")
        require(pin(decoded) == part["decoded"], "whole decoded part identity")
        require(part["start"] == len(result) and part["end"] == len(result) + len(decoded), "contiguous ranges")
        result.extend(decoded)
        require(len(result) <= 619338, "bounded original ZIP")
    require(len(manifest["parts"]) == 3 and len(result) == 619338, "complete three-part archive")
    require(pin(result) == manifest["original_zip"] and hashlib.sha256(result).hexdigest() == ORIGINAL_SHA256,
            "literal original archive identity")
    with output.open("xb") as stream:
        stream.write(result)
    require(pin(output.read_bytes()) == manifest["original_zip"], "written archive readback")
    return {"schema": "p196.checkout-failure.archive-restoration.v1", "status": "EXACT_ORIGINAL_ZIP_RESTORED",
            "manifest": pin(raw), "original_zip": pin(result), "parts": 3, "output": str(output),
            "archive_extracted": False, "network_requests": 0, "native_credit": 0}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(restore(Path(__file__).resolve().parent, args.output), indent=2))
