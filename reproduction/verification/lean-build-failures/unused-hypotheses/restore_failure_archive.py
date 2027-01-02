#!/usr/bin/env python3
"""Restore the exact failed common06 diagnostic ZIP without extracting it."""
import argparse
import base64
import gzip
import hashlib
import io
import json
from pathlib import Path


EXPECTED_ORIGINAL = {
    "bytes": 3096825,
    "sha256": "89706f751175989d6ff44711afddaec54949672b4c0f45e5c16d722fd092a957",
    "git_blob": "881b56b085d8a7d94df421dc9f97542f46dd9276",
}
EXPECTED_COMPRESSED = {
    "bytes": 2918801,
    "sha256": "a4b325394c75ef22a4d57f0012b02c773905cd92232133f3b025f9347c8fa0de",
    "git_blob": "38e9c702fe5bb3463c607c2cb556e9cae400148c",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def identity(data):
    return {
        "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(),
        "git_blob": hashlib.sha1(
            b"blob " + str(len(data)).encode("ascii") + b"\0" + data
        ).hexdigest(),
    }


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def restore(manifest_path, output_path):
    manifest_path = Path(manifest_path)
    output_path = Path(output_path)
    require(not output_path.exists() and not output_path.is_symlink(), "output exists")
    require(manifest_path.is_file() and not manifest_path.is_symlink(), "ordinary manifest required")
    require(manifest_path.stat().st_size <= 65536, "manifest exceeds bound")
    manifest_bytes = manifest_path.read_bytes()
    require(len(manifest_bytes) <= 65536, "manifest exceeds bound")
    manifest = json.loads(manifest_bytes, object_pairs_hook=unique_object)
    require(manifest["schema"] == "p196.common06.failure-archive.v1", "manifest schema")
    require(manifest["original_zip"] == EXPECTED_ORIGINAL, "selected original archive")
    require(manifest["compressed"] == EXPECTED_COMPRESSED, "selected compressed stream")
    require(manifest["whole_compressed_or_zip_Git_blob_hosted"] is False, "parts-only identity distinction")
    require(type(manifest["parts"]) is list and len(manifest["parts"]) == 10, "exact ten-part domain")
    compressed = bytearray()
    for index, part in enumerate(manifest["parts"]):
        require(type(part["index"]) is int and part["index"] == index, "part order")
        name = "failure-carrier-%03d.base64" % index
        require(part["path"] == name, "exact relative carrier path")
        path = manifest_path.parent / name
        require(path.is_file() and not path.is_symlink(), "ordinary carrier required")
        require(path.stat().st_size <= 400001, "carrier exceeds bound")
        carrier = path.read_bytes()
        require(identity(carrier) == part["carrier"], "complete carrier identity")
        require(carrier.endswith(b"\n") and b"\n" not in carrier[:-1], "single final LF")
        decoded = base64.b64decode(carrier[:-1], validate=True)
        require(base64.b64encode(decoded) + b"\n" == carrier, "canonical independent base64")
        require(identity(decoded) == part["decoded"], "decoded part identity")
        require(part["compressed_start"] == len(compressed), "contiguous decoded range")
        require(part["compressed_end"] == len(compressed) + len(decoded), "exact decoded endpoint")
        compressed.extend(decoded)
        require(len(compressed) <= EXPECTED_COMPRESSED["bytes"], "compressed stream exceeds bound")
    require(identity(compressed) == EXPECTED_COMPRESSED, "complete compressed identity")
    with gzip.GzipFile(fileobj=io.BytesIO(compressed), mode="rb") as stream:
        original = stream.read(EXPECTED_ORIGINAL["bytes"] + 1)
        require(len(original) == EXPECTED_ORIGINAL["bytes"] and stream.read(1) == b"", "exact decompressed length")
    require(identity(original) == EXPECTED_ORIGINAL, "complete original ZIP identity")
    with output_path.open("xb") as destination:
        destination.write(original)
    require(identity(output_path.read_bytes()) == EXPECTED_ORIGINAL, "written original ZIP readback")
    return {
        "schema": "p196.common06.failure-archive-restoration.v1",
        "status": "EXACT_ORIGINAL_ZIP_RESTORED",
        "manifest": identity(manifest_bytes),
        "parts": 10,
        "compressed": EXPECTED_COMPRESSED,
        "original_zip": EXPECTED_ORIGINAL,
        "output": str(output_path),
        "archive_extracted": False,
        "native_acceptance": False,
        "network_requests": 0,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    print(json.dumps(restore(args.manifest, args.output), indent=2))


if __name__ == "__main__":
    main()
