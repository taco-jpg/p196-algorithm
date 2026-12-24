#!/usr/bin/env python3
"""Export one already accepted object from the already downloaded exact ZIP."""
import base64
import hashlib
import json
from pathlib import Path
import sys
import zipfile

ARTIFACT_SHA = "3621e368c919b248a85e20f873bc1123ab70e5d5153b12e740b658b65df01c84"
ARTIFACT_BYTES = 32948035
MODULE = "P196.UniformCapLeftTailDynamics.RootEightWidthSevenRejections"
SOURCE_SHA = "5499b9cde0f7165bb4222b5c6d6b3d35bf2618f0d4b9bc81e308847071e69db2"
OBJECT_SHA = "07a36abecb455f9dcb1eaa09a91b4a9a0678aa5b542e6afe92ca1ef57b4d59d2"
OBJECT_BYTES = 87944
RECEIPT_SHA = "3dbea8b61cdf0d7f4be3eb7ec84402555182a5af5ace70cba67b6c92022e87e7"
CHUNK = 2048

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def require(condition, message):
    if not condition:
        raise ValueError(message)

def main():
    require(len(sys.argv) == 2, "Expected one already downloaded artifact ZIP")
    path = Path(sys.argv[1])
    require(path.stat().st_size == ARTIFACT_BYTES, "Artifact size mismatch")
    require(digest(path.read_bytes()) == ARTIFACT_SHA, "Artifact hash mismatch")
    objects = []
    receipts = []
    suffix = MODULE.replace(".", "/") + ".olean"
    with zipfile.ZipFile(path) as archive:
        for info in archive.infolist():
            if info.is_dir() or info.flag_bits & 1:
                continue
            if info.filename == suffix or info.filename.endswith("/" + suffix):
                if info.file_size == OBJECT_BYTES:
                    raw = archive.read(info)
                    if len(raw) == OBJECT_BYTES and digest(raw) == OBJECT_SHA:
                        objects.append(raw)
            elif info.filename.endswith("gate/verification.json"):
                require(info.file_size <= 1024 * 1024, "Receipt exceeds bound")
                raw = archive.read(info)
                if digest(raw) == RECEIPT_SHA:
                    receipts.append(json.loads(raw))
    require(objects and receipts, "Exact accepted object or receipt absent")
    for receipt in receipts:
        require(receipt["passed"] is True
                and receipt["axiom_audit_passed"] is True
                and receipt["module"] == MODULE
                and receipt["source_sha256"] == SOURCE_SHA
                and receipt["object_sha256"] == OBJECT_SHA
                and receipt["object_bytes"] == OBJECT_BYTES,
                "Accepted receipt binding differs")
    require(all(raw == objects[0] for raw in objects), "Object copies differ")
    encoded = base64.b64encode(objects[0]).decode("ascii")
    require(len(encoded) == 117260, "Unexpected base64 size")
    parts = [encoded[i:i + CHUNK] for i in range(0, len(encoded), CHUNK)]
    metadata = {"module": MODULE, "artifact_id": 17779893923,
                "object_sha256": OBJECT_SHA, "object_bytes": OBJECT_BYTES,
                "source_sha256": SOURCE_SHA, "receipt_sha256": RECEIPT_SHA,
                "base64_characters": len(encoded), "parts": len(parts),
                "new_proof_execution": False}
    print("BEGIN_ACCEPTED_OBJECT_BASE64 " + json.dumps(metadata, sort_keys=True))
    for i, part in enumerate(parts):
        print("OBJECT_BASE64_PART %04d/%04d %s" % (i + 1, len(parts), part))
    print("END_ACCEPTED_OBJECT_BASE64 " + OBJECT_SHA)

if __name__ == "__main__":
    main()
