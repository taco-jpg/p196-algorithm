#!/usr/bin/env python3
"""One data-only pass over the original immutable Head17 repair03 artifact."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import zipfile

ROOT = Path("/tmp/p196_audit_head17_repair03_accepted")
ARCHIVE = ROOT / "P196_OriginalHead17Necessities_Repair03_51734819444.zip"
EXPECTED_SHA = "2ac1c746a8c09194f04ba71acfc4177d9803f118561a7c41b77d7ed5e89da38e"
EXPECTED_BYTES = 1360546

def digest(data):
    return hashlib.sha256(data).hexdigest()

def save_new(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
        stream.flush()
        os.fsync(stream.fileno())
    assert path.read_bytes() == data, ("write readback", str(path))

def json_bytes(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode("utf-8")

archive_bytes = ARCHIVE.read_bytes()
assert len(archive_bytes) == EXPECTED_BYTES
assert digest(archive_bytes) == EXPECTED_SHA
claim = {
    "schema": "p196-original-member-pass-claim-v1",
    "status": "CLAIMED_ONE_MEMBER_PASS_NO_AUTOMATIC_REPEAT",
    "run_id": 51734819444,
    "job_id": 159931915017,
    "artifact_id": 17828842347,
    "archive_sha256": EXPECTED_SHA,
    "archive_bytes": EXPECTED_BYTES,
    "original_github_downloads": 1,
    "native_deliveries": 1,
    "compiler": 0, "query": 0, "controls": 0
}
save_new(ROOT / "ORIGINAL_MEMBER_PASS_CLAIM.json", json_bytes(claim))
records = []
seen = set()
with zipfile.ZipFile(ARCHIVE, "r") as archive:
    for info in archive.infolist():
        name = info.filename
        item = PurePosixPath(name)
        assert name not in seen, ("duplicate archive path", name)
        assert not item.is_absolute() and ".." not in item.parts and "\\" not in name
        seen.add(name)
        raw = archive.read(info)
        target = ROOT / "original" / name
        if info.is_dir():
            target.mkdir(parents=True, exist_ok=True)
        else:
            save_new(target, raw)
        records.append({
            "path": name, "directory": info.is_dir(),
            "bytes": len(raw), "compressed_bytes": info.compress_size,
            "crc32": info.CRC, "sha256": digest(raw)
        })
inventory = {
    "schema": "p196-head17-repair03-original-member-inventory-v1",
    "status": "PASS_ALL_ORIGINAL_MEMBERS_PRESERVED",
    "run_id": 51734819444, "job_id": 159931915017,
    "artifact_id": 17828842347,
    "archive_sha256": EXPECTED_SHA, "archive_bytes": EXPECTED_BYTES,
    "member_count": len(records), "files": records,
    "original_github_downloads": 1, "native_deliveries": 1, "member_passes": 1,
    "compiler": 0, "query": 0, "controls": 0
}
save_new(ROOT / "MEMBER_INVENTORY.json", json_bytes(inventory))
receipt = {
    "status": "COMPLETED_ONE_ORIGINAL_MEMBER_PASS",
    "member_count": len(records),
    "member_inventory_sha256": digest(json_bytes(inventory)),
    "archive_sha256": EXPECTED_SHA,
    "original_github_downloads": 1, "native_deliveries": 1, "member_passes": 1,
    "source_members": sum(r["path"].endswith(".lean") for r in records),
    "object_members": [r for r in records if r["path"].endswith(".olean")]
}
save_new(ROOT / "ORIGINAL_MEMBER_PASS_COMPLETED.json", json_bytes(receipt))
print(json.dumps(receipt))
print(json.dumps({"top_level": [r["path"] for r in records if "/" not in r["path"]]}))
