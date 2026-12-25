#!/usr/bin/env python3
"""Finish exact input staging from the preserved index; no subject import."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
ROOT = Path(__file__).resolve().parent
manifest = json.loads((ROOT / "staging_manifest.json").read_bytes())
prior = json.loads((ROOT / "staging_input_index_0001.json").read_bytes())
assert prior["status"] == "MISSING_BYTES_NO_SUBJECT_CALL" and len(prior["missing"]) == 6
assert not (ROOT / "staging_complete.json").exists()
content = {}
def keep(data, expected_sha, expected_bytes):
    assert len(data) == expected_bytes and hashlib.sha256(data).hexdigest() == expected_sha
    key = (expected_sha, expected_bytes)
    if key in content: assert content[key] == data
    content[key] = data
for p in sorted(ROOT.glob("cached_payloads_*.json")):
    for row in json.loads(p.read_bytes())["contents"]:
        keep(row["raw"].encode(), row["sha256"], row["bytes"])
for row in prior["origins"]:
    if row["kind"] == "existing_exact_local_file":
        keep(Path(row["path"]).read_bytes(), row["sha256"], row["bytes"])
for row in json.loads((ROOT / "additional_exact_payloads.json").read_bytes())["contents"]:
    keep(row["raw"].encode(), row["sha256"], row["bytes"])
object_blob = "5c105838a50c4095a89115cd89ee584f4f3661b9"
data = subprocess.run(["git", "-C", "/tmp/p196-local-13b", "cat-file", "blob", object_blob],
                      check=True, capture_output=True).stdout
keep(data, "7ae5d02861d1f4a7fc502f285d9ad1cf3c573a70fdb6496bacbd8dfbd75da9f2", 114272)
assert hashlib.sha1(b"blob 114272\0" + data).hexdigest() == object_blob
observed = []
for row in manifest["expected"]:
    rel = Path(row["path"])
    assert not rel.is_absolute() and rel.as_posix() == row["path"]
    assert all(x not in ("", ".", "..") for x in rel.parts)
    data = content[(row["sha256"], row["bytes"])]
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert blob == row["git_blob"]
    p = ROOT / rel
    p.parent.mkdir(parents=True, exist_ok=True)
    assert p.parent.resolve().is_relative_to(ROOT)
    with p.open("xb") as f:
        f.write(data); f.flush(); os.fsync(f.fileno())
    assert p.read_bytes() == data
    observed.append({"path": row["path"], "bytes": len(data),
        "sha256": hashlib.sha256(data).hexdigest(), "git_blob": blob})
receipt = {"schema": "p196-transition-image-owned-source-staging-receipt-v1",
    "status": "PASS_EXACT_388_INPUTS_ZERO_SUBJECT_CALLS",
    "source_commit": manifest["commit"], "files": observed, "file_count": len(observed),
    "initial_input_inventory_preserved": "staging_input_index_0001.json",
    "initial_missing_inputs": 6, "additional_exact_text_blobs": 5,
    "original_object_transport": {"method": "existing_git_object_cat_file",
        "git_blob": object_blob, "bytes": 114272,
        "sha256": "7ae5d02861d1f4a7fc502f285d9ad1cf3c573a70fdb6496bacbd8dfbd75da9f2"},
    "unsupported_text_only_binary_fetch_preserved": True,
    "assembler_calls": 0, "guard_calls": 0, "compiler_calls": 0,
    "checker_calls": 0, "proof_calls": 0, "archive_scans": 0, "native_queries": 0}
raw = (json.dumps(receipt, indent=2, sort_keys=True) + "\n").encode()
with (ROOT / "staging_complete.json").open("xb") as f:
    f.write(raw); f.flush(); os.fsync(f.fileno())
print(json.dumps({"status": receipt["status"], "file_count": len(observed),
                  "receipt_sha256": hashlib.sha256(raw).hexdigest()}))
