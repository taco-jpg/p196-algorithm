#!/usr/bin/env python3
"""Reassemble the selected common-provider transport archive from verified text carriers."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("manifest", type=Path)
    parser.add_argument("--root", type=Path)
    parser.add_argument("--output", type=Path, default=Path("selected-common-providers.tar.gz"))
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    root = args.root or args.manifest.parent
    expected_size = manifest["archive"]["bytes"]
    expected_sha = manifest["archive"]["sha256"]
    if args.output.exists():
        existing = args.output.read_bytes()
        if len(existing) == expected_size and hashlib.sha256(existing).hexdigest() == expected_sha:
            print(json.dumps({"status": "EXISTING_EXACT", "bytes": expected_size, "sha256": expected_sha}))
            return
        raise FileExistsError("Refusing to replace a different existing output")
    temporary = args.output.with_name(args.output.name + ".part")
    total = 0
    full = hashlib.sha256()
    created_temporary = False
    try:
        with temporary.open("xb") as output:
            created_temporary = True
            for expected_index, row in enumerate(manifest["chunks"]):
                assert row["index"] == expected_index and row["offset"] == total
                carrier = (root / row["path"]).read_bytes()
                assert len(carrier) == row["carrier_bytes"]
                assert hashlib.sha256(carrier).hexdigest() == row["carrier_sha256"]
                assert git_blob(carrier) == row["carrier_git_blob"]
                raw = base64.b64decode(carrier, validate=True)
                assert len(raw) == row["bytes"]
                assert hashlib.sha256(raw).hexdigest() == row["sha256"]
                assert git_blob(raw) == row["raw_git_blob"]
                output.write(raw)
                full.update(raw)
                total += len(raw)
        assert total == expected_size and full.hexdigest() == expected_sha
        os.link(temporary, args.output)
        temporary.unlink()
    except BaseException:
        if created_temporary and temporary.exists():
            temporary.unlink()
        raise
    print(json.dumps({"status": "REASSEMBLED_EXACT", "bytes": total, "sha256": full.hexdigest()}))

if __name__ == "__main__":
    main()
