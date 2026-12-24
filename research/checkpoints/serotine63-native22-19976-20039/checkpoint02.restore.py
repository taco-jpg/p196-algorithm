#!/usr/bin/env python3
"""Verify and restore the exact first archive plus checkpoint02 delta locally."""
from pathlib import Path, PurePosixPath
import argparse
import base64
import hashlib
import io
import json
import tarfile


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def archive_bytes(path):
    raw = path.read_bytes()
    return base64.b64decode(b"".join(raw.split()), validate=True) if path.name.endswith(".b64") else raw


def files(raw):
    result = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as tar:
        for entry in tar.getmembers():
            path = PurePosixPath(entry.name)
            if not entry.isfile() or path.is_absolute() or ".." in path.parts or entry.name in result:
                raise RuntimeError("Unsafe or repeated archive member: " + entry.name)
            result[entry.name] = tar.extractfile(entry).read()
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base-archive", type=Path, required=True)
    parser.add_argument("--delta-archive", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--destination", type=Path, required=True)
    args = parser.parse_args()
    if args.destination.exists():
        raise RuntimeError("Destination already exists; restore only into a fresh directory")
    manifest = json.loads(args.manifest.read_text())
    base = archive_bytes(args.base_archive)
    delta = archive_bytes(args.delta_archive)
    if sha(base) != manifest["base_archive"]["sha256"] or sha(delta) != manifest["delta_archive"]["sha256"]:
        raise RuntimeError("Archive hash mismatch")
    base_files, delta_files = files(base), files(delta)
    if sha(delta_files["SNAPSHOT_MANIFEST.json"]) != manifest["snapshot_manifest_sha256"]:
        raise RuntimeError("Embedded snapshot manifest mismatch")
    snapshot = json.loads(delta_files["SNAPSHOT_MANIFEST.json"])
    if snapshot["files"] != manifest["files"]:
        raise RuntimeError("Snapshot file inventory mismatch")
    selected = {}
    for row in manifest["files"]:
        name = row["path"]
        origin = delta_files if row["storage"] == "delta02" else base_files
        raw = origin[name]
        if sha(raw) != row["sha256"] or len(raw) != row["bytes"]:
            raise RuntimeError("Recovered file mismatch: " + name)
        selected[name] = raw
    args.destination.mkdir(parents=True)
    for name, raw in sorted(selected.items()):
        path = args.destination / name
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as f:
            f.write(raw)
    print(json.dumps({"status": "EXACT_SOURCE_CHECKPOINT_RESTORED", "files": len(selected),
                      "destination": str(args.destination.resolve()), "native_invocations": 0}))


if __name__ == "__main__":
    main()
