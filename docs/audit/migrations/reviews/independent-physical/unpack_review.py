#!/usr/bin/env python3
"""Verify and extract a preserved independent review packet to a new directory."""
from __future__ import annotations
import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import tarfile


def checked(raw, expected, label):
    if len(raw) != expected["bytes"] or hashlib.sha256(raw).hexdigest() != expected["sha256"]:
        raise ValueError(f"Identity mismatch: {label}")
    return raw


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    index = json.loads((root / "manifest.json").read_text())
    raw = b"".join(checked((root / part["path"]).read_bytes(), part, part["path"]) for part in index["parts"])
    checked(raw, {"bytes": index["archive_bytes"], "sha256": index["archive_sha256"]}, "complete archive")
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:gz") as archive:
        members = archive.getmembers()
        names = [member.name for member in members]
        if len(names) != len(set(names)):
            raise ValueError("Duplicate archive member")
        for member in members:
            path = PurePosixPath(member.name)
            if not member.isfile() or path.is_absolute() or ".." in path.parts:
                raise ValueError(f"Unsafe archive member: {member.name}")
        manifest = json.loads(archive.extractfile("PACKET_MANIFEST.json").read())
        expected_names = {entry["path"] for entry in manifest["files"]} | {"PACKET_MANIFEST.json"}
        if set(names) != expected_names:
            raise ValueError("Archive members do not exactly match the payload manifest")
        for entry in manifest["files"]:
            checked(archive.extractfile(entry["path"]).read(), entry, entry["path"])
        args.output.mkdir(parents=True, exist_ok=False)
        for member in members:
            destination = args.output / member.name
            destination.parent.mkdir(parents=True, exist_ok=True)
            with destination.open("xb") as output:
                output.write(archive.extractfile(member).read())
    print(json.dumps({"status": "PASS_EXACT_PACKET_EXTRACTION", "files": len(members), "output": str(args.output.resolve()), "archive_sha256": index["archive_sha256"]}))


if __name__ == "__main__":
    main()
