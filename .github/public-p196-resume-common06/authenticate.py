#!/usr/bin/env python3
"""Authenticate the complete pinned additive control package before execution."""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import json
import os
import re
import stat

HERE = Path(__file__).resolve().parent


def need(ok, label):
    if not ok:
        raise ValueError(label)


def pin(path, cap=16777216):
    path = Path(path)
    mode = path.lstat()
    need(stat.S_ISREG(mode.st_mode) and mode.st_size <= cap, "Ordinary bounded whole selected control")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(mode.st_size).encode() + b"\0")
    count = 0
    with path.open("rb") as source:
        while True:
            block = source.read(65536)
            if not block:
                break
            count += len(block)
            need(count <= mode.st_size, "Selected control did not grow")
            sha.update(block)
            git.update(block)
    after = path.lstat()
    attributes = ("st_dev", "st_ino", "st_mode", "st_size", "st_mtime_ns", "st_ctime_ns")
    need(count == mode.st_size and all(getattr(after, key) == getattr(mode, key) for key in attributes),
         "Whole stable selected control")
    return {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}


def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "No duplicate selected JSON field")
        result[key] = value
    return result


def check(manifest_sha256, root_sha256):
    for value in (manifest_sha256, root_sha256):
        need(type(value) is str and re.fullmatch(r"[0-9a-f]{64}", value), "External whole source selectors")
    manifest_pin = pin(HERE / "controls.json")
    need(manifest_pin["sha256"] == manifest_sha256, "Exact selected controls manifest")
    raw = (HERE / "controls.json").read_bytes()
    body = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Non-finite JSON")))
    need(type(body) is dict and set(body) == {"schema", "files"} and body["schema"] == "p196.resume06.control-files.v1"
         and type(body["files"]) is dict and 0 < len(body["files"]) <= 512, "Exact finite selected control manifest")
    total = 0
    for name, expected in body["files"].items():
        need(type(name) is str and name == PurePosixPath(name).as_posix() and not PurePosixPath(name).is_absolute()
             and "\\" not in name and all(part not in ("", ".", "..") for part in name.split("/")), "Ordinary exact source path")
        path = HERE / name
        need(not any(p.is_symlink() for p in [path, *path.parents] if p.is_relative_to(HERE)), "No selected source symlink")
        observed = pin(path)
        need(observed == expected, "Exact selected complete control " + name)
        total += observed["bytes"]
        need(total <= 268435456, "Bounded complete new control package")
    root = pin(HERE / "Root-INPUT.json", 1048576)
    need(root["sha256"] == root_sha256, "Exact externally selected Root body")
    need(pin(HERE / "controls.json") == manifest_pin, "Selected manifest unchanged")
    return {"schema": "p196.resume06.package-authentication.v1", "files": len(body["files"]), "bytes": total,
            "controls": manifest_pin, "Root_input": root, "native_acceptance": False}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--manifest-sha256", required=True)
    parser.add_argument("--root-sha256", required=True)
    args = parser.parse_args()
    print(json.dumps(check(args.manifest_sha256, args.root_sha256), sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
