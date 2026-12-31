#!/usr/bin/env python3
"""Read or copy one exactly bound original version; never execute archived code."""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import shutil
import stat
import tempfile

EXPECTED_MAP = {
    "bytes": 2151562,
    "sha256": "f2e7581947bfc83c67695e08128e682ce92e84652ca791dbbc742cd40790e7fe",
    "git_blob": "4e40196b7c41a4fb64f422640440148c917be028",
}
BLOCK = 1 << 20


def need(condition, message):
    if not condition:
        raise ValueError(message)


def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest(),
    }


def safe(value):
    need(isinstance(value, str) and value and "\\" not in value and "\0" not in value,
         "Invalid relative path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and str(p) == value
         and all(x not in ("", ".", "..") and x.casefold() != ".git" for x in p.parts),
         "Unsafe relative path")
    return p


def read_map():
    raw = Path(__file__).with_name("files.json").read_bytes()
    need(identity(raw) == EXPECTED_MAP, "Exact complete version map differs")
    value = json.loads(raw)
    need(value["schema"] == "p196.exact-original-version-resolver.v1"
         and len(value["contents"]) == 2577 and len(value["versions"]) == 4409,
         "Unexpected fixed domain")
    for i, row in enumerate(value["contents"]):
        need(len(row) == 6 and row[0] in ("100644", "100755") and row[1] == "blob"
             and isinstance(row[3], int) and row[3] >= 0, "Invalid typed content")
        safe(row[4])
    for i, row in enumerate(value["versions"]):
        need(len(row) == 4 and row[0] == i and type(row[2]) is int
             and 0 <= row[2] < 2577, "Invalid version owner")
        safe(row[1])
    return value


def input_path(root, relative):
    path = root
    for part in safe(relative).parts:
        path = path / part
        need(not path.is_symlink(), "Symbolic link in current input")
    need(path.is_file() and path.resolve().is_relative_to(root),
         "Current source is absent or outside the checkout")
    return path


def consume(root, row, output=None):
    mode, typ, blob, size, relative, expected_sha = row
    path = input_path(root, relative)
    flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_CLOEXEC", 0)
    fd = os.open(path, flags)
    with os.fdopen(fd, "rb") as stream:
        before = os.fstat(stream.fileno())
        need(stat.S_ISREG(before.st_mode) and before.st_size == size,
             "Current file type or size differs")
        actual_mode = "100755" if before.st_mode & stat.S_IXUSR else "100644"
        need(actual_mode == mode, "Current executable mode differs")
        sha = hashlib.sha256()
        git = hashlib.sha1(b"blob " + str(size).encode("ascii") + b"\0")
        total = 0
        while chunk := stream.read(BLOCK):
            total += len(chunk)
            need(total <= size, "Current source grew while read")
            sha.update(chunk)
            git.update(chunk)
            if output is not None:
                output.write(chunk)
        after = os.fstat(stream.fileno())
        attributes = ("st_dev", "st_ino", "st_size", "st_mode", "st_mtime_ns", "st_ctime_ns")
        need(all(getattr(before, k) == getattr(after, k) for k in attributes),
             "Current source changed during the complete read")
    observed = {"bytes": total, "git_blob": git.hexdigest(), "sha256": sha.hexdigest(), "mode": mode}
    need(total == size and observed["git_blob"] == blob
         and (expected_sha is None or observed["sha256"] == expected_sha),
         "Whole current bytes differ from the exact original")
    return observed


def restore_one(root, manifest, index, destination):
    need(0 <= index < len(manifest["versions"]), "Version index is out of range")
    version = manifest["versions"][index]
    row = manifest["contents"][version[2]]
    destination = Path(destination).absolute()
    need(not os.path.lexists(destination), "Destination already exists")
    parent = destination.parent.resolve(strict=True)
    destination = parent / destination.name
    need(not destination.is_relative_to(root), "Restore outside the current checkout")
    with tempfile.TemporaryDirectory(prefix=".p196-original-version-", dir=parent) as work:
        stage = Path(work) / "tree"
        stage.mkdir(mode=0o700)
        target = stage.joinpath(*safe(version[1]).parts)
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as out:
            observed = consume(root, row, out)
            out.flush()
            os.fsync(out.fileno())
        target.chmod(0o755 if row[0] == "100755" else 0o644)
        # Reserve the destination atomically; a concurrently created path is refused.
        destination.mkdir(mode=0o700)
        published = destination.joinpath(*safe(version[1]).parts)
        published.parent.mkdir(parents=True, exist_ok=True)
        # Same-filesystem hard-link creation is atomic and refuses an existing target.
        os.link(target, published, follow_symlinks=False)
    return {"version_index": index, "original_path": version[1], "canonical_path": row[4],
            "identity": observed, "occurrences": version[3], "destination": str(destination),
            "executed": False, "complete_original_package": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[3])
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--list", action="store_true")
    action.add_argument("--verify", action="store_true")
    action.add_argument("--copy-version", type=int)
    parser.add_argument("--prefix", default="")
    parser.add_argument("--destination", type=Path)
    args = parser.parse_args()
    need(args.destination is None or args.copy_version is not None,
         "A destination is used only with --copy-version")
    root = args.root.resolve(strict=True)
    manifest = read_map()
    if args.list:
        for version in manifest["versions"]:
            if version[1].startswith(args.prefix):
                content = manifest["contents"][version[2]]
                print(json.dumps({"version_index": version[0], "original_path": version[1],
                                  "identity": {"mode": content[0], "git_blob": content[2],
                                               "bytes": content[3], "sha256": content[5]},
                                  "canonical_path": content[4], "occurrences": version[3]},
                                 ensure_ascii=True, sort_keys=True))
    elif args.verify:
        total = 0
        for content in manifest["contents"]:
            total += consume(root, content)["bytes"]
        print(json.dumps({"status": "EXACT_CURRENT_BYTE_CUSTODY", "contents": 2577,
                          "original_versions": 4409, "bytes_read": total,
                          "native_execution": False, "source_tree_changed": False}, sort_keys=True))
    else:
        need(args.destination is not None, "--copy-version requires a new external destination")
        print(json.dumps(restore_one(root, manifest, args.copy_version, args.destination),
                         ensure_ascii=True, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
