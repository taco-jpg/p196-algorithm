#!/usr/bin/env python3
"""Byte-custody primitives; no subject process or network entry point."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat

HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
MODULE = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+")

class CohortError(Exception):
    pass

def need(ok, code):
    if not ok:
        raise CohortError(code)

def integer(x, minimum=0):
    return type(x) is int and x >= minimum

def unique(pairs):
    out = {}
    for k, v in pairs:
        need(k not in out, "DUPLICATE_JSON_KEY")
        out[k] = v
    return out

def forbidden_constant(_):
    raise CohortError("NONFINITE_JSON_CONSTANT")

def parse(raw):
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=unique, parse_constant=forbidden_constant)

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True,
                       indent=2, allow_nan=False) + "\n").encode("utf-8")

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}

def regular(path):
    path = Path(path)
    need(path.is_absolute(), "ABSOLUTE_PATH_REQUIRED")
    for p in [path, *path.parents]:
        need(not p.is_symlink(), "SYMLINK_FORBIDDEN")
    need(path.is_file() and stat.S_ISREG(path.stat().st_mode), "REGULAR_FILE_REQUIRED")
    return path

def file_pin(path):
    path = regular(path)
    before = path.lstat()
    size = before.st_size
    a = hashlib.sha256()
    b = hashlib.sha1(("blob " + str(size) + "\0").encode("ascii"))
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        opened = os.fstat(stream.fileno())
        identity = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
        need(identity(opened) == identity(before), "FILE_CHANGED_BEFORE_HASH")
        for part in iter(lambda: stream.read(1048576), b""):
            a.update(part)
            b.update(part)
            count += len(part)
        after = os.fstat(stream.fileno())
    current = path.lstat()
    need(count == size and identity(before) == identity(after) == identity(current),
         "FILE_CHANGED_WHILE_HASHING")
    return {"bytes": count, "sha256": a.hexdigest(), "git_blob": b.hexdigest()}

def compare(actual, expected):
    need(type(expected) is dict and integer(expected.get("bytes")) and
         type(expected.get("sha256")) is str and HEX64.fullmatch(expected["sha256"]),
         "INCOMPLETE_WHOLE_PIN")
    keys = ["bytes", "sha256"]
    if expected.get("git_blob") is not None:
        need(type(expected["git_blob"]) is str and HEX40.fullmatch(expected["git_blob"]),
             "INVALID_GIT_PIN")
        keys.append("git_blob")
    need(all(actual[k] == expected[k] for k in keys), "WHOLE_PIN_MISMATCH")
    if expected.get("computed_git_blob") is not None:
        need(HEX40.fullmatch(expected["computed_git_blob"]) and
             actual["git_blob"] == expected["computed_git_blob"], "COMPUTED_WHOLE_GIT_MISMATCH")
    return actual

def relative(name):
    need(type(name) is str and name and "\\" not in name and "\0" not in name,
         "RELATIVE_PATH_REQUIRED")
    p = PurePosixPath(name)
    need(not p.is_absolute() and p.as_posix() == name and
         all(x not in ("", ".", "..") for x in p.parts), "CANONICAL_RELATIVE_PATH")
    return name

def at(root, name):
    path = Path(root) / relative(name)
    need(path.is_absolute() and path.is_relative_to(root), "PATH_ESCAPES_ROOT")
    for p in [path, *path.parents]:
        need(not p.is_symlink(), "SYMLINK_FORBIDDEN")
    return path

def read(path, expected, maximum=33554432):
    path = regular(path)
    before = path.lstat()
    need(before.st_size <= maximum, "READ_LIMIT")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        opened = os.fstat(stream.fileno())
        identity = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
        need(identity(opened) == identity(before), "FILE_CHANGED_BEFORE_READ")
        raw = stream.read(before.st_size + 1)
        after = os.fstat(stream.fileno())
    need(identity(before) == identity(after) == identity(path.lstat()) and
         len(raw) == before.st_size, "FILE_CHANGED_DURING_READ")
    compare(pin(raw), expected)
    return raw

def write_new(path, raw):
    path = Path(path)
    need(type(raw) is bytes and not path.exists(), "EXCLUSIVE_FILE_REQUIRED")
    path.parent.mkdir(parents=True, exist_ok=True)
    for p in [path.parent, *path.parent.parents]:
        need(not p.is_symlink(), "SYMLINK_FORBIDDEN")
    temporary = path.with_name(path.name + ".partial")
    with temporary.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(not path.exists(), "DESTINATION_APPEARED")
    os.link(temporary, path, follow_symlinks=False)
    temporary.unlink()
    fd = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return pin(raw)

def save(path, value):
    return write_new(path, encode(value))

def copy_new(source, destination, expected, maximum):
    compare(file_pin(source), expected)
    need(expected["bytes"] <= maximum, "COPY_LIMIT")
    destination = Path(destination)
    need(not destination.exists(), "COPY_DESTINATION_EXISTS")
    destination.parent.mkdir(parents=True, exist_ok=True)
    for p in [destination.parent, *destination.parent.parents]:
        need(not p.is_symlink(), "SYMLINK_FORBIDDEN")
    temporary = destination.with_name(destination.name + ".partial")
    with Path(source).open("rb") as src, temporary.open("xb") as dst:
        for part in iter(lambda: src.read(1048576), b""):
            dst.write(part)
        dst.flush()
        os.fsync(dst.fileno())
    compare(file_pin(temporary), expected)
    need(not destination.exists(), "COPY_DESTINATION_APPEARED")
    os.link(temporary, destination, follow_symlinks=False)
    temporary.unlink()
    fd = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)
    return compare(file_pin(destination), expected)

def pointer(value, path):
    need(path == "" or path.startswith("/"), "JSON_POINTER")
    for key in ([] if path == "" else path[1:].split("/")):
        key = key.replace("~1", "/").replace("~0", "~")
        if type(value) is list:
            need(key.isdigit() and str(int(key)) == key, "ARRAY_POINTER")
            value = value[int(key)]
        else:
            need(type(value) is dict and key in value, "MISSING_POINTER")
            value = value[key]
    return value

def imports(raw):
    out = []
    for line in raw.decode("utf-8", errors="strict").splitlines():
        line = line.strip()
        if line.startswith("import "):
            names = line[7:].split()
            need(names and all(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9.]*", n) for n in names),
                 "UNEXPECTED_IMPORT_SYNTAX")
            out.extend(names)
    need(len(out) == len(set(out)), "DUPLICATE_IMPORT")
    return out

def inventory(root, excluded=()):
    out = []
    root = Path(root)
    need(root.is_dir() and not root.is_symlink(), "INVENTORY_ROOT")
    for directory, dirs, files in os.walk(root, followlinks=False):
        dirs.sort()
        files.sort()
        for name in dirs:
            need(not (Path(directory) / name).is_symlink(), "DIRECTORY_SYMLINK")
        for name in files:
            path = Path(directory) / name
            name = relative(path.relative_to(root).as_posix())
            if name not in excluded:
                out.append({"path": name, **file_pin(path)})
    need(len(out) <= 100000, "FILE_COUNT_LIMIT")
    return out
