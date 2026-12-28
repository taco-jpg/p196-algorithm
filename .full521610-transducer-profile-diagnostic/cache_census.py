#!/usr/bin/env python3
"""Read-only exact cache census primitives extracted from reviewed immutable sources."""
import hashlib
import json
import os
from pathlib import Path
import stat

MAX_BINDING = 16 * 1024 * 1024
CHUNK = 65536
MAX_CACHE_FILES = 65536
MAX_CACHE_FILE_BYTES = 2 * 1024 * 1024 * 1024
MAX_CACHE_TOTAL_BYTES = 64 * 1024 * 1024 * 1024
CACHE_MARKER = "p196-final-source-cache.json"
LEDGER = "kernel-replay-ok.json"
RUNTIME_BINDING = "p196-runtime-binding.json"

def require(value, message):
    if not value:
        raise ValueError(message)

def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                     allow_nan=False).encode()).hexdigest()

def parse(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "Duplicate input JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=pairs,
                      parse_constant=lambda _value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))

def stable(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_size, value.st_mtime_ns, value.st_ctime_ns)

def read_file(path, maximum, keep=False):
    path = Path(path)
    require(all(parent.is_dir() and not parent.is_symlink() for parent in path.parents),
            "Input traverses a nonregular parent")
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and 0 <= before.st_size <= maximum,
            "Input is not a bounded regular file")
    fd = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
    total, chunks = 0, []
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    try:
        require(stable(os.fstat(fd)) == stable(before), "Input changed on open")
        while True:
            block = os.read(fd, CHUNK)
            if not block:
                break
            total += len(block)
            require(total <= before.st_size and total <= maximum, "Input grew during read")
            sha.update(block)
            git.update(block)
            if keep:
                chunks.append(block)
        require(total == before.st_size and
                stable(os.fstat(fd)) == stable(before) == stable(path.lstat()),
                "Input changed during complete read")
    finally:
        os.close(fd)
    return {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}, b"".join(chunks) if keep else None

def cache_census(cache, require_runtime_binding=True):
    """Stream every transported cache file and record its exact permission mode."""
    cache = Path(cache)
    require(cache.is_dir() and not cache.is_symlink(), "Missing regular restored cache")
    require(all(parent.is_dir() and not parent.is_symlink() for parent in cache.parents),
            "Restored cache traverses a nonregular parent")
    allowed = {"build", LEDGER, RUNTIME_BINDING, CACHE_MARKER}
    require({item.name for item in cache.iterdir()} <= allowed,
            "An untransported project-cache entry was restored")
    files, directories, total = {}, [], 0
    build = cache / "build"
    require(build.is_dir() and not build.is_symlink(), "Missing regular restored build directory")
    for directory, children, names in os.walk(build, followlinks=False):
        directory = Path(directory)
        require(stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink(),
                "Restored build directory is not regular")
        relative = directory.relative_to(cache).as_posix()
        require(len(relative.encode()) <= 4096, "Cache directory path is too long")
        directories.append(relative)
        require(len(directories) <= MAX_CACHE_FILES, "Cache directory census exceeded its bound")
        for child in children:
            path = directory / child
            require(stat.S_ISDIR(path.lstat().st_mode) and not path.is_symlink(),
                    "Restored cache contains a nonregular directory")
        for name in names:
            path = directory / name
            before = path.lstat()
            info, _ = read_file(path, MAX_CACHE_FILE_BYTES)
            require(stable(before) == stable(path.lstat()), "Cache file or mode changed while censusing")
            relative = path.relative_to(cache).as_posix()
            require(len(relative.encode()) <= 4096, "Cache file path is too long")
            files[relative] = {key: info[key] for key in ("sha256", "bytes")}
            files[relative]["mode"] = oct(stat.S_IMODE(before.st_mode))
            total += info["bytes"]
            require(len(files) <= MAX_CACHE_FILES and total <= MAX_CACHE_TOTAL_BYTES,
                    "Complete cache census exceeded its finite bound")
    for name in (LEDGER, RUNTIME_BINDING):
        path = cache / name
        if path.exists() or path.is_symlink():
            before = path.lstat()
            info, _ = read_file(path, MAX_BINDING)
            require(stable(before) == stable(path.lstat()), "Cache metadata changed while censusing")
            files[name] = {key: info[key] for key in ("sha256", "bytes")}
            files[name]["mode"] = oct(stat.S_IMODE(before.st_mode))
            total += info["bytes"]
            require(len(files) <= MAX_CACHE_FILES and total <= MAX_CACHE_TOTAL_BYTES,
                    "Complete cache metadata census exceeded its finite bound")
    require(not require_runtime_binding or RUNTIME_BINDING in files,
            "Restored progress has no complete policy-aware runtime binding")
    return {"files": dict(sorted(files.items())), "directories": sorted(directories)}

def build_only(census):
    return {"files": {name: value for name, value in census["files"].items()
                      if name.startswith("build/")}, "directories": census["directories"]}

