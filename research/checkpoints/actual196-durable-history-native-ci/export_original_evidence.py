#!/usr/bin/env python3
"""Return original evidence bytes through a bounded, hash-pinned text carrier."""
import base64
import hashlib
import json
import os
import pathlib
import re
import stat
import sys

PREFIX = "P196_RAW_EVIDENCE_V1 "
RAW_CHUNK = 9216
MAX_FILE_BYTES = 12 * 1024**2
MAX_TOTAL_BYTES = 16 * 1024**2
MAX_FILES = 512

def pin_bytes(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(("blob " + str(len(data)) + "\0").encode() + data).hexdigest()}

def file_pin(path):
    with path.open("rb") as stream:
        size = os.fstat(stream.fileno()).st_size
        assert size <= MAX_FILE_BYTES
        sha, git = hashlib.sha256(), hashlib.sha1(("blob " + str(size) + "\0").encode())
        total = 0
        while True:
            block = stream.read(1024 * 1024)
            if not block:
                break
            total += len(block)
            assert total <= size
            sha.update(block)
            git.update(block)
        assert total == size and os.fstat(stream.fileno()).st_size == size
    return {"bytes": total, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def emit(value):
    print(PREFIX + json.dumps(value, separators=(",", ":"), sort_keys=True), flush=True)

def inventory(root):
    result = []
    for path in sorted(root.rglob("*"), key=lambda p: p.relative_to(root).as_posix()):
        mode = path.lstat().st_mode
        assert not stat.S_ISLNK(mode), str(path)
        if stat.S_ISDIR(mode):
            continue
        assert stat.S_ISREG(mode), str(path)
        name = path.relative_to(root).as_posix()
        assert re.fullmatch(r"[A-Za-z0-9_./-]+", name) and ".." not in pathlib.PurePosixPath(name).parts
        result.append({"path": name, **file_pin(path)})
        assert len(result) <= MAX_FILES
    assert 0 < len(result) <= MAX_FILES
    assert sum(row["bytes"] for row in result) <= MAX_TOTAL_BYTES
    return result

def main():
    assert os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
    root = pathlib.Path(os.environ["RUNNER_TEMP"]) / "p196-root95-evidence"
    assert root.is_dir() and not root.is_symlink()
    root = root.resolve(strict=True)
    identity = {"repository": os.environ["GITHUB_REPOSITORY"],
                "head": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
                "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"]}
    assert re.fullmatch("[0-9a-f]{40}", identity["head"])
    assert identity["run_id"].isdigit() and identity["run_attempt"].isdigit()
    rows = inventory(root)
    index_path = root / "FILE_INDEX.json"
    scope = "PARTIAL_CONTROLLER_EVIDENCE_NO_COMPLETENESS_CLAIM"
    if index_path.is_file():
        original = json.loads(index_path.read_text())
        observed = {r["path"]: {k: r[k] for k in ("bytes", "sha256", "git_blob")}
                    for r in rows if r["path"] != "FILE_INDEX.json"}
        assert original == observed, "Original FILE_INDEX must cover every other evidence file exactly"
        scope = "COMPLETE_ORIGINAL_FILE_INDEX"
    manifest = json.dumps(rows, separators=(",", ":"), sort_keys=True, ensure_ascii=True).encode("ascii")
    manifest_pin = pin_bytes(manifest)
    total = sum(row["bytes"] for row in rows)
    emit({"kind": "begin", "schema": "p196-original-evidence-raw-base64-v1", **identity,
          "scope": scope, "file_count": len(rows), "raw_bytes": total,
          "manifest_pin": manifest_pin, "chunk_raw_bytes": RAW_CHUNK,
          "maximum_raw_bytes": MAX_TOTAL_BYTES, "maximum_file_bytes": MAX_FILE_BYTES,
          "maximum_files": MAX_FILES, "native_acceptance_interpreted": False})
    for ordinal, row in enumerate(rows):
        path = root / row["path"]
        expected = {k: row[k] for k in ("bytes", "sha256", "git_blob")}
        assert file_pin(path) == expected
        emit({"kind": "file", "ordinal": ordinal, "path": row["path"], "pin": expected})
        chunks = 0
        with path.open("rb") as source:
            while True:
                block = source.read(RAW_CHUNK)
                if not block:
                    break
                emit({"kind": "chunk", "ordinal": ordinal, "index": chunks,
                      "raw_bytes": len(block), "data": base64.b64encode(block).decode("ascii")})
                chunks += 1
        assert file_pin(path) == expected
        emit({"kind": "file_end", "ordinal": ordinal, "chunks": chunks})
    assert inventory(root) == rows, "Evidence changed during export"
    emit({"kind": "end", **identity, "file_count": len(rows), "raw_bytes": total,
          "manifest_pin": manifest_pin, "native_acceptance_interpreted": False})

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        emit({"kind": "export_failed", "error_type": type(error).__name__, "message": str(error),
              "native_acceptance_interpreted": False})
        raise
