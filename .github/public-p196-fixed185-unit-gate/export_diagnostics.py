"""Export whole bounded unit diagnostics through one flushed binary log stream."""
import argparse
import base64
import hashlib
import json
from pathlib import Path
import stat
import sys

def pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def emit(row):
    raw = (json.dumps(row, sort_keys=True, separators=(",", ":")) + "\n").encode()
    if len(raw) > 32768:
        raise ValueError("Bounded complete diagnostic record")
    sys.stdout.buffer.write(b"P196_CURRENT_UNIT_DIAGNOSTICS " + raw)
    sys.stdout.buffer.flush()

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--evidence", required=True, type=Path)
    a = p.parse_args()
    root = a.evidence.resolve(strict=True)
    selected = ["fixed127.json", "unfiltered.json", "result.json",
                "fixed127.stdout", "fixed127.stderr", "unfiltered.stdout", "unfiltered.stderr",
                "fixed179-cases.json", "fixed179.stdout", "fixed179.stderr", "fixture-preparation.json",
                "fixed185-cases.json", "fixed185.stdout", "fixed185.stderr", "fixed185-inputs.json"]
    rows, bodies, missing = {}, {}, []
    for name in selected:
        path = root / name
        if not path.exists():
            missing.append(name)
            continue
        before = path.lstat()
        if (path.resolve(strict=True) != path or not stat.S_ISREG(before.st_mode)
                or before.st_nlink != 1 or before.st_size > 16777216):
            raise ValueError("Exact bounded ordinary diagnostic")
        raw = path.read_bytes()
        after = path.lstat()
        if ((before.st_dev, before.st_ino, before.st_mode, before.st_size, before.st_mtime_ns)
                != (after.st_dev, after.st_ino, after.st_mode, after.st_size, after.st_mtime_ns)
                or len(raw) != before.st_size):
            raise ValueError("Unchanged whole diagnostic")
        rows[name], bodies[name] = pin(raw), raw
    total = sum(len(v) for v in bodies.values())
    if total > 8388608:
        raise ValueError("Whole diagnostic export exceeds8MiB; artifact retains originals")
    emit({"kind": "manifest", "files": rows, "missing": missing, "whole_bytes": total,
          "truncation": False, "native_acceptance": None})
    for name, raw in bodies.items():
        emit({"kind": "file", "path": name, "whole": rows[name],
              "chunks": (len(raw) + 16383) // 16384})
        for i, offset in enumerate(range(0, len(raw), 16384)):
            chunk = raw[offset:offset + 16384]
            emit({"kind": "chunk", "path": name, "index": i, "byte_offset": offset,
                  "bytes": len(chunk), "base64": base64.b64encode(chunk).decode("ascii")})
        emit({"kind": "end", "path": name, "whole": rows[name], "complete": True})
    emit({"kind": "complete", "file_count": len(rows), "missing": missing,
          "whole_bytes": total, "truncation": False, "native_acceptance": None})
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
