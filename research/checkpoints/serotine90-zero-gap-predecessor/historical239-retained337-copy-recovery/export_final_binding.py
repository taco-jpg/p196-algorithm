#!/usr/bin/env python3
"""Bounded read-only export of the final copy custody record."""
import base64
import hashlib
import json
import os
from pathlib import Path
import stat
import sys

LIMIT = 524288
CHUNK = 16384
path = Path(os.environ["RUNNER_TEMP"]) / "p196-historical239-copy337-recovery-evidence" / "artifact-bindings.json"
def emit(tag, value):
    print(tag + " " + json.dumps(value, sort_keys=True, separators=(",", ":")), flush=True)
if not path.exists():
    emit("COPY337_RECOVERY_FINAL_MISSING", {"member": "artifact-bindings.json", "native_acceptance": False})
    raise SystemExit(0)
st = path.lstat()
if path.is_symlink() or not stat.S_ISREG(st.st_mode) or st.st_size > LIMIT:
    raise RuntimeError("Final binding is not a bounded regular file")
with path.open("rb") as handle:
    before = os.fstat(handle.fileno())
    raw = handle.read(LIMIT + 1)
    after = os.fstat(handle.fileno())
if len(raw) != before.st_size or len(raw) > LIMIT:
    raise RuntimeError("Final binding size differs")
fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
if any(getattr(before, field) != getattr(after, field) for field in fields):
    raise RuntimeError("Final binding changed while read")
record = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
          "git_blob": hashlib.sha1(("blob " + str(len(raw)) + "\0").encode("ascii") + raw).hexdigest()}
count = (len(raw) + CHUNK - 1) // CHUNK
header = {"member": "artifact-bindings.json", "record": record, "chunks": count,
          "chunk_bytes": CHUNK, "native_acceptance": False}
emit("COPY337_RECOVERY_FINAL_RAW_BEGIN", header)
for number in range(count):
    offset = number * CHUNK
    part = raw[offset:offset + CHUNK]
    emit("COPY337_RECOVERY_FINAL_RAW_CHUNK", {"member": "artifact-bindings.json", "index": number,
         "offset": offset, "bytes": len(part), "base64": base64.b64encode(part).decode("ascii")})
emit("COPY337_RECOVERY_FINAL_RAW_COMPLETE", header)
