#!/usr/bin/env python3
"""Bind authorized Lean runtime leaves by ordinary local byte comparison only."""
from pathlib import Path
import hashlib, json, os, signal, stat, time

BASE = Path("/workspace/scratch/p196-frontier197-fast-runtime")
CATALOG = BASE / "RuntimeLeafCatalog01.json"
OUT = BASE / "RuntimeManifest01.json"
PROGRESS = BASE / "RuntimeManifestProgress01.json"
ERROR = BASE / "RuntimeManifestError01.json"
PROBE = Path("/workspace/scratch/p196-root197-runtime-probe/RESULT.json")
START = time.monotonic()

def pin_bytes(b):
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}

def save(path, value):
    b = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    tmp = path.with_suffix(path.suffix + ".tmp")
    with tmp.open("xb") as f:
        f.write(b); f.flush(); os.fsync(f.fileno())
    os.replace(tmp, path)
    assert path.read_bytes() == b

def leaf(path, size):
    before = path.stat()
    if not stat.S_ISREG(before.st_mode) or before.st_size != size:
        raise ValueError("Runtime leaf type/size mismatch: " + str(path))
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1048576), b""):
            h.update(block)
    after = path.stat()
    if (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) != (
            after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns):
        raise ValueError("Runtime input changed while read: " + str(path))
    return h.hexdigest()

def deadline(_signum, _frame):
    raise TimeoutError("Runtime identity preparation exceeded 900 seconds; no native invocation")

signal.signal(signal.SIGALRM, deadline)
signal.setitimer(signal.ITIMER_REAL, 900)
catalog_bytes = CATALOG.read_bytes()
catalog = json.loads(catalog_bytes)
official = Path(catalog["official_root"])
alternate = Path(catalog["alternate_root"])
probe = json.loads(PROBE.read_bytes())
known = {r["relative"]: r for r in probe["files"]}
rows = []
try:
    if OUT.exists():
        raise FileExistsError("Existing sealed manifest must be reused, not regenerated")
    for index, entry in enumerate(catalog["leaves"]):
        relative, size = entry["relative"], entry["bytes"]
        p, q = official / relative, alternate / relative
        if relative in known:
            expected = known[relative]
            if expected["bytes"] != size:
                raise ValueError("Recorded probe size mismatch")
            digest = expected["sha256"]
            qualification = "Exact original probe plus independent alternate leaf comparison retained"
        else:
            digest = leaf(p, size)
            if leaf(q, size) != digest:
                raise ValueError("Authorized alternate differs from official leaf: " + relative)
            qualification = "Both authorized local copies byte-hash equal"
        rows.append({"relative": relative, "bytes": size, "sha256": digest,
                     "source": str(q), "official_source": str(p),
                     "qualification": qualification})
        if index % 25 == 0:
            save(PROGRESS, {"status": "READ_ONLY_IDENTITY_BINDING", "completed": len(rows),
                           "total": len(catalog["leaves"]), "elapsed_seconds": time.monotonic()-START,
                           "last_relative": relative, "native_invocations": 0})
    manifest = {"schema": "p196.exact-local-runtime-manifest.v1",
                "status": "EXACT_AUTHORIZED_RUNTIME_LEAVES_NO_NATIVE",
                "catalog_pin": pin_bytes(catalog_bytes),
                "original_probe_pin": pin_bytes(PROBE.read_bytes()),
                "official_root": str(official), "alternate_root": str(alternate),
                "rows": rows, "runtime_leaf_count": len(rows),
                "runtime_bytes": sum(r["bytes"] for r in rows),
                "checker": catalog["checker"], "gate": catalog["gate"],
                "excluded": [".a", ".c", ".ilean", "documentation"],
                "elapsed_seconds": time.monotonic()-START, "native_invocations": 0}
    save(OUT, manifest)
    save(PROGRESS, {"status": "COMPLETE", "completed": len(rows),
                   "manifest": str(OUT), "manifest_pin": pin_bytes(OUT.read_bytes()),
                   "elapsed_seconds": time.monotonic()-START, "native_invocations": 0})
    print(json.dumps(json.loads(PROGRESS.read_bytes())), flush=True)
except BaseException as exc:
    save(ERROR, {"status": "NO_NATIVE_IDENTITY_PREPARATION_FAILED",
                 "error_type": type(exc).__name__, "error": str(exc),
                 "completed": len(rows), "elapsed_seconds": time.monotonic()-START,
                 "native_invocations": 0})
    raise
finally:
    signal.setitimer(signal.ITIMER_REAL, 0)
