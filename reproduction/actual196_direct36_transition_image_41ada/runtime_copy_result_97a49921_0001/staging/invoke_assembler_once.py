#!/usr/bin/env python3
"""Invoke the independently reviewed bound metadata assembler exactly once."""
from pathlib import Path
import hashlib
import json
import os
import subprocess
import sys
import time
ROOT = Path(__file__).resolve().parent
OUT = Path("/tmp/p196_transition_image_runtime_assembly_97a49921_0001")
ATTEMPT = ROOT / "execution_attempt_0001"
REVIEW = "0114dca05cb2abc59f2d1cd7deec74aa0029ba4416a91a8b09b1741163c50221"
assert __debug__ and not ATTEMPT.exists() and not OUT.exists() and not OUT.is_symlink()
staging = (ROOT / "staging_complete.json").read_bytes()
assert hashlib.sha256(staging).hexdigest() == "361b779fda7b909817aff68e6f4c0c58aa6e764f3d4dfa9aa743c0b770f8427b"
rows = json.loads(staging)["files"]
def readback():
    result = {}
    for row in rows:
        p = ROOT / row["path"]
        assert p.is_file() and not p.is_symlink()
        raw = p.read_bytes()
        assert len(raw) == row["bytes"]
        assert hashlib.sha256(raw).hexdigest() == row["sha256"]
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == row["git_blob"]
        result[row["path"]] = row["sha256"]
    return result
def put(name, data):
    raw = (json.dumps(data, indent=2, sort_keys=True) + "\n").encode()
    with (ATTEMPT / name).open("xb") as f:
        f.write(raw); f.flush(); os.fsync(f.fileno())
before = readback()
assert hashlib.sha256((ROOT / "package/independent_execution_review.json").read_bytes()).hexdigest() == REVIEW
command = [sys.executable, "-E", str(ROOT / "package/assemble_runtime_gate.py"),
    "--package", str(ROOT / "package"), "--carrier-root", str(ROOT / "carrier_root"),
    "--execution-review-sha256", REVIEW]
ATTEMPT.mkdir()
put("started.json", {"schema": "p196-image-runtime-assembly-owned-invocation-v1",
    "status": "SOLE_REVIEWED_METADATA_ASSEMBLER_DISPATCHED",
    "command": command, "source_commit": "7493c496e9989ed196225efc1c1f5677877ce00c",
    "review_sha256": REVIEW, "input_files": len(before), "inputs_before": before,
    "assembler_invocations": 1, "prior_assembler_invocations": 0,
    "automatic_retry_allowed": False, "output_root": str(OUT)})
t = time.monotonic()
with (ATTEMPT / "stdout.log").open("xb") as stdout, (ATTEMPT / "stderr.log").open("xb") as stderr:
    result = subprocess.run(command, stdout=stdout, stderr=stderr, check=False)
elapsed = time.monotonic() - t
after = readback()
assert before == after
receipt = {"schema": "p196-image-runtime-assembly-owned-invocation-v1",
    "status": "PASS" if result.returncode == 0 else "INCOMPLETE_PRESERVED",
    "exit_code": result.returncode, "elapsed_seconds": elapsed,
    "source_commit": "7493c496e9989ed196225efc1c1f5677877ce00c",
    "review_sha256": REVIEW, "command": command, "assembler_invocations": 1,
    "automatic_retry_allowed": False, "input_files": len(before),
    "inputs_before": before, "inputs_after": after, "output_root": str(OUT),
    "stdout_sha256": hashlib.sha256((ATTEMPT / "stdout.log").read_bytes()).hexdigest(),
    "stderr_sha256": hashlib.sha256((ATTEMPT / "stderr.log").read_bytes()).hexdigest()}
put("receipt.json", receipt)
print(json.dumps({k: receipt[k] for k in ("status", "exit_code", "elapsed_seconds",
    "assembler_invocations", "input_files", "output_root", "stdout_sha256", "stderr_sha256")}))
print((ATTEMPT / "stdout.log").read_text()[-4000:])
print((ATTEMPT / "stderr.log").read_text()[-4000:])
raise SystemExit(result.returncode)
