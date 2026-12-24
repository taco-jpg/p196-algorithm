#!/usr/bin/env python3
"""Compile only the exact failed, unaccepted scalar source; retain full diagnostics."""
import hashlib
import json
import os
import pathlib
import signal
import subprocess
import sys
import time

root = pathlib.Path(".").resolve()
tmp = pathlib.Path(os.environ["RUNNER_TEMP"]).resolve()
out = tmp / "serotine90-isolated-scalar-evidence"
out.mkdir(parents=True, exist_ok=True)
source_name = "lean/P196/Actual196NongrowthAdjacency/ZeroGapMarkerNeighbourArithmetic.lean"
data = (root / source_name).read_bytes()
blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
assert blob == "dbebd32924939e247819d6a836065ba2cf2b929f"
for name, wanted in [
    ("tools/verify.py", "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9"),
    ("tools/lean_source.py", "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764")]:
    assert hashlib.sha256((root / name).read_bytes()).hexdigest() == wanted
receipt_path = tmp / "serotine90-marker-neighbours-intake.json"
receipt_data = receipt_path.read_bytes()
receipt = json.loads(receipt_data)
assert receipt["status"] == "EXACT_ACCEPTED_NEIGHBOUR_IMPORTS_READY"
old = receipt["installed_original_files"]
assert len(old) == 183
def identity(name):
    p = root / name
    assert p.is_file() and not p.is_symlink()
    b = p.read_bytes()
    return {"bytes": len(b), "sha256": hashlib.sha256(b).hexdigest()}
before = {name: identity(name) for name in old}
for name in old:
    assert before[name]["bytes"] == old[name]["bytes"]
    assert before[name]["sha256"] == old[name]["sha256"]
cmd = ["lake", "env", "lean", "-o", str(out / "Arithmetic.olean"),
       "P196/Actual196NongrowthAdjacency/ZeroGapMarkerNeighbourArithmetic.lean"]
start = time.monotonic()
p = subprocess.Popen(cmd, cwd=root / "lean", stdin=subprocess.DEVNULL,
                     stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
timed_out = False
try:
    stdout, stderr = p.communicate(timeout=300)
except subprocess.TimeoutExpired:
    timed_out = True
    os.killpg(p.pid, signal.SIGKILL)
    stdout, stderr = p.communicate()
elapsed = time.monotonic() - start
(out / "stdout.log").write_bytes(stdout)
(out / "stderr.log").write_bytes(stderr)
(out / "source.lean.txt").write_bytes(data)
(out / "original-input-intake.json").write_bytes(receipt_data)
after = {name: identity(name) for name in old}
unchanged = after == before
record = {
    "status": "ISOLATED_UNACCEPTED_SOURCE_DIAGNOSTIC",
    "diagnostic_commit": os.environ.get("GITHUB_SHA"),
    "diagnostic_run_id": os.environ.get("GITHUB_RUN_ID"),
    "failed_candidate": "7afd90696a0e6200ef7dfff500d009053a0dd2af",
    "source_git_blob": blob, "source_bytes": len(data),
    "source_sha256": hashlib.sha256(data).hexdigest(),
    "command": cmd, "returncode": 124 if timed_out else p.returncode,
    "timed_out": timed_out, "elapsed_seconds": elapsed,
    "compiler_invocations": 1, "old_proof_compiler_invocations": 0,
    "kernel_replay_invocations": 0, "imported_endpoint_audits": 0,
    "official_acceptance": False,
    "original_files_before": before, "original_files_after": after,
    "original_files_unchanged": unchanged,
    "stdout": {"bytes": len(stdout), "sha256": hashlib.sha256(stdout).hexdigest()},
    "stderr": {"bytes": len(stderr), "sha256": hashlib.sha256(stderr).hexdigest()}
}
(out / "diagnostic.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({k: v for k, v in record.items() if not k.startswith("original_files_")}, sort_keys=True))
print("BEGIN_FULL_ISOLATED_LEAN_STDOUT")
print(stdout.decode("utf-8", errors="replace"))
print("END_FULL_ISOLATED_LEAN_STDOUT")
print("BEGIN_FULL_ISOLATED_LEAN_STDERR")
print(stderr.decode("utf-8", errors="replace"))
print("END_FULL_ISOLATED_LEAN_STDERR")
assert unchanged, "An accepted input changed during isolated diagnostics"
sys.exit(0 if p.returncode == 0 and not timed_out else 1)
