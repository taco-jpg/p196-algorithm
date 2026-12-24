#!/usr/bin/env python3
"""Read only the original failed build diagnostic; no proof execution."""
import hashlib
import json
import pathlib
import sys

root = pathlib.Path(sys.argv[1]).resolve(strict=True)
name = "serotine90-marker-neighbours-verification.json"
p = root / name
assert p.is_file() and not p.is_symlink() and p.resolve().parent == root
data = p.read_bytes()
assert len(data) == 814162
assert hashlib.sha256(data).hexdigest() == "1c9810109428a1fe38d1ebdbabc997981a5f133f0dd06d38be838f9009183a63"
b = root / "artifact-bindings.json"
assert b.is_file() and not b.is_symlink() and b.resolve().parent == root
bindings = b.read_bytes()
assert len(bindings) == 81664
assert hashlib.sha256(bindings).hexdigest() == "089b303f939617e2e42dd9b9ac5d48848720fee9875f9c340edc128f2e499e36"
report = json.loads(data)
build = report["phases"]["build"]
assert build["status"] == "failed" and build["returncode"] != 0
tail = build["diagnostic_tail"]
assert isinstance(tail, str) and len(tail) <= 8000
record = {
  "status": "ORIGINAL_FAILED_REPORT_READ_ONLY",
  "source_commit": "954b02761a9ddeba06d5114ec86b02b8c07e3628",
  "original_run_id": 51682312496,
  "original_artifact_id": 17807511679,
  "original_report_sha256": hashlib.sha256(data).hexdigest(),
  "original_report_bytes": len(data),
  "report_status": report.get("status"),
  "requested_build_modules": report.get("requested_build_modules"),
  "build": build,
  "compiler_invocations": 0,
  "kernel_replay_invocations": 0
}
out = pathlib.Path(sys.argv[2]).resolve()
out.parent.mkdir(parents=True, exist_ok=True)
out.write_text(json.dumps(record, indent=2, ensure_ascii=False) + "\n")
print(json.dumps(record, sort_keys=True, ensure_ascii=False))
print("BEGIN_ORIGINAL_DIAGNOSTIC_TAIL")
print(tail)
print("END_ORIGINAL_DIAGNOSTIC_TAIL")
