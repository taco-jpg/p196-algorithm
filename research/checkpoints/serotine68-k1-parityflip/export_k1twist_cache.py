#!/usr/bin/env python3
"""Bind and export the original accepted K1Twist cache; no native execution."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path

MODULE = "P196.K1Finite.K1Twist"
STEM = "P196/K1Finite/K1Twist"
TOOLCHAIN = "leanprover/lean4:v4.19.0"
SOURCE_SHA = "1623fc8d3767301692901815f824f90a2bd3494c215c53a6394e877f94fe00f8"
REPORT_SHA = "8a128e9dd77578d17580885d4ffce6d51536c844f648cc0e51aaeefa368e2b4d"
ACCEPTED_KEY = "fceffae4be2ba3844533910d6c7f661e36714f675de2964ec8190a83f542c2ff"
CACHE_KEY = ("lake-86fb0afe31431406bdc5b1691b843128a5731c4792d5e6c1bbcd745af8097b7d-"
             "92af573a93dc23479019fd189ca711318fb086a1-51571338698-1")

def require(condition: bool, text: str) -> None:
    if not condition:
        raise SystemExit(text)

def read_regular(path: Path, maximum: int) -> bytes:
    require(path.is_file() and not path.is_symlink(), f"Missing regular input: {path}")
    require(path.stat().st_size <= maximum, f"Oversized input: {path}")
    data = path.read_bytes()
    require(len(data) <= maximum, f"Oversized read: {path}")
    return data

def digest(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()

def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, output = args.repo.resolve(), args.output.absolute()
    source = read_regular(repo / "lean" / f"{STEM}.lean", 1 << 20)
    require(digest(source) == SOURCE_SHA, "Original K1Twist source identity mismatch")
    require(read_regular(repo / "lean/lean-toolchain", 1024).decode().strip() == TOOLCHAIN,
            "Pinned toolchain mismatch")
    raw_report = read_regular(repo / "docs/audit/active_full_92af_verification.json", 8 << 20)
    require(digest(raw_report) == REPORT_SHA, "Original report identity mismatch")
    report = json.loads(raw_report)
    require(report["status"] == "passed", "Original report is not passed")
    require(report["source_commit"] == "92af573a93dc23479019fd189ca711318fb086a1",
            "Original report commit mismatch")
    require(report["source_modules_sha256"][MODULE] == SOURCE_SHA, "Report source mismatch")
    require(report["phases"]["kernel_replay"]["accepted_module_keys"][MODULE] == ACCEPTED_KEY,
            "Original accepted key mismatch")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        require(report["phases"][phase]["status"] == "passed", f"Unaccepted phase: {phase}")
    cache = repo / "lean/.lake"
    obj = read_regular(cache / "build/lib/lean" / f"{STEM}.olean", 64 << 20)
    trace = read_regular(cache / "build/lib/lean" / f"{STEM}.trace", 4 << 20)
    ledger = json.loads(read_regular(cache / "kernel-replay-ok.json", 8 << 20))
    key = hashlib.sha256(TOOLCHAIN.encode() + obj + trace).hexdigest()
    require(key == ACCEPTED_KEY, "Restored object/trace differ from accepted original")
    require(ledger.get(MODULE) == ACCEPTED_KEY, "Restored ledger binding mismatch")
    require(not output.exists(), "Export path already exists; use a fresh evidence path")
    output.mkdir(parents=True)
    files = {"source/P196/K1Finite/K1Twist.lean": source,
             "lib/P196/K1Finite/K1Twist.olean": obj,
             "lib/P196/K1Finite/K1Twist.trace": trace}
    for relative, data in files.items():
        target = output / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
        require(target.read_bytes() == data, f"Export readback mismatch: {relative}")
    receipt = {
        "status": "accepted-original-object-restored", "module": MODULE,
        "source_commit": report["source_commit"], "source_run_id": 51571338698,
        "source_proof_job_id": 159390537147,
        "source_run_overall_conclusion": "failure in separate organization job; proof passed",
        "cache_key": CACHE_KEY, "original_report_sha256": REPORT_SHA,
        "toolchain": TOOLCHAIN, "accepted_kernel_key": key,
        "files": {name: {"bytes": len(data), "sha256": digest(data)}
                  for name, data in files.items()},
        "endpoint_axioms": {name: axioms for name, axioms in
            report["endpoint_audits"]["K1Finite"]["observed_axioms"].items()
            if name.startswith("K1Twist.")},
        "new_native_invocations": 0,
    }
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "module": MODULE,
                      "accepted_kernel_key": key, "output": str(output)}))

if __name__ == "__main__":
    main()
