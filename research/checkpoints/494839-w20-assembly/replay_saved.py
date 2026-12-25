#!/usr/bin/env python3
"""Replay the preserved W20 assembly audit in an isolated working directory.

The original control, samples, audit, receipts and Lean sources are preserved.
This command replays saved local edges; it does not generate new samples.
Use --prepare-only to decode/check inputs without executing the audit.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HISTORICAL_ROOT = "ROOT = Path('/dev/shm/p196_494839_assembly_control')"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare_saved_audit(checkpoint: Path, workspace: Path) -> dict:
    checkpoint = checkpoint.resolve()
    workspace = workspace.resolve()
    if workspace == checkpoint or checkpoint in workspace.parents:
        raise ValueError("Choose a working directory outside the preserved checkpoint.")
    destination = workspace / "checkpoint"
    if destination.exists():
        raise FileExistsError(f"Refusing to overwrite an existing copy: {destination}")
    workspace.mkdir(parents=True, exist_ok=True)
    shutil.copytree(checkpoint, destination)
    control = destination / "control"
    audit_dir = destination / "independent_audit"
    for name in ("samples.json", "receipt.json"):
        encoded = b"".join((control / (name + ".gz.b64")).read_bytes().split())
        decoded = gzip.decompress(base64.b64decode(encoded, validate=True))
        (control / name).write_bytes(decoded)

    # Bind the copied data to both original recorded receipts before retargeting.
    saved_receipt = json.loads((control / "receipt.json").read_text())
    for name, expected in saved_receipt["files"].items():
        if Path(name).name != name:
            raise ValueError(f"Unexpected control receipt filename: {name}")
        if digest(control / name) != expected:
            raise ValueError(f"Control receipt digest mismatch: {name}")
    original_audit_receipt = json.loads((audit_dir / "audit-receipt.json").read_text())
    locations = {
        "assembly-control.cjs": control / "assembly-control.cjs",
        "fixture.json": control / "fixture.json",
        "samples.json": control / "samples.json",
        "frozen-source-values.json": audit_dir / "frozen-source-values.json",
        "audit.py": audit_dir / "audit.py",
    }
    for historical_path, expected in original_audit_receipt["files"].items():
        name = Path(historical_path).name
        if name not in locations or digest(locations[name]) != expected:
            raise ValueError(f"Independent audit digest mismatch: {historical_path}")

    audit = audit_dir / "audit.py"
    original_bytes = audit.read_bytes()
    original_text = original_bytes.decode("utf-8")
    if original_text.count(HISTORICAL_ROOT) != 1:
        raise ValueError("The frozen audit root declaration has changed.")
    replacement = "ROOT = Path(" + repr(str(control)) + ")"
    audit.write_text(original_text.replace(HISTORICAL_ROOT, replacement, 1), encoding="utf-8")

    provenance = {
        "kind": "isolated-saved-data-replay",
        "preserved_checkpoint": str(checkpoint),
        "working_copy": str(destination),
        "frozen_audit_sha256": hashlib.sha256(original_bytes).hexdigest(),
        "retargeted_audit_sha256": digest(audit),
        "only_script_change": {"original": HISTORICAL_ROOT, "replacement": replacement},
        "decoded_sha256": {
            name: digest(control / name) for name in ("samples.json", "receipt.json")
        },
        "audit_script": str(audit),
        "new_sample_generation": False,
        "lean_execution": False,
        "original_files_modified": False,
    }
    (workspace / "replay-provenance.json").write_text(
        json.dumps(provenance, indent=2) + "\n", encoding="utf-8"
    )
    return provenance


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--work-dir", type=Path,
        help="Output workspace; its checkpoint subdirectory must not already exist.",
    )
    parser.add_argument(
        "--prepare-only", action="store_true",
        help="Copy, decode and verify the saved inputs without running the audit.",
    )
    args = parser.parse_args()
    workspace = args.work_dir or Path(tempfile.mkdtemp(prefix="p196-w20-assembly-replay-"))
    prepared = prepare_saved_audit(Path(__file__).resolve().parent, workspace)
    print(json.dumps(prepared, indent=2), flush=True)
    if args.prepare_only:
        return 0
    audit = Path(prepared["audit_script"])
    return subprocess.run([sys.executable, str(audit)], cwd=audit.parent, check=False).returncode


if __name__ == "__main__":
    raise SystemExit(main())

