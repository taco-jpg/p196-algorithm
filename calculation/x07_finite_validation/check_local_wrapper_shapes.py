#!/usr/bin/env python3
"""Compile exact public Local wrappers with row checks supplied as hypotheses.

This is an early elaboration check, not a numerical certificate or acceptance.
The unchanged full leaf gate must still compile, replay and audit every source.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[2]
plan = json.loads((root / "calculation/x07_finite_validation/plan.json").read_text())
pieces = []
header = None
selected = [entry for entry in plan["leaves"] if entry["family"] == "local"]
assert len(selected) == 37
for entry in selected:
    source = (root / entry["path"]).read_text()
    assert hashlib.sha256(source.encode()).hexdigest() == entry["source_sha256"]
    found = re.search(
        r"theorem (local_slice_\d+) : (.*?) := by\n  have hh : (.*?) := by\n",
        source, re.S)
    assert found, entry["path"]
    marker = "\n  intro i hlo hhi\n"
    assert source.count(marker) == 1, entry["path"]
    body = source.split(marker, 1)[1].split("\n#print axioms", 1)[0]
    body = "  intro i hlo hhi\n" + body.rstrip()
    if header is None:
        header = source.split("private theorem ", 1)[0]
    pieces.append(
        f"theorem wrapper_shape_{found.group(1)} (hh : {found.group(3)}) : "
        f"{found.group(2)} := by\n{body}\n")
target = Path(os.environ["RUNNER_TEMP"]) / "x07-finite-wrapper-shapes.lean"
target.write_text(header + "\n".join(pieces) + "\nend X07AdaptiveZeros.CoupledRank\n")
subprocess.run(["lake", "env", "lean", str(target)], cwd=root / "lean",
               check=True, timeout=120)
print(json.dumps({"status": "passed", "exact_public_wrappers": len(selected),
                  "numerical_proofs_accepted": 0,
                  "plan_sha256": hashlib.sha256(
                      (root / "calculation/x07_finite_validation/plan.json").read_bytes()).hexdigest(),
                  "generated_shape_sha256": hashlib.sha256(target.read_bytes()).hexdigest()}))
