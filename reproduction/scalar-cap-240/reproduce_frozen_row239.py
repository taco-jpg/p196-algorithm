#!/usr/bin/env python3
"""Reproduce the frozen row239 Lean source, including its current import path."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
OLD = ROOT / "reports/research/W20Joint44"
SOURCE = ROOT / "lean/P196/ScalarCapChecks240/Row239JointCertificate.lean"
ORIGINAL = "5177da896be6fa9c81edad408af8f884367ae3035cb428922c4087939d3a8130"
INPUT = "8e27f6a69df57471d0a18edb29016975dbfbb7be69983ce6cbf85f240750c975"
GENERATOR = "a66fbd43d1e0e263fe9d5363cebdea82f08d4fe2e3f8c3f0d74a66e0f50f4849"
OLD_IMPORT = b"import P196.W20ScalarT240.JointChargeSupport\n"
CURRENT_IMPORT = b"import P196.ScalarCapChecks240.JointChargeSupport\n"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-dir", type=Path, required=True,
                        help="new scratch output directory")
    output = parser.parse_args().output_dir.resolve()
    if output.exists():
        raise ValueError("Output directory must not already exist")
    generator = OLD / "build_certificate.py"
    frozen_input = OLD / "input-row239.json"
    if digest(generator.read_bytes()) != GENERATOR or digest(frozen_input.read_bytes()) != INPUT:
        raise ValueError("Frozen original generator/input identity differs")
    raw_dir = output / "historical"
    subprocess.run([sys.executable, str(generator), "--input", str(frozen_input),
                    "--output-dir", str(raw_dir)], check=True)
    historical = raw_dir / "P196/W20ScalarT240/Row239JointCertificate.lean"
    raw = historical.read_bytes()
    if digest(raw) != ORIGINAL or not raw.startswith(OLD_IMPORT):
        raise ValueError("Historical regenerated source differs from accepted original")
    current = CURRENT_IMPORT + raw[len(OLD_IMPORT):]
    if current != SOURCE.read_bytes():
        raise ValueError("Current source differs from historical source beyond exact import rebind")
    target = output / "P196/ScalarCapChecks240/Row239JointCertificate.lean"
    target.parent.mkdir(parents=True)
    target.write_bytes(current)
    receipt = {
        "historical_source_sha256": ORIGINAL,
        "historical_generator_sha256": GENERATOR,
        "frozen_input_sha256": INPUT,
        "current_source_sha256": digest(current),
        "historical_source_path": historical.relative_to(output).as_posix(),
        "current_source_path": target.relative_to(output).as_posix(),
        "scope": "exact historical reproduction and current import-path rebinding",
        "new_compilation": False, "new_search": False,
    }
    (output / "current_source_receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
