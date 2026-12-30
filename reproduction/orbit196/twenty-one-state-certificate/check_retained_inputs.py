#!/usr/bin/env python3
"""Verify the exact retained inputs of the historical 21-state recovery.

Optional export restores the original seven-file layout without executing it.
This is preservation evidence; Lean compilation and kernel replay have their
own acceptance records for each current module identity.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json

BASE_COMMIT = "4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1"
ORIGINAL_PACKAGE = "reproduction/actual196_twenty_one_recovery_41ada"
PINS = {'prepare_canonical.py': {'sha256': '56df50380bc0b5c1b113c09c905ebea8991e0541b9db8a337ed94eca37fe77d4', 'git_blob': 'cf8c8d658fc3a8a62651379145c6d49ebbecec14', 'bytes': 9281}, 'original_extractor.py': {'sha256': '840fb5bba8e679c05031dbf4f9a1e7596ff068c668379e1b750b8ec3ca44ebc9', 'git_blob': 'c80d8092d32b593579d8038abb903ffc0ef957a0', 'bytes': 5661}, 'generate_negative_sources.py': {'sha256': 'aa6827c72f9ae87cea884d89108c9c4b76239f9a0e92d9249ee6d3c8365d5991', 'git_blob': 'e4bd89140a20cccd97800ba719bcdd870df9d72d', 'bytes': 7546}, 'recover_certificate.py': {'sha256': 'c553f7d6562f0f9473692775441bbf76ef0dd94a49f27016dbce519df5cadd33', 'git_blob': '94bad3068e727d9367ce0e5124e6275669fde0f5', 'bytes': 8734}, 'restore_comparisons_data.py': {'sha256': '99a2429fa501bcec76b5abdac88a7d82bd687399f7762b09906a7a38769fd17c', 'git_blob': '4992e102d9dd3e2becff1c380746c4a86a58097c', 'bytes': 3558}, 'retained_data.json': {'sha256': '184fa4e342f3ee046babc89683c52238f701087438636865e9bdd19af9f42cec', 'git_blob': '06545b4118d5ed53c8442a99c96ccc6f0353c7da', 'bytes': 226125}, 'history/MinimumStates_original.lean.txt': {'sha256': 'f4da15fb63c5ed75af02170f6db393517a56e4f674833ea9869017793f77bc1a', 'git_blob': '1cf9fa8a953a0db543e6df3724d62fa5ac29a4c7', 'bytes': 4630}}


def identities(raw):
    return {
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "bytes": len(raw),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-original-layout", type=Path,
                        help="Restore the seven original payloads into a fresh, empty directory.")
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    if len(PINS) != 7:
        raise RuntimeError("The fixed seven-input preservation manifest is incomplete")
    checked = []
    payloads = {}
    for relative, expected in sorted(PINS.items()):
        path = package / relative
        raw = path.read_bytes()
        actual = identities(raw)
        if actual != expected:
            raise RuntimeError("Retained historical input differs: " + relative)
        if relative.endswith(".py"):
            ast.parse(raw.decode("utf-8"), filename=str(path))
        payloads[relative] = raw
        checked.append({"original_path": ORIGINAL_PACKAGE + "/" + relative,
                        "current_path": str(path), **actual})
    report = {
        "schema_version": 1,
        "scope": "Exact historical recovery-input bytes and Python syntax only",
        "base_commit": BASE_COMMIT,
        "checked_files": checked,
        "fresh_lean_module_verification": "separate required gate",
        "p196_status": "unresolved",
    }
    if args.export_original_layout is not None:
        destination = args.export_original_layout.resolve()
        if destination.exists() and (not destination.is_dir() or any(destination.iterdir())):
            raise ValueError("Original-layout destination must be a fresh or empty directory")
        destination.mkdir(parents=True, exist_ok=True)
        for relative, raw in payloads.items():
            out = destination / ORIGINAL_PACKAGE / relative
            out.parent.mkdir(parents=True, exist_ok=True)
            out.write_bytes(raw)
            if out.read_bytes() != raw:
                raise RuntimeError("Export did not preserve input bytes: " + relative)
        (destination / "RECOVERY_INPUTS.json").write_text(json.dumps(report, indent=2) + "\n")
        report["original_layout_export"] = str(destination)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
