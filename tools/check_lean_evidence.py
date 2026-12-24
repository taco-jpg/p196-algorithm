#!/usr/bin/env python3
"""Check that current mathematical inputs still match the recorded full CI run.

This checks source identity only. It does not run Lean or substitute a new proof
audit when inputs change. The actual build/replay/axiom evidence is linked from
docs/audit/lean_ci_verification.json.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent.parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    root = args.root.resolve()
    manifest = json.loads((root / "docs/audit/lean_input_manifest.json").read_text())
    expected = manifest["input_git_blob_sha1"]
    actual_paths = set()
    for directory, dirs, names in os.walk(root / "lean"):
        dirs[:] = [d for d in dirs if d != ".lake"]
        for name in names:
            if name.endswith((".lean", ".json", ".toml")) or name == "lean-toolchain":
                actual_paths.add((Path(directory) / name).relative_to(root).as_posix())
    errors = ["new mathematical input: " + p for p in sorted(actual_paths - expected.keys())]
    errors.extend("missing mathematical input: " + p for p in sorted(expected.keys() - actual_paths))
    for name in sorted(actual_paths & expected.keys()):
        path = root / name
        if not path.is_file():
            errors.append("missing mathematical input: " + name)
            continue
        data = path.read_bytes()
        digest = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if digest != expected[name]:
            errors.append("changed mathematical input: " + name)
    if errors:
        print("CI SOURCE IDENTITY DOES NOT MATCH:\n" + "\n".join(errors))
        return 1
    print(f"SOURCE IDENTITY MATCHES: {len(expected)} mathematical inputs match full CI run "
          f"{manifest['verified_ci_run']}. This command did not run Lean.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
