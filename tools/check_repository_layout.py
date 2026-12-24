#!/usr/bin/env python3
"""Validate the physical subject layout of tracked files; no proof acceptance."""
import argparse
import json
from pathlib import Path, PurePosixPath
import re
import subprocess

SUBJECTS = dict(Foundations="foundations", Dynamics="dynamics", DigitCarry="digit-carry",
    Orbit196="orbit196", Prefixes="prefixes", Automata="automata", Periodic="periodic",
    Bands="bands", Boundaries="boundaries", Certificates="certificates",
    Nondecimal="nondecimal", Obstructions="obstructions")
RESEARCH_ROOTS = {"reports", "results", "calculation", "research", "reproduction"}
ACTOR = re.compile(r"(?:serotine|agent|manager|researcher|formalizer)[_-]?[a-z]*\d+", re.I)
SPRINT = re.compile(r"Sprint\d+(?:[-_].*)?", re.I)

def inspect_paths(paths, root=None):
    errors = []
    for name in sorted(paths):
        path = PurePosixPath(name)
        parts = path.parts
        if path.is_absolute() or ".." in parts or str(path) != name:
            errors.append(f"Unsafe tracked path: {name}")
            continue
        if not parts:
            continue
        if root is not None and not (root / path).is_file():
            errors.append(f"Tracked file is absent from physical tree: {name}")
        if SPRINT.fullmatch(parts[0]) or name in {"RESULTS.md", "OPEN_PROBLEMS.md", "ARCHIVE.md"}:
            errors.append(f"Legacy research remains at repository root: {name}")
        if parts[:2] in {("lean", "P196"), ("lean", "registry.d")}:
            subjects = SUBJECTS if parts[1] == "P196" else set(SUBJECTS.values())
            if len(parts) < 4 or parts[2] not in subjects:
                errors.append(f"Lean source or registry outside mathematical package: {name}")
            if any(ACTOR.search(p) or SPRINT.fullmatch(p) for p in parts[2:]):
                errors.append(f"Canonical Lean or registry path contains actor identity: {name}")
        if parts[0] in RESEARCH_ROOTS:
            if len(parts) == 2 and parts[1] == "README.md":
                continue
            if len(parts) < 3 or parts[1] not in set(SUBJECTS.values()) | {"overview", "verification"}:
                errors.append(f"Research payload outside subject or verification package: {name}")
            # Original identifiers inside a curated historical package are retained payloads.
            if any(ACTOR.search(p) or SPRINT.fullmatch(p) for p in parts[1:3]):
                errors.append(f"Canonical research package contains actor identity: {name}")
    return errors

def tracked_paths(root):
    raw = subprocess.check_output(["git", "ls-files", "-z"], cwd=root)
    return [name.decode("utf-8") for name in raw.split(b"\0") if name]

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1])
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--json", type=Path)
    args = parser.parse_args()
    paths = tracked_paths(args.root)
    errors = inspect_paths(paths, args.root)
    result = {"schema_version": 1, "status": "failed" if errors else "passed",
              "tracked_file_count": len(paths), "errors": errors,
              "scope": "Physical canonical layout only; no mathematical acceptance"}
    if args.json:
        args.json.parent.mkdir(parents=True, exist_ok=True)
        args.json.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result, indent=2))
    return int(bool(errors))

if __name__ == "__main__":
    raise SystemExit(main())
