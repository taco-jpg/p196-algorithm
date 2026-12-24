#!/usr/bin/env python3
"""Validate the physical subject layout of tracked files; no proof acceptance."""
import argparse
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
from physical_migration import git_blob, load_migration

SUBJECTS = dict(Foundations="foundations", Dynamics="dynamics", DigitCarry="digit-carry",
    Orbit196="orbit196", Prefixes="prefixes", Automata="automata", Periodic="periodic",
    Bands="bands", Boundaries="boundaries", Certificates="certificates",
    Nondecimal="nondecimal", Obstructions="obstructions")
RESEARCH_ROOTS = {"reports", "results", "calculation", "research", "reproduction"}
ACTOR = re.compile(r"(?:serotine|agent|manager|researcher|formalizer)[_-]?[a-z]*\d+", re.I)
SPRINT = re.compile(r"Sprint(?:\d+(?:[-_].*)?)?", re.I)

def bound_historical_payload(name, root, migration, baseline=None):
    """Require an exact per-file original/current binding for retained identities."""
    if root is None or migration is None or not migration.present:
        return False
    root = Path(root).resolve()
    if migration.root != root:
        return False
    old = migration.original_path(name)
    row = migration.moves.get(old)
    if (not row or row.get("new_path") != name or row.get("reference_policy") != "historical"
            or row.get("old_blob") != row.get("new_blob")
            or row.get("old_mode") != row.get("new_mode")):
        return False
    entry = (migration.baseline_entries() if baseline is None else baseline).get(old)
    if (not entry or entry["kind"] != "blob" or entry["git_blob_sha1"] != row["old_blob"]
            or entry["git_mode"] != row["old_mode"]):
        return False
    path = root / name
    if not path.is_file() or not path.resolve().is_relative_to(root):
        return False
    if any(p.is_symlink() for p in [path, *path.parents] if p != root and root in p.parents):
        return False
    mode = "100755" if path.stat().st_mode & 0o111 else "100644"
    return mode == row["new_mode"] and git_blob(path.read_bytes()) == row["new_blob"]

def inspect_paths(paths, root=None, migration=None):
    errors = []
    baseline = migration.baseline_entries() if migration is not None and migration.present else {}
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
        actors = [i for i, part in enumerate(parts) if ACTOR.search(part) or SPRINT.fullmatch(part)]
        if actors:
            active_interface = (len(parts) == 1 or parts[:2] in {
                ("lean", "P196"), ("lean", "registry.d"), (".github", "workflows")}
                or parts[0] == "tools"
                or (parts[0] in RESEARCH_ROOTS and any(i < 3 for i in actors)))
            if active_interface or not bound_historical_payload(name, root, migration, baseline):
                errors.append(f"Actor identity in a live or unbound canonical path: {name}")
        if parts[:2] in {("lean", "P196"), ("lean", "registry.d")}:
            subjects = SUBJECTS if parts[1] == "P196" else set(SUBJECTS.values())
            if len(parts) < 4 or parts[2] not in subjects:
                errors.append(f"Lean source or registry outside mathematical package: {name}")
        if parts[0] in RESEARCH_ROOTS:
            if len(parts) == 2 and parts[1] == "README.md":
                continue
            if len(parts) < 3 or parts[1] not in set(SUBJECTS.values()) | {"overview", "verification"}:
                errors.append(f"Research payload outside subject or verification package: {name}")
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
    migration = load_migration(args.root, required=True)
    errors = inspect_paths(paths, args.root, migration)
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
