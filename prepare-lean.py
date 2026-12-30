#!/usr/bin/env python3
"""Prepare the checked uniform-cap report relocation against its exact parent."""
import csv
import hashlib
import json
from pathlib import Path
import subprocess
import sys

root = Path.cwd()
control = Path(__file__).resolve().parent
sys.path[:0] = [str(control), str(root / "tools")]
import migration_reference_rewrite as rewrite
import research_catalog

def git(*args):
    return subprocess.check_output(["git", *args])

def write_json(path, data):
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

base = "9465c9f7bb63a5179c392737f5e1a66fe82ad4cb"
stage = "a77e9d2e482fcb51f74408e4b924b7546300ab47"
if git("rev-parse", "HEAD").decode().strip() != stage:
    raise SystemExit("The source checkout does not match the exact staged Lean tree")
moves = json.loads((control / "lean-moves.json").read_text())
known = frozenset(x.decode() for x in git("ls-tree", "-r", "--name-only", "-z", base).split(b"\0") if x)
table = rewrite.MoveTable(moves)
ledger_path = Path("docs/audit/preservation_changes.json")
ledger = json.loads(ledger_path.read_bytes())
with Path("docs/audit/original-tree.tsv").open() as handle:
    original_blobs = {row["original_path"]: row["git_blob_sha1"] for row in csv.DictReader(handle, delimiter="\t")}
existing_mappings = ledger.get("path_mappings", [])
existing_moves = {row["original_prefix"]: row["current_prefix"] for row in existing_mappings}
reviewed = {row["path"]: row for row in ledger["changes"]}

for old, new in sorted(moves.items()):
    if Path(old).exists() or not Path(new).is_file():
        raise SystemExit("Missing physical move: " + old)
    matching = [key for key in existing_moves if old.startswith(key) or new.startswith(existing_moves[key])]
    if matching:
        raise SystemExit("Overlapping preservation map: " + old)
    existing_mappings.append({
        "original_prefix": old,
        "current_prefix": new,
        "reason": "Group the original modular Lean module by the mathematical result."
    })

def retain_edit(old_path, current_path, after, reason):
    original = next(
        (old + old_path[len(new):] for old, new in existing_moves.items() if old_path.startswith(new)),
        old_path,
    )
    if original in original_blobs:
        blob = original_blobs[original]
        if rewrite.git_blob(after) == blob:
            reviewed.pop(original, None)
        else:
            reviewed[original] = {
                **reviewed.get(original, {}),
                "path": original,
                "current_path": current_path,
                "original_git_blob": blob,
                "current_sha256": hashlib.sha256(after).hexdigest(),
                "reason": reason if original not in reviewed else reviewed[original]["reason"] + " " + reason,
            }

module_path = lambda path: path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
modules = {module_path(old): module_path(new) for old, new in moves.items()}
import re
pattern = re.compile(rb"^(?P<prefix>[\t ]*(?:(?:public|private|meta)[\t ]+)?import[\t ]+)(?P<name>P196\.[A-Za-z0-9_.]+)", re.M)

def update_import(match):
    name = match["name"].decode("ascii")
    return match["prefix"] + modules.get(name, name).encode("ascii")

for old in sorted(path for path in known if path.startswith("lean/P196/") and path.endswith(".lean")):
    path = Path(moves.get(old, old))
    before = path.read_bytes()
    expected = git("show", base + ":" + old) if old in moves else before
    after = pattern.sub(update_import, expected)
    if old in moves and before != after:
        raise SystemExit("The staged module differs from its original outside the reviewed import rewrite: " + old)
    if after != before:
        path.write_bytes(after)
    if after != expected:
        retain_edit(old, str(path), after, "Update Lean module imports for the mathematical subject paths.")

registry_paths = [Path("lean/registry.json"), *sorted(Path("lean/registry.d").rglob("*.json"))]
for path in registry_paths:
    text = path.read_text(encoding="utf-8")
    data = json.loads(text)
    projects = data["projects"] if path.name == "registry.json" else data
    updated = False
    for project in projects.values():
        for field in ("roots", "modules"):
            original = project.get(field, [])
            mapped = [modules.get(name, name) for name in original]
            if original != mapped:
                project[field] = mapped
                updated = True
    if updated:
        write_json(path, data)
        retain_edit(str(path), str(path), path.read_bytes(), "Relocate the registered module paths with identical endpoint declarations.")

for old in sorted(known):
    new = moves.get(old, old)
    current = Path(new)
    if current.is_symlink() or not current.is_file() or old in research_catalog.OUTPUTS:
        continue
    if rewrite.skip_reason(old, new):
        continue
    data = current.read_bytes()
    try:
        after, hunks = rewrite.rewrite_bytes(data, old, new, table, known)
    except UnicodeDecodeError:
        if old != new:
            raise
        continue
    if hunks:
        current.write_bytes(after)
        retain_edit(old, new, after, "Rebase active references to the relocated Lean subjects.")

def update_paths(value):
    if isinstance(value, str):
        return moves.get(value, value)
    if isinstance(value, list):
        return [update_paths(item) for item in value]
    if isinstance(value, dict):
        return {moves.get(key, key): update_paths(item) for key, item in value.items()}
    return value

for name in ("docs/catalog/coverage_annotations.json", "docs/audit/documentation_language_exceptions.json", "docs/REFERENCE_DISPOSITIONS.json"):
    path = Path(name)
    original = json.loads(path.read_bytes())
    updated = update_paths(original)
    if updated != original:
        write_json(path, updated)
        retain_edit(name, name, path.read_bytes(), "Carry the curated references forward to their reviewed subject paths.")

ledger["path_mappings"] = sorted(existing_mappings, key=lambda row: row["original_prefix"])
ledger["changes"] = sorted(reviewed.values(), key=lambda row: row["path"])
write_json(ledger_path, ledger)
print(f"Prepared {len(moves)} exact physical paths and rebased live references.")
