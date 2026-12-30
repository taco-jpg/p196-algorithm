"""Move the original forward-invariant census into its existing subject directory."""
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

old_root = Path("sprint/agent-02")
new_root = Path("research/prefixes/forward-invariant-census")
audit_path = Path("tools/audit_preservation.py")
receipt_path = Path("docs/audit/preservation_changes.json")
base = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()

def run(*arguments):
    return subprocess.check_output(["git", *arguments], text=True)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def mode(path):
    return "100755" if path.stat().st_mode & 0o100 else "100644"

with open("docs/audit/original-tree.tsv", newline="") as stream:
    original = {p["original_path"]: p for p in csv.DictReader(stream, delimiter="\t")}
receipt = json.loads(receipt_path.read_bytes())
reviewed = {row["path"]: row for row in receipt["changes"]}
paths = [Path(line) for line in run("ls-files", "--", str(old_root)).splitlines()]
assert len(paths) == 36, f"Unexpected package size: {len(paths)}"
assert not any(p.as_posix().startswith(row["original_prefix"])
               for p in paths for row in receipt.get("path_mappings", []))

repro_old = new_root / "repro/gen_fwd_agent124.py"
repro_new = new_root / "repro/generate_forward_closure.py"
assert repro_old.is_file() and not repro_new.exists()
destinations = {}
aliases = {}
for old in paths:
    local = old.relative_to(old_root)
    destination = new_root / ("README.md" if local.as_posix() == "REPORT.md" else local)
    baseline = original[old.as_posix()]
    data = old.read_bytes()
    assert blob(data) == baseline["git_blob_sha1"] and mode(old) == baseline["git_mode"], old
    if destination.exists():
        assert destination.is_file() and not destination.is_symlink(), destination
        assert old.read_bytes() == destination.read_bytes() and mode(old) == mode(destination), old
        aliases[old] = repro_new if destination == repro_old else destination
    else:
        destinations[old] = destination

assert len(aliases) == 21 and len(destinations) == 15
assert repro_old.as_posix() not in original
repro_old.rename(repro_new)
for old, destination in destinations.items():
    destination.parent.mkdir(parents=True, exist_ok=True)
    old.rename(destination)
    receipt["path_mappings"].append(
        {"original_prefix": old.as_posix(), "current_prefix": destination.as_posix(),
         "reason": "Place the forward-invariant census source with its data and reproduction scripts."}
    )

for old, canonical in aliases.items():
    old.unlink()
    receipt.setdefault("consolidated_paths", []).append(
        {"original_path": old.as_posix(), "canonical_path": canonical.as_posix(),
         "git_blob": original[old.as_posix()]["git_blob_sha1"], "git_mode": mode(canonical)}
    )

def update(path, source):
    data = source.encode()
    if path.read_bytes() == data:
        return
    current = path.as_posix()
    origin = next((old for old, dest in destinations.items() if path == dest), path).as_posix()
    if origin == current:
        former = [row["original_prefix"] + current[len(row["current_prefix"]):]
                  for row in receipt["path_mappings"] if current.startswith(row["current_prefix"])]
        if former:
            assert len(former) == 1, current
            origin = former[0]
    if origin in original:
        row = original[origin]
        if blob(data) == row["git_blob_sha1"]:
            reviewed.pop(origin, None)
        else:
            reviewed[origin] = {"path": origin, "current_path": path.as_posix(),
                                "original_git_blob": row["git_blob_sha1"], "current_sha256": sha(data),
                                "reason": "Update repository-relative references after physical census consolidation."}
    path.write_bytes(data)

all_routes = {**destinations, **aliases}
source_extensions = {".md", ".py", ".sh", ".c", ".cpp", ".h", ".toml", ".yaml", ".yml", ".tex"}
scan = set(Path(x) for x in run("ls-files").splitlines())
scan.update(destinations.values())
restore_url = "https://github.com/taco-jpg/p196-algorithm/tree/" + base + "/" + old_root.as_posix()
root_regex = re.compile(r"(?<![A-Za-z0-9_./-])(?:/|(?:\.\./)*)(sprint/agent-02)(/[A-Za-z0-9_.-]+)*")
link_regex = re.compile(r"(?<=\]\()([^\s)]+)")
for path in sorted(scan):
    if not path.is_file() or path.suffix not in source_extensions:
        continue
    if any(part in {"audit", "catalog", "history", "checkpoints", "archives", "originals"} for part in path.parts[:-1]):
        continue
    if path in {Path("docs/FORMALIZATION_BACKLOG.md"), Path("docs/RESEARCH_INDEX.md"),
                Path("docs/FILE_INDEX.md"), Path("docs/COMPUTATION_INDEX.md"), Path("docs/ARCHIVE_CONTENTS.md")}:
        continue
    try:
        source = path.read_bytes().decode()
    except UnicodeDecodeError:
        continue
    if "agent-02" not in source and "gen_fwd_agent124.py" not in source:
        continue
    def local_link(match):
        href = match[0]
        if "://" in href or href.startswith("#"):
            return href
        target, marker, anchor = href.partition("#")
        full = Path(os.path.normpath(path.parent / target))
        if full in all_routes or full == old_root:
            return os.path.relpath(all_routes.get(full, new_root), path.parent) + marker + anchor
        return href
    updated = link_regex.sub(local_link, source)
    def repo_path(match):
        token = match[0]
        prefix, _, suffix = token.partition(old_root.as_posix())
        if prefix not in {"", "/", "../", "../../", "../../../", "../../../../"}:
            return token
        old = Path(old_root.as_posix() + suffix)
        if old == old_root or old in all_routes:
            return prefix + all_routes.get(old, new_root).as_posix()
        return token
    updated = root_regex.sub(repo_path, updated)
    if path == Path("sprint/README.md"):
        updated = updated.replace("| `agent-02` |", "| [Forward-invariant census](../research/prefixes/forward-invariant-census/README.md) |")
    if path.is_relative_to(new_root):
        updated = updated.replace("gen_fwd_agent124.py", "generate_forward_closure.py")
    if path == new_root / "README.md":
        updated = updated.replace("# Sprint agent 02 — generalizing `Agent124ForwardInvariant`", "# Forward-invariant prefix census")
    if path in aliases.values():
        assert updated == source, f"Canonical alias payload changed: {path}"
    update(path, updated)

legacy = Path("docs/history/research/legacy-results.md")
legacy_source = legacy.read_text()
old_link = "../../../sprint/agent-02/REPORT.md"
new_link = "../../../research/prefixes/forward-invariant-census/README.md"
assert legacy_source.count(old_link) == 1
update(legacy, legacy_source.replace(old_link, new_link))

manifest = {
    "archive_commit": base,
    "former_directory": old_root.as_posix(),
    "path_count": len(paths),
    "archive_scope": "Exact pre-consolidation report, programs and data. Git stores each equal blob once.",
    "copies_consolidated": [
        {"path": old.as_posix(), "canonical_path": aliases[old].as_posix(),
         "git_blob": original[old.as_posix()]["git_blob_sha1"], "git_mode": original[old.as_posix()]["git_mode"]}
        for old in sorted(aliases)
    ],
}
(new_root / "restoration.json").write_text(json.dumps(manifest, indent=2) + "\n")
report = new_root / "README.md"
update(report, report.read_text() + f"""

## Restore the original layout

The [restoration manifest](restoration.json) records the identical data and generator copies consolidated into this directory. The [source snapshot]({restore_url}) includes the original filenames, modes and bytes. To restore that layout into an empty directory, run these commands from a Git checkout of this repository.

```sh
git fetch --depth=1 origin {base}
destination=$(mktemp -d)
git archive {base} {old_root} | tar -x -C "$destination"
```
""")

source = audit_path.read_text()
insertion = """    duplicates = {row["original_path"]: row for row in receipt.get("consolidated_paths", [])}
    if len(duplicates) != len(receipt.get("consolidated_paths", [])):
        errors.append("Duplicate consolidation records")
"""
if 'receipt.get("consolidated_paths"' not in source:
    source = source.replace('    mappings = receipt.get("path_mappings", [])\n',
                            '    mappings = receipt.get("path_mappings", [])\n' + insertion)
    source = source.replace('        current = original\n', '''        if original in duplicates:
            record = duplicates.pop(original)
            canonical = safe_path(record["canonical_path"])
            if (record["git_blob"] != row["git_blob_sha1"] or record["git_mode"] != row["git_mode"]
                    or safe_path(original).exists() or not canonical.is_file() or canonical.is_symlink()):
                errors.append("Invalid exact-duplicate consolidation: " + original)
                continue
            mode = "100755" if canonical.stat().st_mode & stat.S_IXUSR else "100644"
            if mode != row["git_mode"] or git_blob(canonical.read_bytes()) != row["git_blob_sha1"]:
                errors.append("Consolidated original has different bytes or mode: " + original)
            continue
        current = original
''')
    source = source.replace('    for original in approved.keys() - changed:\n',
                            '    for original in duplicates:\n'
                            '        errors.append("Unknown original in consolidation receipt: " + original)\n'
                            '    for original in approved.keys() - changed:\n')
    assert source.count("Invalid exact-duplicate consolidation") == 1
    update(audit_path, source)

receipt["changes"] = [reviewed[key] for key in sorted(reviewed)]
receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")

archive_tree = run("ls-tree", "-r", base, "--", old_root.as_posix()).splitlines()
assert len(archive_tree) == len(paths)
for record in archive_tree:
    meta, path = record.split("\t", 1)
    row = original[path]
    file_mode, kind, oid = meta.split()
    assert kind == "blob" and file_mode == row["git_mode"] and oid == row["git_blob_sha1"]
print(f"Consolidated {len(aliases)} identical files and physically moved {len(destinations)} unique files.")
