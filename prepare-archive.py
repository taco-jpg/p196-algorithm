#!/usr/bin/env python3
"""Prepare the checked uniform-cap report relocation against its exact parent."""
import csv
import posixpath
from urllib.parse import quote, unquote, urlsplit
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
stage = "686c012cc09ec3dbcc4cad32825c0df68f1a2dd2"
if git("rev-parse", "HEAD").decode().strip() != stage:
    raise SystemExit("The source checkout does not match the exact archived checkpoint tree")

from checkpoint_archive import MANIFEST, archived_files, read_archived_file
import research_catalog

known = sorted(x.decode() for x in git("ls-tree", "-r", "--name-only", "-z", base).split(b"\0") if x)
archived = archived_files(root)
if not archived:
    raise SystemExit("The compacted checkpoint manifest supplied no original paths")
archive = json.loads(Path(MANIFEST).read_bytes())
directory = archive["source"]["directory"]
kept = {}

for row in archive["removed"]:
    original = directory + "/" + row["path"]
    if Path(original).exists():
        raise SystemExit("A compacted original still exists in the checkout: " + original)
    raw = read_archived_file(root, archived[original])
    target = row["kept_as"]
    if target is not None:
        if target not in kept:
            current = Path(directory) / target
            if current.is_symlink():
                raise SystemExit("A retained checkpoint path is a link: " + str(current))
            kept[target] = hashlib.sha256(current.read_bytes()).digest()
        if hashlib.sha256(raw).digest() != kept[target]:
            raise SystemExit("Retained checkpoint bytes differ from " + original)
    elif raw:
        raise SystemExit("The archived empty file is not empty: " + original)
print(f"Restored and verified {len(archived)} original paths against retained bytes.")

ledger_path = Path("docs/audit/preservation_changes.json")
ledger = json.loads(ledger_path.read_bytes())
with Path("docs/audit/original-tree.tsv").open() as handle:
    original_blobs = {row["original_path"]: row["git_blob_sha1"] for row in csv.DictReader(handle, delimiter="\t")}
moves = {row["original_prefix"]: row["current_prefix"] for row in ledger.get("path_mappings", [])}
reviewed = {row["path"]: row for row in ledger["changes"]}

def retain_edit(path, body, reason):
    original = next((old + path[len(new):] for old, new in moves.items() if path.startswith(new)), path)
    if original not in original_blobs:
        return
    blob = original_blobs[original]
    if rewrite.git_blob(body) == blob:
        reviewed.pop(original, None)
        return
    reviewed[original] = {
        **reviewed.get(original, {}),
        "path": original,
        "current_path": path,
        "original_git_blob": blob,
        "current_sha256": hashlib.sha256(body).hexdigest(),
        "reason": reason if original not in reviewed else reviewed[original]["reason"] + " " + reason,
    }

for filename in ("tools/audit_checkpoints.py", "tools/reference_audit_support.py"):
    retain_edit(filename, Path(filename).read_bytes(), "Validate historical paths against the exact checkpoint Git tree.")

live = directory + "/README.md"
readme = Path(live)
if readme.is_file():
    target = posixpath.relpath(posixpath.dirname(MANIFEST) + "/README.md", directory)
    readme.write_text(readme.read_text() + "\n## Restore the original checkpoint\n\nSee the [archive and restoration instructions](" + target + ") for omitted copies and the original layout.\n")

github = "https://github.com/taco-jpg/p196-algorithm"
for name in known:
    path = Path(name)
    if not path.is_file() or name in research_catalog.OUTPUTS or path.suffix.lower() not in {".md", ".markdown"}:
        continue
    try:
        text = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        continue
    replacements = []
    for start, end, *_ in rewrite.markdown_targets(text):
        target = text[start:end]
        rel, suffix = rewrite.split_suffix(target)
        parsed = urlsplit(rel)
        if parsed.scheme or parsed.netloc:
            for prefix in (github + "/blob/main/", github + "/tree/main/", "https://raw.githubusercontent.com/taco-jpg/p196-algorithm/main/"):
                if rel.startswith(prefix):
                    candidate = unquote(rel[len(prefix):])
                    break
            else:
                continue
        elif rel:
            candidate = posixpath.normpath(posixpath.join(posixpath.dirname(name), unquote(rel)))
        else:
            continue
        record = archived.get(candidate)
        if record:
            replacements.append((start, end, f"{github}/blob/{record.commit}/{quote(record.path, safe='/')}{suffix}"))
    if replacements:
        for start, end, replacement in sorted(replacements, reverse=True):
            text = text[:start] + replacement + text[end:]
        body = text.encode("utf-8")
        path.write_bytes(body)
        retain_edit(name, body, "Link to the immutable original Git path for compacted checkpoint evidence.")

ledger["changes"] = sorted(reviewed.values(), key=lambda row: row["path"])
if ledger["changes"] != json.loads(ledger_path.read_bytes())["changes"]:
    write_json(ledger_path, ledger)
