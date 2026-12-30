"""Move the affine run model with a reversible import and registry edit."""
import csv
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

moves = dict(json.loads(Path(sys.argv[1]).read_bytes()))
base = sys.argv[2]

def git(*args):
    return subprocess.check_output(["git", *args])

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()

def module(path):
    return path.removeprefix("lean/").removesuffix(".lean").replace("/", ".")

tracked = git("ls-files", "-z").decode().split("\0")
for old, new in moves.items():
    if old not in tracked or Path(new).exists():
        raise ValueError(f"Affine source changed or destination occupied: {old} -> {new}")

names = {module(old): module(new) for old, new in moves.items()}
reverse = {value: key for key, value in names.items()}
token = re.compile(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+")
imports = re.compile(r"^([ \t]*import[ \t]+)([^\r\n]*)", re.M)
quotes = re.compile(r'"(P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+)"')
def import_update(text, mapping):
    return imports.sub(lambda match: match[1] + token.sub(
        lambda name: mapping.get(name[0], name[0]), match[2]), text)
def registry_update(text, mapping):
    return quotes.sub(lambda match: '"' + mapping.get(match[1], match[1]) + '"', text)

ledger_file = Path("docs/audit/preservation_changes.json")
ledger = json.loads(ledger_file.read_bytes())
mapping_rows = ledger["path_mappings"]
mapping_by_current = {row["current_prefix"]: row for row in mapping_rows}
changes = {row["path"]: row for row in ledger["changes"]}
with Path("docs/audit/original-tree.tsv").open(newline="") as stream:
    originals = {row["original_path"]: row["git_blob_sha1"]
                 for row in csv.DictReader(stream, delimiter="\t")}
entries = []
reason = "Group boundary cases, parameter intervals, tail decisions and scalar arithmetic under the affine run model. Update only exact import or registry references."

for item in tracked:
    if item.startswith("lean/") and item.endswith(".lean"):
        rewrite = import_update
    elif item == "lean/registry.json" or item.startswith("lean/registry.d/") and item.endswith(".json"):
        rewrite = registry_update
    else:
        continue
    input_path = Path(item)
    before = input_path.read_bytes()
    updated = rewrite(before.decode("utf-8"), names)
    after = updated.encode("utf-8")
    target = moves.get(item, item)
    if target == item and before == after:
        continue
    if rewrite(updated, reverse).encode("utf-8") != before:
        raise ValueError(f"Non-reversible module edit: {item}")
    before_sha, after_sha = digest(before), digest(after)
    before_blob, after_blob = blob(before), blob(after)
    mapping = mapping_by_current.get(item)
    original = mapping["original_prefix"] if mapping else item
    review = changes.get(original)
    historic_git = originals.get(original)
    if review and (review.get("current_path", original), review["current_sha256"]) != (item, before_sha):
        raise ValueError(f"Current preservation receipt changed: {item}")
    if mapping and mapping.get("current_sha256", before_sha) != before_sha:
        raise ValueError(f"Current path receipt changed: {item}")
    if historic_git is not None and target != item:
        if mapping is None:
            mapping = dict(original_prefix=original, retained_snapshot=base,
                           retained_git_blob=before_blob, retained_sha256=before_sha)
            mapping_rows.append(mapping)
        mapping.update(current_prefix=target, current_sha256=after_sha,
                       reason=(mapping.get("reason", "") + " " + reason).strip())
    if historic_git is not None and historic_git != after_blob:
        if review is None:
            review = dict(path=original, original_git_blob=historic_git)
            changes[original] = review
        else:
            review.setdefault("review_history", []).append(dict(retained_snapshot=base,
                current_path=item, current_sha256=before_sha, reason=review["reason"]))
        review.update(current_path=target, current_sha256=after_sha,
                      reason=(review.get("reason", "") + " " + reason).strip())
    elif review:
        changes.pop(original)
    if target != item:
        target_path = Path(target)
        target_path.parent.mkdir(parents=True, exist_ok=True)
        input_path.rename(target_path)
    Path(target).write_bytes(after)
    entries.append(dict(from_path=item, to_path=target, before_git_blob=before_blob,
                        after_git_blob=after_blob, before_sha256=before_sha, after_sha256=after_sha))
ledger["changes"] = list(changes.values())
ledger["affine_run_model_organization"] = dict(source_commit=base, paths=entries, reason=reason)
ledger_file.write_text(json.dumps(ledger, ensure_ascii=False, indent=2) + "\n")
print(f"Physically moved {len(moves)} Lean modules. Verified reversible exact edits for {len(entries)} paths.")
