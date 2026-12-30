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

base = "e5cf080527138839260d082b26ee328f296a674e"
stage = "07c782e6b51abd83111f7e77f26d5f95cb1e36cf"
if git("rev-parse", "HEAD").decode().strip() != stage:
    raise SystemExit("The source checkout does not match the exact staged report tree")
moves = json.loads((control / "report-moves.json").read_text())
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
        "reason": "Group the original modular uniform-cap report and reproduction evidence by the mathematical result."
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
        retain_edit(old, new, after, "Rebase active references to the relocated uniform-cap report evidence.")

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

# These handoffs are exact historical sources. Supply the existing checker with
# English reading copies rather than modifying the captured handoffs.
exceptions_path = Path("docs/audit/documentation_language_exceptions.json")
exceptions = json.loads(exceptions_path.read_bytes())
frozen_paths = ["research/checkpoints/494839-source-progress-cp432/frontier43_additional/HANDOFF.md","research/checkpoints/494839-source-progress-cp432/frontier43_repairs/HANDOFF.md","research/checkpoints/494839-source-progress-cp432/frontier_refined_peer/HANDOFF.md","research/checkpoints/494839-source-progress-cp432/semantic43_copied/HANDOFF.md","research/checkpoints/494839-source-progress-cp432/semantic43_repairs/HANDOFF.md","research/checkpoints/494839-source-progress-cp432/semantic69_future/HANDOFF.md","research/checkpoints/494839-source-progress-cp433/frontier17_sixth_nine/packet/HANDOFF.md","research/checkpoints/494839-source-progress-cp433/legacy39_zero_repair/packet/HANDOFF.md","research/checkpoints/494839-source-progress-cp433/root43_oom_peer/HANDOFF.md","research/checkpoints/494839-source-progress-cp433/semantic13_seven_late/HANDOFF.md"]
for name in frozen_paths:
    path = Path(name)
    frozen = path.read_bytes()
    text = frozen.decode("utf-8")
    reading = text.replace("\u548c", "and")
    if reading == text:
        raise SystemExit("The observed baseline language finding is no longer present: " + name)
    english = path.with_suffix(".en.md")
    if english.exists() or any(row["path"] == name for row in exceptions["exceptions"]):
        raise SystemExit("The historical handoff already has an English reading copy: " + name)
    digest = hashlib.sha256(frozen).hexdigest()
    english.write_text(
        f"> **English reading copy.** The exact original is [retained here]({path.name}) (SHA-256 `{digest}`).\n\n" + reading,
        encoding="utf-8",
    )
    subprocess.run(["git", "add", "--", str(english)], check=True)
    exceptions["exceptions"].append({
        "path": name,
        "sha256": digest,
        "english_companion": str(english),
        "reason": "The exact checkpoint handoff is retained with an English reading copy."
    })
write_json(exceptions_path, exceptions)
retain_edit(str(exceptions_path), str(exceptions_path), exceptions_path.read_bytes(),
            "Register exact original digests for English checkpoint reading copies.")
ledger["changes"] = sorted(reviewed.values(), key=lambda row: row["path"])
write_json(ledger_path, ledger)

for name in ("tools/catalog_archived_lean.py", "docs/audit/archived_lean_paths.json"):
    retain_edit(name, name, Path(name).read_bytes(),
                "Classify the 59 exact source-only W20 drafts as historical evidence.")
ledger["changes"] = sorted(reviewed.values(), key=lambda row: row["path"])
write_json(ledger_path, ledger)

note = Path("results/UniformCapRightWidthThree.md")
before = note.read_text(encoding="utf-8")
after = before
for old in ["reports/research/AAECRightMinimumWidthFour/actual_review.json","reports/research/AAECRightMinimumWidthFour/native_handoff.json","reports/research/PR502503PublicationRepair20261225/receipt.json","reports/research/PR502503PublicationRepair20261225/verification.json"]:
    if after.count("../" + old) != 1:
        raise SystemExit("The reviewed publication link preimage differs: " + old)
    after = after.replace("../" + old, "../" + moves[old])
note.write_text(after, encoding="utf-8")
retain_edit(str(note), str(note), note.read_bytes(),
            "Rebase the four independently audited links to their uniform-cap evidence.")
ledger["changes"] = sorted(reviewed.values(), key=lambda row: row["path"])
write_json(ledger_path, ledger)

note = "tools/audit_checkpoints.py"
retain_edit(note, note, Path(note).read_bytes(),
            "Resolve exact moved evidence and retain the original Markdown identity for the historical manifest.")
ledger["changes"] = sorted(reviewed.values(), key=lambda row: row["path"])
write_json(ledger_path, ledger)

