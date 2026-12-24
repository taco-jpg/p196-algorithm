#!/usr/bin/env python3
"""Account for every pre-organization file, rename, and reviewed content edit.

This is a provenance gate, separate from the current-file research catalog.
The immutable baseline records Git blob identities at the original audit commit.
Changed research remains recoverable at that commit; every edited payload needs
an exact current hash and an explanation in the reviewed preservation receipt.
"""

from pathlib import Path
import argparse
import csv
import hashlib
import json
import stat

from physical_migration import load_migration, repository_path

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "docs/audit/original-tree.tsv"
RECEIPT = ROOT / "docs/audit/preservation_changes.json"


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def safe_path(name):
    repository_path(name)
    return ROOT / name


def audit(baseline, receipt, migration=None):
    """Preserve the old provenance guard across an exact later migration.

    The historical receipt continues to describe the pre-migration payload.
    New reference edits are separately bound to that payload by the shared
    migration manifest; the old reviewed hashes are never silently refreshed.
    """
    migration = migration if migration is not None else load_migration(ROOT)
    errors = migration.validate()
    unchanged = moved = 0
    reconstructed = migration_edits = 0
    changed = set()
    destinations = set()
    approved = {row["path"]: row for row in receipt["changes"]}
    if len(approved) != len(receipt["changes"]):
        errors.append("Duplicate reviewed-change paths")
    mappings = receipt.get("path_mappings", [])
    for row in baseline:
        original = row["original_path"]
        before_path = original
        matches = [m for m in mappings if original.startswith(m["original_prefix"])]
        if len(matches) > 1:
            errors.append("Ambiguous path mapping: " + original)
            continue
        if matches:
            mapping = matches[0]
            before_path = mapping["current_prefix"] + original[len(mapping["original_prefix"]):]
            if not mapping.get("reason"):
                errors.append("Missing rename reason: " + original)
            if safe_path(original).exists():
                errors.append("Moved source also remains at its old path: " + original)
        current = migration.resolve(before_path)
        if current != original:
            moved += 1
        if current in destinations:
            errors.append("Multiple originals mapped to one file: " + current)
        destinations.add(current)
        path = safe_path(current)
        if not path.is_file() or path.is_symlink():
            errors.append("Original research file missing or replaced by a link: " + current)
            continue
        mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
        if mode != row["git_mode"]:
            errors.append("Unreviewed file-mode change: " + current)
        data = path.read_bytes()
        try:
            before = migration.read_before(before_path)
        except (ValueError, OSError) as error:
            errors.append(str(error))
            continue
        if data != before:
            migration_edits += 1
        if git_blob(data) == row["git_blob_sha1"]:
            unchanged += 1
        if git_blob(before) == row["git_blob_sha1"]:
            if data != before:
                reconstructed += 1
            continue
        changed.add(original)
        entry = approved.get(original)
        if not entry:
            errors.append("Undocumented content edit: " + original)
            continue
        if entry.get("current_path", original) != before_path:
            errors.append("Wrong current-path receipt: " + original)
        if not entry.get("reason"):
            errors.append("Missing edit reason: " + original)
        if entry.get("original_git_blob") != row["git_blob_sha1"]:
            errors.append("Wrong original identity: " + original)
        if entry.get("current_sha256") != hashlib.sha256(before).hexdigest():
            errors.append("Unreviewed pre-migration bytes: " + before_path)
    for original in approved.keys() - changed:
        errors.append("Stale reviewed-change record: " + original)
    for item in receipt.get("canonicalized_duplicates", []):
        try:
            canonical = migration.read_before(item["canonical"])
        except (ValueError, OSError) as error:
            errors.append(str(error))
            canonical = None
        if canonical is None or hashlib.sha256(canonical).hexdigest() != item["original_sha256"]:
            errors.append("Canonical research payload no longer preserves original bytes: " + item["canonical"])
        alias = safe_path(migration.resolve(item["redirect"]))
        if not alias.is_file() or alias.is_symlink():
            errors.append("Canonical redirect is missing: " + item["redirect"])
    originals = {row["original_path"]: row["git_blob_sha1"] for row in baseline}
    for item in receipt.get("preserved_originals", []):
        expected = originals.get(item["original_path"])
        path = safe_path(migration.resolve(item["preserved_at"]))
        if not expected or expected != item["original_git_blob"]:
            errors.append("Wrong preserved-source provenance: " + item["original_path"])
        if not path.is_file() or path.is_symlink() or git_blob(path.read_bytes()) != expected:
            errors.append("Preserved original bytes are missing or changed: " + item["preserved_at"])
    return errors, {"baseline_files": len(baseline), "byte_identical": unchanged,
                    "mapped_moves": moved, "reviewed_edits": len(changed),
                    "reconstructed_original_payloads": reconstructed,
                    "migration_content_edits": migration_edits}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.add_argument("--migration-manifest", help="Exact shared physical-migration manifest")
    args = parser.parse_args()
    migration = load_migration(ROOT, args.migration_manifest, required=bool(args.migration_manifest))
    receipt_path = safe_path(migration.resolve(RECEIPT.relative_to(ROOT).as_posix()))
    baseline_path = safe_path(migration.resolve(BASELINE.relative_to(ROOT).as_posix()))
    receipt = json.loads(receipt_path.read_text())
    if hashlib.sha256(baseline_path.read_bytes()).hexdigest() != receipt["baseline_manifest_sha256"]:
        print("FAIL: immutable original-tree manifest changed")
        return 1
    with baseline_path.open(newline="") as stream:
        baseline = list(csv.DictReader(stream, delimiter="\t"))
    errors, counts = audit(baseline, receipt, migration)
    if errors:
        print("\n".join(errors))
        return 1
    print("PASS: " + json.dumps(counts, sort_keys=True) + "; every original accounted for; canonical research payloads preserved")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
