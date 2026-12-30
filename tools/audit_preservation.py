#!/usr/bin/env python3
"""Account for every pre-organization file, rename, and reviewed content edit.

This is a provenance gate, separate from the current-file research catalog.
The immutable baseline records Git blob identities at the original audit commit.
Changed research remains recoverable at that commit; every edited payload needs
an exact current hash and an explanation in the reviewed preservation receipt.
"""

from pathlib import Path, PurePosixPath
import argparse
import csv
import hashlib
import json
import stat

ROOT = Path(__file__).resolve().parents[1]
BASELINE = ROOT / "docs/audit/original-tree.tsv"
RECEIPT = ROOT / "docs/audit/preservation_changes.json"


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def safe_path(name):
    path = PurePosixPath(name)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise ValueError("Unsafe repository path: " + name)
    return ROOT / name


def audit(baseline, receipt):
    errors = []
    unchanged = moved = 0
    changed = set()
    destinations = set()
    current_to_original = {}
    approved = {row["path"]: row for row in receipt["changes"]}
    if len(approved) != len(receipt["changes"]):
        errors.append("Duplicate reviewed-change paths")
    # Match complete path components, not lexical character prefixes.
    # Both a slash-terminated directory receipt and an exact-file receipt
    # may match descendants only at a component boundary. Indexing also
    # retains every duplicate/overlapping mapping for ambiguity detection.
    mapping_index = {}
    for mapping in receipt.get("path_mappings", []):
        mapping_index.setdefault(mapping["original_prefix"], []).append(mapping)
    for row in baseline:
        original = row["original_path"]
        current = original
        components = original.split("/")
        prefixes = [original]
        for i in range(1, len(components)):
            parent = "/".join(components[:i])
            prefixes.extend((parent, parent + "/"))
        matches = [m for prefix in prefixes for m in mapping_index.get(prefix, [])]
        if len(matches) > 1:
            errors.append("Ambiguous path mapping: " + original)
            continue
        if matches:
            mapping = matches[0]
            current = mapping["current_prefix"] + original[len(mapping["original_prefix"]):]
            moved += 1
            if not mapping.get("reason"):
                errors.append("Missing rename reason: " + original)
            if safe_path(original).exists():
                errors.append("Moved source also remains at its old path: " + original)
        if current in destinations:
            errors.append("Multiple originals mapped to one file: " + current)
        destinations.add(current)
        current_to_original[current] = original
        path = safe_path(current)
        if not path.is_file() or path.is_symlink():
            errors.append("Original research file missing or replaced by a link: " + current)
            continue
        mode = "100755" if path.stat().st_mode & stat.S_IXUSR else "100644"
        if mode != row["git_mode"]:
            errors.append("Unreviewed file-mode change: " + current)
        data = path.read_bytes()
        if git_blob(data) == row["git_blob_sha1"]:
            unchanged += 1
            continue
        changed.add(original)
        entry = approved.get(original)
        if not entry:
            errors.append("Undocumented content edit: " + original)
            continue
        if entry.get("current_path", original) != current:
            errors.append("Wrong current-path receipt: " + original)
        if not entry.get("reason"):
            errors.append("Missing edit reason: " + original)
        if entry.get("original_git_blob") != row["git_blob_sha1"]:
            errors.append("Wrong original identity: " + original)
        if entry.get("current_sha256") != hashlib.sha256(data).hexdigest():
            errors.append("Unreviewed later bytes: " + current)
    for original in approved.keys() - changed:
        errors.append("Stale reviewed-change record: " + original)
    originals = {row["original_path"]: row["git_blob_sha1"] for row in baseline}
    for item in receipt.get("canonicalized_duplicates", []):
        canonical = item["canonical"]
        path = safe_path(canonical)
        if "historical_canonical" not in item:
            if not path.is_file() or hashlib.sha256(path.read_bytes()).hexdigest() != item["original_sha256"]:
                errors.append("Canonical research payload no longer preserves original bytes: " + canonical)
        else:
            # A later reviewed path-only repair can change the shared runnable
            # canonical source. Preserve its exact pre-repair, baseline-bound
            # bytes once, rather than pretending the new bytes equal the old.
            history = item["historical_canonical"]
            fields = {"baseline_commit", "original_git_blob", "preserved_at", "current_sha256"}
            if not isinstance(history, dict) or set(history) != fields:
                errors.append("Malformed historical canonical receipt: " + canonical)
            else:
                canonical_original = current_to_original.get(canonical, canonical)
                redirect_original = current_to_original.get(item["redirect"], item["redirect"])
                original_blob = originals.get(canonical_original)
                edited = approved.get(canonical_original, {})
                preserved = {"original_path": canonical_original, "original_git_blob": original_blob,
                             "preserved_at": history["preserved_at"]}
                archive = safe_path(history["preserved_at"])
                valid = (isinstance(original_blob, str)
                         and original_blob == originals.get(redirect_original) == history["original_git_blob"]
                         and history["baseline_commit"] == receipt.get("baseline_commit")
                         and isinstance(history["baseline_commit"], str)
                         and len(history["baseline_commit"]) == 40
                         and canonical_original in changed
                         and edited.get("current_path", canonical_original) == canonical
                         and edited.get("original_git_blob") == original_blob
                         and edited.get("current_sha256") == history["current_sha256"]
                         and receipt.get("preserved_originals", []).count(preserved) == 1
                         and path.is_file() and not path.is_symlink()
                         and hashlib.sha256(path.read_bytes()).hexdigest() == history["current_sha256"]
                         and archive.is_file() and not archive.is_symlink())
                if valid:
                    raw = archive.read_bytes()
                    valid = (git_blob(raw) == original_blob
                             and hashlib.sha256(raw).hexdigest() == item["original_sha256"])
                if not valid:
                    errors.append("Historical canonical payload or reviewed current source differs: " + canonical)
        alias = safe_path(item["redirect"])
        if not alias.is_file() or alias.is_symlink():
            errors.append("Canonical redirect is missing or linked: " + item["redirect"])
    for item in receipt.get("preserved_originals", []):
        expected = originals.get(item["original_path"])
        path = safe_path(item["preserved_at"])
        if not expected or expected != item["original_git_blob"]:
            errors.append("Wrong preserved-source provenance: " + item["original_path"])
        if not path.is_file() or path.is_symlink() or git_blob(path.read_bytes()) != expected:
            errors.append("Preserved original bytes are missing or changed: " + item["preserved_at"])
    return errors, {"baseline_files": len(baseline), "byte_identical": unchanged,
                    "mapped_moves": moved, "reviewed_edits": len(changed)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", required=True)
    parser.parse_args()
    receipt = json.loads(RECEIPT.read_text())
    if hashlib.sha256(BASELINE.read_bytes()).hexdigest() != receipt["baseline_manifest_sha256"]:
        print("FAIL: immutable original-tree manifest changed")
        return 1
    with BASELINE.open(newline="") as stream:
        baseline = list(csv.DictReader(stream, delimiter="\t"))
    errors, counts = audit(baseline, receipt)
    if errors:
        print("\n".join(errors))
        return 1
    print("PASS: " + json.dumps(counts, sort_keys=True) + "; every original accounted for; canonical research payloads preserved")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
