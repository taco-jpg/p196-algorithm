#!/usr/bin/env python3
"""Prepare approved Git evidence references in an isolated verification checkout.

Default checks local exact tags, trees and requested payloads only. Explicit
--fetch-missing permits narrowly scoped ordinary Git fetches from the project's
verified public origin; no remote refs are changed. Snapshot metadata never
requires fetching its payload blobs.
"""
import argparse
import json
from pathlib import Path
import subprocess

import git_evidence_reuse as files
import git_snapshot_reuse as snapshots
from prepare_relocated_lean_refs import prepare as prepare_relocated_lean_refs
import audit_root797_original254 as original254

ORIGINS = {"https://github.com/taco-jpg/p196-algorithm",
           "https://github.com/taco-jpg/p196-algorithm.git"}


def documents(root):
    listed = files.git(root, "ls-files", "-z", "--cached").decode().split("\0")
    for name in sorted(set(listed)):
        if not name or "manifest" not in Path(name).name.lower() or not name.endswith(".json"):
            continue
        path = root / files.safe_path(name)
        if not path.is_file() or path.is_symlink() or path.stat().st_size > files.MAX_MANIFEST:
            continue
        try:
            loose = json.loads(path.read_text())
        except (ValueError, UnicodeError):
            # The ordinary structured-data audit remains authoritative for
            # malformed unrelated manifests. Do not treat this as acceptance.
            continue
        if isinstance(loose, dict) and loose.get("schema") == files.SCHEMA:
            yield files.read_manifest(path)
        elif isinstance(loose, dict) and loose.get("schema") == snapshots.SCHEMA:
            yield snapshots.read_document(path)


def check_object(root, expression):
    try:
        files.git(root, "cat-file", "-e", expression)
        return True
    except subprocess.CalledProcessError:
        return False


def local_tag(root, tag):
    try:
        return files.git(root, "rev-parse", "--verify", "--end-of-options",
                         tag + "^{commit}").decode().strip()
    except subprocess.CalledProcessError:
        return None


def fetch(root, *args):
    # This function is invoked only by explicit --fetch-missing, after normal
    # source-repository identity and strict manifest checks. No force or push.
    origin = files.git(root, "remote", "get-url", "origin").decode().strip()
    files.require(origin in ORIGINS, "origin must be the approved HTTPS project")
    subprocess.run(["git", "-C", str(root), "fetch", "--no-tags", *args],
                   check=True, env={**files.git_env(), "GIT_ALLOW_PROTOCOL": "https"})


def prepare(root, docs, fetch_missing=False):
    root = Path(root).resolve()
    tags, parents, requested = {}, set(), []
    for doc in docs:
        if doc.get("schema") == files.SCHEMA:
            files.validate(doc)
            requested.append(doc)
        else:
            snapshots.validate(doc)
            parents.add(doc["parent_commit"])
        tag, commit = doc["source_ref"], doc["source_commit"]
        files.git(root, "check-ref-format", tag)
        files.require(tags.setdefault(tag, commit) == commit, "conflicting exact tag requests")
    missing_tags = []
    for tag, commit in sorted(tags.items()):
        current = local_tag(root, tag)
        files.require(current is None or current == commit, "local retained tag identity differs")
        if current is None:
            missing_tags.append(tag)
    if missing_tags:
        files.require(fetch_missing, "exact custody tags must be fetched before verification")
        # Tag and commit trees only. This does not fetch all 90k snapshot
        # payloads or reconstruct the working tree.
        fetch(root, "--depth=1", "--filter=blob:none", "origin",
              *(tag + ":" + tag for tag in missing_tags))
    for tag, commit in tags.items():
        files.require(local_tag(root, tag) == commit, "retained tag identity differs after fetch")
    missing_parents = [parent for parent in sorted(parents) if not check_object(root, parent + "^{commit}")]
    if missing_parents:
        files.require(fetch_missing, "exact historical parent commits must be fetched")
        fetch(root, "--depth=1", "--filter=blob:none", "origin", *missing_parents)
    needed = set()
    for doc in docs:
        if doc["schema"] == snapshots.SCHEMA:
            snapshots.checked_records(root, doc)
    for doc in requested:
        for row in doc["entries"]:
            mode, blob = files.lookup(root, doc["source_commit"], row["source_path"])
            files.require((mode, blob) == (row["mode"], row["git_blob"]), "pinned path identity differs")
            needed.add(blob)
    missing_blobs = [blob for blob in sorted(needed) if not check_object(root, blob)]
    if missing_blobs:
        files.require(fetch_missing, "exact per-file evidence blobs must be fetched")
        for i in range(0, len(missing_blobs), 128):
            fetch(root, "origin", *missing_blobs[i:i + 128])
    for doc in requested:
        files.verify(root, doc)
    result = {"status": "prepared", "tags": len(tags), "snapshot_parent_commits": len(parents),
            "per_file_blob_count": len(needed), "requested_tag_fetches": len(missing_tags),
            "requested_blob_fetches": len(missing_blobs)}
    result.update(prepare_relocated_lean_refs(root, fetch_missing, fetch, check_object))
    if (root / original254.NAME).is_file():
        closure = original254.read_manifest(root)
        commits = {row["commit"] for row in original254.declarations(closure)
                   if not original254.has_local(root, row["path"])}
        missing = [c for c in sorted(commits) if not check_object(root, c + "^{commit}")]
        if missing:
            files.require(fetch_missing, "exact original254 historical metadata commits must be fetched")
            fetch(root, "--depth=1", "--filter=blob:none", "origin", *missing)
        for c in commits:
            files.require(check_object(root, c + "^{commit}"), "original254 historical metadata commit unavailable")
        result["original254_metadata_commits"] = len(commits)
        result["original254_metadata_fetches"] = len(missing)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path("."))
    parser.add_argument("--fetch-missing", action="store_true")
    args = parser.parse_args()
    try:
        root = args.repo.resolve()
        print(json.dumps(prepare(root, list(documents(root)), args.fetch_missing), sort_keys=True))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
