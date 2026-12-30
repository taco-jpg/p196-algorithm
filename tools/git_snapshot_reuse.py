#!/usr/bin/env python3
"""Archive-pointer verification for an exact, add-only, unactivated Git snapshot.

No ref mutation, fetch, deletion, activation, Lean compilation or proof claim.
Metadata-only audit verifies the immutable commit's complete added inventory.
An explicit offline restore additionally rehashes every extracted Git blob.
"""
import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile

from git_evidence_reuse import (git, git_env, require, safe_path, SHA1, SHA256,
                                exact_fields, unique_object, MAX_MANIFEST, REPOSITORY)

SCHEMA = "p196-git-frozen-snapshot-v1"
STATUS = "FROZEN_SOURCE_ONLY_UNACTIVATED"
CANCELLED_STATUS = "PRE_NATIVE_CANCELLED_ACTIVATION_REQUEST"
RESTRICTION = "restore only in an isolated authorized checkout; no activation or proof acceptance"

def commit_header(root, commit):
    require(isinstance(commit, str) and SHA1.fullmatch(commit), "exact commit required")
    require(git(root, "cat-file", "-t", commit).strip() == b"commit", "source is not a commit")
    binary = git(root, "cat-file", "commit", commit)
    require(hashlib.sha1(b"commit " + str(len(binary)).encode() + b"\0" + binary).hexdigest()
            == commit, "commit bytes differ")
    headers = binary.split(b"\n\n", 1)[0].split(b"\n")
    trees = [line[5:].decode("ascii") for line in headers if line.startswith(b"tree ")]
    parents = [line[7:].decode("ascii") for line in headers if line.startswith(b"parent ")]
    require(len(trees) == 1 and SHA1.fullmatch(trees[0]), "invalid commit tree")
    return trees[0], parents


def inventory(root, source, parent):
    source_tree, parents = commit_header(root, source)
    parent_tree, _ = commit_header(root, parent)
    require(parents == [parent], "snapshot must be an exact single-parent commit")
    delta = git(root, "diff-tree", "-r", "-z", "--no-renames", "--name-status",
                "--no-commit-id", parent, source).split(b"\0")
    require(delta[-1] == b"" and len(delta) % 2 == 1, "invalid diff transaction")
    require(all(delta[i] == b"A" for i in range(0, len(delta) - 1, 2)),
            "snapshot transaction is not add-only")
    additions = set(delta[1:-1:2])
    require(additions and len(additions) * 2 == len(delta) - 1, "empty or duplicate additions")
    full = git(root, "ls-tree", "-r", "-z", source).split(b"\0")
    require(full[-1] == b"", "invalid source inventory")
    digest = hashlib.sha256()
    records = []
    counts = Counter()
    missing = set(additions)
    for line in full[:-1]:
        meta, path = line.split(b"\t", 1)
        if path not in additions:
            continue
        require(path in missing, "duplicate source path")
        missing.remove(path)
        mode, typ, blob = meta.decode("ascii").split()
        name = safe_path(path.decode("utf-8"))
        require(typ == "blob" and mode in ("100644", "100755")
                and SHA1.fullmatch(blob), "unsupported snapshot object")
        digest.update(line + b"\0")
        counts["/".join(name.split("/")[:3])] += 1
        records.append((mode, blob, name))
    require(not missing, "snapshot inventory omits additions")
    names = {name.casefold() for _, _, name in records}
    require(len(names) == len(records), "case-insensitive duplicate paths")
    return source_tree, parent_tree, digest.hexdigest(), dict(sorted(counts.items())), records


def validate(doc):
    require(isinstance(doc, dict), "invalid snapshot document")
    kind = doc.get("status")
    exact_fields(doc, "schema repository source_ref source_commit parent_commit source_tree parent_tree "
                     "inventory_sha256 added_paths unique_blobs scope_counts status restriction"
                     + (" workflow_observation" if kind == CANCELLED_STATUS else ""))
    require(doc["schema"] == SCHEMA and doc["repository"] == REPOSITORY, "bad snapshot schema")
    require(kind in (STATUS, CANCELLED_STATUS) and doc["restriction"] == RESTRICTION,
            "invalid custody restriction")
    if kind == CANCELLED_STATUS:
        observation = doc["workflow_observation"]
        exact_fields(observation, "run_id job_id conclusion native_invoked checkout_conclusion native_step_conclusion receipt_step_conclusion")
        require(type(observation["run_id"]) is int and observation["run_id"] > 0
                and type(observation["job_id"]) is int and observation["job_id"] > 0
                and observation["conclusion"] == "cancelled"
                and observation["native_invoked"] is False
                and observation["checkout_conclusion"] == "cancelled"
                and observation["native_step_conclusion"] == "skipped"
                and observation["receipt_step_conclusion"] in ("failure", "cancelled", "skipped"),
                "invalid cancellation observation")
    require(isinstance(doc["source_ref"], str) and doc["source_ref"].startswith("refs/tags/"),
            "retained tag required")
    for field in ("source_commit", "parent_commit", "source_tree", "parent_tree"):
        require(isinstance(doc[field], str) and SHA1.fullmatch(doc[field]), "bad exact " + field)
    require(isinstance(doc["inventory_sha256"], str) and SHA256.fullmatch(doc["inventory_sha256"]),
            "bad inventory hash")
    for field in ("added_paths", "unique_blobs"):
        require(type(doc[field]) is int and doc[field] > 0, "bad snapshot count")
    require(doc["unique_blobs"] <= doc["added_paths"], "invalid unique blob count")
    require(isinstance(doc["scope_counts"], dict) and doc["scope_counts"]
            and all(isinstance(k, str) and safe_path(k) and type(v) is int and v > 0
                    for k, v in doc["scope_counts"].items())
            and sum(doc["scope_counts"].values()) == doc["added_paths"], "invalid scope counts")


def verify_tag(root, ref, commit):
    require(isinstance(ref, str) and ref.startswith("refs/tags/"), "retained tag required")
    git(root, "check-ref-format", ref)
    actual = git(root, "rev-parse", "--verify", "--end-of-options", ref + "^{commit}").decode().strip()
    require(actual == commit, "tag does not resolve to exact source commit")


def describe(root, source_ref, source, parent, workflow_observation=None):
    verify_tag(root, source_ref, source)
    st, pt, digest, scopes, records = inventory(root, source, parent)
    doc = dict(schema=SCHEMA, repository=REPOSITORY, source_ref=source_ref,
               source_commit=source, parent_commit=parent, source_tree=st, parent_tree=pt,
               inventory_sha256=digest, added_paths=len(records),
               unique_blobs=len({blob for _, blob, _ in records}), scope_counts=scopes,
               status=STATUS, restriction=RESTRICTION)
    if workflow_observation is not None:
        doc.update(status=CANCELLED_STATUS, workflow_observation=workflow_observation)
    validate(doc)
    return doc


def checked_records(root, doc):
    validate(doc)
    verify_tag(root, doc["source_ref"], doc["source_commit"])
    st, pt, digest, scopes, records = inventory(root, doc["source_commit"], doc["parent_commit"])
    require((st, pt, digest, scopes, len(records), len({b for _, b, _ in records})) ==
            (doc["source_tree"], doc["parent_tree"], doc["inventory_sha256"], doc["scope_counts"],
             doc["added_paths"], doc["unique_blobs"]), "exact snapshot metadata differs")
    return records


def read_document(path):
    with Path(path).open("rb") as stream:
        data = stream.read(MAX_MANIFEST + 1)
    require(len(data) <= MAX_MANIFEST, "snapshot manifest too large")
    doc = json.loads(data, object_pairs_hook=unique_object)
    validate(doc)
    return doc


def verify_not_live(root, records):
    current = set(git(root, "ls-files", "-z", "--cached").split(b"\0"))
    live = set(name.encode("utf-8") for _, _, name in records) & current
    require(not live, f"{len(live)} frozen snapshot paths remain tracked live")


def restore(root, doc, dest):
    root, dest = Path(root).resolve(), Path(dest).absolute()
    require(not dest.resolve().is_relative_to(root), "restore outside repository")
    require(not os.path.lexists(dest), "destination exists")
    records = checked_records(root, doc)
    total_bytes = 0
    receipt_hash = hashlib.sha256()
    with tempfile.TemporaryDirectory(dir=dest.parent) as work:
        stage = Path(work) / "stage"
        stage.mkdir(mode=0o700)
        # Sequential batch reader avoids 90k subprocesses; each streamed
        # payload independently matches its original Git blob ID.
        with subprocess.Popen(["git", "--no-replace-objects", "cat-file", "--batch"],
                              cwd=root, env=git_env(), stdin=subprocess.PIPE,
                              stdout=subprocess.PIPE, stderr=subprocess.DEVNULL) as proc:
            try:
                for mode, blob, logical in records:
                    proc.stdin.write(blob.encode("ascii") + b"\n")
                    proc.stdin.flush()
                    head = proc.stdout.readline().split()
                    require(len(head) == 3 and head[0] == blob.encode("ascii")
                            and head[1] == b"blob" and head[2].isdigit(),
                            "missing or invalid exact source blob " + blob)
                    size = remaining = int(head[2])
                    actual = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
                    sha = hashlib.sha256()
                    target = stage / logical
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open("xb") as output:
                        while remaining:
                            chunk = proc.stdout.read(min(1 << 20, remaining))
                            require(chunk, "truncated Git payload")
                            output.write(chunk)
                            actual.update(chunk)
                            sha.update(chunk)
                            remaining -= len(chunk)
                    require(proc.stdout.read(1) == b"\n" and actual.hexdigest() == blob,
                            "Git payload hash mismatch")
                    target.chmod(0o755 if mode == "100755" else 0o644)
                    total_bytes += size
                    receipt_hash.update(json.dumps([logical, mode, blob, size, sha.hexdigest()],
                                                   separators=(",", ":"), ensure_ascii=False).encode()
                                        + b"\n")
                proc.stdin.close()
                require(proc.wait() == 0, "Git batch payload read failed")
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        require(not os.path.lexists(dest), "destination appeared during restore")
        stage.rename(dest)
    return {"snapshot_paths_restored": len(records), "bytes_restored": total_bytes,
            "restored_path_git_sha256_receipt": receipt_hash.hexdigest(),
            "source_commit": doc["source_commit"], "compiler_acceptance_claimed": False}


def inspect(name, value, rows, *, root):
    if not isinstance(value, dict) or value.get("schema") != SCHEMA:
        return None
    result = {"path": name, "schema": SCHEMA, "status": "needs-schema-review",
              "payload_bytes_rehashed": False, "compiler_acceptance_claimed": False}
    try:
        path = Path(root).resolve() / safe_path(name)
        require(path.resolve() == path and path.is_file(), "expected regular snapshot pointer")
        doc = read_document(path)
        require(value == doc, "snapshot pointer changed during audit")
        records = checked_records(root, doc)
        verify_not_live(root, records)
        result.update(status="inspected-archive-metadata", source_commit=doc["source_commit"],
                      source_tree=doc["source_tree"], added_paths=doc["added_paths"],
                      unique_blobs=doc["unique_blobs"], inventory_sha256=doc["inventory_sha256"],
                      note="Exact immutable Git tree metadata independently checked; payload bytes "
                           "are rehashed only by explicit offline restore.")
        if "workflow_observation" in doc:
            result.update(workflow_observation=doc["workflow_observation"],
                          workflow_observation_verified_by_this_audit=False)
    except (ValueError, TypeError, KeyError, OSError, subprocess.SubprocessError) as error:
        result["error"] = str(error)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    actions = parser.add_subparsers(dest="action", required=True)
    create = actions.add_parser("describe")
    create.add_argument("--source-ref", required=True)
    create.add_argument("--source-commit", required=True)
    create.add_argument("--parent-commit", required=True)
    for action in ("verify", "paths", "objects", "restore"):
        sub = actions.add_parser(action)
        sub.add_argument("manifest", type=Path)
        if action == "restore":
            sub.add_argument("destination", type=Path)
    args = parser.parse_args()
    try:
        if args.action == "describe":
            value = describe(args.repo, args.source_ref, args.source_commit, args.parent_commit)
            print(json.dumps(value, indent=2, sort_keys=True))
            return
        doc = read_document(args.manifest)
        if args.action == "restore":
            print(json.dumps(restore(args.repo, doc, args.destination), sort_keys=True))
            return
        records = checked_records(args.repo, doc)
        if args.action == "paths":
            # Exact null-delimited path list for independently reviewed
            # transaction planners; this helper never deletes paths.
            import sys
            for _, _, path in records:
                sys.stdout.buffer.write(path.encode("utf-8") + b"\0")
        elif args.action == "objects":
            for blob in sorted({b for _, b, _ in records}):
                print(blob)
        else:
            print(json.dumps({"status": "verified-snapshot-metadata",
                              "source_commit": doc["source_commit"], "added_paths": len(records),
                              "payload_bytes_rehashed": False,
                              "compiler_acceptance_claimed": False}, sort_keys=True))
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
