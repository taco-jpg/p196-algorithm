#!/usr/bin/env python3
"""Prepare exact historical relocation source custody for shallow CI checkouts.

Only metadata of specifically named retained commits and exact required Git
blobs is requested. Ancestry is never inferred from independently fetched
objects: shallow HEAD is deepened in bounded increments, then checked.
"""
import json
from pathlib import Path
import subprocess

import git_evidence_reuse as files
from audit_relocated_lean_sources import (
    DIGEST40, PRECOMPILE_MANIFEST, PRECOMPILE_SOURCE, PRECOMPILE_SOURCE_COMMIT,
    digest, eligible_path, exact_mapping, identity, safe_repo_path,
    d64b_closing_source_pin, retained_manifest_path,
)

LEDGER = "docs/audit/preservation_changes.json"
PREVIOUS = "docs/audit/checkpoint_audit.json"
DEEPEN_STEPS = (4, 16, 64, 256)


def ancestor(root, snapshot, head):
    try:
        files.git(root, "merge-base", "--is-ancestor", snapshot, head)
        return True
    except subprocess.CalledProcessError as error:
        if error.returncode != 1:
            raise
        return False


def prepare_ancestry(root, snapshots, fetch_missing, fetch):
    head = files.git(root, "rev-parse", "--verify", "HEAD^{commit}").decode().strip()
    files.require(digest(head, DIGEST40), "invalid verification HEAD")
    pending = {s for s in snapshots if not ancestor(root, s, head)}
    if not pending:
        return 0
    files.require(fetch_missing, "retained relocation ancestry requires explicit preparation")
    files.require(files.git(root, "rev-parse", "--is-shallow-repository").strip() == b"true",
                  "retained relocation commit is not an ancestor of verification HEAD")
    total = 0
    for n in DEEPEN_STEPS:
        # Request the exact checked HEAD, not a mutable branch tip; no local
        # named ref or remote ref updates. Do not retrieve unrelated payloads.
        fetch(root, "--deepen=" + str(n), "--filter=blob:none", "origin", head)
        total += n
        files.require(files.git(root, "rev-parse", "--verify", "HEAD^{commit}").decode().strip() == head,
                      "verification HEAD changed during ancestry preparation")
        pending = {s for s in pending if not ancestor(root, s, head)}
        if not pending:
            return total
        if files.git(root, "rev-parse", "--is-shallow-repository").strip() != b"true":
            break
    raise ValueError("retained relocation ancestry not verified within bounded deepening: " + ", ".join(sorted(pending)))


def relocation_rows(ledger, root):
    result = {}
    for row in ledger["path_mappings"]:
        old = row.get("original_prefix")
        if eligible_path(old) and not (root / old).exists() and not (root / old).is_symlink():
            mapped = exact_mapping(ledger, old)
            files.require(mapped is not None and old not in result, "invalid exact relocation mapping")
            result[old] = mapped
    return result


def references(value, paths):
    """Find exact old path keys/values; no broad legacy prefix matches."""
    if isinstance(value, str):
        if value in paths:
            yield value
    elif isinstance(value, dict):
        for key, child in value.items():
            if key in paths:
                yield key
            yield from references(child, paths)
    elif isinstance(value, list):
        for child in value:
            yield from references(child, paths)


def explicit_pins(value, moves, inherited=None):
    """Find exact source-path/hash rows with a differing retained fingerprint."""
    if not isinstance(value, dict):
        if isinstance(value, list):
            for child in value:
                yield from explicit_pins(child, moves, inherited)
        return
    pin = inherited
    for key in ("source_commit", "verified_source_commit", "canonical_ref",
                "known_verified_source_commit", "main_commit"):
        if digest(value.get(key), DIGEST40):
            pin = value[key]
            break
    def different(old, row):
        if old not in moves or not isinstance(row, dict) or not digest(pin, DIGEST40):
            return False
        expected = next((row[k] for k in ("sha256", "source_sha256", "canonical_source_sha256")
                         if isinstance(row.get(k), str)), None)
        return expected is not None and expected != moves[old]["retained_sha256"]
    for key, child in value.items():
        if key in moves and different(key, child):
            yield pin, key
        if isinstance(child, (dict, list)):
            yield from explicit_pins(child, moves, pin)
    for field in ("path", "source_path", "canonical_path"):
        old = value.get(field)
        if isinstance(old, str) and different(old, value):
            yield pin, old


def collect_requests(root, moves):
    matched, pins = {}, set()
    # The previous checked audit distinguishes actual declared file checks
    # from incidental path mentions in generated catalogs and frozen manifests.
    # Use it only to avoid redundant fetches; the actual gate remains strict.
    known, checked, historical = set(), {}, {}
    previous = root / PREVIOUS
    if previous.is_file() and not previous.is_symlink():
        prior = json.loads(previous.read_bytes())
        known.update(row["path"] for row in prior.get("manifests", [])
                     if isinstance(row, dict) and isinstance(row.get("path"), str))
        for row in prior.get("records", []):
            if not isinstance(row, dict) or not isinstance(row.get("manifest"), str):
                continue
            manifest=row["manifest"]
            known.add(manifest)
            old = next((row.get(key) for key in ("resolved_path", "declared_path", "snapshot_path")
                        if isinstance(row.get(key), str) and row[key] in moves), None)
            if old is not None:
                checked.setdefault(manifest, set()).add(old)
                if digest(row.get("snapshot_commit"), DIGEST40):
                    historical.setdefault(manifest, set()).add((row["snapshot_commit"], old))
    listed = set(files.git(root, "ls-files", "-z", "--cached").decode().split("\0"))
    for name in sorted(listed):
        if not safe_repo_path(name) or not name.endswith(".json") or "manifest" not in Path(name).name.lower():
            continue
        p = root / name
        if not p.is_file() or p.is_symlink():
            continue
        try:
            raw = p.read_bytes()
            value = json.loads(raw)
        except (ValueError, UnicodeError):
            continue  # normal gate will reject malformed manifests
        refs = set(references(value, moves))
        if name in known:
            refs.intersection_update(checked.get(name, set()))
        if name == PRECOMPILE_MANIFEST and PRECOMPILE_SOURCE in moves:
            refs.add(PRECOMPILE_SOURCE)
            pins.add((PRECOMPILE_SOURCE_COMMIT, PRECOMPILE_SOURCE))
        if refs:
            matched[name] = refs
            pins.update((commit, old) for commit, old in explicit_pins(value, moves) if old in refs)
            pins.update((commit, old) for commit, old in historical.get(name, set()) if old in refs)
            for old in refs:
                pin = d64b_closing_source_pin(name, old, raw)
                if pin is not None:
                    pins.add((pin, old))
    return matched, pins


def prepare(root, fetch_missing, fetch, check_object):
    root = Path(root).resolve()
    path = root / LEDGER
    if not path.is_file():
        return {"relocation_paths": 0}
    files.require(not path.is_symlink(), "unsafe relocation preservation ledger")
    moves = relocation_rows(json.loads(path.read_bytes()), root)
    if not moves:
        return {"relocation_paths": 0}
    matched, pins = collect_requests(root, moves)
    retained = {row["retained_snapshot"] for row in moves.values()}
    historical_rows = []
    history_path = root / "docs/audit/history/subject_organization_snapshot_bindings.json"
    if history_path.is_file() and not history_path.is_symlink():
        history = json.loads(history_path.read_bytes())
        files.require(history.get("schema") == "p196-reviewed-historical-manifest-bindings-v1"
                      and digest(history.get("snapshot"), DIGEST40), "invalid historical organization preparation")
        historic_snapshot = history["snapshot"]
        for row in history["bindings"]:
            manifest = row["manifest"]
            files.require(safe_repo_path(manifest) and safe_repo_path(row["snapshot_path"])
                          and safe_repo_path(row.get("snapshot_manifest_path", manifest))
                          and safe_repo_path(row.get("current_path", row["snapshot_path"])),
                          "unsafe historical organization path")
            p = root / manifest
            if p.is_file() and not p.is_symlink() and identity(p.read_bytes())[1] == row["manifest_sha256"]:
                historical_rows.append(row)
        if historical_rows:
            retained.add(historic_snapshot)
    commits = retained | {commit for commit, _ in pins}
    missing_commits = [c for c in sorted(commits) if not check_object(root, c + "^{commit}")]
    if missing_commits:
        files.require(fetch_missing, "exact relocation source commits must be fetched")
        fetch(root, "--depth=1", "--filter=blob:none", "origin", *missing_commits)
    for commit in commits:
        files.require(check_object(root, commit + "^{commit}"), "exact relocation source commit unavailable: " + commit)
    depth = prepare_ancestry(root, retained, fetch_missing, fetch)
    needed = set()
    for manifest, olds in sorted(matched.items()):
        current = identity((root / manifest).read_bytes())[0]
        for old in sorted(olds):
            m = moves[old]
            commit = m["retained_snapshot"]
            mode, source_blob = files.lookup(root, commit, old)
            files.require(mode in {"100644", "100755"} and source_blob == m["retained_git_blob"],
                          "exact retained relocation source differs: " + old)
            mode, manifest_blob = files.lookup(root, commit, retained_manifest_path(manifest, (root / manifest).read_bytes()))
            files.require(mode in {"100644", "100755"} and manifest_blob == current,
                          "exact original manifest differs: " + manifest)
            needed.update((source_blob, manifest_blob))
    for commit, old in sorted(pins):
        mode, blob = files.lookup(root, commit, old)
        files.require(mode in {"100644", "100755"}, "historical source not a regular Git file")
        needed.add(blob)
    for row in historical_rows:
        mode, source_blob = files.lookup(root, historic_snapshot, row["snapshot_path"])
        files.require(mode in {"100644", "100755"} and source_blob == row["git_blob"],
                      "historical organization source differs")
        mode, manifest_blob = files.lookup(root, historic_snapshot, row.get("snapshot_manifest_path", row["manifest"]))
        files.require(mode in {"100644", "100755"} and manifest_blob == identity((root / row["manifest"]).read_bytes())[0],
                      "historical organization manifest differs")
        needed.update((source_blob, manifest_blob))
    missing_blobs = [blob for blob in sorted(needed) if not check_object(root, blob)]
    if missing_blobs:
        files.require(fetch_missing, "exact relocated source/manifest blobs must be fetched")
        for i in range(0, len(missing_blobs), 128):
            fetch(root, "origin", *missing_blobs[i:i + 128])
    for blob in needed:
        files.require(check_object(root, blob), "relocation source/manifest blob unavailable: " + blob)
    return {"relocation_paths": len(moves), "relocation_manifest_count": len(matched),
            "relocation_exact_blob_count": len(needed), "relocation_commit_fetches": len(missing_commits),
            "relocation_blob_fetches": len(missing_blobs), "relocation_head_deepened_by": depth}
