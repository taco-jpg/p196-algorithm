#!/usr/bin/env python3
"""Fetch exact historical commits required by the unchanged checkpoint contracts."""
import argparse
import ast
import hashlib
import json
import re
from pathlib import Path, PurePosixPath
import subprocess
import stat

from physical_migration import git_blob, migration_document
from historical_origins import historical_origin_sets, frozen_historical_origin_sets

def identity(value):
    if not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{40}", value):
        raise ValueError("An exact Git commit identity is required")
    return value

def write_receipt(path, receipt):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".pending")
    temporary.write_text(json.dumps(receipt, indent=2) + "\n")
    temporary.replace(path)

def ensure_commit(commit):
    identity(commit)
    exists = subprocess.run(["git", "cat-file", "-e", commit],
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
    if not exists:
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", commit],
                       check=True, timeout=120)
    if subprocess.check_output(["git", "cat-file", "-t", commit]).decode().strip() != "commit":
        raise ValueError("Historical identity is not a commit: " + commit)

def manifest_role(name):
    return name.lower().endswith(".json") and "manifest" in PurePosixPath(name).name.lower()

def repository_path(value):
    if not isinstance(value, str) or not value or "\0" in value or "\\" in value:
        raise ValueError("Unsafe historical manifest path")
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or str(path) != value or value == ".":
        raise ValueError("Unsafe historical manifest path")
    return value

def logical_migration(migration):
    if isinstance(migration, dict) and "physical_manifest_encoding" in migration:
        import manifest_record_codec as E
        return E.logical_document(migration)
    return migration


def post_baseline_origins(migration, *, frozen_only=False):
    """Read explicit original roles; only fully pinned frozen rows gain context."""
    migration = logical_migration(migration)
    additions = migration.get("new_files", [])
    if not isinstance(additions, list):
        raise ValueError("Physical migration new_files must be a list")
    origins, sources, destinations = {}, set(), set()
    for row in additions:
        if not isinstance(row, dict):
            raise ValueError("Malformed post-baseline new file")
        if "post_baseline_origin" not in row:
            continue
        name = repository_path(row.get("path"))
        origin = row["post_baseline_origin"]
        if not isinstance(origin, dict):
            raise ValueError("Malformed post-baseline origin: " + name)
        commit = identity(origin.get("source_commit"))
        source = repository_path(origin.get("source_path"))
        blob = identity(origin.get("source_blob"))
        if origin.get("source_mode") not in {"100644", "100755"}:
            raise ValueError("Unsupported post-baseline source mode: " + name)
        if name in destinations or (commit, source) in sources:
            raise ValueError("Duplicate post-baseline destination or original source: " + name)
        sources.add((commit, source))
        destinations.add(name)
        frozen = (row.get("reference_policy") == "historical"
                  and row.get("immutable_evidence") is True
                  and origin.get("reference_policy") == "historical")
        if frozen:
            if (identity(row.get("blob")) != blob or row.get("mode") != origin["source_mode"]
                    or not isinstance(row.get("sha256"), str)
                    or re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is None
                    or type(row.get("bytes")) is not int or row["bytes"] < 0):
                raise ValueError("Unbound frozen post-baseline payload: " + name)
        if not frozen_only or frozen:
            origins[name] = dict(origin)
    return origins


def frozen_post_baseline_origins(root, migration, current=None):
    """Bind current copies before their original commits enter the fetch set."""
    migration = logical_migration(migration)
    origins = post_baseline_origins(migration, frozen_only=True)
    rows = {row["path"]: row for row in migration.get("new_files", [])}
    root = Path(root).resolve()
    for name, origin in origins.items():
        row = rows[name]
        if current is None:
            path = root
            for component in PurePosixPath(name).parts:
                path /= component
                if path.is_symlink():
                    raise ValueError("Frozen post-baseline input has a symbolic link component: " + name)
            if not path.is_file() or not path.resolve().is_relative_to(root):
                raise ValueError("Frozen post-baseline input is missing or outside the repository: " + name)
            before = path.stat()
            raw = path.read_bytes()
            after = path.stat()
            if ((before.st_dev, before.st_ino, before.st_size, before.st_mode,
                 before.st_mtime_ns, before.st_ctime_ns)
                    != (after.st_dev, after.st_ino, after.st_size, after.st_mode,
                        after.st_mtime_ns, after.st_ctime_ns)):
                raise ValueError("Frozen post-baseline input changed while measured: " + name)
            now = {"git_blob_sha1": git_blob(raw), "sha256": hashlib.sha256(raw).hexdigest(),
                   "bytes": len(raw), "mode": "100755" if before.st_mode & stat.S_IXUSR else "100644"}
        else:
            now = current.get(name)
        if (now is None or now["git_blob_sha1"] != origin["source_blob"]
                or now["mode"] != origin["source_mode"]
                or now["sha256"] != row["sha256"] or now["bytes"] != row["bytes"]):
            raise ValueError("Frozen post-baseline current identity differs: " + name)
    return origins


def selected_manifests(migration, tracked):
    """Mirror checkpoint selection after physical filenames lose 'manifest'."""
    migration = logical_migration(migration)
    selected = {name: name for name in tracked if manifest_role(name)}
    moves = migration.get("moves", [])
    if not isinstance(moves, list):
        raise ValueError("Physical migration moves must be a list")
    old_paths, new_paths = set(), set()
    for row in moves:
        if not isinstance(row, dict):
            raise ValueError("Malformed physical migration move")
        old, new = repository_path(row.get("old_path")), repository_path(row.get("new_path"))
        if old in old_paths or new in new_paths:
            raise ValueError("Duplicate physical migration source or destination")
        old_paths.add(old); new_paths.add(new)
        if manifest_role(old):
            if new not in tracked:
                raise ValueError("Mapped historical manifest is not tracked: " + new)
            selected[new] = old
    for name, origin in post_baseline_origins(migration, frozen_only=True).items():
        if manifest_role(origin["source_path"]):
            if name not in tracked or name in new_paths:
                raise ValueError("Post-baseline manifest is untracked or collides with a move: " + name)
            selected[name] = origin["source_path"]
    return selected

def selected_manifest_origins(migration, tracked):
    """Enumerate every qualified role without changing selected_manifests."""
    selected = []
    for name, origins in historical_origin_sets(migration).items():
        for origin in origins:
            if not manifest_role(origin["source_path"]):
                continue
            if name not in tracked:
                raise ValueError("Qualified historical manifest is not tracked: " + name)
            selected.append((name, dict(origin)))
    return selected


def generic_source_context(value, strict_packet_schemas):
    """Read only the two generic source roles consumed by _run_snapshot.

    In particular, source_intake_files, nested commit fields, transport entries,
    and ordinary files maps are not generic historical source requests.
    """
    if not isinstance(value, dict):
        return None
    # These metadata inspectors run before the generic source-map branches.
    if (isinstance(value.get("entries"), list)
            or value.get("role") == "partial-build-progress; not a theorem or verification receipt"
            or value.get("schema") == "p196-canonical-positive-sample-provenance-publication-v1"):
        return None
    if (isinstance(value.get("files"), list)
            or (isinstance(value.get("files"), dict)
                and value.get("schema") not in strict_packet_schemas)):
        return None
    source_files = value.get("source_files")
    sources = value.get("sources")
    if (isinstance(source_files, dict) and source_files
            and all(isinstance(row, dict) and isinstance(row.get("sha256"), str)
                    and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                    for row in source_files.values())):
        return value.get("source_commit")
    if (isinstance(sources, dict) and sources
            and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                    and isinstance(row.get("sha256"), str)
                    and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                    for row in sources.values())):
        return value.get("verified_source_commit")
    return None

def required_commits(root):
    root = Path(root).resolve()
    migration = migration_document((root / "docs/history/physical_migration.json").read_bytes())
    if migration.get("schema_version") != 1:
        raise ValueError("Unsupported physical migration schema")
    commits = {identity(migration["base_commit"]),
        "4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1",
        "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27"}
    names = {"COMPACT21_RECOVERY_SOURCE", "HISTORICAL_TRANSPORT_BINDINGS", "HISTORICAL_CHECKPOINT_DOCUMENTS",
             "STRICT_PACKET_SCHEMAS"}
    found = set()
    strict_packet_schemas = set()
    generated_manifest = None
    named_roles = {"lean/lake-manifest.json", "docs/audit/lean_input_manifest.json"}
    tree = ast.parse((root / "tools/audit_checkpoints.py").read_text())
    for node in tree.body:
        if not isinstance(node, ast.Assign) or len(node.targets) != 1 or not isinstance(node.targets[0], ast.Name):
            continue
        name = node.targets[0].id
        if name == "GENERATED_MANIFEST":
            generated_manifest = repository_path(ast.literal_eval(node.value))
            continue
        if name not in names:
            continue
        value = ast.literal_eval(node.value)
        found.add(name)
        if name == "COMPACT21_RECOVERY_SOURCE":
            commits.add(identity(value))
        elif name == "STRICT_PACKET_SCHEMAS":
            if not isinstance(value, set) or not all(isinstance(item, str) for item in value):
                raise ValueError("The exact strict checkpoint schemas could not be read")
            strict_packet_schemas = value
        else:
            named_roles.update(value)
            key = "output_commit" if name == "HISTORICAL_TRANSPORT_BINDINGS" else "source_commit"
            for binding in value.values():
                commits.add(identity(binding[key]))
    if found != names:
        raise ValueError("The exact checkpoint history contracts could not be read")
    for origin in frozen_post_baseline_origins(root, migration).values():
        if origin["source_path"] != generated_manifest:
            commits.add(identity(origin["source_commit"]))
    if "historical_origins" in migration:
        for name, origins in frozen_historical_origin_sets(root, migration).items():
            for origin in origins:
                if name == generated_manifest or origin["source_path"] == generated_manifest:
                    raise ValueError("Generated inputs cannot gain historical source scope")
                commits.add(identity(origin["source_commit"]))
    tracked = {repository_path(raw.decode("utf-8")) for raw in
               subprocess.check_output(["git", "ls-files", "-z"], cwd=root).split(b"\0") if raw}
    roles = set(selected_manifests(migration, tracked).items())
    if "historical_origins" in migration:
        roles.update((name, origin["source_path"])
                     for name, origin in selected_manifest_origins(migration, tracked))
    for name, role in sorted(roles):
        path = root
        for component in PurePosixPath(name).parts:
            path /= component
            if path.is_symlink():
                raise ValueError("Historical manifest has a symbolic link component: " + name)
        if not path.is_file() or not path.resolve().is_relative_to(root):
            raise ValueError("Historical manifest is missing or outside the repository: " + name)
        value = json.loads(path.read_bytes())
        if "source_manifest" in PurePosixPath(role).name.lower():
            # Retain the existing named source-manifest contract unchanged.
            legacy_source = value.get("verified_source_commit") or value.get("source_commit")
            if legacy_source is not None:
                commits.add(identity(legacy_source))
        if (role in named_roles
              or (role.startswith("docs/audit/history/") and role.endswith("_lean_input_manifest.json"))):
            continue
        # A legacy filename cannot suppress a different context consumed by
        # the auditor's generic source_files branch.
        source = generic_source_context(value, strict_packet_schemas)
        if source is not None:
            commits.add(identity(source))
    return sorted(commits)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--list-only", action="store_true")
    args = parser.parse_args()
    receipt = {"schema_version": 1, "status": "started", "commits": [], "fetched": [],
               "native_verification": "not-run", "main_updated": False}
    write_receipt(args.receipt, receipt)
    try:
        receipt["commits"] = required_commits(Path.cwd())
        write_receipt(args.receipt, receipt)
        if not args.list_only:
            for commit in receipt["commits"]:
                ensure_commit(commit)
                receipt["fetched"].append(commit)
                write_receipt(args.receipt, receipt)
        receipt["status"] = "listed" if args.list_only else "history-inputs-present"
        result = 0
    except Exception as error:
        receipt.update(status="failed", error_type=type(error).__name__, error=str(error))
        result = 1
    write_receipt(args.receipt, receipt)
    print(json.dumps(receipt, indent=2))
    return result

if __name__ == "__main__":
    raise SystemExit(main())
