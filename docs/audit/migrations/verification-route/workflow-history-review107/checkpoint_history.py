#!/usr/bin/env python3
"""Fetch exact historical commits required by the unchanged checkpoint contracts."""
import argparse
import ast
import json
import re
from pathlib import Path
import subprocess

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

def required_commits(root):
    migration = json.loads((root / "docs/history/physical_migration.json").read_bytes())
    if migration.get("schema_version") != 1:
        raise ValueError("Unsupported physical migration schema")
    commits = {identity(migration["base_commit"]),
        "4caa062d52dbbd45ddbb2d5ce3d6644f5f04a4e1",
        "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27"}
    names = {"COMPACT21_RECOVERY_SOURCE", "HISTORICAL_TRANSPORT_BINDINGS", "HISTORICAL_CHECKPOINT_DOCUMENTS"}
    found = set()
    tree = ast.parse((root / "tools/audit_checkpoints.py").read_text())
    for node in tree.body:
        if not isinstance(node, ast.Assign) or len(node.targets) != 1 or not isinstance(node.targets[0], ast.Name):
            continue
        name = node.targets[0].id
        if name not in names:
            continue
        value = ast.literal_eval(node.value)
        found.add(name)
        if name == "COMPACT21_RECOVERY_SOURCE":
            commits.add(identity(value))
        else:
            key = "output_commit" if name == "HISTORICAL_TRANSPORT_BINDINGS" else "source_commit"
            for binding in value.values():
                commits.add(identity(binding[key]))
    if found != names:
        raise ValueError("The exact checkpoint history contracts could not be read")
    tracked = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).split(b"\0")
    for raw in tracked:
        if not raw:
            continue
        path = root / raw.decode("utf-8")
        if "source_manifest" in path.name.lower() and path.suffix.lower() == ".json":
            value = json.loads(path.read_bytes())
            source = value.get("verified_source_commit") or value.get("source_commit")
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
