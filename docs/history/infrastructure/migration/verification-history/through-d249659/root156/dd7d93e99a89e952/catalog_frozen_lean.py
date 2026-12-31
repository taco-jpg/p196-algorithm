"""Classify only 607 exact original inputs; never admit a proof or provider.

The original paths and all original status records remain unchanged.  This is
byte custody for an explicitly frozen historical set, not a directory exemption.
"""
import hashlib
import json
from pathlib import PurePosixPath
import re
import stat
import subprocess

import lean_source

INVENTORY = "docs/audit/frozen_lean_inputs.original_inventory.json"
LEDGER = "docs/audit/frozen_lean_inputs.json"
INVENTORY_BLOB = "f933fbd93e6b329c4b9f4c5ed448deb9fd0ceba4"
LEDGER_BLOB = "8ced9b150219a5b4f22ed4559de3838f809791c1"
SNAPSHOT = "cf4728ea95099162c42d3c51013b7abde02d32b2"
SNAPSHOT_TREE = "250115f118be146769a71da5d498bb70ec951c32"
FILE_COUNT = 607
ROLE = "archived-inert-original-input"
STATUS = ("Original source text, original manifests, and original acceptance, "
          "failure, rejection or source-only status are unchanged. This ledger "
          "makes no native-status inference.")


def require(condition, message):
    if not condition:
        raise ValueError("Frozen Lean input custody: " + message)


def identity(raw):
    return {
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "bytes": len(raw),
    }


def safe_path(name):
    require(isinstance(name, str), "non-text path")
    path = PurePosixPath(name)
    require(path.as_posix() == name and not path.is_absolute()
            and ".." not in path.parts and name, "unsafe path: " + name)
    return path


def regular(root, paths, name):
    safe_path(name)
    require(name in paths, "missing frozen path: " + name)
    file = root / name
    info = file.lstat()
    require(stat.S_ISREG(info.st_mode) and not info.st_mode & 0o111,
            "nonregular or executable frozen path: " + name)
    return file.read_bytes()


def git(root, *args):
    result = subprocess.run(["git", "-C", str(root), *args], check=False,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                            timeout=90)
    require(result.returncode == 0, "required read-only Git check failed: " + args[0])
    return result.stdout


def tree_rows(root, ref, names):
    raw = git(root, "ls-tree", "-r", "-z", ref, "--", *sorted(names))
    rows = {}
    for field in raw.split(b"\0"):
        if not field:
            continue
        header, name = field.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split()
        path = name.decode("utf-8")
        safe_path(path)
        require(kind == "blob" and path not in rows, "non-unique non-blob tree row")
        rows[path] = {"mode": mode, "git_blob": blob}
    require(set(rows) == set(names), "original/current Git path coverage differs")
    return rows


def validate_rows(root, paths, doc, inventory, original, current):
    """Pure custody checks, also exercised with isolated byte fixtures in tests."""
    require(set(doc) == {
        "schema", "snapshot_commit", "snapshot_tree", "scope_inventory_git_blob",
        "classification", "source_status", "proof_acceptance_credit",
        "provider_adoptions", "native_actions", "file_count", "files",
    }, "ledger fields differ")
    require(doc["schema"] == "p196-frozen-lean-inputs-v1"
            and doc["snapshot_commit"] == SNAPSHOT
            and doc["snapshot_tree"] == SNAPSHOT_TREE
            and doc["scope_inventory_git_blob"] == INVENTORY_BLOB,
            "exact original snapshot or inventory differs")
    require(doc["classification"] == "frozen-original-input-custody-only"
            and doc["source_status"] == STATUS
            and all(type(doc[k]) is int and doc[k] == 0 for k in
                    ("proof_acceptance_credit", "provider_adoptions", "native_actions")),
            "custody was relabelled as acceptance or execution")
    require(inventory["commit"] == SNAPSHOT and inventory["root_tree"] == SNAPSHOT_TREE
            and inventory["unregistered_count"] == FILE_COUNT
            and inventory["missing"] == [], "original diagnostic inventory differs")
    expected = {r["path"]: r for r in inventory["files"]}
    selected = {r["path"]: r for r in doc["files"]}
    require(len(expected) == len(inventory["files"]) == FILE_COUNT
            and len(selected) == len(doc["files"]) == doc["file_count"] == FILE_COUNT
            and set(selected) == set(expected), "exact frozen scope differs")
    require(set(original) == set(current) == set(expected),
            "snapshot/current tree coverage differs")
    result = {}
    for name, row in selected.items():
        safe_path(name)
        require(name.endswith(".lean") and not name.startswith("lean/")
                and name.startswith(("research/checkpoints/", "historical/", "source/")),
                "frozen input is outside the explicit historical source scope")
        require(set(row) == {"path", "git_blob", "mode", "bytes", "sha256", "imports"},
                "frozen row fields differ: " + name)
        require({k: row[k] for k in ("path", "git_blob", "mode", "bytes")} == expected[name]
                and row["mode"] == "100644"
                and re.fullmatch(r"[0-9a-f]{40}", row["git_blob"])
                and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                and type(row["bytes"]) is int and row["bytes"] >= 0,
                "original source identity differs: " + name)
        pin = {"mode": row["mode"], "git_blob": row["git_blob"]}
        require(original[name] == current[name] == pin,
                "original/current Git mode or blob differs: " + name)
        raw = regular(root, paths, name)
        require(identity(raw) == {k: row[k] for k in ("git_blob", "sha256", "bytes")},
                "whole current source bytes differ: " + name)
        imports = lean_source.imports(raw.decode("utf-8"))
        require(type(row["imports"]) is list and row["imports"] == imports,
                "original lexical imports differ: " + name)
        result[name] = (ROLE, frozenset(imports))
    return result


def load(root, paths, archived):
    """Bind one immutable original tree and every selected current source byte."""
    paths = set(paths)
    if LEDGER not in paths and INVENTORY not in paths:
        return
    inventory_raw = regular(root, paths, INVENTORY)
    ledger_raw = regular(root, paths, LEDGER)
    require(identity(inventory_raw)["git_blob"] == INVENTORY_BLOB
            and identity(ledger_raw)["git_blob"] == LEDGER_BLOB,
            "reviewed frozen ledger or inventory bytes differ")
    inventory, doc = json.loads(inventory_raw), json.loads(ledger_raw)
    require(git(root, "rev-parse", SNAPSHOT + "^{tree}").decode("ascii").strip()
            == SNAPSHOT_TREE, "original snapshot tree differs")
    git(root, "merge-base", "--is-ancestor", SNAPSHOT, "HEAD")
    names = [r["path"] for r in inventory["files"]]
    original = tree_rows(root, SNAPSHOT, names)
    current = tree_rows(root, "HEAD", names)
    selected = validate_rows(root, paths, doc, inventory, original, current)
    require(not set(selected) & set(archived), "overlap with existing archived inputs")
    archived.update(selected)
