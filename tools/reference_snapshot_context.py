"""Exact repository context for partial historical catalog-output archives.

This is path provenance, not current-file/heading resolution or proof acceptance.
Unregistered ZIP releases retain the original self-contained reference checks.
"""
from __future__ import annotations
import csv
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import zipfile

HEX64 = re.compile(r"[0-9a-f]{64}")
HEX40 = re.compile(r"[0-9a-f]{40}")
MAX_ARCHIVE = 64 * 1024 * 1024
MAX_UNPACKED = 128 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError("archive reference context: " + message)


def safe_path(value):
    require(isinstance(value, str) and bool(value) and "\\" not in value
            and "\0" not in value and not value.startswith("/"),
            "portable relative path required")
    path = PurePosixPath(value)
    require(bool(path.parts) and value == str(path) and all(part not in ("..", ".") for part in path.parts),
            "normalized repository path required")
    return value


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def load_contexts(root: Path):
    configuration = root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json"
    if not configuration.exists():
        return {}
    config = json.loads(configuration.read_text(encoding="utf-8"))
    require(config.get("schema") == 1 and isinstance(config.get("contexts"), list),
            "explicit versioned context list required")
    contexts = {}
    for entry in config["contexts"]:
        archive = safe_path(entry["archive"])
        receipt_path = safe_path(entry["receipt"])
        require(archive not in contexts and archive.endswith(".zip"), "unique ZIP identity")
        require(HEX40.fullmatch(entry["source_commit"]) is not None
                and HEX40.fullmatch(entry["source_tree"]) is not None, "immutable source identity")
        receipt_raw = (root / receipt_path).read_bytes()
        require(digest(receipt_raw) == entry["receipt_sha256"], "original receipt digest")
        receipt = json.loads(receipt_raw)
        require(receipt["source_commit"] == receipt["checked_out_commit"] == entry["source_commit"]
                and receipt["source_tree"] == entry["source_tree"]
                and receipt["head_unchanged"] is True, "original checked source binding")
        require(receipt["catalog_tool_sha256"] == entry["catalog_tool_sha256"],
                "original catalog producer binding")
        for phase in ("write", "check"):
            checks = [row for row in receipt["invocations"] if row["phase"] == phase]
            require(len(checks) == 1 and checks[0]["status"] == "COMPLETED"
                    and checks[0]["returncode"] == 0
                    and checks[0]["command"] == ["python3", "tools/research_catalog.py", "--" + phase],
                    "successful original canonical " + phase)
        raw = (root / archive).read_bytes()
        require(0 < len(raw) <= MAX_ARCHIVE and len(raw) == entry["bytes"]
                and digest(raw) == entry["sha256"], "original archive bytes")
        recorded = receipt["generated_archive"]
        require(recorded["bytes"] == len(raw) and recorded["sha256"] == entry["sha256"],
                "archive belongs to original receipt")
        declared = receipt["declared_outputs"]
        require(len(declared) == len(set(declared)) == entry["declared_output_count"]
                and receipt["declared_output_count"] == len(declared)
                and set(recorded["members"]) == set(declared), "complete original output set")
        with zipfile.ZipFile(io.BytesIO(raw)) as package:
            infos = package.infolist()
            names = [safe_path(info.filename) for info in infos]
            require(len(names) == len(set(names)) and set(names) == set(declared)
                    and all(not info.is_dir() for info in infos)
                    and sum(info.file_size for info in infos) <= MAX_UNPACKED,
                    "exact bounded original output members")
            for name in names:
                expected = receipt["after"][name]
                require(isinstance(expected, str) and HEX64.fullmatch(expected) is not None
                        and digest(package.read(name)) == expected, "original member digest: " + name)
            inventory = entry["inventory_member"]
            require(inventory == "docs/catalog/files.csv" and inventory in names
                    and receipt["after"][inventory] == entry["inventory_sha256"],
                    "original complete file inventory binding")
            rows = list(csv.DictReader(io.StringIO(package.read(inventory).decode("utf-8"))))
        require(bool(rows) and {"path", "sha256", "entry_type"} <= set(rows[0]),
                "complete inventory schema")
        paths = set(names)
        seen = set()
        for row in rows:
            path = safe_path(row["path"])
            require(path not in seen, "unique inventory path")
            seen.add(path)
            require(path in declared or HEX64.fullmatch(row["sha256"]) is not None,
                    "nongenerated inventory digest")
            paths.add(path)
        for name in tuple(paths):
            paths.update(str(parent) for parent in PurePosixPath(name).parents)
        contexts[archive] = {
            "paths": paths, "source_commit": entry["source_commit"],
            "source_tree": entry["source_tree"], "inventory_sha256": entry["inventory_sha256"],
            "receipt": receipt_path, "receipt_sha256": entry["receipt_sha256"],
        }
    return contexts


def historical_target(contexts, archive, candidates):
    context = contexts.get(archive)
    if context is None:
        return None
    target = next((name for name in candidates if name in context["paths"]), None)
    if target is None:
        return None
    return {
        "status": "historical-snapshot-path", "resolved": target,
        "source_commit": context["source_commit"], "source_tree": context["source_tree"],
        "inventory_sha256": context["inventory_sha256"],
        "detail": "Path occurs in the hash-bound complete inventory of this historical catalog snapshot. "
                  "Current existence and out-of-archive heading fragments are not asserted.",
    }
