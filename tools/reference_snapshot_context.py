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


def native_source_delta_context(root: Path, entry):
    """Validate an original native source delta before using its saved inventory.

    This checks historical byte/path provenance only. It does not run Git, infer
    current-file existence, check out-of-archive headings, or accept any proof.
    """
    archive = safe_path(entry["archive"])
    manifest_path = safe_path(entry["manifest"])
    require(archive.endswith(".zip"), "native delta ZIP identity")
    for key in ("base_commit", "source_commit", "source_tree"):
        require(isinstance(entry.get(key), str) and HEX40.fullmatch(entry[key]) is not None,
                "native immutable " + key)
    require(entry["base_commit"] != entry["source_commit"], "native source differs from base")
    manifest_raw = (root / manifest_path).read_bytes()
    require(0 < len(manifest_raw) <= 4 * 1024 * 1024
            and len(manifest_raw) == entry["manifest_bytes"]
            and digest(manifest_raw) == entry["manifest_sha256"], "original native manifest bytes")
    manifest = json.loads(manifest_raw)
    require(manifest.get("schema") == "e8-native-source-packet-v1", "native manifest schema")
    require(all(manifest.get(key) == entry[key] for key in ("base_commit", "source_commit", "source_tree")),
            "native manifest source identity")
    require(safe_path(manifest["source_plan_path"]) == safe_path(entry["source_plan_path"]),
            "native source plan path")
    delta = manifest["delta"]
    require(delta["file"] == "source_delta.zip"
            and str(PurePosixPath(manifest_path).parent / delta["file"]) == archive,
            "native delta belongs to this manifest")
    raw = (root / archive).read_bytes()
    require(0 < len(raw) <= MAX_ARCHIVE and len(raw) == entry["bytes"] == delta["bytes"]
            and digest(raw) == entry["sha256"] == delta["sha256"], "original native delta bytes")
    bundle = manifest["bundle"]
    require(bundle["file"] == "native_source.bundle"
            and bundle["prerequisites"] == [entry["base_commit"]]
            and isinstance(bundle["sha256"], str) and HEX64.fullmatch(bundle["sha256"]) is not None,
            "native bundle source prerequisite")
    changes = delta["changes"]
    require(isinstance(changes, list) and bool(changes), "native A/M/D change list")
    changed = {}
    zero = "0" * 40
    for row in changes:
        path = safe_path(row["path"])
        require(path not in changed and row["status"] in {"A", "M", "D"}, "unique native A/M/D path")
        require(all(isinstance(row.get(key), str) and HEX40.fullmatch(row[key]) is not None
                    for key in ("old_blob", "new_blob")), "native Git blob identifiers")
        old_present, new_present = row["status"] != "A", row["status"] != "D"
        for side, present in (("old", old_present), ("new", new_present)):
            require((row[side + "_mode"] in {"100644", "100755"} and row[side + "_blob"] != zero)
                    if present else (row[side + "_mode"] == "000000" and row[side + "_blob"] == zero),
                    "native A/M/D mode and blob semantics")
        changed[path] = row
    expected_members = {path for path, row in changed.items() if row["status"] != "D"}
    tracked = manifest["tracked_inputs"]
    require(isinstance(tracked, dict) and manifest["source_plan_path"] in tracked,
            "native tracked source plan binding")
    for path, binding in tracked.items():
        safe_path(path)
        require(isinstance(binding["bytes"], int) and binding["bytes"] >= 0
                and HEX64.fullmatch(binding["sha256"]) is not None
                and HEX40.fullmatch(binding["git_blob"]) is not None
                and binding["git_mode"] in {"100644", "100755"}, "native tracked-input identity")
    inventory_member = entry["inventory_member"]
    require(inventory_member == "docs/catalog/files.csv" and inventory_member in expected_members,
            "native complete inventory member")
    actual_members = {}
    with zipfile.ZipFile(io.BytesIO(raw)) as package:
        infos = package.infolist()
        names = [safe_path(info.filename) for info in infos]
        require(len(names) == len(set(names)) and set(names) == expected_members
                and all(not info.is_dir() and not info.flag_bits & 1
                        and ((info.external_attr >> 16) & 0o170000) in {0, 0o100000} for info in infos)
                and sum(info.file_size for info in infos) <= MAX_UNPACKED,
                "exact bounded native A/M/D archive members")
        inventory_raw = None
        for info in infos:
            name = info.filename
            body = package.read(name)
            git_blob = hashlib.sha1(b"blob " + str(len(body)).encode("ascii") + b"\0" + body).hexdigest()
            body_sha = digest(body)
            require(git_blob == changed[name]["new_blob"], "native member Git blob: " + name)
            if name in tracked:
                binding = tracked[name]
                require(len(body) == binding["bytes"] and body_sha == binding["sha256"]
                        and git_blob == binding["git_blob"] and changed[name]["new_mode"] == binding["git_mode"],
                        "native tracked member: " + name)
            actual_members[name] = body_sha
            if name == inventory_member:
                inventory_raw = body
        require(inventory_raw is not None and digest(inventory_raw) == entry["inventory_sha256"],
                "native complete inventory digest")
        reader = csv.DictReader(io.StringIO(inventory_raw.decode("utf-8")))
        require({"path", "sha256", "entry_type"} <= set(reader.fieldnames or []), "native inventory schema")
        rows = list(reader)
    require(bool(rows), "nonempty native complete inventory")
    generated = entry["generated_outputs"]
    require(isinstance(generated, list) and len(generated) == len(set(generated)) and bool(generated),
            "explicit native generated-output identities")
    for path in generated:
        safe_path(path)
    paths, generated_seen = set(), set()
    producer = None
    for row in rows:
        path = safe_path(row["path"])
        require(path not in paths, "unique native inventory path")
        paths.add(path)
        if row["entry_type"] == "generated":
            require(path in generated and row["sha256"] == "", "native generated inventory entry")
            generated_seen.add(path)
        else:
            require(row["entry_type"] in {"file", "symlink"}
                    and HEX64.fullmatch(row["sha256"]) is not None, "native nongenerated inventory digest")
            if path in actual_members:
                require(row["sha256"] == actual_members[path], "native inventory/member agreement")
            if path in tracked:
                require(row["sha256"] == tracked[path]["sha256"], "native inventory/tracked-input agreement")
        if path == "tools/research_catalog.py":
            producer = row["sha256"]
    require(generated_seen == set(generated) and expected_members <= paths
            and set(tracked) <= paths
            and not {path for path, row in changed.items() if row["status"] == "D"} & paths,
            "native complete inventory covers the exact source delta")
    require(isinstance(entry["catalog_tool_sha256"], str)
            and HEX64.fullmatch(entry["catalog_tool_sha256"]) is not None
            and producer == entry["catalog_tool_sha256"], "native original catalog producer")
    for name in tuple(paths):
        paths.update(str(parent) for parent in PurePosixPath(name).parents)
    return {"paths": paths, "source_commit": entry["source_commit"], "source_tree": entry["source_tree"],
            "inventory_sha256": entry["inventory_sha256"], "manifest": manifest_path,
            "manifest_sha256": entry["manifest_sha256"], "context_kind": "native-source-delta-v1"}


def load_contexts(root: Path):
    configuration = root / "docs/ARCHIVE_REFERENCE_CONTEXTS.json"
    if not configuration.exists():
        return {}
    config = json.loads(configuration.read_text(encoding="utf-8"))
    require(config.get("schema") == 1 and isinstance(config.get("contexts"), list),
            "explicit versioned context list required")
    contexts = {}
    for entry in config["contexts"]:
        kind = entry.get("context_kind", "catalog-output-snapshot-v1")
        require(kind in {"catalog-output-snapshot-v1", "native-source-delta-v1"},
                "known explicit historical context kind")
        if kind == "native-source-delta-v1":
            archive = safe_path(entry["archive"])
            require(archive not in contexts, "unique native ZIP identity")
            contexts[archive] = native_source_delta_context(root, entry)
            continue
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
