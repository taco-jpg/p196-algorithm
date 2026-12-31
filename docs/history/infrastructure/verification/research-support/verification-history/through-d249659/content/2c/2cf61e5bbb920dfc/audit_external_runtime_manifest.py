"""Inspect the pinned external Lean runtime inventory without acquiring it.

Archive members are not repository-relative files. This inspector checks
the complete frozen inventory and its actual retained provenance/control
bytes. The runtime restore controller still owns archive acquisition and
every executable/member byte check before native use. No compiler or
archive-byte acceptance is inferred here.
"""
import hashlib
import json
from pathlib import Path, PurePosixPath
import stat

PREFIX = "research/checkpoints/direct196-5c8c/terminal-three-ci/"
NAME = PREFIX + "runtime/OFFICIAL_LEAN_MANIFEST.json"
SCHEMA = "p196-official-lean419-runtime-archive-v1"
PINS = {
    "research/checkpoints/direct196-5c8c/terminal-three-ci/runtime/OFFICIAL_LEAN_MANIFEST.json": {
        "bytes": 998707,
        "sha256": "0731067ccc520c6882651ddc8386d1dbb8b9f34634a991a0192d4a3a3ee80283",
        "git_blob": "d392341c9f9b15cef158bac0b339345a934ddbd8"
    },
    "research/checkpoints/direct196-5c8c/terminal-three-ci/runtime/OBSERVED_TOOL_ARTIFACT.json": {
        "bytes": 784,
        "sha256": "17d367121a1488ba0162fbff4149c499824cc3d1ee4c5db9598f8e3a4b956f41",
        "git_blob": "ef1a2932aa70359eda01bd97122bbf10678744e0"
    },
    "research/checkpoints/direct196-5c8c/terminal-three-ci/runtime/ORIGINAL_TOOL_EXPORT_CONTROL.json": {
        "bytes": 1770,
        "sha256": "a898dc4d626715ed9a7e1382b2215e6f24902a8f145a4e7049ed4a5caf4a425f",
        "git_blob": "3b776a8f847b28a3af9546f6cf7ce3526e52de18"
    },
    "research/checkpoints/direct196-5c8c/terminal-three-ci/restore_runtime.py": {
        "bytes": 41320,
        "sha256": "ba097e27c76906c4e6793428f9ff357f8fcd99985ee4d0b5ab249e612f3f3ade",
        "git_blob": "1200836533ac014fc57f8be9f532a70b0173ad12"
    }
}

def require(condition, message):
    if not condition:
        raise ValueError(message)

def identity(raw):
    return {
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest(),
    }

def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object)

def safe_member(name):
    if not isinstance(name, str) or not name or "\0" in name or "\\" in name:
        return False
    path = PurePosixPath(name)
    return bool(path.parts) and not path.is_absolute() and ".." not in path.parts and str(path) == name

def retained(root, name):
    path = root / name
    require(path.is_file() and not path.is_symlink() and path.resolve() == path,
            "Missing or unsafe pinned runtime control: " + name)
    require(not (path.stat().st_mode & (stat.S_IXUSR | stat.S_IXGRP | stat.S_IXOTH)),
            "Pinned runtime metadata/control mode changed: " + name)
    require(path.stat().st_size == PINS[name]["bytes"],
            "Pinned runtime control byte count changed: " + name)
    raw = path.read_bytes()
    require(identity(raw) == PINS[name], "Pinned runtime control identity changed: " + name)
    return raw

def verify(root, value):
    root = Path(root).resolve()
    raw = {name: retained(root, name) for name in PINS}
    require(parse(raw[NAME]) == value and value.get("schema") == SCHEMA,
            "Supplied runtime inventory differs from its exact retained bytes")
    entries = value.get("files")
    require(isinstance(entries, list) and len(entries) == 4617,
            "Pinned runtime inventory member count differs")
    require(all(isinstance(row, dict) and safe_member(row.get("path")) for row in entries),
            "Malformed runtime archive member name")
    require(len({row["path"] for row in entries}) == len(entries),
            "Duplicate runtime archive member")
    regular = [row for row in entries if row.get("type") == "file"]
    links = [row for row in entries if row.get("type") == "symlink"]
    require(len(regular) == 4605 and len(links) == 12,
            "Pinned runtime member kinds differ")
    require(all(type(row.get("bytes")) is int and row["bytes"] >= 0
                and type(row.get("mode")) is int
                and isinstance(row.get("sha256"), str) and len(row["sha256"]) == 64
                and all(c in "0123456789abcdef" for c in row["sha256"])
                for row in regular), "Malformed runtime file identity")
    require(all(isinstance(row.get("target"), str) and row["target"]
                and "\0" not in row["target"] for row in links),
            "Malformed runtime symlink metadata")
    require(value.get("release") == "v4.19.0"
            and value.get("archive") == {
                "name": "lean-4.19.0-linux.tar.zst",
                "bytes": 343842845,
                "sha256": "6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe",
            }, "Pinned official release/archive identity differs")
    control = parse(raw[PREFIX + "runtime/ORIGINAL_TOOL_EXPORT_CONTROL.json"])
    observed = parse(raw[PREFIX + "runtime/OBSERVED_TOOL_ARTIFACT.json"])
    require(control.get("purpose") == "TOOL_RECOVERY_ONLY"
            and control.get("toolchain") == "leanprover/lean4:v4.19.0"
            and control.get("lean_sha256") == value["pinned_executables"]["bin/lean"]
            and control.get("p196_compilations") == 0
            and control.get("p196_replays") == 0
            and control.get("proof_acceptance_credit") == 0,
            "Frozen tool-only provenance is inconsistent")
    require(observed.get("id") == 17786433755
            and observed.get("workflow_run", {}).get("id") == 51633588102,
            "Frozen original tool-artifact observation differs")
    require(value.get("P196_compilations") == 0
            and value.get("official_kernel_replays") == 0
            and value.get("solver_calls") == 0,
            "Runtime inventory has acquired a mathematical acceptance claim")
    control_rows = [{
        "manifest": NAME,
        "declared_path": name,
        "resolved_path": name,
        "role": "pinned-external-runtime-control",
        "status": "verified",
        "bytes": len(body),
        "expected_sha256": PINS[name]["sha256"],
        "actual_sha256": identity(body)["sha256"],
        "expected_git_blob_sha1": PINS[name]["git_blob"],
        "actual_git_blob_sha1": identity(body)["git_blob"],
    } for name, body in raw.items()]
    return control_rows, {
        "member_count": len(entries),
        "regular_file_count": len(regular),
        "symlink_count": len(links),
        "archive_identity": value["archive"],
        "original_tool_artifact_id": observed["id"],
        "validator": PREFIX + "restore_runtime.py",
        "validator_sha256": PINS[PREFIX + "restore_runtime.py"]["sha256"],
        "runtime_bytes_verified": False,
        "runtime_acquired": False,
        "compiler_acceptance_claimed": False,
        "note": "Only exact frozen inventory/provenance/control bytes are checked. "
                "Archive members are external runtime names; restore_runtime.py "
                "must acquire and verify the archive and its members before native use.",
    }

def inspect(name, value, rows, *, root):
    if name != NAME:
        return None
    result = {"path": name, "schema": SCHEMA, "status": "needs-schema-review",
              "runtime_bytes_verified": False, "compiler_acceptance_claimed": False}
    try:
        verified_rows, details = verify(root, value)
        rows.extend(verified_rows)
        result.update(details)
        result["status"] = "parsed-delegated"
    except (ValueError, KeyError, TypeError, OSError) as error:
        result["error"] = str(error)
    return result
