"""Verify exact archived earlier000-second-native transport; no new Lean execution."""
from __future__ import annotations

import gzip
import hashlib
import json
from pathlib import PurePosixPath
import re

BASE = "research/checkpoints/manager599-earlier000-second-native"
MANIFEST = BASE + "/MANIFEST.json"
MANIFEST_GIT_BLOB = "94cd7129475cb7d6a17c87df47356495e616f719"
MODULE = "P196/Direct196Nongrowth/Earlier000SecondColumn"
AUDIT = "Earlier000SecondColumnAudit.lean"
STATUS = "NEW_MODULE_COMPILE_SAME_OBJECT_OFFICIAL_REPLAY_FULL_IMPORTED_AUDIT_PASS"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def safe(path):
    return (isinstance(path, str) and bool(path) and path != "."
            and not path.startswith("/") and "\\" not in path and "\0" not in path
            and ".." not in PurePosixPath(path).parts
            and PurePosixPath(path).as_posix() == path)


def read(root, name, path, rows, *, expected_sha=None, expected_blob=None,
         size=None, original=None):
    relative = BASE + "/" + path
    row = {"manifest": name, "declared_path": original or path,
           "resolved_path": relative, "role": "earlier000-native-frozen-transport"}
    rows.append(row)
    if expected_sha is not None:
        row["expected_sha256"] = expected_sha
    if expected_blob is not None:
        row["expected_git_blob_sha1"] = expected_blob
    if size is not None:
        row["expected_bytes"] = size
    file = root / relative
    if (not safe(path) or not file.is_file() or file.is_symlink()
            or not file.resolve().is_relative_to(root.resolve())):
        row["status"] = "missing"
        raise ValueError("Missing or unsafe archived file: " + relative)
    raw = file.read_bytes()
    row.update(bytes=len(raw), actual_sha256=sha(raw), actual_git_blob_sha1=git_blob(raw))
    if ((expected_sha is not None and row["actual_sha256"] != expected_sha)
            or (expected_blob is not None and row["actual_git_blob_sha1"] != expected_blob)):
        row["status"] = "digest-mismatch"
        raise ValueError("Archived payload digest differs: " + relative)
    if size is not None and len(raw) != size:
        row["status"] = "size-mismatch"
        raise ValueError("Archived payload size differs: " + relative)
    row["status"] = "verified-historical-map" if original and original != path else "verified"
    return raw


def inspect(name, value, rows, *, root):
    if name != MANIFEST:
        return None
    schema = "frozen earlier000-second-native original/publication path and digest identities"
    try:
        raw = read(root, name, "MANIFEST.json", rows,
                   expected_blob=MANIFEST_GIT_BLOB)
        require(json.loads(raw) == value, "Manifest JSON differs from pinned bytes")
        require(value["remote_prefix"] == BASE and value["status"] == STATUS
                and value["provider_files_excluded"] is True, "Frozen scope changed")
        files = value["files"]
        require(isinstance(files,list) and len(files) == 28, "Frozen file scope changed")
        payload = {}
        decoded_object = None
        for item in files:
            path, original = item["checkpoint_path"], item["original_path"]
            require(safe(path) and safe(original) and path not in payload
                    and type(item["bytes"]) is int and item["bytes"] >= 0
                    and all(re.fullmatch(r"[0-9a-f]{64}", item[k])
                            for k in ("sha256", "original_sha256"))
                    and re.fullmatch(r"[0-9a-f]{40}", item["git_blob"]),
                    "Malformed or duplicate historical path")
            require(path == original or (original.endswith(".lean") and path == original + ".in")
                    or (original == MODULE + ".olean" and path == original + ".gz"),
                    "Unexpected archival file mapping")
            raw = read(root, name, path, rows, expected_sha=item["sha256"],
                       expected_blob=item["git_blob"], size=item["bytes"], original=original)
            payload[path] = raw
            identity = raw
            if path == MODULE + ".olean.gz":
                decoded_object = identity = gzip.decompress(raw)
            require(sha(identity) == item["original_sha256"],
                    "Frozen original bytes differ: " + original)
        result = json.loads(payload["RESULT.json"])
        require(result["status"] == STATUS and result["p196_verdict"] == "UNRESOLVED"
                and result["provider_hashes_unchanged"] is True
                and result["accepted_provider_native_calls"] == 0
                and result["public_contracts_changed"] is False
                and result["source"] == MODULE + ".lean" and result["audit"] == AUDIT
                and result["object"] == MODULE + ".olean"
                and sha(payload[MODULE + ".lean.in"]) == result["source_sha256"]
                and sha(payload[AUDIT + ".in"]) == result["audit_sha256"]
                and decoded_object is not None
                and len(decoded_object) == result["object_bytes"]
                and sha(decoded_object) == result["object_sha256"]
                and set(result["axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
                "Original result or retained source/object binding differs")
        stages = {"01_compile": 1, "02_compile": 0, "03_replay": 0, "05_audit": 0}
        require(len(result["stages"]) == len(stages)
                and {r["stage"]: r["returncode"] for r in result["stages"]} == stages,
                "Frozen stage scope/status changed")
        for row in result["stages"]:
            stage = row["stage"]
            receipt = "logs/" + stage + ".json"
            require(row["receipt"] == receipt
                    and sha(payload[receipt]) == row["receipt_sha256"]
                    and sha(payload["logs/" + stage + ".log"]) == row["log_sha256"]
                    and json.loads(payload[receipt])["returncode"] == stages[stage],
                    "Recorded stage receipt/log differs: " + stage)
    except (OSError, ValueError, KeyError, TypeError, AttributeError, EOFError) as error:
        return {"path": name, "schema": schema, "status": "needs-schema-review",
                "note": str(error)}
    return {"path": name, "schema": schema, "status": "inspected",
            "note": "All 28 exact publication/original file identities and recorded receipts verified; no new Lean run or proof promotion."}
