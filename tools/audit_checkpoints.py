#!/usr/bin/env python3
"""Validate retained checkpoint manifest files and resolve frozen-source provenance.

Checks byte counts, file digests and declared result paths without rerunning
scientific searches. Historical absolute paths are mapped only to a retained
same-name file whose digest matches. --verify-generated also runs the existing,
small deterministic three-cell witness checker (it writes no generated files).
"""

from __future__ import annotations

import argparse
from collections import Counter
import csv
import hashlib
import io
import json
from pathlib import Path
import re
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "docs/audit"
GENERATED_MANIFEST = "calculation/decimal_frontier/lattice_kinks/agent3_threecell_boolean/manifest.json"
# Exact pre-repair source retained in Git; this is not a compilation receipt.
COMPACT21_RECOVERY_SOURCE = "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"
STRICT_PACKET_SCHEMAS = {
    "p196-labelled21-query-source-manifest-v1",
    "p196-labelled21-query-assignments-publication-v1",
    "p196-canonical-positive-sample-provenance-publication-v1",
}


def _digest(value, width):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{" + str(width) + "}", value) is not None


def _safe_relative(value):
    return (isinstance(value, str) and bool(value) and "\\" not in value and "\0" not in value
            and not Path(value).is_absolute() and ".." not in Path(value).parts
            and Path(value).as_posix() == value and value != ".")


def _nonnegative_integer(value):
    return isinstance(value, int) and not isinstance(value, bool) and value >= 0



# These immutable deliveries describe earlier outputs. Pin both the manifest
# bytes and the exact retained output source; ordinary manifests still check
# today's files. Historical transport identity never establishes compilation.
HISTORICAL_TRANSPORT_BINDINGS = {
    "docs/audit/history/reference_closure_430_manifest.json": {
        "manifest_sha256": "0f63e86ab8672739a392f3557762142d770e14a8adc930940f69d6b5fa833501",
        "manifest_git_blob_sha1": "d55c792fcd71b33bd28554cf39aeb197c7aa0afd",
        "output_commit": "ea713112f7766907e748751b1c599da42edd0c15",
        "retained_paths": {
            "docs/audit/external_citations.json": "docs/audit/history/reference_citations_430.json"
        }
    },
    "docs/audit/ebec_proof_delivery_manifest.json": {
        "manifest_sha256": "908a001cfd476c35e4c5d2ad1cf09c51c252611adc5cabb7679d53011f294d48",
        "manifest_git_blob_sha1": "26495363d337bc84e1e2440fbe29481d5f6905a5",
        "output_commit": "39e7ef50f24e0034472ea72c41fae81991c9eba7",
        "retained_paths": {},
    },
    "docs/audit/history/reference_closure_399_manifest.json": {
        "manifest_sha256": "288fdbc5ee0deda81a8875bdbc94534d416c0157bbac7593c2a2720f987c5376",
        "manifest_git_blob_sha1": "6f860737736e9d4180f068f0b27f8e3783870630",
        "output_commit": "39e7ef50f24e0034472ea72c41fae81991c9eba7",
        "retained_paths": {
            "docs/audit/external_citations.json": "docs/audit/history/reference_citations_399.json",
        },
    },
}


# These prose files gained current-status navigation after their immutable
# checkpoint manifests. Only their exact original Git bytes may satisfy those
# older documentation entries; every mathematical/data entry still checks the
# current retained payload. This is provenance, never compilation evidence.
HISTORICAL_CHECKPOINT_DOCUMENTS = {
    "research/checkpoints/f86-spatial-three-charge-20261224/source_manifest.json": {
        "manifest_sha256": "d680b0264dced378b2b7146430d44f816d38e298f6c68fd407dd9f7f96621932",
        "manifest_git_blob_sha1": "9efad97d63ad5887979b054463e93c0feefa0c05",
        "source_commit": "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
        "documents": {
            "README.md": {
                "sha256": "8bb504dcf3faaf0b9870202ab5dd3eb5b0888b86e53e26058140c69d1432b2da",
                "git_blob_sha1": "afebede62f1c2f233e2efc7380aee7aa61ef9ddf",
                "bytes": 797
            },
            "DERIVATION.md": {
                "sha256": "e1709bbaf609acce015dbf376a321bc3b16718bddfbb92e979e2b9c2680c75b1",
                "git_blob_sha1": "1df89ab1d965d43149aa2f281c51988005781b78",
                "bytes": 1635
            }
        }
    },
    "research/checkpoints/f86-spatial-three-left-charge-20261224/source_manifest.json": {
        "manifest_sha256": "a4361009c1869cd5e0295241811c5fe743c663c379c9d3b4c8bf1480bf165e1c",
        "manifest_git_blob_sha1": "83e06de3a8b5cd2b4eba3ccea48833b5375729de",
        "source_commit": "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
        "documents": {
            "README.md": {
                "sha256": "7a38efe897b5193456ce65bf708cd800dc8bb2b04a685d3364cbd47e6ee83065",
                "git_blob_sha1": "fa644cd9283b1fa4a6cad6fb28f0a27e1a1ca452",
                "bytes": 781
            },
            "DERIVATION.md": {
                "sha256": "1b0163c4756fc0409a90931de6cb29fc6b7979913bf843292c9b018763d96786",
                "git_blob_sha1": "5b555cb145df78128b586bceff283b526a895369",
                "bytes": 1345
            }
        }
    },
    "research/checkpoints/f86-spatial-three-right-root-eight-20261224/source_manifest.json": {
        "manifest_sha256": "1478728bc20bb942fefe14c100d16693e64eff2b3b5bc65278369202063dec0a",
        "manifest_git_blob_sha1": "5759c6b83ccef48134852b1b9e1d0b38424574dd",
        "source_commit": "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
        "documents": {
            "README.md": {
                "sha256": "aa0d401eba624330a88e40e73a3923cec37c29b2ccab0086742ee5efedb2f2b5",
                "git_blob_sha1": "4c1e51557e9dc1b1c955a4bea56a760b920e0807",
                "bytes": 773
            },
            "GLUING_CHECK.md": {
                "sha256": "fabb8af921034930769703bae2c9e741b0429d29e7cade4a5f9be11e1ad1d41e",
                "git_blob_sha1": "7cbe3f8e27b51eb27b113c7ced8d6c4d4efb2e1f",
                "bytes": 928
            }
        }
    },
    "research/checkpoints/f86-spatial-three-right-root-sixteen-20261224/MANIFEST.json": {
        "manifest_sha256": "bf19512992ed9ddc077c837b4165b80c2709c966e942a303729451347cefcf55",
        "manifest_git_blob_sha1": "c0686d583f2c3116f4e42def012df21a80491f83",
        "source_commit": "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
        "documents": {
            "README.md": {
                "sha256": "ecb093a0bb9a76d9105254049843f514a43a29435e9b9351b15bb440a6d7663f",
                "git_blob_sha1": "cdea0d2989cd4a80a6b23ce6fa9017a73f8faaf1",
                "bytes": 1018
            }
        }
    },
    "research/checkpoints/f86-spatial-three-right24-interface-20261224/source_manifest.json": {
        "manifest_sha256": "6e36157a6d13703a77e09ab165efb39a18e8e5c11e89d2aba751c74d8db5dd45",
        "manifest_git_blob_sha1": "7e9416734139ba5462bbf65eb2e29bca9cd6baed",
        "source_commit": "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
        "documents": {
            "README.md": {
                "sha256": "943b45c7f90d4d0a89c21038c65fa86d66d7de96a9adc93c1bdf95dab0b66ec4",
                "git_blob_sha1": "3402e68237990027c49518c09acbf89ec3e2563f",
                "bytes": 713
            }
        }
    }
}


def inspect_historical_checkpoint_documents(name, value, check):
    """Keep immutable checkpoint prose hashes alongside corrected current docs."""
    binding = HISTORICAL_CHECKPOINT_DOCUMENTS.get(name)
    if binding is None:
        return None
    raw = (ROOT / name).read_bytes()
    blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    files = value.get("files") if isinstance(value, dict) else None
    documents = binding.get("documents")
    valid = (hashlib.sha256(raw).hexdigest() == binding.get("manifest_sha256")
             and blob == binding.get("manifest_git_blob_sha1")
             and json.loads(raw) == value
             and _digest(binding.get("source_commit"), 40)
             and isinstance(files, dict) and bool(files)
             and all(_safe_relative(path) and isinstance(row, dict)
                     and _digest(row.get("sha256"), 64)
                     and _nonnegative_integer(row.get("bytes"))
                     for path, row in files.items())
             and isinstance(documents, dict) and bool(documents)
             and set(documents) <= set(files)
             and all(_safe_relative(path) and path.endswith(".md")
                     and isinstance(row, dict)
                     and _digest(row.get("git_blob_sha1"), 40)
                     and row.get("sha256") == files[path]["sha256"]
                     and type(row.get("bytes")) is int
                     and row["bytes"] == files[path]["bytes"]
                     for path, row in documents.items()))
    if not valid:
        return {"path": name, "schema": "pinned historical checkpoint documentation",
                "status": "needs-schema-review",
                "errors": ["Pinned manifest or explicit document identities differ"],
                "compiler_acceptance_claimed": False}
    for path, row in files.items():
        document = documents.get(path)
        check(name, path, row["sha256"], row["bytes"],
              snapshot=binding["source_commit"] if document else None,
              expected_git_blob=document["git_blob_sha1"] if document else None,
              role="historical-checkpoint-document" if document else "file")
    return {"path": name, "schema": "pinned historical checkpoint documentation and current payloads",
            "status": "inspected", "historical_document_count": len(documents),
            "compiler_acceptance_claimed": False}


def inspect_pinned_historical_transport(name, value, records):
    """Validate every original output against an explicit immutable source."""
    binding = HISTORICAL_TRANSPORT_BINDINGS.get(name)
    if binding is None:
        return None
    errors = []
    raw = (ROOT / name).read_bytes()
    raw_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
    if (hashlib.sha256(raw).hexdigest() != binding["manifest_sha256"]
            or raw_blob != binding["manifest_git_blob_sha1"]
            or json.loads(raw) != value):
        errors.append("Pinned historical transport manifest identity differs")
    declared = None
    if isinstance(value, dict) and value.get("schema") == 1:
        if isinstance(value.get("files"), dict):
            declared = [dict(row, path=path) for path, row in value["files"].items()
                        if isinstance(row, dict)]
            if len(declared) != len(value["files"]):
                declared = None
        elif isinstance(value.get("entries"), list):
            declared = value["entries"]
    valid = (isinstance(declared, list) and bool(declared)
             and all(isinstance(row, dict) and _safe_relative(row.get("path"))
                     and _digest(row.get("sha256"), 64)
                     and _digest(row.get("git_blob_sha1"), 40)
                     and _nonnegative_integer(row.get("bytes"))
                     and ("blob" not in row or row["blob"] == row["git_blob_sha1"])
                     for row in declared)
             and len({row["path"] for row in declared}) == len(declared))
    retained = binding.get("retained_paths")
    if (not valid or not _digest(binding.get("output_commit"), 40)
            or not isinstance(retained, dict)
            or (valid and not set(retained) <= {row["path"] for row in declared})
            or any(not _safe_relative(path) or not _safe_relative(target)
                   for path, target in (retained.items() if isinstance(retained, dict) else []))):
        errors.append("Malformed pinned historical transport output identities")
    if errors:
        return {"path": name, "schema": "exact pinned historical transport",
                "status": "needs-schema-review", "errors": errors,
                "current_tree_identity_claimed": False, "compiler_acceptance_claimed": False}
    for item in declared:
        target = item["path"]
        row = {
            "manifest": name, "declared_path": target, "role": "historical-transport-output",
            "expected_sha256": item["sha256"], "expected_git_blob_sha1": item["git_blob_sha1"],
            "expected_bytes": item["bytes"], "resolved_path": "",
            "current_tree_identity_claimed": False, "compiler_acceptance_claimed": False,
        }
        body = None
        if target in retained:
            source = ROOT / retained[target]
            row["resolved_path"] = retained[target]
            if source.is_file() and not source.is_symlink():
                body = source.read_bytes()
            else:
                row.update(status="missing", detail="The exact named historical copy is unavailable.")
            accepted_status = "verified-historical-map"
        else:
            row.update(snapshot_commit=binding["output_commit"], snapshot_path=target)
            saved = subprocess.run(
                ["git", "show", binding["output_commit"] + ":" + target],
                cwd=ROOT, capture_output=True)
            if saved.returncode == 0:
                body = saved.stdout
            else:
                row.update(status="missing", detail=(
                    "The exact pinned historical output commit/path is unavailable; "
                    "fetch that revision before checking this historical delivery."))
            accepted_status = "verified-historical-git"
        if body is not None:
            row.update(bytes=len(body), actual_sha256=hashlib.sha256(body).hexdigest(),
                       actual_git_blob_sha1=hashlib.sha1(
                           b"blob " + str(len(body)).encode() + b"\0" + body).hexdigest())
            if (row["actual_sha256"] != item["sha256"]
                    or row["actual_git_blob_sha1"] != item["git_blob_sha1"]):
                row.update(status="digest-mismatch", detail="Historical output digest differs from the original delivery.")
            elif len(body) != item["bytes"]:
                row.update(status="size-mismatch", detail="Historical output byte count differs from the original delivery.")
            else:
                row.update(status=accepted_status, detail=(
                    "Exact original delivery bytes are retained; this historical transport check "
                    "does not assert today's output identity or compiler acceptance."))
        records.append(row)
    return {
        "path": name, "schema": "exact pinned historical transport",
        "status": "inspected-historical", "original_rows_checked": len(declared),
        "output_commit": binding["output_commit"], "retained_paths": retained,
        "current_tree_identity_claimed": False, "compiler_acceptance_claimed": False,
    }


def inspect_historical_lean_manifest(name, value):
    """Check a historical schema and receipt without asserting today's identity."""
    if not (name.startswith("docs/audit/history/") and name.endswith("_lean_input_manifest.json")):
        return None
    errors = []
    value = value if isinstance(value, dict) else {}
    identities = value.get("input_git_blob_sha1")
    valid_map = (isinstance(identities, dict) and bool(identities)
                 and all(_safe_relative(path) and path.startswith("lean/")
                         and ".lake" not in Path(path).parts
                         and (path.endswith((".lean", ".json", ".toml"))
                              or Path(path).name == "lean-toolchain")
                         and _digest(digest, 40) for path, digest in identities.items()))
    if not valid_map:
        errors.append("Invalid historical mathematical input map")
    elif (not _nonnegative_integer(value.get("input_count")) or value.get("input_count") != len(identities)
          or value.get("inputs_fingerprint_sha256") != hashlib.sha256(
              json.dumps(identities, sort_keys=True, separators=(",", ":")).encode()).hexdigest()):
        errors.append("Historical mathematical input count or fingerprint differs")
    receipt_name = name.removesuffix("_lean_input_manifest.json") + "_lean_ci_verification.json"
    try:
        receipt = json.loads((ROOT / receipt_name).read_text())
    except (OSError, ValueError):
        receipt = {}
    receipt = receipt if isinstance(receipt, dict) else {}
    if not (receipt.get("schema") == value.get("schema") == 1
            and _digest(value.get("verified_ci_commit"), 40)
            and _digest(value.get("baseline_commit"), 40)
            and _digest(value.get("baseline_lean_git_tree"), 40)
            and value.get("verified_ci_commit") == receipt.get("audited_commit")
            and value.get("baseline_commit") == receipt.get("organization_baseline_commit")
            and value.get("verified_ci_run") == receipt.get("ci", {}).get("run_id")
            and value.get("baseline_lean_git_tree") == receipt.get("identity", {}).get("lean_tree_at_organization_baseline")):
        errors.append("Historical receipt/source binding is absent or inconsistent")
    if valid_map and receipt.get("counts", {}).get("active_lean_modules") != sum(
            p.startswith("lean/P196/") and p.endswith(".lean") for p in identities):
        errors.append("Historical receipt module count differs from the retained map")
    return {"path": name, "schema": "retained historical Lean input identities",
            "status": "needs-schema-review" if errors else "parsed-historical",
            "input_count": len(identities) if isinstance(identities, dict) else 0,
            "historical_receipt": receipt_name, "errors": errors,
            "note": "Checks the retained map fingerprint and original receipt correspondence. "
                    "It does not compare historical inputs with today's source or assert current compilation."}


# Original nested collector identities retain explicit local/external scope.
ARCHIVE17_TRANSPORT_PATH = "docs/audit/collected/archive_continuation_51571092675/accepted-17-transport-manifest.json"
ARCHIVE17_TRANSPORT_SHA256 = "c9cbe1856b37844c0786bae15585e62dffb62417582d9fa42f727fec2295bf12"
ARCHIVE17_TRANSPORT_GIT_BLOB = "d85034ab12fdfd6d0ff5a655c82158ed72a90d27"
ARCHIVE17_HISTORY_PATH = "docs/audit/history/historical_archive_ci_f022_20261224.tar.gz"
ARCHIVE17_HISTORY_SHA256 = "4af8275aad2bf8cf5f3bc924c71e32a03f3b60fadf3f541a4b418734245a0179"
ARCHIVE17_STATUS_PATH = "docs/audit/archive_parallel_continuation.json"
ARCHIVE17_ACCEPTED10_PATH = "docs/audit/history/archive_parallel_continuation_accepted10_20261224.json"


def _transport_identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def archive17_status_bindings(ten, seventeen):
    """Bind the old status to its exact retained copy and the new active status."""
    def rows(value):
        entries = value.get("entries", [])
        if not isinstance(entries, list) or not entries or any(not isinstance(x, dict) for x in entries):
            raise ValueError("Archive transition entries are malformed")
        paths = [x.get("path") for x in entries]
        if any(not _safe_relative(x) for x in paths) or len(set(paths)) != len(paths):
            raise ValueError("Archive transition paths are unsafe or duplicated")
        return {x["path"]: x for x in entries}
    old, new = rows(ten), rows(seventeen)
    if ARCHIVE17_STATUS_PATH not in old or not {ARCHIVE17_STATUS_PATH, ARCHIVE17_ACCEPTED10_PATH} <= set(new):
        raise ValueError("Archive transition omits old status, retained history, or current status")
    previous, retained, current = old[ARCHIVE17_STATUS_PATH], new[ARCHIVE17_ACCEPTED10_PATH], new[ARCHIVE17_STATUS_PATH]
    for item in (previous, retained, current):
        if not (_digest(item.get("sha256"), 64) and _digest(item.get("git_blob_sha1"), 40)
                and _nonnegative_integer(item.get("bytes"))):
            raise ValueError("Archive transition identity is malformed")
    fields = ("sha256", "git_blob_sha1", "bytes")
    if any(previous[k] != retained[k] for k in fields):
        raise ValueError("Retained accepted10 status differs from its original transport row")
    guard = seventeen.get("status_update_guard", {})
    if (seventeen.get("mode") != "additive-evidence-and-guarded-status-update"
            or guard.get("path") != ARCHIVE17_STATUS_PATH
            or guard.get("expected_before_sha256") != previous["sha256"]
            or guard.get("expected_before_git_blob_sha1") != previous["git_blob_sha1"]):
        raise ValueError("Archive17 status-update guard differs from accepted10")
    if all(current[k] == previous[k] for k in fields):
        raise ValueError("Archive17 current status was not advanced")
    return {"previous": previous, "retained": retained, "current": current}


def inspect_archive17_transport(name, value, inventory, records):
    if name != ARCHIVE17_TRANSPORT_PATH:
        return None
    errors, external = [], []
    raw = (ROOT / name).read_bytes()
    manifest_id = _transport_identity(raw)
    if (manifest_id["sha256"] != ARCHIVE17_TRANSPORT_SHA256
            or manifest_id["git_blob_sha1"] != ARCHIVE17_TRANSPORT_GIT_BLOB):
        return {"path": name, "schema": "pinned archive17 transport",
                "status": "needs-schema-review", "errors": ["Original collector manifest bytes changed"],
                "verification_claimed": False}

    def require(condition, message):
        if not condition:
            raise ValueError(message)

    def valid_identity(item):
        return (isinstance(item, dict) and _nonnegative_integer(item.get("bytes"))
                and _digest(item.get("sha256"), 64) and _digest(item.get("git_blob_sha1"), 40))

    def identity_key(item):
        require(valid_identity(item), "Malformed transported identity")
        return item["sha256"], item["git_blob_sha1"], item["bytes"]

    def record_bytes(item, label, body, location):
        observed = _transport_identity(body)
        ok = all(observed[k] == item[k] for k in ("sha256", "git_blob_sha1", "bytes"))
        records.append({"manifest": name, "declared_path": label, "role": "archive-transport-byte-identity",
                        "resolved_path": location, "expected_sha256": item["sha256"],
                        "expected_git_blob_sha1": item["git_blob_sha1"], "expected_bytes": item["bytes"],
                        "actual_sha256": observed["sha256"], "actual_git_blob_sha1": observed["git_blob_sha1"],
                        "bytes": observed["bytes"], "status": "verified-archive-transport" if ok else "digest-mismatch"})
        require(ok, "Transported bytes differ: " + label)
        return body

    def local(item, label, path):
        identity_key(item)
        require(_safe_relative(path), "Unsafe transported path: " + str(path))
        p = ROOT / path
        require(p.is_file() and not p.is_symlink(), "Missing transported file: " + path)
        return record_bytes(item, label, p.read_bytes(), path)

    def external_identity(item, label, artifact=None):
        identity_key(item)
        if artifact is not None:
            require(item["sha256"] == artifact.get("sha256") and item["bytes"] == artifact.get("bytes"),
                    "External diagnostic blob differs from original artifact metadata: " + label)
        external.append({"declared_identity": dict(item), "role": label,
                         "git_blob_url": "https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/" + item["git_blob_sha1"],
                         "payload_bytes_rehashed_here": False, "verification_claimed": False})

    def artifact(item, label):
        require(isinstance(item, dict) and _nonnegative_integer(item.get("id")) and item["id"] > 0
                and _nonnegative_integer(item.get("run")) and item["run"] > 0
                and _digest(item.get("head"), 40) and _digest(item.get("sha256"), 64)
                and _nonnegative_integer(item.get("bytes")) and item["bytes"] > 0
                and isinstance(item.get("name"), str), "Malformed original artifact: " + label)

    def decoded(body, label):
        result = json.loads(body)
        require(isinstance(result, dict), "Expected JSON object: " + label)
        return result

    try:
        require(isinstance(value, dict) and value.get("schema") == 1
                and value.get("source_contract_commit") == "f0226331937874c910faa84d6bf48c4f426e94a3"
                and value.get("full_archive_accepted") is False and value.get("proofs_launched") is False,
                "Transport scope or full-archive claim differs")
        accepted, additive = value["accepted_packages"], value["additive_packages"]
        require(isinstance(accepted, list) and accepted == sorted(set(accepted))
                and all(re.fullmatch(r"K[78]C[0-9]{3}", p) for p in accepted)
                and isinstance(additive, dict) and set(additive) <= set(accepted)
                and len(accepted) - len(additive) == value["frozen_publication_accepted_count"],
                "Accepted/additive package partition differs")
        canonical = value["canonical_package_files"]
        core = {"archive-preparation.json", "receipt.json", "verification.json", "verification.log"}
        require(isinstance(canonical, dict) and set(canonical) == set(accepted)
                and all(isinstance(x, dict) and set(x) == core for x in canonical.values()),
                "Canonical package identity set differs")
        desired = {identity_key(meta) for group in canonical.values() for meta in group.values()}
        by_identity = {}
        for path in inventory:
            if not path.startswith("docs/audit/collected/") or Path(path).name not in core:
                continue
            p = ROOT / path
            if p.is_file() and not p.is_symlink():
                body = p.read_bytes()
                key = identity_key(_transport_identity(body))
                if key in desired:
                    by_identity.setdefault(key, (body, path))
        history_raw = (ROOT / ARCHIVE17_HISTORY_PATH).read_bytes()
        require(hashlib.sha256(history_raw).hexdigest() == ARCHIVE17_HISTORY_SHA256,
                "Frozen original archive evidence container changed")
        with tarfile.open(fileobj=io.BytesIO(history_raw), mode="r:gz") as package:
            for member in package.getmembers():
                if not member.isfile() or Path(member.name).name not in core:
                    continue
                stream = package.extractfile(member)
                require(stream is not None, "Unreadable historical evidence member")
                body = stream.read()
                key = identity_key(_transport_identity(body))
                if key in desired:
                    by_identity.setdefault(key, (body, ARCHIVE17_HISTORY_PATH + "!" + member.name))

        base = str(Path(name).parent)
        aggregate = decoded(local(value["aggregate_validation"], "aggregate",
                                  base + "/accepted-17-aggregate.json"), "aggregate")
        selection = decoded(local(value["receipt_selection"], "receipt-selection",
                                  base + "/accepted-17-receipt-selection.json"), "receipt-selection")
        validation = decoded((ROOT / (base + "/accepted-17-validation.json")).read_bytes(), "validation")
        require(aggregate.get("status") == "failed" and aggregate.get("verified_packages") == accepted
                and aggregate.get("verified_archive_modules") == value["verified_archive_modules"]
                and aggregate.get("verified_final_theorems") == value["verified_final_theorems"],
                "Partial aggregate scope differs")
        require(validation.get("full_archive_acceptance") is False
                and validation.get("proofs_rerun_by_this_review") is False
                and validation.get("accepted_packages") == accepted
                and validation.get("expected_incomplete_errors") == aggregate.get("errors")
                and validation.get("receipt_validation_errors") == []
                and validation.get("collector_manifest_git_blob_sha1") == manifest_id["git_blob_sha1"],
                "Collector validation differs from original partial aggregate")
        selected, candidates = selection.get("selected_receipts", {}), selection.get("retained_candidates", [])
        require(selection.get("source_contract_commit") == value["source_contract_commit"]
                and selection.get("canonical_aggregate_return_code") == 1
                and selection.get("complete_acceptance_requires_unchanged_aggregate_pass") is True
                and selection.get("original_history_edited") is False
                and set(selected) == set(accepted) and len(candidates) == len(accepted),
                "Original receipt selection scope differs")
        fingerprints = aggregate["package_input_fingerprints"]
        for p in accepted:
            matches = [x for x in candidates if x.get("package") == p and x.get("selected") is True]
            require(len(matches) == 1 and matches[0].get("path") == selected[p]
                    and matches[0].get("receipt_sha256") == canonical[p]["receipt.json"]["sha256"]
                    and matches[0].get("input_fingerprint") == fingerprints[p],
                    "Selected package identity differs: " + p)
            bodies = {}
            for leaf, meta in canonical[p].items():
                key = identity_key(meta)
                require(key in by_identity, "Canonical original bytes are unavailable: " + p + "/" + leaf)
                body, location = by_identity[key]
                bodies[leaf] = record_bytes(meta, p + "/" + leaf, body, location)
            receipt = decoded(bodies["receipt.json"], p)
            require(receipt.get("selected_packages") == [p] and receipt.get("input_fingerprint") == fingerprints[p]
                    and receipt.get("status") == "passed" and receipt.get("return_code") == 0
                    and receipt.get("completion_marker_found") is True
                    and receipt.get("validation_errors") == []
                    and receipt.get("verification_report_sha256") == canonical[p]["verification.json"]["sha256"]
                    and receipt.get("verification_log_sha256") == canonical[p]["verification.log"]["sha256"],
                    "Retained package receipt differs: " + p)

        for p, item in additive.items():
            folder = "docs/audit/collected/archive_" + p + "_serial_51571092675"
            sidecar = decoded((ROOT / (folder + "/validation.json")).read_bytes(), p + " sidecar")
            require(sidecar.get("package") == p and sidecar.get("input_fingerprint") == fingerprints[p]
                    and sidecar.get("complete_archive_acceptance") is False
                    and sidecar.get("compiler_invoked_by_this_review") is False
                    and sidecar.get("collector_manifest_git_blob_sha1") == manifest_id["git_blob_sha1"],
                    "Package sidecar scope differs: " + p)
            for kind in ("canonical", "diagnostic", "progress"):
                expected = item[kind + "_artifact"]
                artifact(expected, p + "/" + kind)
                require(sidecar.get(kind + "_artifact") == expected, "Sidecar artifact differs: " + p + "/" + kind)
            require(item.get("source_input_fingerprint") == fingerprints[p]
                    and item.get("progress_payload_independently_downloaded") is False
                    and sidecar.get("progress_payload_independently_downloaded") is False,
                    "External progress scope differs: " + p)
            for key, subdir in (("canonical_files", "canonical"), ("diagnostic_summary_files", "diagnostics")):
                require(isinstance(item.get(key), dict) and bool(item[key]), "Missing local file map: " + p)
                for leaf, meta in item[key].items():
                    require(_safe_relative(leaf) and "/" not in leaf, "Unsafe archive filename")
                    local(meta, p + "/" + subdir + "/" + leaf, folder + "/" + subdir + "/" + leaf)
            require(all(item["canonical_files"].get(leaf) == canonical[p][leaf] for leaf in core),
                    "Additive canonical files differ from selected receipts: " + p)
            external_identity(item["independent_full_diagnostic_artifact"], p + "/full-diagnostics",
                              item["diagnostic_artifact"])

        failure = value["failed_K8C004"]
        require(failure.get("status") == "failed; no acceptance inferred" and "K8C004" not in accepted,
                "Original K8C004 failure was promoted")
        artifact(failure["artifact"], "failed K8C004")
        for leaf, meta in failure["files"].items():
            require(_safe_relative(leaf) and "/" not in leaf, "Unsafe failed-attempt member")
            local(meta, "failed K8C004/" + leaf, "docs/audit/collected/archive_K8C004_original_51531667591/canonical/" + leaf)
        original = failure["original_branch_source"]
        identity_key(original)
        require(_safe_relative(original.get("member")), "Unsafe original archive source member")
        with zipfile.ZipFile(ROOT / "calculation/math_v7.zip") as package:
            record_bytes(original, "original K8C004 source", package.read(original["member"]),
                         "calculation/math_v7.zip!" + original["member"])
        artifact(value["aggregate_artifact"], "aggregate artifact")
        external_identity(value["source_selection"], "original source selection")
        external_identity(value["source_observed_jobs"], "original observed jobs")
        prior = value["preserved_prior_queue_action"]
        require(prior.get("original_monitor_later_failed_closed") is True, "Original queue failure was erased")
        artifact(prior["artifact"], "prior queue action")
        for leaf, meta in prior["files"].items():
            require(_safe_relative(leaf) and "/" not in leaf, "Unsafe remote queue filename")
            external_identity(meta, "prior queue action/" + leaf)
    except (KeyError, TypeError, ValueError, OSError, tarfile.TarError, zipfile.BadZipFile) as error:
        errors.append(str(error))
    return {"path": name, "schema": "pinned archive17 local bytes and explicit external transport identities",
            "status": "needs-schema-review" if errors else "inspected-archive-transport", "errors": errors,
            "external_identity_records": external, "verification_claimed": False,
            "remote_payloads_rehashed_here": False,
            "note": "Local and retained-TAR bytes are checked. External Git/artifact identities remain explicitly external; original canonical package acceptance and incomplete whole-archive aggregate retain their scopes."}


def inspect_transport_manifest(name, value, inventory, check):
    """Check transport entries as exact files, including old mutable status."""
    if not (isinstance(value, dict) and isinstance(value.get("entries"), list)):
        return None
    declared = value["entries"]
    valid = (bool(declared) and value.get("schema") == 1
             and all(isinstance(row, dict) and _safe_relative(row.get("path"))
                     and _digest(row.get("sha256"), 64)
                     and _digest(row.get("git_blob_sha1"), 40)
                     and _nonnegative_integer(row.get("bytes")) for row in declared)
             and len({row["path"] for row in declared}) == len(declared))
    if not valid:
        return {"path": name, "schema": "transport file identities",
                "status": "needs-schema-review", "errors": ["Malformed or duplicate transport entries"]}
    for row in declared:
        target = row["path"]
        retained = None
        guard = value.get("status_update_guard", {})
        # Only this explicit historical status-update contract can resolve
        # its mutable status target through an exact retained history copy.
        if (value.get("mode") == "additive-evidence-and-guarded-status-update"
                and isinstance(guard, dict)
                and guard.get("path") == target == "docs/audit/archive_parallel_continuation.json"):
            current = ROOT / target
            raw = current.read_bytes() if current.is_file() else b""
            if len(raw) != row["bytes"] or hashlib.sha256(raw).hexdigest() != row["sha256"]:
                for candidate in inventory:
                    if not (candidate.startswith("docs/audit/history/archive_parallel_continuation_")
                            and candidate.endswith(".json")):
                        continue
                    saved = (ROOT / candidate).read_bytes()
                    blob = hashlib.sha1(b"blob " + str(len(saved)).encode() + b"\0" + saved).hexdigest()
                    if (len(saved) == row["bytes"] and hashlib.sha256(saved).hexdigest() == row["sha256"]
                            and blob == row["git_blob_sha1"]):
                        retained = candidate
                        break
        check(name, retained or target, row["sha256"], row["bytes"],
              historical=target if retained else None, role="transported-file",
              expected_git_blob=row["git_blob_sha1"])
    return {"path": name, "schema": "transport byte lengths, SHA-256 and Git blob identities",
            "status": "inspected", "note": "Transport integrity only; no compiler acceptance implied."}


def inspect_progress_manifest(name, value):
    """Validate retained progress metadata without treating it as proof acceptance."""
    if not (isinstance(value, dict) and value.get("role") ==
            "partial-build-progress; not a theorem or verification receipt"):
        return None
    errors = []
    binding, entries, payload, provenance = (value.get(key) for key in
                                             ("binding", "cache_files", "payload", "provenance"))
    if not (value.get("schema") == 1 and isinstance(binding, dict)
            and all(_digest(binding.get(key), 64) for key in
                    ("archive_sha256", "canonical_runner_sha256", "input_fingerprint",
                     "preparation_sha256", "staged_registry_sha256"))
            and binding.get("source_contract_commit") == "f0226331937874c910faa84d6bf48c4f426e94a3"
            and isinstance(binding.get("toolchain"), str)
            and isinstance(binding.get("selected_packages"), list)
            and len(binding["selected_packages"]) == 1
            and re.fullmatch(r"K[78]C[0-9]{3}", str(binding["selected_packages"][0]))
            and isinstance(entries, list) and bool(entries)
            and all(isinstance(row, dict) and _safe_relative(row.get("path"))
                    and _digest(row.get("sha256"), 64) and _nonnegative_integer(row.get("bytes"))
                    and _nonnegative_integer(row.get("mtime_ns"))
                    and _nonnegative_integer(row.get("mode")) and row["mode"] <= 0o777
                    for row in entries)
            and len({row["path"] for row in entries}) == len(entries)
            and _nonnegative_integer(value.get("uncompressed_bytes"))
            and value.get("uncompressed_bytes") == sum(row["bytes"] for row in entries)
            and isinstance(payload, dict) and payload.get("path") == "lake-progress.tar.gz"
            and _digest(payload.get("sha256"), 64) and _nonnegative_integer(payload.get("bytes"))
            and isinstance(provenance, dict)
            and provenance.get("source_kind") == "current-canonical-attempt"
            and provenance.get("progress_bundle_claims_acceptance") is False):
        return {"path": name, "schema": "source-bound partial build progress",
                "status": "needs-schema-review", "errors": ["Malformed progress metadata"],
                "verification_claimed": False}
    folder = (ROOT / name).parent

    def read_object(path):
        try:
            obj = json.loads(path.read_text())
            return obj if isinstance(obj, dict) else {}
        except (OSError, ValueError):
            return {}

    prep_path = folder / "archive-preparation.json"
    prep = read_object(prep_path)
    prep_raw = prep_path.read_bytes() if prep_path.is_file() else b""
    if not (hashlib.sha256(prep_raw).hexdigest() == binding["preparation_sha256"]
            and prep.get("archive_sha256") == binding["archive_sha256"]
            and prep.get("archive_runner_sha256") == binding["canonical_runner_sha256"]
            and prep.get("input_fingerprint") == binding["input_fingerprint"]
            and prep.get("selected_packages") == binding["selected_packages"]
            and prep.get("toolchain") == binding["toolchain"]
            and prep.get("staged_configuration_sha256", {}).get("lean/registry.json") == binding["staged_registry_sha256"]):
        errors.append("Progress preparation binding differs")
    origin, capture, attempt = (provenance.get(key, {}) for key in ("origin", "capture", "canonical_attempt"))
    if not (isinstance(origin, dict) and isinstance(capture, dict) and isinstance(attempt, dict)
            and _nonnegative_integer(capture.get("run_id")) and capture["run_id"] > 0
            and _nonnegative_integer(capture.get("run_attempt")) and capture["run_attempt"] > 0
            and _digest(capture.get("head_sha"), 40)
            and capture.get("repository") == "taco-jpg/p196-algorithm"
            and isinstance(capture.get("ref"), str)
            and origin.get("run_id") == capture["run_id"]
            and origin.get("head_sha") == capture["head_sha"]
            and origin.get("cache_ref") == capture["ref"]
            and origin.get("cache_key") ==
                f"archive-v1-{binding['selected_packages'][0]}-{binding['input_fingerprint']}-"
                f"{capture['run_id']}-{capture['run_attempt']}-diagnostic"):
        errors.append("Progress origin/capture binding differs")
    receipt_path = folder / "origin-attempt-receipt.json"
    if not receipt_path.exists():
        receipt_path = folder / "receipt.json"
    receipt = read_object(receipt_path)
    receipt_raw = receipt_path.read_bytes() if receipt_path.is_file() else b""
    if not (isinstance(attempt, dict)
            and hashlib.sha256(receipt_raw).hexdigest() == attempt.get("receipt_sha256")
            and receipt.get("input_fingerprint") == binding["input_fingerprint"]
            and receipt.get("selected_packages") == binding["selected_packages"]
            and receipt.get("archive_sha256") == binding["archive_sha256"]
            and receipt.get("status") == attempt.get("status")
            and receipt.get("return_code") == attempt.get("return_code")
            and receipt.get("verification_report_sha256") == attempt.get("verification_report_sha256")):
        errors.append("Original attempt receipt binding differs")
    preservation_path = folder / "progress-preservation.json"
    if preservation_path.is_file():
        preservation = read_object(preservation_path)
        transport = preservation.get("transport_result", {})
        if preservation.get("verification_claimed") is not False:
            errors.append("Progress preservation claims verification")
    else:
        preservation_path = folder.parent / "transport-validation.json"
        transport = read_object(preservation_path)
    manifest_digest = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
    if preservation_path.name == "progress-preservation.json" and preservation.get("manifest_sha256", manifest_digest) != manifest_digest:
        errors.append("Progress preservation manifest digest differs")
    if not (isinstance(transport, dict) and transport.get("binding") == binding
            and transport.get("manifest_sha256") == manifest_digest
            and transport.get("cache_files") == len(entries)
            and transport.get("uncompressed_bytes") == value["uncompressed_bytes"]
            and transport.get("compiler_invoked") is False
            and transport.get("verification_claimed") is False
            and transport.get("status") in {"partial-progress-preserved", "partial-progress-restored"}
            and ("payload_sha256" not in transport or transport["payload_sha256"] == payload["sha256"])):
        errors.append("Progress transport summary differs")
    external_reference = None
    for parent in folder.parents:
        if not parent.is_relative_to(ROOT):
            break
        retained = read_object(parent / "validation.json")
        transport_record = retained.get("transports", {}).get("progress", {})
        progress_record = retained.get("progress_transport", {})
        if (isinstance(transport_record, dict) and isinstance(progress_record, dict)
                and transport_record.get("source_run") == capture.get("run_id")
                and transport_record.get("source_head") == capture.get("head_sha")
                and progress_record.get("manifest_sha256") == manifest_digest
                and progress_record.get("binding") == binding
                and _nonnegative_integer(transport_record.get("id")) and transport_record["id"] > 0
                and _digest(transport_record.get("sha256"), 64)):
            external_reference = {"record": (parent / "validation.json").relative_to(ROOT).as_posix(),
                                  "artifact_id": transport_record["id"], "artifact_sha256": transport_record["sha256"]}
            break
    if external_reference is None:
        status_path = ROOT / "docs/audit/archive_parallel_continuation.json"
        status = read_object(status_path)
        accepted = status.get("continuation_attempts", {}).get(str(capture.get("run_id")), {}).get("accepted_packages", {}).get(binding["selected_packages"][0], {})
        if (isinstance(accepted, dict) and accepted.get("input_fingerprint") == binding["input_fingerprint"]
                and accepted.get("progress_manifest_sha256") == manifest_digest
                and _nonnegative_integer(accepted.get("progress_artifact_id")) and accepted["progress_artifact_id"] > 0
                and _digest(accepted.get("progress_artifact_sha256"), 64)):
            external_reference = {"record": status_path.relative_to(ROOT).as_posix(),
                                  "artifact_id": accepted["progress_artifact_id"],
                                  "artifact_sha256": accepted["progress_artifact_sha256"]}
    if external_reference is not None:
        external_reference["url"] = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(external_reference["artifact_id"])
    payload_path = folder / payload["path"]
    payload_checked = payload_path.is_file()
    if not payload_checked and external_reference is None:
        errors.append("External progress payload has no matching retained artifact reference")
    if payload_checked:
        raw = payload_path.read_bytes()
        if len(raw) != payload["bytes"] or hashlib.sha256(raw).hexdigest() != payload["sha256"]:
            errors.append("Retained progress payload bytes differ")
    return {"path": name, "schema": "source-bound partial build progress",
            "status": "needs-schema-review" if errors else "inspected-progress-metadata",
            "errors": errors, "cache_file_count": len(entries),
            "preparation": prep_path.relative_to(ROOT).as_posix(),
            "origin_receipt": receipt_path.relative_to(ROOT).as_posix(),
            "transport_summary": preservation_path.relative_to(ROOT).as_posix(),
            "payload_sha256": payload["sha256"], "payload_bytes_checked": payload_checked,
            "external_payload_reference": external_reference,
            "payload_scope": "retained payload bytes" if payload_checked else
                "external progress payload; only retained metadata checked here",
            "cache_file_payloads_rehashed": False, "verification_claimed": False,
            "note": "Progress cannot establish theorem acceptance; the unchanged archive verifier owns that gate."}


def inspect_positive_sample_manifest(name, value, check):
    if not (isinstance(value, dict) and value.get("schema") ==
            "p196-canonical-positive-sample-provenance-publication-v1"):
        return None
    folder = ROOT / Path(name).parent
    def packet(filename):
        path = folder / filename
        try:
            result = json.loads(path.read_text()) if path.is_file() else {}
        except (OSError, ValueError):
            return {}
        return result if isinstance(result, dict) else {}
    project = "Actual196PositiveSampleProvenance"
    entries = value.get("modules", [])
    dependencies = value.get("canonical_dependencies", [])
    gate = packet("verification.json")
    recovery = packet("recovery/source_recovery.json")
    originals = recovery.get("recovered_sources", [])
    repairs = value.get("proof_repairs", [])
    def identity(entry):
        return (isinstance(entry, dict) and isinstance(entry.get("module"), str)
                and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", entry["module"])
                and entry.get("path") == "lean/" + entry["module"].replace(".", "/") + ".lean"
                and isinstance(entry.get("source_sha256"), str)
                and re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"])
                and isinstance(entry.get("git_blob"), str)
                and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"])
                and type(entry.get("bytes")) is int and entry["bytes"] >= 0)
    valid = (value.get("project") == project
             and isinstance(entries, list) and bool(entries)
             and isinstance(dependencies, list) and bool(dependencies)
             and value.get("source_count") == len(entries)
             and value.get("canonical_dependency_count") == len(dependencies)
             and all(identity(e) and isinstance(e.get("imports"), list)
                     and all(isinstance(m, str) and m.startswith("P196.") for m in e["imports"])
                     and isinstance(e.get("printed_endpoints"), list) and bool(e["printed_endpoints"])
                     and all(isinstance(p, str) and p for p in e["printed_endpoints"]) for e in entries)
             and all(identity(e) for e in dependencies)
             and value.get("registry_path") == "lean/registry.d/" + project + ".json"
             and isinstance(value.get("registry_sha256"), str)
             and re.fullmatch(r"[0-9a-f]{64}", value["registry_sha256"])
             and isinstance(value.get("registry_git_blob"), str)
             and re.fullmatch(r"[0-9a-f]{40}", value["registry_git_blob"])
             and isinstance(value.get("canonical_base"), str)
             and re.fullmatch(r"[0-9a-f]{40}", value["canonical_base"])
             and gate.get("status") == "passed"
             and all(gate.get("phases", {}).get(p, {}).get("status") == "passed"
                     for p in ("rules", "build", "kernel_replay", "axioms"))
             and isinstance(gate.get("source_commit"), str)
             and re.fullmatch(r"[0-9a-f]{40}", gate["source_commit"])
             and recovery.get("schema") == "p196-positive-five-offline-recovery-v1"
             and isinstance(originals, list) and len(originals) == len(entries)
             and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                     and isinstance(e.get("source_sha256"), str)
                     and re.fullmatch(r"[0-9a-f]{64}", e["source_sha256"])
                     and isinstance(e.get("git_blob"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"])
                     and type(e.get("bytes")) is int and e["bytes"] >= 0 for e in originals)
             and isinstance(repairs, list)
             and all(isinstance(e, dict) and isinstance(e.get("module"), str) for e in repairs))
    if valid:
        owned = {e["module"] for e in entries}
        pinned = {e["module"] for e in dependencies}
        endpoints = {p: e["module"] for e in entries for p in e["printed_endpoints"]}
        registry_path = ROOT / value["registry_path"]
        registry = json.loads(registry_path.read_text()).get(project, {}) if registry_path.is_file() else {}
        audit = gate.get("endpoint_audits", {}).get(project, {})
        observed = audit.get("observed_axioms", {})
        historical = {e["module"]: e for e in originals}
        by_repair = {e["module"]: e for e in repairs}
        valid = (len(owned) == len(entries) and len(pinned) == len(dependencies)
                 and not owned & pinned
                 and pinned == {m for e in entries for m in e["imports"]} - owned
                 and len(endpoints) == sum(len(e["printed_endpoints"]) for e in entries)
                 and value.get("audited_endpoint_count") == len(endpoints)
                 and set(observed) == set(endpoints) == set(audit.get("requested", []))
                 and all(isinstance(a, list) and set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                         for a in observed.values())
                 and set(gate.get("requested_build_modules", [])) >= owned
                 and set(registry.get("modules", [])) == owned
                 and registry.get("endpoint_modules") == endpoints
                 and len(registry.get("endpoints", [])) == len(endpoints)
                 and set(registry.get("endpoints", [])) == set(endpoints)
                 and set(historical) == owned and len(by_repair) == len(repairs)
                 and set(by_repair) <= owned
                 and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"]
                         for e in entries + dependencies))
        for entry in entries:
            old = historical[entry["module"]]
            repair = by_repair.get(entry["module"])
            if repair:
                valid = (valid and repair.get("before_sha256") == old.get("source_sha256")
                         and repair.get("before_git_blob") == old.get("git_blob")
                         and repair.get("after_sha256") == entry["source_sha256"]
                         and repair.get("after_git_blob") == entry["git_blob"]
                         and all(repair.get(k) is True for k in ("public_statements_unchanged",
                             "imports_unchanged", "literal_data_unchanged", "endpoint_names_unchanged")))
            else:
                valid = (valid and all(old.get(k) == entry[k]
                                      for k in ("source_sha256", "git_blob", "bytes")))
    if valid:
        for entry in entries + dependencies:
            check(name, entry["path"], entry["source_sha256"], entry["bytes"],
                  snapshot=gate["source_commit"], expected_git_blob=entry["git_blob"],
                  role="canonical-positive-source" if entry["module"] in owned else "canonical-dependency-comparison")
        check(name, value["registry_path"], value.get("registry_sha256"),
              expected_git_blob=value.get("registry_git_blob"), role="recorded-registry")
        retained = {
            "P196.FoldedDFAMonitor.ActualPositiveSamples.Soundness":
                "attempts/run51569160592/Soundness.original.txt",
            "P196.FoldedDFAMonitor.ActualPositiveSamples.Collection":
                "attempts/attempt_0003/Collection.before.lean.txt",
        }
        for module, repair in by_repair.items():
            old = historical[module]
            target = retained.get(module)
            if target is None:
                valid = False
                continue
            check(name, target, old.get("source_sha256"), old.get("bytes"),
                  historical="lean/" + module.replace(".", "/") + ".lean",
                  expected_git_blob=old.get("git_blob"), role="retained-pre-repair-source")
        generator = recovery.get("original_generator", {})
        digest = generator.get("sha256")
        valid = (valid and isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest))
                 and value.get("recovery", {}).get("original_generator_sha256") == digest
                 and recovery.get("canonical_base") == value.get("canonical_base")
                 and all(e.get("verified_at_commit") == value.get("canonical_base") for e in dependencies))
        if valid:
            check(name, "recovery/build_checkpoint_sources.py", digest, generator.get("bytes"),
                  role="retained-original-generator")
    return {"path": name,
            "schema": "positive-sample canonical sources, endpoint ownership, direct dependencies and pre-repair identities",
            "status": "inspected" if valid else "needs-schema-review",
            "errors": [] if valid else ["Positive sample source, dependency, registry, endpoint or retained repair history differs"]}


def run(verify_generated=False):
    raw = subprocess.check_output(["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard"], cwd=ROOT).decode().split("\0")
    deleted = set(subprocess.check_output(["git", "ls-files", "--deleted", "-z"], cwd=ROOT).decode().split("\0"))
    # The generated audit is an output, not another research manifest. Excluding
    # it explicitly keeps this gate valid after the audit itself is committed.
    own_output = "docs/audit/checkpoint_audit.json"
    inventory = sorted({p for p in raw if p and p not in deleted and p != own_output})
    paths = [p for p in inventory if p.lower().endswith(".json") and "manifest" in Path(p).name.lower()]
    rows = []
    manifests = []
    generated = []
    previous_path = DATA / "checkpoint_audit.json"
    previous = json.loads(previous_path.read_text()) if previous_path.exists() else {}

    # JSONL fixtures must remain machine-readable; a plain human summary on the
    # last line previously made two otherwise valid N21 traces fail parsing.
    structured_counts = Counter()
    structured_errors = []
    for name in inventory:
        extension = Path(name).suffix.lower()
        if extension not in {".json", ".jsonl"}:
            continue
        line_number = None
        try:
            with (ROOT / name).open(encoding="utf-8") as handle:
                if extension == ".json":
                    json.load(handle)
                else:
                    for line_number, line in enumerate(handle, 1):
                        if line.strip():
                            json.loads(line)
            structured_counts[extension] += 1
        except (ValueError, UnicodeError, OSError) as error:
            structured_errors.append({"path": name, "line": line_number, "error": str(error)})

    def check(manifest, target, expected=None, expected_bytes=None, historical=None, role="file", snapshot=None,
              expected_git_blob=None):
        source = ROOT / manifest
        candidate = source.parent / target
        if role == "transported-file" or target.startswith(("calculation/", "lean/", "reports/", "results/", "docs/", "tools/", "reproduction/")):
            candidate = ROOT / target
        row = {"manifest": manifest, "declared_path": historical or target, "role": role}
        if not candidate.is_file():
            row.update(status="missing", resolved_path=str(candidate.relative_to(ROOT)) if candidate.is_relative_to(ROOT) else "", detail="Declared result or retained source is absent.")
        else:
            raw = candidate.read_bytes()
            row.update(resolved_path=candidate.relative_to(ROOT).as_posix(), bytes=len(raw))
            if expected:
                digest = hashlib.sha256(raw).hexdigest()
                row.update(expected_sha256=expected, actual_sha256=digest)
            if expected_bytes is not None:
                row["expected_bytes"] = expected_bytes
            if expected_git_blob:
                row["expected_git_blob_sha1"] = expected_git_blob
                row["actual_git_blob_sha1"] = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
            if ((expected and row["actual_sha256"] != expected)
                    or (expected_git_blob and row["actual_git_blob_sha1"] != expected_git_blob)):
                row.update(status="digest-mismatch", detail="Original manifest preserved; current bytes differ.")
            elif expected_bytes is not None and len(raw) != expected_bytes:
                row.update(status="size-mismatch", detail="Original manifest preserved; current byte count differs.")
            else:
                row["status"] = "verified-historical-map" if historical else ("verified" if expected or expected_git_blob else "present")
            # A source-bound manifest records its verified revision. Later
            # helper additions must not rewrite that historical fingerprint
            # or silently turn it into a current-source receipt.
            if (row["status"] in {"digest-mismatch", "size-mismatch"}
                    and (expected or expected_git_blob) and isinstance(snapshot, str)
                    and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                snapshot_path = candidate.relative_to(ROOT).as_posix()
                saved = subprocess.run(["git", "show", snapshot + ":" + snapshot_path],
                                       cwd=ROOT, capture_output=True)
                if saved.returncode == 0:
                    saved_digest = hashlib.sha256(saved.stdout).hexdigest()
                    blob = hashlib.sha1(b"blob " + str(len(saved.stdout)).encode() + b"\0" + saved.stdout).hexdigest()
                    if ((not expected or saved_digest == expected)
                            and (not expected_git_blob or blob == expected_git_blob)
                            and (expected_bytes is None or len(saved.stdout) == expected_bytes)):
                        row.update(status="verified-historical-git", snapshot_commit=snapshot,
                                   snapshot_path=snapshot_path, snapshot_bytes=len(saved.stdout),
                                   snapshot_sha256=saved_digest, snapshot_git_blob_sha1=blob,
                                   detail="The pinned Git source matches the original manifest; the separately recorded current bytes differ. This validates historical identity, not current compilation.")
                else:
                    row["detail"] = ("Current bytes differ and the manifest's pinned Git source is unavailable. "
                                     "Fetch that exact source revision before checking this historical snapshot.")
        rows.append(row)

    for name in paths:
        value = json.loads((ROOT / name).read_text())
        strict_packet = isinstance(value, dict) and value.get("schema") in STRICT_PACKET_SCHEMAS
        if strict_packet and "files" in value:
            # Additive compatibility maps supplement the source/endpoint/history
            # contract below; they must never replace its named-schema checks.
            mapping = value["files"]
            valid_map = (isinstance(mapping, dict) and bool(mapping)
                         and all(isinstance(target, str) and isinstance(row, dict)
                                 and isinstance(row.get("sha256"), str)
                                 and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                                 and type(row.get("bytes")) is int and row["bytes"] >= 0
                                 for target, row in mapping.items()))
            if not valid_map:
                manifests.append({"path": name, "schema": "malformed additive compatibility map",
                                  "status": "needs-schema-review"})
                continue
            for target, row in mapping.items():
                check(name, target, row["sha256"], row["bytes"], role="additive-compatibility-map")
        extra = (inspect_pinned_historical_transport(name, value, rows)
                 or inspect_historical_checkpoint_documents(name, value, check)
                 or inspect_historical_lean_manifest(name, value)
                 or inspect_progress_manifest(name, value)
                 or inspect_positive_sample_manifest(name, value, check)
                 or inspect_archive17_transport(name, value, inventory, rows)
                 or inspect_transport_manifest(name, value, inventory, check))
        if extra is not None:
            manifests.append(extra)
            continue
        if name == "lean/lake-manifest.json":
            manifests.append({"path": name, "schema": "Lake dependency configuration", "status": "parsed", "note": "No research-file hashes; Lean build audit owns dependency validation."})
            continue
        if name == "docs/audit/lean_input_manifest.json":
            identities = value.get("input_git_blob_sha1", {})
            valid = (isinstance(identities, dict) and value.get("input_count") == len(identities)
                     and all(isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{40}", digest)
                             for digest in identities.values())
                     and (ROOT / "tools/check_lean_evidence.py").is_file())
            manifests.append({"path": name, "schema": "historical Lean input Git-blob identities",
                              "status": "parsed-delegated" if valid else "needs-schema-review",
                              "input_count": len(identities), "validator": "tools/check_lean_evidence.py",
                              "note": "Exact mathematical input identity is checked by the maintained Lean evidence gate; this checkpoint gate validates the schema without duplicating that whole-tree check or claiming a new build."})
            continue
        if name == GENERATED_MANIFEST:
            entry = {"manifest": name, "status": "generated-not-rerun", "keys": sorted(value), "command": "python3 calculation/decimal_frontier/lattice_kinks/agent3_threecell_boolean/verify.py", "note": "These are hashes of deterministic generated JSON objects, not missing committed files."}
            inputs = {str((Path(name).parent / f).as_posix()): hashlib.sha256((ROOT / Path(name).parent / f).read_bytes()).hexdigest() for f in ("verify.py", "model.py", "lat2.txt", "counterexample.json", "manifest.json")}
            entry["input_sha256"] = inputs
            if verify_generated:
                proc = subprocess.run(["python3", str(ROOT / "calculation/decimal_frontier/lattice_kinks/agent3_threecell_boolean/verify.py")], cwd=ROOT, capture_output=True, text=True, timeout=180)
                entry.update(status="verified" if proc.returncode == 0 else "failed", exit_code=proc.returncode, output=proc.stdout + proc.stderr)
            else:
                old = next((x for x in previous.get("generated_objects", []) if x.get("manifest") == name), {})
                if old.get("status") in {"verified", "verified-cached"} and old.get("input_sha256") == inputs:
                    entry.update(status="verified-cached", exit_code=old["exit_code"], output=old["output"], note="Earlier successful deterministic check reused only because every source/data/manifest SHA-256 still matches; this is not a fresh rerun.")
            generated.append(entry)
            manifests.append({"path": name, "schema": "generated witness hashes", "status": entry["status"]})
            continue
        if isinstance(value, list) and all(isinstance(row, dict) and "sha256" in row for row in value):
            for row in value:
                old = row.get("frozen", row.get("source", ""))
                check(name, Path(old).name, row["sha256"], row.get("bytes"), old)
            schema = "historical absolute frozen paths"
        elif isinstance(value, dict) and isinstance(value.get("files"), dict) and not strict_packet:
            for target, row in value["files"].items():
                check(name, target, row.get("sha256"), row.get("bytes"))
            schema = "relative file hash map"
        elif name == "research/checkpoints/494839-w20-paired-ends/MANIFEST.json":
            # Preserve the pre-verification manifest. The frozen Lean text was
            # published with .txt to avoid creating a second active module;
            # the README may acquire a current-status banner after that snapshot.
            source_manifest = ROOT / "reports/research/W20PairedEndSupport/source_manifest.json"
            source_record = json.loads(source_manifest.read_text()) if source_manifest.is_file() else {}
            snapshot = source_record.get("source_commit", "")
            expected_names = {"INDEPENDENT_SOURCE_REVIEW.json", "P196/W20ScalarT240/PairedEndSupport.lean",
                              "README.md", "cost_from_existing_tables.json"}
            declared = value.get("files", [])
            if (isinstance(declared, list) and len(declared) == len(expected_names)
                    and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                            and isinstance(row.get("sha256"), str)
                            and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                            and isinstance(row.get("bytes"), int) for row in declared)
                    and {row["path"] for row in declared} == expected_names
                    and isinstance(snapshot, str) and re.fullmatch(r"[0-9a-f]{40}", snapshot)):
                for row in declared:
                    original = row["path"]
                    retained = original + ".txt" if original.endswith(".lean") else original
                    check(name, retained, row["sha256"], row["bytes"],
                          historical=original if retained != original else None,
                          snapshot=snapshot if original == "README.md" else None)
                schema = "frozen paired-end source and historical document identities"
            else:
                schema = "unsupported"
        elif isinstance(value, dict) and isinstance(value.get("files"), list):
            for row in value["files"]:
                check(name, row["path"], row.get("sha256"), row.get("bytes"))
            schema = "repository file hash list"
        elif (isinstance(value, dict) and isinstance(value.get("source_files"), dict)
              and value["source_files"]
              and all(isinstance(row, dict) and isinstance(row.get("sha256"), str)
                      and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                      for row in value["source_files"].values())):
            for target, row in value["source_files"].items():
                check(name, target, row["sha256"], row.get("bytes"), role="source",
                      snapshot=value.get("source_commit"))
            schema = "source file identity map"
        elif (isinstance(value, dict) and isinstance(value.get("sources"), dict)
              and value["sources"]
              and all(isinstance(row, dict) and isinstance(row.get("path"), str)
                      and isinstance(row.get("sha256"), str)
                      and re.fullmatch(r"[0-9a-f]{64}", row["sha256"])
                      for row in value["sources"].values())):
            for label, row in value["sources"].items():
                check(name, row["path"], row["sha256"], row.get("bytes"), role="named-source:" + label,
                      snapshot=value.get("verified_source_commit"))
            schema = "named source identity map"
        elif isinstance(value, dict) and value.get("schema") == "p196-publication16-packet-v1":
            # This intake packet records Git blob IDs rather than SHA-256 file
            # identities. Cross-check both against the named canonical receipt;
            # neither the packet nor this integrity check is a new Lean build.
            modules = value.get("modules")
            gate_name = value.get("canonical_gate_report", "")
            if not isinstance(gate_name, str):
                gate_name = ""
            gate_path = ROOT / Path(name).parent / gate_name
            gate = (json.loads(gate_path.read_text())
                    if isinstance(gate_name, str) and Path(gate_name).name == gate_name
                    and gate_path.is_file() else {})
            if not isinstance(gate, dict):
                gate = {}
            valid_modules = (isinstance(modules, list) and bool(modules)
                             and all(isinstance(m, dict)
                                     and isinstance(m.get("module"), str)
                                     and re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+", m["module"])
                                     and isinstance(m.get("git_blob"), str)
                                     and re.fullmatch(r"[0-9a-f]{40}", m["git_blob"])
                                     and isinstance(m.get("endpoints"), list) and m["endpoints"]
                                     and all(isinstance(e, str) and e for e in m["endpoints"])
                                     for m in modules))
            endpoints = [e for m in modules for e in m["endpoints"]] if valid_modules else []
            hashes = gate.get("source_modules_sha256", {})
            if not isinstance(hashes, dict):
                hashes = {}
            audits = gate.get("endpoint_audits", {})
            observed = {e for project in (audits.values() if isinstance(audits, dict) else [])
                        if isinstance(project, dict) and isinstance(project.get("observed_axioms"), dict)
                        for e in project["observed_axioms"]}
            groups = value.get("groups", {})
            valid_groups = (isinstance(groups, dict) and bool(groups)
                            and all(isinstance(g, dict)
                                    and isinstance(g.get("modules"), int)
                                    and isinstance(g.get("endpoints"), int)
                                    for g in groups.values()))
            valid = (valid_modules and valid_groups
                     and value.get("source_count") == len(modules) == len({m["module"] for m in modules})
                     and value.get("audited_endpoint_count") == len(endpoints) == len(set(endpoints))
                     and sum(g["modules"] for g in groups.values()) == len(modules)
                     and sum(g["endpoints"] for g in groups.values()) == len(endpoints)
                     and set(endpoints) <= observed
                     and isinstance(gate.get("source_commit"), str)
                     and re.fullmatch(r"[0-9a-f]{40}", gate["source_commit"])
                     and all(isinstance(hashes.get(m["module"]), str)
                             and re.fullmatch(r"[0-9a-f]{64}", hashes[m["module"]]) for m in modules))
            if valid:
                for module in modules:
                    check(name, "lean/" + module["module"].replace(".", "/") + ".lean",
                          hashes[module["module"]], role="intake-source",
                          snapshot=gate["source_commit"], expected_git_blob=module["git_blob"])
                check(name, gate_name, role="canonical-gate-record")
                schema = "intake Git blobs, source hashes and endpoint correspondence"
            else:
                schema = "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-labelled21-query-source-manifest-v1",
                "p196-labelled21-query-assignments-publication-v1"}:
            parent = ROOT / Path(name).parent
            historical = parent.name == "source_history"
            folder = parent.parent if historical else parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            publication, intake, gate = (packet("publication_manifest.json"),
                                        packet("source_manifest.json"), packet("verification.json"))
            old_publication = packet("source_history/attempt_0001_publication_manifest.json")
            old_intake = packet("source_history/attempt_0001_source_manifest.json")
            failure = packet("source_history/attempt_0001_failure.json")
            recovery = packet("source_recovery.json")
            entries, old_entries = publication.get("modules", []), old_publication.get("modules", [])
            dependencies = publication.get("canonical_dependencies", [])
            project = "Actual196TwentyOneQueryAssignments"
            def identity(entry, path_required=False):
                return (isinstance(entry, dict) and isinstance(entry.get("module"), str)
                        and (not path_required or entry.get("path")
                             == "lean/" + entry["module"].replace(".", "/") + ".lean")
                        and isinstance(entry.get("source_sha256"), str)
                        and re.fullmatch(r"[0-9a-f]{64}", entry["source_sha256"])
                        and isinstance(entry.get("git_blob"), str)
                        and re.fullmatch(r"[0-9a-f]{40}", entry["git_blob"]))
            valid = (publication.get("schema") == old_publication.get("schema")
                     == "p196-labelled21-query-assignments-publication-v1"
                     and intake.get("schema") == old_intake.get("schema") == "p196-labelled21-query-source-manifest-v1"
                     and publication.get("project") == old_publication.get("project") == project
                     and isinstance(entries, list) and bool(entries)
                     and intake.get("modules") == entries and old_intake.get("modules") == old_entries
                     and isinstance(old_entries, list) and len(old_entries) == len(entries)
                     and all(identity(e, True) and isinstance(e.get("endpoints"), list)
                             and all(isinstance(p, str) for p in e["endpoints"]) for e in entries + old_entries)
                     and isinstance(dependencies, list) and bool(dependencies)
                     and all(identity(e) for e in dependencies)
                     and old_publication.get("canonical_dependencies") == dependencies
                     and publication.get("source_count") == old_publication.get("source_count") == len(entries)
                     and publication.get("registry_path") == old_publication.get("registry_path")
                     == "lean/registry.d/" + project + ".json"
                     and isinstance(publication.get("registry_sha256"), str)
                     and re.fullmatch(r"[0-9a-f]{64}", publication["registry_sha256"])
                     and old_publication.get("registry_sha256") == publication["registry_sha256"]
                     and gate.get("status") == "passed"
                     and all(gate.get("phases", {}).get(p, {}).get("status") == "passed"
                             for p in ("rules", "build", "kernel_replay", "axioms"))
                     and (not historical or Path(name).name in {
                         "attempt_0001_publication_manifest.json", "attempt_0001_source_manifest.json"}))
            if valid:
                owned = {e["module"] for e in entries}
                old = {e["module"]: e for e in old_entries}
                endpoints = {p: e["module"] for e in entries for p in e["endpoints"]}
                pins = {e["module"]: e["source_sha256"] for e in dependencies}
                registry_path = ROOT / publication["registry_path"]
                registry = json.loads(registry_path.read_text()).get(project, {}) if registry_path.is_file() else {}
                audit = gate.get("endpoint_audits", {}).get(project, {})
                observed = audit.get("observed_axioms", {})
                repair = publication.get("proof_repair", {})
                repaired = "P196.FoldedDFAMonitor.TwentyOneStateLowerBound.QueryAssignments"
                recovered = recovery.get("sources", [])
                valid = (len(owned) == len(entries) == len(old) and set(old) == owned
                         and repaired in owned and len(pins) == len(dependencies)
                         and intake.get("direct_dependency_source_pin") == old_intake.get("direct_dependency_source_pin") == pins
                         and not owned & set(pins)
                         and len(endpoints) == sum(len(e["endpoints"]) for e in entries)
                         and publication.get("audited_endpoint_count") == old_publication.get("audited_endpoint_count") == len(endpoints)
                         and set(observed) == set(endpoints) == set(audit.get("requested", []))
                         and all(isinstance(a, list) and set(a) <= {"propext", "Classical.choice", "Quot.sound"}
                                 for a in observed.values())
                         and registry.get("endpoint_modules") == endpoints
                         and set(registry.get("modules", [])) == owned
                         and len(registry.get("endpoints", [])) == len(endpoints)
                         and set(registry.get("endpoints", [])) == set(endpoints)
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"]
                                 for e in entries + dependencies)
                         and all(old[e["module"]]["endpoints"] == e["endpoints"] for e in entries)
                         and repair == intake.get("proof_repair")
                         and repair.get("statement_change") is False
                         and repair.get("failed_run") == failure.get("run_id")
                         and failure.get("failure_module") == repaired and failure.get("full_gate") == "FAIL"
                         and failure.get("main_published") is False
                         and isinstance(recovered, list) and len(recovered) == len(old)
                         and all(isinstance(e, dict) for e in recovered)
                         and {e.get("module") for e in recovered} == owned
                         and all(isinstance(e, dict) and e.get("module") in old
                                 and e.get("sha256") == old[e["module"]]["source_sha256"]
                                 and e.get("git_blob") == old[e["module"]]["git_blob"] for e in recovered))
                for entry in entries:
                    prior = old[entry["module"]]
                    if entry["module"] == repaired:
                        valid = (valid and repair.get("before_sha256") == prior["source_sha256"]
                                 and repair.get("after_sha256") == entry["source_sha256"])
                    else:
                        valid = valid and entry == prior
            if valid:
                selected = old_entries if historical else entries
                for entry in selected:
                    target, original_path, role = entry["path"], None, "canonical-query-source"
                    if historical and entry["module"] == repaired:
                        target = (folder / "source_history/QueryAssignments_a538_oom.lean.txt").relative_to(ROOT).as_posix()
                        original_path, role = entry["path"], "retained-failed-source"
                    check(name, target, entry["source_sha256"], expected_git_blob=entry["git_blob"],
                          historical=original_path, role=role)
                for dependency in dependencies:
                    check(name, "lean/" + dependency["module"].replace(".", "/") + ".lean",
                          dependency["source_sha256"], expected_git_blob=dependency["git_blob"],
                          role="canonical-dependency-comparison")
                check(name, publication["registry_path"], publication["registry_sha256"], role="recorded-registry")
                namespace = recovery.get("namespace_repair", {})
                digest = namespace.get("old_sha256")
                valid = (isinstance(digest, str) and bool(re.fullmatch(r"[0-9a-f]{64}", digest))
                         and namespace.get("new_sha256") == old[repaired]["source_sha256"])
                if valid:
                    check(name, (folder / "source_history/QueryAssignments_before_namespace_fix.lean.txt").relative_to(ROOT).as_posix(),
                          digest, historical="pre-namespace-fix QueryAssignments.lean", role="retained-pre-repair-source")
            schema = (("historical failed query intake and retained source identities" if historical else
                       "canonical query assignments, dependency pins and endpoint correspondence")
                      if valid else "unsupported")

        elif isinstance(value, dict) and value.get("schema") in {
                "p196-universal-state-canonical-intake-v1",
                "p196-universal-state-constraint-publication-v1"}:
            folder = ROOT / Path(name).parent
            def packet(filename):
                path = folder / filename
                return json.loads(path.read_text()) if path.is_file() else {}
            intake, publication, gate = (packet("source_manifest.json"),
                                        packet("publication_manifest.json"), packet("verification.json"))
            entries = publication.get("modules", [])
            sources = intake.get("sources", [])
            dependencies = intake.get("direct_dependency_source_pin", {})
            valid = (intake.get("schema") == "p196-universal-state-canonical-intake-v1"
                     and publication.get("schema") == "p196-universal-state-constraint-publication-v1"
                     and publication.get("project") == "Actual196UniversalStateConstraint"
                     and gate.get("status") == "passed"
                     and isinstance(entries, list) and bool(entries)
                     and isinstance(sources, list) and len(sources) == len(entries)
                     and publication.get("source_count") == intake.get("source_count") == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                         and isinstance(e.get("source_sha256"), str)
                         and re.fullmatch(r"[0-9a-f]{64}", e["source_sha256"])
                         and isinstance(e.get("git_blob"), str) and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"])
                         and isinstance(e.get("endpoints"), list)
                         and all(isinstance(endpoint, str) for endpoint in e["endpoints"]) for e in entries)
                     and all(isinstance(e, dict) and isinstance(e.get("path"), str)
                         and isinstance(e.get("sha256"), str)
                         and isinstance(e.get("imports"), list)
                         and all(isinstance(module, str) for module in e["imports"]) for e in sources)
                     and isinstance(dependencies, dict) and bool(dependencies)
                     and all(isinstance(module, str) and isinstance(digest, str)
                         and re.fullmatch(r"[0-9a-f]{64}", digest) for module, digest in dependencies.items()))
            if valid:
                paths = {"lean/" + e["module"].replace(".", "/") + ".lean": e["source_sha256"] for e in entries}
                endpoints = [endpoint for e in entries for endpoint in e["endpoints"]]
                observed = gate.get("endpoint_audits", {}).get("Actual196UniversalStateConstraint", {}).get("observed_axioms", {})
                valid = (len(paths) == len(entries)
                         and paths == {e["path"]: e["sha256"] for e in sources}
                         and len(endpoints) == len(set(endpoints))
                         and publication.get("audited_endpoint_count") == intake.get("endpoint_count") == len(endpoints)
                         and set(endpoints) == set(observed)
                         and set(dependencies) == {module for e in sources for module in e["imports"]}
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e["source_sha256"] for e in entries)
                         and all(gate.get("source_modules_sha256", {}).get(module) == digest for module, digest in dependencies.items())
                         and intake.get("registry_path") == "lean/registry.d/Actual196UniversalStateConstraint.json")
            if valid:
                for entry in entries:
                    check(name, "lean/" + entry["module"].replace(".", "/") + ".lean", entry["source_sha256"],
                          snapshot=gate.get("source_commit"), expected_git_blob=entry["git_blob"], role="canonical-intake-source")
                for module, digest in dependencies.items():
                    check(name, "lean/" + module.replace(".", "/") + ".lean", digest,
                          snapshot=gate.get("source_commit"), role="canonical-dependency-comparison")
                check(name, intake["registry_path"], role="recorded-registry")
            schema = "universal-state source, publication, dependency and endpoint correspondence" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") == "p196-compact21-negative-sources-v1":
            entries = value.get("sources", [])
            source_path = ROOT / Path(name).parent / "source_manifest.json"
            intake = json.loads(source_path.read_text()) if source_path.is_file() else {}
            current = {entry["path"]: entry for entry in intake.get("sources", [])}
            mapping = value.get("endpoint_modules", {})
            valid = (isinstance(entries, list) and bool(entries)
                     and isinstance(mapping, dict)
                     and all(isinstance(e, dict) and isinstance(e.get("path"), str)
                         and e["path"].startswith("research/lean/P196/FoldedDFAMonitor/TwentyOneStateLowerBound/")
                         and isinstance(e.get("sha256"), str) and re.fullmatch(r"[0-9a-f]{64}", e["sha256"])
                         and isinstance(e.get("bytes"), int) and e["bytes"] >= 0 for e in entries)
                     and len({e["path"] for e in entries}) == len(entries))
            if valid:
                for entry in entries:
                    target = entry["path"].removeprefix("research/")
                    canonical = current.get(target, {})
                    module = target.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
                    endpoints = mapping.get(module)
                    valid = (valid and canonical.get("module") == module
                             and entry["sha256"] in {canonical.get("source_sha256"), canonical.get("recovered_source_sha256")}
                             and isinstance(endpoints, list) and bool(endpoints)
                             and set(endpoints) <= set(canonical.get("endpoints", [])))
                    check(name, target, entry["sha256"], entry["bytes"], historical=entry["path"],
                          snapshot=COMPACT21_RECOVERY_SOURCE, role="original-negative-source")
                check(name, "certificate.json", value["certificate_sha256"], role="frozen-input")
                check(name, "reproduction/actual196_twenty_one_recovery_41ada/generate_negative_sources.py",
                      value["generator_sha256"], snapshot=COMPACT21_RECOVERY_SOURCE,
                      role="original-negative-generator")
            schema = "historical generated negatives and exact pre-repair source identities" if valid else "unsupported"
        elif isinstance(value, dict) and value.get("schema") in {
                "p196-generic20-canonical-publication-v1", "p196-canonical-generic20-intake-v1",
                "p196-canonical-boolean-certificate-publication-v1",
                "p196-canonical-boolean-certificate-intake-v1",
                "p196-native-samples-canonical-source-manifest-v1",
                "p196-compact21-recovered-sources-v1",
                "p196-source-publication-manifest-v1"}:
            boolean = value["schema"].startswith("p196-canonical-boolean-certificate-")
            native = value["schema"] in {"p196-native-samples-canonical-source-manifest-v1",
                                         "p196-source-publication-manifest-v1"}
            compact21 = (value["schema"] == "p196-compact21-recovered-sources-v1"
                         or value.get("project") == "Actual196TwentyOneStateLowerBound")
            repaired = boolean or native or compact21
            publication = (value["schema"].endswith("-publication-v1")
                           or value["schema"] == "p196-source-publication-manifest-v1")
            entries = value.get("modules" if publication else "sources", [])
            count = value.get("source_count" if publication else "module_count")
            sha_key = "source_sha256" if publication or repaired else "staged_source_sha256"
            gate_path = ROOT / Path(name).parent / "verification.json"
            gate = json.loads(gate_path.read_text()) if gate_path.is_file() else {}
            valid = (isinstance(entries, list) and bool(entries) and count == len(entries)
                     and all(isinstance(e, dict) and isinstance(e.get("module"), str)
                             and e.get("path") == "lean/" + e["module"].replace(".", "/") + ".lean"
                             and isinstance(e.get(sha_key), str)
                             and re.fullmatch(r"[0-9a-f]{64}", e[sha_key]) for e in entries)
                     and len({e["module"] for e in entries}) == count
                     and (not (publication or repaired) or all(isinstance(e.get("git_blob"), str)
                          and re.fullmatch(r"[0-9a-f]{40}", e["git_blob"]) for e in entries)))
            if repaired and valid:
                valid = (gate.get("status") == "passed"
                         and all(gate.get("source_modules_sha256", {}).get(e["module"]) == e[sha_key]
                                 for e in entries)
                         and (publication or all(isinstance(e.get("endpoints"), list)
                              and all(isinstance(endpoint, str) for endpoint in e["endpoints"])
                              for e in entries)))
            if not valid:
                schema = "unsupported"
            else:
                for entry in entries:
                    check(name, entry["path"], entry[sha_key], entry.get("source_bytes"), role="canonical-intake-source",
                          snapshot=gate.get("source_commit"), expected_git_blob=entry.get("git_blob"))
                    if repaired and not publication:
                        if entry.get("local_verification_receipt"):
                            check(name, entry["local_verification_receipt"], entry["local_verification_receipt_sha256"],
                                  role="retained-local-receipt")
                    elif not publication:
                        check(name, entry["staged_receipt"], entry["local_receipt_sha256"],
                              historical=entry["local_receipt"], role="historical-local-receipt")
                        receipt_path = ROOT / entry["staged_receipt"]
                        receipt = json.loads(receipt_path.read_text()) if receipt_path.is_file() else {}
                        source_path = ROOT / entry["path"]
                        raw = source_path.read_bytes() if source_path.is_file() else b""
                        delta = value.get("only_source_delta", {})
                        changed = entry["module"] == delta.get("module")
                        if changed:
                            old, new = delta["old_import"].encode(), delta["new_import"].encode()
                            lines = raw.splitlines(keepends=True)
                            occurrences = sum(line.rstrip(b"\r\n") == new for line in lines)
                            original = b"".join(old + line[len(new):] if line.rstrip(b"\r\n") == new else line
                                                for line in lines)
                        else:
                            occurrences, original = 1, raw
                        original_digest = hashlib.sha256(original).hexdigest()
                        consistent = (occurrences == 1 and bool(raw)
                                      and original_digest == entry["original_verified_source_sha256"]
                                      and receipt.get("module") == entry["module"]
                                      and receipt.get("source_sha256") == entry["original_verified_source_sha256"]
                                      and receipt.get("compiled_olean_sha256") == entry["original_verified_object_sha256"]
                                      and entry.get("source_changed") is changed
                                      and entry.get("proof_bytes_changed") is False)
                        rows.append({"manifest": name, "declared_path": entry["path"],
                                     "resolved_path": entry["path"], "role": "original-import-identity",
                                     "status": "verified-import-port" if consistent else "digest-mismatch",
                                     "expected_original_sha256": entry["original_verified_source_sha256"],
                                     "recovered_original_sha256": original_digest,
                                     "detail": "Checks the original receipt identity and the declared import-only port in memory. No missing source/object is written or new build claimed."})
                if publication:
                    check(name, "source_manifest.json", value["source_manifest_sha256"] if repaired
                          else value["original_staging_manifest_sha256"], role="original-intake-manifest")
                    intake_path = ROOT / Path(name).parent / "source_manifest.json"
                    intake = json.loads(intake_path.read_text()) if intake_path.is_file() else {}
                    same_sources = (not repaired or {(e["module"], e[sha_key], e.get("git_blob")) for e in entries}
                                    == {(e["module"], e["source_sha256"], e.get("git_blob"))
                                        for e in intake.get("sources", [])})
                    publication_valid = (same_sources and value.get("audited_endpoint_count") == intake.get("endpoint_count"))
                    if native or compact21:
                        pins_digest = value.get("existing_dependency_pins_sha256")
                        publication_valid = (publication_valid and value.get("project") == (
                                                 "Actual196TwentyOneStateLowerBound" if compact21 else "Actual196NativeSamples")
                                             and isinstance(pins_digest, str)
                                             and bool(re.fullmatch(r"[0-9a-f]{64}", pins_digest)))
                        if publication_valid:
                            check(name, "canonical_dependency_pins.json", pins_digest,
                                  role="canonical-dependency-manifest")
                    schema = ("canonical module hashes and original intake manifest"
                              if publication_valid else "unsupported")
                else:
                    expected_endpoints = {endpoint: e["module"] for e in entries
                                          for endpoint in e["endpoints" if repaired else "audited_endpoints"]}
                    observed = {e for project in gate.get("endpoint_audits", {}).values()
                                for e in project.get("observed_axioms", {})}
                    scope_valid = ((compact21 or expected_endpoints == value.get("endpoint_modules"))
                                   and value.get("endpoint_count") == len(expected_endpoints)
                                   and set(expected_endpoints) <= observed)
                    comparison_path = ROOT / Path(name).parent / "canonical_source_comparison.json"
                    comparison = json.loads(comparison_path.read_text()) if comparison_path.is_file() else {}
                    for dependency in comparison.get("sources", []):
                        check(name, dependency["canonical_path"], dependency["source_sha256"], dependency["bytes"],
                              snapshot=comparison.get("main_commit"), expected_git_blob=dependency["canonical_blob"],
                              role="canonical-dependency-comparison")
                    if native or compact21:
                        if compact21:
                            check(name, "certificate.json", value["certificate_sha256"], role="frozen-input")
                        pins_path = ROOT / Path(name).parent / "canonical_dependency_pins.json"
                        pins = json.loads(pins_path.read_text()) if pins_path.is_file() else {}
                        dependencies = pins.get("existing_certificate_closure", [])
                        direct = pins.get("direct_imports", [])
                        pins_valid = ((compact21 or pins.get("schema") == "p196-native-samples-existing-canonical-dependencies-v1")
                                      and isinstance(dependencies, list) and bool(dependencies)
                                      and all(isinstance(d, dict) and isinstance(d.get("module"), str)
                                          and d.get("path") == "lean/" + d["module"].replace(".", "/") + ".lean"
                                          and isinstance(d.get("source_sha256"), str)
                                          and re.fullmatch(r"[0-9a-f]{64}", d["source_sha256"])
                                          and isinstance(d.get("git_blob"), str)
                                          and re.fullmatch(r"[0-9a-f]{40}", d["git_blob"]) for d in dependencies)
                                      and isinstance(direct, list) and (compact21 or bool(direct))
                                      and all(isinstance(module, str) for module in direct))
                        if pins_valid:
                            names = {d["module"] for d in dependencies}
                            pins_valid = len(names) == len(dependencies) and set(direct) <= names
                            for dependency in dependencies:
                                check(name, dependency["path"], dependency["source_sha256"],
                                      snapshot=pins.get("known_verified_source_commit"),
                                      expected_git_blob=dependency["git_blob"], role="canonical-dependency-comparison")
                        scope_valid = (scope_valid and pins_valid
                                       and len(expected_endpoints) == sum(len(e["endpoints"]) for e in entries))
                        schema = ("canonical compact21 sources, endpoints and pinned dependencies" if compact21 else
                                  "canonical native-sample sources, endpoints and pinned dependencies") if scope_valid else "unsupported"
                    elif boolean:
                        comparison_path = ROOT / Path(name).parent / "canonical_dependency_equivalence.json"
                        comparison = json.loads(comparison_path.read_text()) if comparison_path.is_file() else {}
                        dependencies = value.get("canonical_dependencies", [])
                        scope_valid = (scope_valid and dependencies == comparison.get("dependencies")
                                       and len(expected_endpoints) == sum(len(e["endpoints"]) for e in entries))
                        for dependency in dependencies:
                            check(name, dependency["canonical_path"], dependency["canonical_source_sha256"],
                                  snapshot=dependency.get("canonical_ref"),
                                  expected_git_blob=dependency["canonical_git_blob"], role="canonical-dependency-comparison")
                        schema = "canonical repaired sources, endpoints and dependency identities" if scope_valid else "unsupported"
                    else:
                        schema = "canonical import port and retained original receipts" if scope_valid else "unsupported"
        elif name == "reports/research/W20Joint44/precompile-manifest.json":
            # The original generator used scratch names. Retain that manifest
            # and validate the exact emitted source and frozen input now kept
            # in the published package; no generation or compilation occurs.
            check(name, "lean/P196/W20ScalarT240/Row239JointCertificate.lean",
                  value["source_sha256"], historical=value["source"], role="generated-source")
            check(name, "input-row239.json", value["input_sha256"],
                  historical="row239-certificate.json", role="frozen-input")
            schema = "historical precompile source and frozen input"
        elif name == "research/checkpoints/494839-w20-reset-reuse/manifest.json":
            targets = {
                "P196/EvenPeriodAffineReset/Core.lean": "Core.lean.txt",
                "P196/W20ScalarT240/PhaseCharge.lean": "PhaseCharge.lean.txt",
                "PhaseCharge.original.lean": "../494839-w20-charge/PhaseCharge.lean.txt",
            }
            declared = {key for key, digest in value.items()
                        if isinstance(digest, str) and re.fullmatch(r"[0-9a-f]{64}", digest)}
            if declared == set(targets):
                for target, retained in targets.items():
                    check(name, retained, value[target], historical=target, role="retained-draft-source")
                schema = "historical reset replacement and original source identities"
            else:
                schema = "unsupported"
        elif name == "research/checkpoints/494839-w20-support/manifest.json":
            check(name, "ChargeSupport.lean.txt", value["source_sha256"], role="retained-draft-source")
            check(name, "Paths.lean.txt", value["paths_source_sha256"], role="retained-established-dependency")
            check(name, value["phase_charge_source"], role="current-dependency-path")
            schema = "historical row-support source and established dependency"
        elif name == "reports/research/W20ScalarT240PhaseMass/isolated-manifest.json":
            # Original names are ZIP members; the final key is a fingerprint
            # of a separate dependency archive. Preserve the source manifest.
            review = json.loads((ROOT / Path(name).parent / "source-review.json").read_text())
            snapshot = review.get("original_commit", "")
            if (not re.fullmatch(r"[0-9a-f]{40}", snapshot)
                    or not all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
                               for v in value.values())):
                schema = "unsupported"
            else:
                prefix = "research/checkpoints/4363-w20-t240/receipts/"
                archive_path = prefix + "phase-mass-verified.zip"
                saved = subprocess.run(["git", "show", snapshot + ":" + archive_path], cwd=ROOT, capture_output=True)
                archive = None
                if saved.returncode == 0:
                    try:
                        archive = zipfile.ZipFile(io.BytesIO(saved.stdout))
                    except zipfile.BadZipFile:
                        pass
                declared = {k: v for k, v in value.items() if k != "base_closure_archive_sha256"}
                declared["phase-mass-manifest.json"] = hashlib.sha256((ROOT / name).read_bytes()).hexdigest()
                for target, expected in declared.items():
                    row = {"manifest": name, "declared_path": target, "role": "historical-archive-member",
                           "snapshot_commit": snapshot, "snapshot_path": archive_path, "archive_member": target,
                           "expected_sha256": expected, "resolved_path": ""}
                    if archive is None or target not in archive.namelist():
                        row.update(status="missing", detail="Fetch the pinned original commit; its declared historical ZIP member must be present.")
                    else:
                        payload = archive.read(target)
                        digest = hashlib.sha256(payload).hexdigest()
                        row.update(bytes=len(payload), actual_sha256=digest,
                                   archive_sha256=hashlib.sha256(saved.stdout).hexdigest(),
                                   status="verified-historical-archive" if digest == expected else "digest-mismatch",
                                   detail="Exact member read from a pinned Git archive; historical byte identity is not a current build receipt.")
                    rows.append(row)
                if archive is not None:
                    archive.close()
                dependency_path = prefix + "mass-verified-closure.zip"
                dependency = subprocess.run(["git", "show", snapshot + ":" + dependency_path], cwd=ROOT, capture_output=True)
                expected = value["base_closure_archive_sha256"]
                digest = hashlib.sha256(dependency.stdout).hexdigest()
                rows.append({"manifest": name, "declared_path": "base_closure_archive_sha256",
                             "role": "historical-dependency-archive", "snapshot_commit": snapshot,
                             "snapshot_path": dependency_path, "resolved_path": "",
                             "expected_sha256": expected, "actual_sha256": digest,
                             "bytes": len(dependency.stdout),
                             "status": "missing" if dependency.returncode else ("verified-historical-git" if digest == expected else "digest-mismatch"),
                             "detail": "Dependency fingerprint checked against its exact pinned Git archive; no code is executed."})
                for original, retained in {"PhaseMass.lean": "OriginalPhaseMass.lean.txt",
                                           "phase-mass-verification.json": "isolated-verification.json",
                                           "phase-mass-export.json": "phase-mass-export.json"}.items():
                    check(name, retained, value[original], role="retained-isolated-copy")
                schema = "pinned historical archive members and dependency fingerprint"
        elif isinstance(value, dict) and value and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v) for v in value.values()):
            for target, digest in value.items():
                check(name, target, digest)
            schema = "relative digest map"
        elif isinstance(value, dict) and isinstance(value.get("runs"), list):
            for row in value["runs"]:
                if "source" in row:
                    check(name, row["source"], row.get("source_sha256"), role="source")
                for key in ("file", "results"):
                    if key in row:
                        check(name, row[key], role="recorded-result")
                        if key == "results" and "results_key" in row and rows[-1]["status"] == "present":
                            retained = json.loads((ROOT / rows[-1]["resolved_path"]).read_text())
                            rows[-1]["json_key"] = row["results_key"]
                            rows[-1]["role"] = "recorded-result-member"
                            if row["results_key"] not in retained:
                                rows[-1].update(status="missing", detail="Consolidated result file exists, but the declared member is absent.")
            for target in value.get("prior_art", []):
                check(name, target, role="prior-art")
            schema = "run provenance and result paths"
        else:
            schema = "unsupported"
        manifests.append({"path": name, "schema": schema, "status": "inspected" if schema != "unsupported" else "needs-schema-review"})

    # Cross-check the recent checkpoint's stated model totals against its lane
    # summaries. These arithmetic checks preserve the distinct search predicates.
    checkpoint = ROOT / "calculation/new_structures/X07RenewalSearch20261221/checkpoint.json"
    summary_checks = []
    if checkpoint.exists():
        value = json.loads(checkpoint.read_text())
        a = value["lane_summaries"]["research_synthesis"]
        b = value["lane_summaries"]["research_ancestry"]
        total = value["overall_synthesis_summary"]
        tests = {
            "models": (a["decimal_cases"] + b["constructive_cases"], total["models"]),
            "scoped_unsat": (a["unsat_scoped_cases"] + b["outcomes"]["UNSAT"], total["narrow_unsat"]),
            "unknown_timeouts": (a["unknown_timeout_cases"] + b["outcomes"]["UNKNOWN"], total["unknown_timeouts"]),
        }
        for key, (actual, recorded) in tests.items():
            summary_checks.append({"checkpoint": checkpoint.relative_to(ROOT).as_posix(), "field": key, "sum_of_lanes": actual, "recorded": recorded, "status": "consistent" if actual == recorded else "inconsistent"})

    failures = sum(row["status"] in {"missing", "digest-mismatch", "size-mismatch"} for row in rows)
    # A stale or absent generated-object receipt is not a passing manifest.
    # Require its existing deterministic checker to be run explicitly instead
    # of allowing changed inputs to inherit a green checkpoint gate.
    failures += sum(row["status"] in {"needs-schema-review", "failed", "generated-not-rerun"} for row in manifests)
    failures += sum(row["status"] == "inconsistent" for row in summary_checks)
    failures += len(structured_errors)
    return {"schema_version": 1, "scope": "All tracked and nonignored JSON research manifests, retained source/result paths and declared file hashes; generated-object hashes separately identified. All JSON and JSONL data also receive a syntax check, excluding this generated audit itself.", "manifest_count": len(manifests), "file_record_count": len(rows), "status_counts": dict(sorted(Counter(row["status"] for row in rows).items())), "failure_count": failures, "manifests": manifests, "records": rows, "generated_objects": generated, "summary_checks": summary_checks, "structured_data": {"parsed_file_counts": dict(sorted(structured_counts.items())), "errors": structured_errors}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--verify-generated", action="store_true")
    args = parser.parse_args()
    result = run(args.verify_generated)
    if args.write:
        DATA.mkdir(parents=True, exist_ok=True)
        (DATA / "checkpoint_audit.json").write_text(json.dumps(result, indent=2) + "\n")
        buffer = io.StringIO()
        writer = csv.DictWriter(buffer, ["manifest", "declared_path", "resolved_path", "sha256", "status"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in result["records"]:
            if row["status"] == "verified-historical-map":
                writer.writerow({"manifest": row["manifest"], "declared_path": row["declared_path"], "resolved_path": row["resolved_path"], "sha256": row["actual_sha256"], "status": row["status"]})
            elif (row["status"] == "verified-historical-git"
                  and row.get("role") == "historical-checkpoint-document"):
                writer.writerow({"manifest": row["manifest"], "declared_path": row["declared_path"],
                                 "resolved_path": "git:" + row["snapshot_commit"] + ":" + row["snapshot_path"],
                                 "sha256": row["snapshot_sha256"], "status": row["status"]})
        (DATA / "frozen_source_map.tsv").write_text(buffer.getvalue())
    print(f"Manifests: {result['manifest_count']}; file records: {result['file_record_count']}; failures: {result['failure_count']}")
    print(json.dumps(result["status_counts"], sort_keys=True))
    print("Structured data: " + json.dumps(result["structured_data"]["parsed_file_counts"], sort_keys=True))
    for row in result["structured_data"]["errors"]:
        print(f"{row['path']}:{row['line'] or ''}: structured-data parse error: {row['error']}")
    for row in result["manifests"]:
        if row["status"] == "generated-not-rerun":
            print(f"{row['path']}: generated-object receipt is absent or stale; rerun with --write --verify-generated")
        elif row["status"] == "needs-schema-review":
            print(f"{row['path']}: manifest schema or declared source/endpoint correspondence requires review")
    for row in result["records"]:
        if row["status"] in {"missing", "digest-mismatch", "size-mismatch"}:
            print(f"{row['manifest']}: {row['status']}: {row['declared_path']}")
    return 1 if result["failure_count"] else 0


if __name__ == "__main__":
    raise SystemExit(main())
