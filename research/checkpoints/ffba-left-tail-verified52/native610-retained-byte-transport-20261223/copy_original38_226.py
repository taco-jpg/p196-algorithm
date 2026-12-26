#!/usr/bin/env python3
"""Copy 226 existing accepted pairs from the pinned original38 artifact.

Data custody only. No Lean, checker, old intake, acceptance validator, workflow
activation, source reconstruction, or accepted-source compilation is invoked.
The historical downloader is imported unchanged; only download_artifact is used.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import importlib.util
import json
import os
import re
import stat
import sys

sys.dont_write_bytecode = True
import urllib.error
import zipfile

BLOCK = 1024 * 1024
ARTIFACT_ID = 17868812239
ARTIFACT_BYTES = 200608910
ARTIFACT_SHA = "8e2657ed0dc78e2faa7cdc772889ed962d2eacfbdf8ea6abc88e14022a366c96"
CORE_SHA = "cb4a3c8a4a5c2dbd546eeb034987becb81f1e43ea4124024dcfd643a6690e72a"
REQUIRED_SHA = "dc8a8da4bfe0dd783a7499f3e6493ebfb1beb0c8ed6f356525442e61aa001151"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
INDEX_SHA = "352045ae74ab8a8f10180b05e131d4edba9a9e0681b680fe7d8ab524330fbf2f"
SPEC_SHA = "0aab6e1f4b5cae0d512c2def94350f7e373bf33b269dde1e839ac83a477f50fe"
MAX_MEMBER = 64 * 1024 * 1024
MAX_TOTAL = 512 * 1024 * 1024


def require(test, message):
    if not test:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode("utf-8")


def file_sha(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(BLOCK), b""):
            h.update(block)
    return h.hexdigest()


def canonical_local(value, exists=True):
    require(isinstance(value, str) and os.path.isabs(value) and
            os.path.normpath(value) == value, "Local path must be absolute and canonical")
    path = Path(value)
    require(path.anchor == "/", "Local path must use one POSIX root")
    for part in (path, *path.parents):
        require(not part.is_symlink(), "Symlink local path")
    if exists:
        require(path.exists(), "Input is absent")
    return path


def member_name(name):
    require(isinstance(name, str) and name and "\x00" not in name and
            "\\" not in name, "Invalid archive member name")
    body = name[:-1] if name.endswith("/") else name
    path = PurePosixPath(body)
    require(body and not path.is_absolute() and str(path) == body and
            all(p not in ("", ".", "..") for p in path.parts),
            "Noncanonical archive member name")
    return path


def read_pinned_json(path, expected):
    data = path.read_bytes()
    require(sha(data) == expected, "Pinned metadata differs: " + path.name)
    return json.loads(data)


def safe_error(error):
    result = {"type": type(error).__name__}
    if isinstance(error, urllib.error.HTTPError):
        result["http_status"] = error.code
    elif isinstance(error, ValueError):
        result["detail"] = str(error)
    elif isinstance(error, OSError):
        result["errno"] = error.errno
    # Network exception strings and tracebacks can contain private redirect URLs.
    return result


def verify_inputs(packet):
    spec = read_pinned_json(packet / "copy226_spec.json", SPEC_SHA)
    core = read_pinned_json(packet / "core607.json", CORE_SHA)
    required = read_pinned_json(packet / "required_accepted_pairs.json", REQUIRED_SHA)
    index = read_pinned_json(packet / "accepted514_source_object_index.json", INDEX_SHA)
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(spec["schema"] == "p196-original38-copy226-spec/v1", "Spec schema")
    require(core["accepted_count"] == len(core["pairs"]) == 607, "Core cardinality")
    require(index["accepted_count"] == len(index["pairs"]) == 514, "Index cardinality")
    require(required["pair_count"] == len(required["pairs"]) == 245, "Required count")
    artifact = index["artifact"]
    require((artifact["id"], artifact["size_in_bytes"], artifact["sha256"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, ARTIFACT_SHA), "Original artifact identity")
    require(artifact["workflow_run"]["id"] == 51837672214 and
            artifact["workflow_run"]["head_sha"] ==
            "216911619d10d33b2dd52375322bb3625fb5a84c", "Original run/head identity")
    authority = {r["module"]: r for r in core["pairs"]}
    indexed = {r["module"]: r for r in index["pairs"]}
    require(len(authority) == 607 and len(indexed) == 514, "Duplicate authority module")
    selected = [r for r in required["pairs"] if r["accepted_append_order"] <= 514]
    require(len(selected) == spec["pair_count"] == 226, "Baseline selection count")
    require(spec["pairs"] == selected, "Exact baseline selection differs")
    emitted = set()
    for row in selected:
        module = row["module"]
        require(module in authority and module in indexed and module not in emitted,
                "Unexpected selected module")
        for key in ("source_sha256", "object_sha256", "imports"):
            require(row[key] == authority[module][key], "Accepted tuple mismatch")
        for dependency in row["imports"]:
            if dependency.startswith("P196."):
                require(dependency in emitted, "Baseline dependency order differs")
        emitted.add(module)
        for kind, ext in (("source", ".lean"), ("object", ".olean")):
            info = indexed[module][kind]
            rel = module.replace(".", "/") + ext
            require(row[kind + "_relative"] == rel, "Module path mismatch")
            require(info["member"] == "new_proof_gate/lean/" + rel, "Original member path")
            require(info["sha256"] == row[kind + "_sha256"], "Member digest mismatch")
            require(0 <= info["bytes"] <= MAX_MEMBER, "Member size cap")
            member_name(info["member"])
    return selected, indexed, helper


def copy226(packet, work):
    receipt = {
        "schema": "p196-original38-byte-copy-receipt/v1",
        "status": "IN_PROGRESS",
        "accepted_catalog_unchanged": 607,
        "artifact_id": ARTIFACT_ID,
        "artifact_run_id": 51837672214,
        "artifact_head": "216911619d10d33b2dd52375322bb3625fb5a84c",
        "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES,
        "core607_sha256": CORE_SHA,
        "required_pairs_sha256": REQUIRED_SHA,
        "accepted514_index_sha256": INDEX_SHA,
        "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "old_intake_calls": 0,
        "acceptance_assessments": 0, "accepted_replays": 0,
        "original_evidence_mutations": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "partial_download_policy": "Historical helper deletes an incomplete download; completed ZIP and selected files plus the failure receipt remain.",
        "original38_gate_completion_reclaimed": False,
        "new_acceptance_claim": False,
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    selected_rows = []
    try:
        selected, indexed, helper = verify_inputs(packet)
        token = os.environ.get("P196_GITHUB_TOKEN", "")
        require(token, "P196_GITHUB_TOKEN is absent")
        download = work / "P196_Completion38_Original_51837672214.zip"
        require(not download.exists() and not download.with_suffix(".download").exists(),
                "Download destination is not fresh")
        module_spec = importlib.util.spec_from_file_location(
            "p196_existing_artifact_downloader", helper)
        module = importlib.util.module_from_spec(module_spec)
        module_spec.loader.exec_module(module)
        receipt["download_attempts"] = 1
        status = module.download_artifact(
            "taco-jpg/p196-algorithm",
            {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA},
            download, token)
        require(status == "DOWNLOADED_EXACT_ZIP", "Unexpected fresh-copy status")
        receipt["download_status"] = status
        receipt["actual_zip_sha256"] = file_sha(download)
        require(download.stat().st_size == ARTIFACT_BYTES and
                receipt["actual_zip_sha256"] == ARTIFACT_SHA, "Fresh copy digest/size")
        total = 0
        with zipfile.ZipFile(download) as archive:
            infos = archive.infolist()
            require(len(infos) <= 10000, "Archive member count cap")
            names = {}
            expanded = 0
            for info in infos:
                member_name(info.filename)
                require(info.filename not in names, "Duplicate original archive member")
                names[info.filename] = info
                expanded += info.file_size
            require(expanded <= 2 * 1024 * 1024 * 1024, "Archive expanded-byte cap")
            for row in selected:
                original = indexed[row["module"]]
                pair_receipt = {"module": row["module"], "imports": row["imports"]}
                for kind in ("source", "object"):
                    expected = original[kind]
                    require(expected["member"] in names, "Pinned original member absent")
                    info = names[expected["member"]]
                    require(not info.is_dir() and not (info.flag_bits & 1),
                            "Selected member is a directory or encrypted")
                    mode = info.external_attr >> 16
                    require(stat.S_IFMT(mode) in (0, stat.S_IFREG),
                            "Selected member is not regular")
                    require(info.file_size == expected["bytes"] and
                            info.CRC == expected["crc32"], "Original member size/CRC differs")
                    require(info.file_size <= MAX_MEMBER, "Selected member cap")
                    rel = row[kind + "_relative"]
                    destination = work / "lean" / rel
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    h = hashlib.sha256()
                    size = 0
                    with archive.open(info, "r") as source, destination.open("xb") as out:
                        for block in iter(lambda: source.read(BLOCK), b""):
                            size += len(block)
                            total += len(block)
                            require(size <= expected["bytes"] and total <= MAX_TOTAL,
                                    "Selected byte cap exceeded")
                            h.update(block)
                            out.write(block)
                    require(size == expected["bytes"] and h.hexdigest() == expected["sha256"],
                            "Selected accepted bytes differ")
                    destination.chmod(0o444)
                    require(file_sha(destination) == expected["sha256"], "Written bytes differ")
                    pair_receipt[kind] = {
                        "member": info.filename, "relative": rel, "bytes": size,
                        "crc32": info.CRC, "sha256": h.hexdigest(), "mode": "0444"}
                selected_rows.append(pair_receipt)
                receipt["copied_pairs"] = len(selected_rows)
                receipt["selected_bytes"] = total
        require(len(selected_rows) == 226, "Incomplete selected copy")
        require(file_sha(download) == ARTIFACT_SHA, "Copied ZIP changed")
        members_bytes = encoded(selected_rows)
        (work / "selected226_members.json").write_bytes(members_bytes)
        receipt.update({
            "status": "PASS_BYTE_COPY_226_ONLY",
            "selected226_manifest_sha256": sha(members_bytes),
            "copied_source_files": 226, "copied_object_files": 226,
            "missing_post514_pairs": 19,
            "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy_receipt.json").write_bytes(encoded(receipt))
        print(json.dumps(receipt, sort_keys=True), flush=True)
    return return_code


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--work", required=True)
    args = parser.parse_args()
    packet = canonical_local(str(Path(__file__).absolute().parent))
    work = canonical_local(args.work, exists=False)
    require(not work.exists() and work.parent.is_dir(), "Work directory must be fresh")
    require(work != packet and packet not in work.parents and work not in packet.parents,
            "Work and input packet must be disjoint")
    work.mkdir(mode=0o700)
    return copy226(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
