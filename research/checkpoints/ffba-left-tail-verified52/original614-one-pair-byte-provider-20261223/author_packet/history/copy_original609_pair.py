#!/usr/bin/env python3
"""Restore one exact already-accepted original609 source/object pair.

Byte custody only. The pinned whole artifact is downloaded once; only the
uniquely identified original-work source/object members are read. No original
log, compiler, checker, proof intake or acceptance validator is invoked.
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
ARTIFACT_ID = 17907561266
ARTIFACT_BYTES = 905577393
ARTIFACT_SHA = "25508724832c3c78509360e1c8dfaf1a364bcb2ba041ebae155be586b8600c20"
CORE_SHA = "ede0911ecb003507b62ee6627c3d29216ddc7d3d0d6c121e70ef7adadd76c7bf"
SPEC_SHA = "55e00d9a2e0a27d26b44171f1cbbc99a41382a4ff67262a52e09c0ae21bb1746"
ACCEPTANCE_SHA = "0e282925a7c7a4702fabdb0c75a36cb1184a838e2df5d10e906f10ff0fdc8d2c"
RESULT_SHA = "66c6f50cb66b0e213d1ef6888da8742f854ba9d35447980f5cfffcc29e22d13f"
ARTIFACT_METADATA_SHA = "2eeedf638918e651957bc168965a9d203d8e84ea15e8daafd937481fdeb32262"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
MODULE = "P196.UniformCapLeftTailDynamics.RootEightPhaseFortyEightNineExclusionRaw"
MAX_MEMBER = 64 * 1024 * 1024
MAX_TOTAL = 465139
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"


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
    spec = read_pinned_json(packet / "copy609_spec.json", SPEC_SHA)
    core = read_pinned_json(packet / "core614.json", CORE_SHA)
    acceptance = read_pinned_json(packet / "original_acceptance.json", ACCEPTANCE_SHA)
    original = read_pinned_json(packet / "original_native_result.json", RESULT_SHA)
    artifact = read_pinned_json(packet / "retained_artifact_metadata.json",
                                ARTIFACT_METADATA_SHA)
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(spec["schema"] == "p196-original609-one-pair-byte-provider-spec/v1",
            "Spec schema")
    require(core["accepted_count"] == len(core["pairs"]) == 614,
            "Bound authority cardinality")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 614 and spec["pair"]["ordinal"] == 609,
            "Duplicate authority or selected ordinal")
    row = spec["pair"]
    require(row["module"] == MODULE and core["pairs"][608]["module"] == MODULE,
            "Selected module differs")
    for key in ("module", "source_sha256", "object_sha256", "imports"):
        require(row[key] == authority[MODULE][key] == acceptance[key],
                "Accepted source/object/import tuple differs")
    require(acceptance["status"] ==
            "ACCEPTED_NEW_RAW_MODULE_FROM_ORIGINAL_NATIVE_EVIDENCE" and
            acceptance["accepted_before"] == 608 and acceptance["accepted_after"] == 609,
            "Original acceptance identity")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA),
            "Original artifact identity")
    require(spec["artifact"]["id"] == ARTIFACT_ID and
            spec["artifact"]["size_in_bytes"] == ARTIFACT_BYTES and
            spec["artifact"]["sha256"] == ARTIFACT_SHA and
            spec["artifact"]["workflow_run"] == artifact["workflow_run"],
            "Spec artifact identity")
    run = artifact["workflow_run"]
    require(run["id"] == 51935452699 and run["head_sha"] ==
            "75d034c26e80a0627ab10d167655db067a26d023",
            "Original artifact run/head")
    require(acceptance["original"]["run"] == 51935452699 and
            acceptance["original"]["job"] == 160573844810 and
            acceptance["original"]["attempt"] == 1 and
            acceptance["original"]["head"] == run["head_sha"],
            "Original intake provenance")
    require(original["module"] == MODULE and
            original["source_sha256"] == row["source_sha256"] and
            original["object_sha256"] == row["object_sha256"] and
            original["object_bytes"] == 459288,
            "Retained original object identity")
    require(original["new_job"]["GITHUB_RUN_ID"] == "51935452699" and
            original["new_job"]["GITHUB_RUN_ATTEMPT"] == "1" and
            original["new_job"]["GITHUB_SHA"] == run["head_sha"],
            "Retained original run identity")
    source_path = acceptance["original"]["compile"]["command"][-1]
    object_path = original["object_path"]
    require(source_path == object_path[:-6] + ".lean" and
            object_path.endswith(".olean"), "Adjacent original source/object")
    require(spec["selected_pairs"] == 1 and spec["selected_members"] == 2 and
            spec["selected_total_bytes"] == MAX_TOTAL, "Selected cardinality")
    require(spec["member_identity"]["mode"] ==
            "UNIQUE_CANONICAL_ORIGINAL_WORK_SUFFIX_AND_ADJACENT_PAIR" and
            spec["member_identity"]["full_zip_prefix_observed"] is False,
            "Unobserved archive-prefix status")
    for kind, ext, path, size in (
            ("source", ".lean", source_path, 5851),
            ("object", ".olean", object_path, 459288)):
        expected = spec[kind]
        relative = MODULE.replace(".", "/") + ext
        require(path.startswith(ORIGINAL_WORK_PREFIX) and
                path == expected["original_absolute_path"],
                "Retained original work path")
        suffix = path[len(ORIGINAL_WORK_PREFIX):]
        require(suffix == "p196_native609_raw_target/lean/" + relative and
                expected["archive_suffix"] == suffix and
                expected["relative"] == relative,
                "Exact original-work suffix")
        require(expected["bytes"] == size == acceptance[kind + "_bytes"] and
                expected["sha256"] == row[kind + "_sha256"] and
                expected["full_archive_member"] is None,
                "Selected byte identity or preobserved path claim")
        member_name(suffix)
    return spec, helper

def copy609(packet, work):
    receipt = {
        "schema": "p196-original609-one-pair-byte-copy-receipt/v1",
        "status": "IN_PROGRESS",
        "provider_authority_count": 614,
        "accepted_original_ordinal": 609,
        "artifact_id": ARTIFACT_ID,
        "artifact_run_id": 51935452699,
        "artifact_head": "75d034c26e80a0627ab10d167655db067a26d023",
        "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES,
        "core614_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA,
        "original_acceptance_sha256": ACCEPTANCE_SHA,
        "original_native_result_sha256": RESULT_SHA,
        "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "old_intake_calls": 0,
        "acceptance_assessments": 0, "accepted_replays": 0,
        "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "archive_prefix_previously_observed": False,
        "new_acceptance_claim": False,
        "original609_gate_or_intake_reexecuted": False,
        "partial_download_policy": "Historical helper deletes an incomplete download; the completed ZIP, any selected files and failure receipt remain.",
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    selected_rows = []
    try:
        spec, helper = verify_inputs(packet)
        token = os.environ.get("P196_GITHUB_TOKEN", "")
        require(token, "P196_GITHUB_TOKEN is absent")
        download = work / "P196_Original609_51935452699.zip"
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
                require(info.filename not in names, "Duplicate archive member")
                names[info.filename] = info
                expanded += info.file_size
            require(expanded <= 2 * 1024 * 1024 * 1024, "Archive expanded-byte cap")
            object_suffix = spec["object"]["archive_suffix"]
            objects = [name for name in names
                       if name == object_suffix or name.endswith("/" + object_suffix)]
            require(len(objects) == 1, "Original-work object suffix must be unique")
            object_member = objects[0]
            prefix = object_member[:-len(object_suffix)]
            source_suffix = spec["source"]["archive_suffix"]
            sources = [name for name in names
                       if name == source_suffix or name.endswith("/" + source_suffix)]
            require(len(sources) == 1 and sources[0] == prefix + source_suffix,
                    "Adjacent original-work source suffix must be unique")
            receipt["first_observed_archive_prefix"] = prefix
            receipt["first_observed_member_names"] = {
                "source": sources[0], "object": object_member}
            pair_receipt = {
                "module": MODULE, "imports": spec["pair"]["imports"],
                "accepted_ordinal": 609,
                "member_prefix_status": "FIRST_OBSERVED_IN_EXACT_HASHED_ZIP",
            }
            for kind, name in (("source", sources[0]), ("object", object_member)):
                expected = spec[kind]
                info = names[name]
                require(not info.is_dir() and not (info.flag_bits & 1),
                        "Selected member is a directory or encrypted")
                mode = info.external_attr >> 16
                require(stat.S_IFMT(mode) in (0, stat.S_IFREG),
                        "Selected member is not regular")
                require(info.file_size == expected["bytes"] and
                        info.file_size <= MAX_MEMBER,
                        "Selected member size differs")
                destination = work / "lean" / expected["relative"]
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
                require(size == expected["bytes"] and
                        h.hexdigest() == expected["sha256"],
                        "Selected accepted bytes differ")
                destination.chmod(0o444)
                require(file_sha(destination) == expected["sha256"],
                        "Written bytes differ")
                pair_receipt[kind] = {
                    "member": name, "original_work_suffix": expected["archive_suffix"],
                    "relative": expected["relative"], "bytes": size,
                    "crc32": info.CRC, "crc32_status": "OBSERVED_IN_EXACT_ZIP",
                    "sha256": h.hexdigest(), "mode": "0444"}
                receipt["selected_bytes"] = total
            selected_rows.append(pair_receipt)
            receipt["copied_pairs"] = 1
        require(len(selected_rows) == 1 and total == MAX_TOTAL,
                "Incomplete single-pair copy")
        require(file_sha(download) == ARTIFACT_SHA, "Copied ZIP changed")
        members_bytes = encoded(selected_rows)
        (work / "selected609_members.json").write_bytes(members_bytes)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL609_PAIR_ONLY",
            "selected609_manifest_sha256": sha(members_bytes),
            "copied_source_files": 1, "copied_object_files": 1,
            "opened_archive_member_bodies": 2,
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
    return copy609(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
