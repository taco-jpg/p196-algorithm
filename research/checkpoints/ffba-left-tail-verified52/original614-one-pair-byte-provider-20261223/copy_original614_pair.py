#!/usr/bin/env python3
"""Restore one exact already-accepted original614 source/object pair.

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
ARTIFACT_ID = 17917252459
ARTIFACT_BYTES = 906168025
ARTIFACT_SHA = "3ea7128ea036b3f507b71352fa1c1344ef618b0b63d3a8199fd5309e6606f051"
CORE_SHA = "5a5dfd9503a3fd696da49fca9da1d26f4be78c53485dbb015a9a4225c42707f4"
SPEC_SHA = "1d1652cc18c91759feb2764600606e0f7ff0e964a978fd1ba58665a274cca8ad"
ACCEPTANCE_SHA = "825ad418e0e1d6507d372a0217a167a0c477545297f50492fa8a7f32ecabefc1"
WORKFLOW_SHA = "a2c13b8e5148586aca33f2976daf475fea2ce6b904337067d628e59bfe4ea1bf"
ARTIFACT_METADATA_SHA = "7bb2babf2dd1a6630cc5d8d212224de2d594e51af36603c61fb585a75de3af83"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
MODULE = "P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyThreeSevenSmallThirdRaw"
MAX_MEMBER = 64 * 1024 * 1024
MAX_TOTAL = 404337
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
    spec = read_pinned_json(packet / "copy614_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original614-one-pair-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED",
            "Spec identity")
    expected_inputs = {
        "core648.json", "original614_acceptance.json",
        "retained_artifact_metadata.json", "executed614_candidate_binding.json",
        "executed614_workflow.yml.txt", "historical_inventory_downloader.py",
    }
    require(set(spec["input_pins"]) == expected_inputs, "Exact input set")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core648.json", CORE_SHA)
    acceptance = read_pinned_json(packet / "original614_acceptance.json",
                                 ACCEPTANCE_SHA)
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
                               ARTIFACT_METADATA_SHA)
    require(len(retained["artifacts"]) == 1, "One retained artifact metadata record")
    artifact = retained["artifacts"][0]
    binding = read_pinned_json(packet / "executed614_candidate_binding.json",
        spec["input_pins"]["executed614_candidate_binding.json"]["sha256"])
    helper = canonical_local(str(packet / "historical_inventory_downloader.py"))
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 648,
            "Bound authority cardinality")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 648 and spec["pair"]["ordinal"] == 614,
            "Duplicate authority or selected ordinal")
    row = spec["pair"]
    require(row["module"] == MODULE and core["pairs"][613]["module"] == MODULE,
            "Selected module differs")
    for key in ("module", "source_sha256", "object_sha256", "imports"):
        require(row[key] == authority[MODULE][key] == acceptance[key],
                "Accepted source/object/import tuple differs")
    require(spec["authority"]["count"] == 648 and
            spec["authority"]["sha256"] == CORE_SHA and
            spec["authority"]["accepted_ordinal"] == 614,
            "Fixed authority spec")
    require(acceptance["status"] ==
            "ACCEPTED_NEW_RAW_MODULE_FROM_ORIGINAL_NATIVE_EVIDENCE" and
            acceptance["accepted_before"] == 613 and acceptance["accepted_after"] == 614,
            "Original accepted metadata identity")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA),
            "Original artifact identity")
    require(artifact == acceptance["retained_artifact"],
            "Retained artifact metadata differs from accepted intake")
    require(spec["artifact"]["id"] == ARTIFACT_ID and
            spec["artifact"]["size_in_bytes"] == ARTIFACT_BYTES and
            spec["artifact"]["sha256"] == ARTIFACT_SHA and
            spec["artifact"]["workflow_run"] == artifact["workflow_run"],
            "Spec artifact identity")
    run = artifact["workflow_run"]
    require(run["id"] == 51961823804 and run["head_sha"] ==
            "8a805dbaf1d1691e74715eb29d3ababb530b69e0",
            "Original artifact run/head")
    require(acceptance["original"]["run"] == 51961823804 and
            acceptance["original"]["job"] == 160656589352 and
            acceptance["original"]["attempt"] == 1 and
            acceptance["original"]["head"] == run["head_sha"],
            "Original intake provenance")
    workflow_path = ".github/workflows/ffba-k7-small-third-native614.yml"
    require(binding["candidate"] == run["head_sha"] and
            binding["workflow"] == workflow_path, "Executed candidate identity")
    workflows = [item for item in binding["new_files"]
                 if item["path"] == workflow_path]
    require(len(workflows) == 1 and workflows[0]["sha256"] == WORKFLOW_SHA and
            workflows[0]["bytes"] == 4391 and
            workflows[0]["git_blob"] == "8d5da478c7ad0e3757805c1dd53f1a5f77411dea",
            "Executed workflow binding")
    workflow = packet / "executed614_workflow.yml.txt"
    require(file_sha(workflow) == WORKFLOW_SHA, "Executed workflow differs")
    command = acceptance["original"]["compile"]["command"]
    require(len(command) == 5 and command[1:3] == ["-j1", "-o"],
            "Retained original output layout")
    source_path, object_path = command[-1], command[-2]
    require(source_path == object_path[:-6] + ".lean" and
            object_path.endswith(".olean"), "Adjacent original source/object")
    require(spec["selected_pairs"] == 1 and spec["selected_members"] == 2 and
            spec["selected_total_bytes"] == MAX_TOTAL, "Selected cardinality")
    limits = spec["limits"]
    require(limits["whole_archive_bytes"] == ARTIFACT_BYTES and
            limits["maximum_archive_members"] == 10000 and
            limits["maximum_archive_expanded_bytes"] == 2 * 1024 * 1024 * 1024 and
            limits["maximum_selected_member_bytes"] == MAX_MEMBER and
            limits["maximum_selected_total_bytes"] == MAX_TOTAL and
            limits["nested_archive_opens"] == limits["other_member_body_opens"] == 0,
            "Unchanged exact archive and selected-byte limits")
    require(spec["member_identity"]["mode"] ==
            "UNIQUE_CANONICAL_ORIGINAL_WORK_SUFFIX_AND_ADJACENT_PAIR" and
            spec["member_identity"]["full_zip_prefix_observed"] is False and
            spec["member_identity"]["crc32_previously_observed"] is False and
            spec["member_identity"]["archive_member_modes_observed"] is False,
            "Unobserved archive directory status")
    require(spec["download_destination"] == "P196_Original614_51961823804.zip" and
            spec["receipt_file"] == "copy_receipt.json" and
            spec["member_manifest_file"] == "selected614_members.json",
            "Fixed output names")
    gate = spec["future_gate"]
    require(gate["ready_for_new_proof_gate"] is False and
            gate["then_current_catalog_comparison_required"] is True and
            gate["required_tuple_fields"] ==
            ["module", "imports", "source_sha256", "object_sha256"] and
            gate["required_ordinal"] == 614 and
            gate["no_accepted_proof_execution"] is True,
            "Future gate must compare the fixed accepted tuple")
    for kind, ext, path, size in (
            ("source", ".lean", source_path, 7137),
            ("object", ".olean", object_path, 397200)):
        expected = spec[kind]
        relative = MODULE.replace(".", "/") + ext
        require(path.startswith(ORIGINAL_WORK_PREFIX) and
                path == expected["original_absolute_path"],
                "Retained original work path")
        suffix = path[len(ORIGINAL_WORK_PREFIX):]
        require(suffix == "p196_native614_raw_target/lean/" + relative and
                expected["archive_suffix"] == suffix and
                expected["relative"] == relative,
                "Exact original-work suffix")
        require(expected["bytes"] == size == acceptance[kind + "_bytes"] and
                expected["sha256"] == row[kind + "_sha256"] and
                expected["full_archive_member"] is None and
                expected["crc32"] is None and expected["archive_mode"] is None,
                "Selected byte identity or invented archive observation")
        member_name(suffix)
    return spec, helper

def copy614(packet, work):
    receipt = {
        "schema": "p196-original614-one-pair-byte-copy-receipt/v1",
        "status": "IN_PROGRESS",
        "provider_authority_count": 648,
        "accepted_original_ordinal": 614,
        "artifact_id": ARTIFACT_ID,
        "artifact_run_id": 51961823804,
        "artifact_head": "8a805dbaf1d1691e74715eb29d3ababb530b69e0",
        "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES,
        "core648_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA,
        "original_acceptance_sha256": ACCEPTANCE_SHA,
        "executed614_workflow_sha256": WORKFLOW_SHA,
        "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "old_intake_calls": 0,
        "acceptance_assessments": 0, "accepted_replays": 0,
        "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "archive_prefix_previously_observed": False,
        "archive_modes_previously_observed": False,
        "then_current_catalog_comparison_required": True,
        "new_acceptance_claim": False,
        "original614_gate_or_intake_reexecuted": False,
        "partial_download_policy": "Historical helper deletes an incomplete download; the completed ZIP, any selected files and failure receipt remain.",
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    selected_rows = []
    try:
        spec, helper = verify_inputs(packet)
        token = os.environ.get("P196_GITHUB_TOKEN", "")
        require(token, "P196_GITHUB_TOKEN is absent")
        download = work / "P196_Original614_51961823804.zip"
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
            receipt["archive_directory_entries"] = len(infos)
            receipt["archive_expanded_bytes_from_directory"] = expanded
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
                "accepted_ordinal": 614,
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
                require(file_sha(destination) == expected["sha256"] and
                        stat.S_IMODE(destination.stat().st_mode) == 0o444,
                        "Written bytes or readonly destination mode differ")
                pair_receipt[kind] = {
                    "member": name, "original_work_suffix": expected["archive_suffix"],
                    "relative": expected["relative"], "bytes": size,
                    "crc32": info.CRC, "crc32_status": "OBSERVED_IN_EXACT_ZIP",
                    "sha256": h.hexdigest(),
                    "destination_mode": format(stat.S_IMODE(destination.stat().st_mode), "04o"),
                    "archive_external_attr": info.external_attr,
                    "archive_mode_raw": mode,
                    "archive_mode_status": "OBSERVED_RAW_VALUE_NOT_A_PRIOR_PIN"}
                receipt["selected_bytes"] = total
            selected_rows.append(pair_receipt)
            receipt["copied_pairs"] = 1
        require(len(selected_rows) == 1 and total == MAX_TOTAL,
                "Incomplete single-pair copy")
        require(file_sha(download) == ARTIFACT_SHA, "Copied ZIP changed")
        members_bytes = encoded(selected_rows)
        (work / "selected614_members.json").write_bytes(members_bytes)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL614_PAIR_ONLY",
            "selected614_manifest_sha256": sha(members_bytes),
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
    return copy614(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
