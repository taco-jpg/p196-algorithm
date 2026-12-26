#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original616.

Byte custody only. The exact retained artifact is downloaded once. Only the
570 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
No Lean, checker, installer, original log, proof intake or acceptance is run.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import importlib.util
import json
import os
import stat
import sys
import urllib.error
import zipfile

sys.dont_write_bytecode = True

BLOCK = 1024 * 1024
ARTIFACT_ID = 17921299720
ARTIFACT_BYTES = 2028791234
ARTIFACT_SHA = "ea5e6bdaf76b35fe3c531484b72ef77555150101d8c04731c117fd69a86923ac"
CORE_SHA = "4e30eb4859bb227fe9f9857423fba7a27311957cec8eda7524fc922aab5c24a5"
SPEC_SHA = "cf4d6407cff962a29adf5639323ed82a882718c576dcb7627a04f18cb3528179"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 168614288
MAX_TOTAL = 729030866
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native616_k7_five/lean"
EXTRA_ROOT = "p196_native616_original50_copy/lean"
RUNTIME_SUFFIX = "p196_native616_runtime36_restore/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "feec363da7e234004491513449a239a70a584ec4"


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
    spec = read_pinned_json(packet / "copy616_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original616-selected285-byte-provider-spec/v1",
            "Spec schema")
    require(spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED",
            "Fixed preparation status differs")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core620.json", CORE_SHA)
    acceptance = read_pinned_json(packet / "original616_acceptance.json",
        spec["input_pins"]["original616_acceptance.json"]["sha256"])
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
        spec["input_pins"]["retained_artifact_metadata.json"]["sha256"])
    candidate = read_pinned_json(packet / "original_candidate_binding.json",
        spec["input_pins"]["original_candidate_binding.json"]["sha256"])
    plan = read_pinned_json(packet / "original_target_plan.json",
        spec["input_pins"]["original_target_plan.json"]["sha256"])
    catalog = read_pinned_json(packet / "original_provider_catalog.json",
        spec["input_pins"]["original_provider_catalog.json"]["sha256"])
    old_closure = read_pinned_json(packet / "original_selected269_closure.json",
        spec["input_pins"]["original_selected269_closure.json"]["sha256"])
    selected = read_pinned_json(packet / "selected285_pairs.json",
        spec["selected_manifest"]["sha256"])
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 620 and
            spec["authority"]["accepted_count"] == 620 and
            spec["authority"]["core_sha256"] == CORE_SHA,
            "Bound authority cardinality")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 620, "Duplicate authority module")
    require(acceptance["status"] ==
            "ACCEPTED_FIVE_NEW_MODULES_FROM_ORIGINAL_NATIVE_EVIDENCE" and
            acceptance["accepted_before"] == 615 and acceptance["accepted_after"] == 620,
            "Preserved original acceptance identity")
    original = acceptance["original"]
    require((original["run"], original["job"], original["attempt"], original["head"]) ==
            (51973578663, 160693775337, 1, ORIGINAL_HEAD),
            "Original run/job/head/attempt")
    require(len(retained["artifacts"]) == 1, "Retained artifact metadata cardinality")
    artifact = retained["artifacts"][0]
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA),
            "Original artifact identity")
    require(spec["artifact"] == {
        "id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
        "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
        "Spec artifact identity")
    run = artifact["workflow_run"]
    require(run["id"] == 51973578663 and run["head_sha"] == ORIGINAL_HEAD,
            "Artifact run/head")
    require(candidate["candidate"] == ORIGINAL_HEAD and
            candidate["workflow"]["path"] == ".github/workflows/ffba-k7-five-native616.yml" and
            candidate["workflow"]["sha256"] ==
            spec["input_pins"]["evidence/original_workflow.yml.txt"]["sha256"],
            "Actual retained workflow identity")
    require(plan["paths"]["new_target_work_child"] == "p196_native616_k7_five" and
            plan["paths"]["provider_work_children"]["original50"] ==
            "p196_native616_original50_copy" and
            plan["paths"]["runtime_work_child"] == "p196_native616_runtime36_restore" and
            plan["paths"]["accepted_staging"] == "lean",
            "Reviewed retained work roots")
    workflow = (packet / "evidence/original_workflow.yml.txt").read_text(encoding="utf-8")
    for root in ("p196_native616_k7_five", "p196_native616_original50_copy",
                 "p196_native616_runtime36_restore"):
        require("            $" + "{{ runner.temp }}/" + root + "\n" in workflow,
                "Actual always-run retention root absent")
    require(old_closure["count"] == len(old_closure["pairs"]) == 269,
            "Original selected closure cardinality")
    old_selected = {row["module"]: row for row in old_closure["pairs"]}
    require(len(old_selected) == 269, "Duplicate original closure")
    provider_rows = {}
    for name, count in (("original38", 232), ("original50", 50), ("original609", 1)):
        require(len(catalog["providers"][name]) == count, "Original provider cardinality")
        for row in catalog["providers"][name]:
            require(row["module"] not in provider_rows, "Original provider overlap")
            provider_rows[row["module"]] = (name, row)
            for key in ("module", "imports", "source_sha256", "object_sha256"):
                require(row[key] == authority[row["module"]][key],
                        "Original provider/current tuple differs")
    require(len(provider_rows) == 283, "Original provider union")
    new_targets = {row["module"]: row for row in acceptance["targets"]}
    require(len(new_targets) == 5 and
            [row["ordinal"] for row in acceptance["targets"]] == list(range(616, 621)) and
            [row["module"] for row in plan["targets"]] ==
            [row["module"] for row in acceptance["targets"]],
            "Five accepted original targets differ")
    require(len(selected) == spec["selected_pairs"] == 285 and
            spec["selected_source_object_members"] == 570 and
            spec["selected_pair_bytes"] == PAIR_BYTES and
            spec["selected_total_bytes"] == MAX_TOTAL and
            spec["opened_member_body_limit"] == 571,
            "Selected fixed cardinality or byte total")
    require(spec["member_identity"]["mode"] ==
            "UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX" and
            spec["member_identity"]["full_zip_prefix_observed"] is False and
            spec["member_identity"]["crc32_observed"] is False,
            "Unobserved archive identity must remain explicit")
    selected_modules = set()
    total = 0
    groups = {}
    previous = 0
    for row in selected:
        module = row["module"]
        ordinal = row["ordinal"]
        require(isinstance(ordinal, int) and previous < ordinal <= 620 and
                module not in selected_modules and
                core["pairs"][ordinal - 1]["module"] == module,
                "Selected module/order/ordinal")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        if module in new_targets:
            origin = new_targets[module]
            root = MAIN_ROOT
            provenance = "ORIGINAL616_NEW_TARGET"
            require(origin["ordinal"] == ordinal, "New original ordinal")
            for key in ("module", "imports", "source_sha256", "object_sha256"):
                require(row[key] == origin[key], "Original accepted target tuple")
            source_path = origin["compile"]["command"][-1]
            object_path = origin["compile"]["command"][-2]
            require(origin["compile"]["command"][-3] == "-o" and
                    source_path == ORIGINAL_WORK_PREFIX + root + "/" +
                    module.replace(".", "/") + ".lean" and
                    object_path == source_path[:-5] + ".olean",
                    "Original target command source/object paths")
        else:
            provider, origin = provider_rows[module]
            if module in old_selected:
                root = MAIN_ROOT
                provenance = "ORIGINAL616_SELECTED269_INPUT"
                for key in ("module", "imports", "source_sha256", "object_sha256"):
                    require(row[key] == old_selected[module][key],
                            "Original selected input tuple")
            else:
                require(provider == "original50", "Extra retained provider must be original50")
                root = EXTRA_ROOT
                provenance = "ORIGINAL616_RETAINED_ORIGINAL50_INPUT"
        require(row["original_location"] == root and row["provenance"] == provenance,
                "Selected work-root provenance")
        groups[provenance] = groups.get(provenance, 0) + 1
        for kind, ext in (("source", ".lean"), ("object", ".olean")):
            expected = row[kind]
            relative = module.replace(".", "/") + ext
            size = origin[kind + "_bytes"] if module in new_targets else origin[kind]["bytes"]
            require(expected["relative"] == relative and
                    expected["archive_suffix"] == root + "/" + relative and
                    expected["original_absolute_path"] ==
                    ORIGINAL_WORK_PREFIX + expected["archive_suffix"],
                    "Exact reviewed source/object suffix")
            require(expected["bytes"] == size and 0 < size <= MAX_MEMBER and
                    expected["sha256"] == row[kind + "_sha256"] and
                    expected["mode"] == "0444" and expected["full_archive_member"] is None,
                    "Selected byte pin/mode or preobserved-member claim")
            member_name(relative)
            member_name(expected["archive_suffix"])
            total += size
    require(groups == spec["selected_groups"] == {
        "ORIGINAL616_SELECTED269_INPUT": 269, "ORIGINAL616_NEW_TARGET": 5,
        "ORIGINAL616_RETAINED_ORIGINAL50_INPUT": 11}, "Selected provenance counts")
    require(total == PAIR_BYTES and set(old_selected).issubset(selected_modules) and
            set(new_targets).issubset(selected_modules), "Selected complete pair coverage")
    for row in selected:
        require(all(not dependency.startswith("P196.") or dependency in selected_modules
                    for dependency in row["imports"]), "Selected accepted closure is incomplete")
    runtime = spec["auxiliary_runtime_archive"]
    require(runtime["archive_suffix"] == RUNTIME_SUFFIX and
            runtime["original_absolute_path"] == ORIGINAL_WORK_PREFIX + RUNTIME_SUFFIX and
            runtime["relative"] == "runtime/P196_Completion36_Runtime_51818078399.zip" and
            runtime["full_archive_member"] is None and runtime["bytes"] == RUNTIME_BYTES and
            runtime["sha256"] == RUNTIME_SHA and runtime["mode"] == "0444" and
            runtime["original_artifact_id"] == 17860608186 and
            runtime["original_run_id"] == 51818078399,
            "Exact saved runtime archive identity")
    member_name(runtime["relative"])
    member_name(runtime["archive_suffix"])
    require(total + RUNTIME_BYTES == MAX_TOTAL, "Total copied-byte cap")
    return spec, selected, helper


def copy_selected_member(archive, info, expected, work, receipt, runtime=False):
    require(not info.is_dir() and not (info.flag_bits & 1),
            "Selected member is a directory or encrypted")
    mode = info.external_attr >> 16
    require(stat.S_IFMT(mode) in (0, stat.S_IFREG), "Selected member is not regular")
    cap = RUNTIME_BYTES if runtime else MAX_MEMBER
    require(info.file_size == expected["bytes"] and 0 < info.file_size <= cap,
            "Selected member size differs")
    if runtime:
        require(expected["archive_suffix"] == RUNTIME_SUFFIX and
                expected["bytes"] == RUNTIME_BYTES and expected["sha256"] == RUNTIME_SHA,
                "Only the exact runtime archive has the separate byte bound")
    destination = work / expected["relative"] if runtime else work / "lean" / expected["relative"]
    destination.parent.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256()
    size = 0
    receipt["opened_archive_member_bodies"] += 1
    require(receipt["opened_archive_member_bodies"] <= 571, "Selected body-open cap")
    with archive.open(info, "r") as source, destination.open("xb") as out:
        for block in iter(lambda: source.read(BLOCK), b""):
            size += len(block)
            receipt["selected_bytes"] += len(block)
            if not runtime:
                receipt["selected_pair_bytes"] += len(block)
            require(size <= expected["bytes"] and receipt["selected_bytes"] <= MAX_TOTAL and
                    receipt["selected_pair_bytes"] <= PAIR_BYTES, "Selected byte cap exceeded")
            digest.update(block)
            out.write(block)
    require(size == expected["bytes"] and digest.hexdigest() == expected["sha256"],
            "Selected retained bytes differ")
    destination.chmod(0o444)
    require(file_sha(destination) == expected["sha256"], "Written bytes differ")
    return {"member": info.filename, "original_work_suffix": expected["archive_suffix"],
            "relative": expected["relative"], "bytes": size, "crc32": info.CRC,
            "crc32_status": "FIRST_OBSERVED_IN_EXACT_ZIP",
            "sha256": digest.hexdigest(), "mode": "0444"}


def copy616(packet, work):
    receipt = {
        "schema": "p196-original616-selected285-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 620,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 51973578663,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core620_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original616_gate_or_intake_reexecuted": False,
        "partial_download_policy": "The unchanged helper deletes an incomplete download; the completed ZIP, selected files, partial member manifest and failure receipt remain.",
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    copied = []
    try:
        spec, selected, helper = verify_inputs(packet)
        token = os.environ.get("P196_GITHUB_TOKEN", "")
        require(token, "P196_GITHUB_TOKEN is absent")
        download = work / "P196_Original616_51973578663.zip"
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
            expected_members = [row[kind] for row in selected for kind in ("source", "object")]
            expected_members.append(spec["auxiliary_runtime_archive"])
            resolved = {}
            prefix = None
            for expected in expected_members:
                suffix = expected["archive_suffix"]
                matches = [name for name in names
                           if name == suffix or name.endswith("/" + suffix)]
                require(len(matches) == 1, "Reviewed original-work suffix must be unique")
                name = matches[0]
                current_prefix = name[:-len(suffix)]
                if prefix is None:
                    prefix = current_prefix
                require(current_prefix == prefix, "All selected members need one archive prefix")
                require(suffix not in resolved, "Duplicate selected suffix")
                resolved[suffix] = name
            require(len(resolved) == 571, "Resolved selected-member count")
            receipt["first_observed_archive_prefix"] = prefix
            receipt["actual_archive_member_count"] = len(infos)
            receipt["actual_archive_expanded_bytes"] = expanded
            for row in selected:
                pair = {"ordinal": row["ordinal"], "module": row["module"],
                        "imports": row["imports"], "provenance": row["provenance"],
                        "member_prefix_status": "FIRST_OBSERVED_IN_EXACT_HASHED_ZIP"}
                for kind in ("source", "object"):
                    expected = row[kind]
                    pair[kind] = copy_selected_member(
                        archive, names[resolved[expected["archive_suffix"]]],
                        expected, work, receipt)
                copied.append(pair)
                receipt["copied_pairs"] = len(copied)
            runtime = spec["auxiliary_runtime_archive"]
            receipt["runtime_archive"] = copy_selected_member(
                archive, names[resolved[runtime["archive_suffix"]]],
                runtime, work, receipt, runtime=True)
        require(len(copied) == 285 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 571,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected285_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL616_SELECTED285_AND_RUNTIME_ONLY",
            "selected285_manifest_sha256": sha(manifest),
            "copied_source_files": 285, "copied_object_files": 285,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected285_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy616_receipt.json").write_bytes(encoded(receipt))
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
    return copy616(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
