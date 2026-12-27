#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original646.

Byte custody only. The exact retained artifact is downloaded once. Only the
690 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
No Lean, checker, installer, original log, proof intake or acceptance is run.
"""
from pathlib import Path, PurePosixPath
import argparse
import hashlib
import importlib.util
import json
import os
import shutil
import stat
import sys
import urllib.error
import zipfile

sys.dont_write_bytecode = True

BLOCK = 1024 * 1024
ARTIFACT_ID = 17979357904
ARTIFACT_BYTES = 1177848081
ARTIFACT_SHA = "8f5b9941b6165d8af6ddfa9f445177f01188293c1560904779b10e602b2133a4"
CORE_SHA = "5a575b8645f7a560ad41e5e2b1f0d2088d32a7ef04dc9ebcb99ce3d3f118b2a1"
SPEC_SHA = "26fef9b5cce7f40ca48a14508ae65dc88dec240af92c634dafebaa43c0915e26"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 274013192
MAX_TOTAL = 834429770
MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native646_middle_fifteen/lean"
PRIOR_ROOT = "p196_native646_middle_fifteen/lean"
RUNTIME_SUFFIX = "p196_native646_original645_copy344/runtime/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "41e71742d1d4c71d2f649d9761e6d46c24b27633"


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
    spec = read_pinned_json(packet / "copy646_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original646-selected345-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED", "Spec identity")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core678.json", CORE_SHA)
    root_intake = read_pinned_json(packet / "root_authority/original646_root_intake.json",
        spec["input_pins"]["root_authority/original646_root_intake.json"]["sha256"])
    acceptance = read_pinned_json(packet / "original646_acceptance_projection.json",
        spec["input_pins"]["original646_acceptance_projection.json"]["sha256"])
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
        spec["input_pins"]["retained_artifact_metadata.json"]["sha256"])
    plan = read_pinned_json(packet / "original646_target_plan.json",
        spec["input_pins"]["original646_target_plan.json"]["sha256"])
    catalog = read_pinned_json(packet / "original646_provider_catalog.json",
        spec["input_pins"]["original646_provider_catalog.json"]["sha256"])
    prior = read_pinned_json(packet / "prior_selected344_pairs.json",
        spec["input_pins"]["prior_selected344_pairs.json"]["sha256"])
    selected = read_pinned_json(packet / "selected345_pairs.json",
        spec["selected_manifest"]["sha256"])
    closure = read_pinned_json(packet / "accepted345_closure.json",
        spec["input_pins"]["accepted345_closure.json"]["sha256"])
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 678 and
            spec["authority"]["accepted_count"] == 678 and
            spec["authority"]["core_sha256"] == CORE_SHA, "Authority cardinality")
    prior_core = read_pinned_json(packet / "history/core677.json",
        spec["input_pins"]["history/core677.json"]["sha256"])
    require(prior_core["accepted_count"] == len(prior_core["pairs"]) == 677 and
            core["pairs"][:677] == prior_core["pairs"],
            "All677 previously accepted tuples unchanged")
    publication = read_pinned_json(packet / "root_authority/publication_commit.json",
        spec["input_pins"]["root_authority/publication_commit.json"]["sha256"])
    require(publication["sha"] == spec["authority"]["accepted_publication"] ==
            "29f1f7e6d9c4a424612892c3e19a256cf1e2af4f" and
            publication["tree"]["sha"] == spec["authority"]["accepted_tree"] ==
            "1a369b21887dfa180e89c259f78fd927813a7792", "Published678 commit/tree")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 678, "Duplicate authority module")
    expected_checks = read_pinned_json(packet / "root_authority/expected_intake_check_names.json",
        spec["input_pins"]["root_authority/expected_intake_check_names.json"]["sha256"])
    require(root_intake["schema"] == "p196-root145-native646-original-intake/v1" and
            root_intake["status"] == "PASS_ONE_ORIGINAL_NEW_ACCEPTANCE" and
            root_intake["summary"] == {
                "checks": 45, "passed": 45, "failed": 0, "accepted_before": 677,
                "accepted_after": 678, "new_successes": 1, "failed_targets": 1,
                "unattempted_targets": 46} and
            [row["name"] for row in root_intake["checks"]] == expected_checks and
            len(expected_checks) == len(set(expected_checks)) == 45 and
            all(row["pass"] is True for row in root_intake["checks"]) and
            core["previous_accepted_count"] == 677 and
            core["previous_core_sha256"] ==
            spec["input_pins"]["history/core677.json"]["sha256"] and
            core["root_original_intake_sha256"] ==
            spec["input_pins"]["root_authority/original646_root_intake.json"]["sha256"] and
            core["new_original_batch_complete"] is False and
            core["new_original_success_prefix_count"] == 1 and
            core["new_original_run_id"] == 52118158170 and
            root_intake["original_endpoint"] == "PERMANENTLY_CLOSED" and
            type(root_intake["accepted_proofs_replayed_by_Root"]) is int and
            root_intake["accepted_proofs_replayed_by_Root"] == 0 and
            (root_intake["run"], root_intake["job"], root_intake["candidate"]) ==
            (52118158170, 161156526593, ORIGINAL_HEAD),
            "Published Root original646 accepted678 authority scope")
    batch = read_pinned_json(packet / "root_authority/original646_batch_projection.json",
        spec["input_pins"]["root_authority/original646_batch_projection.json"]["sha256"])
    require(batch["schema"] == "p196-native646-ordered-target-original/v1" and
            batch["status"] == "FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED" and
            batch["accepted_catalog_unchanged"] == 677 and
            batch["selected_accepted_pairs"] == batch["provider_union_pairs"] == 344 and
            batch["all344_and48_sources_tools_and_verified_prefix_unchanged"] is True and
            batch["all344_provider_pairs_runtime_zip_and_receipts_unchanged"] is True and
            batch["automatic_catalog_append"] is False and
            batch["builder_call_attempts"] == 2 and
            core["new_original_batch_receipt_sha256"] == batch["original_result_sha256"],
            "Exact original646 batch and completed input rebindings")
    require(acceptance["schema"] == "p196-original646-accepted678-provider-metadata-projection/v1" and
            acceptance["root_intake"]["sha256"] ==
            spec["input_pins"]["root_authority/original646_root_intake.json"]["sha256"],
            "Projection binds the complete published Root intake")
    require(acceptance["status"] == "ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_MODULE_ONLY" and
            acceptance["previous_accepted_count"] == 677 and
            acceptance["accepted_count"] == 678 and
            acceptance["accepted_ordinals"] == [678] and
            acceptance["whole_batch_passed"] is False and
            acceptance["whole_batch_acceptance"] is False, "Preserved original prefix acceptance")
    require((acceptance["run"], acceptance["job"], acceptance["attempt"],
             acceptance["original_candidate"]) ==
            (52118158170, 161156526593, 1, ORIGINAL_HEAD), "Original run/job/head/attempt")
    require(acceptance["new_pairs"] == core["pairs"][677:678] and
            acceptance["accepted_prefix_unchanged"] is True and
            acceptance["original_endpoint_state"] == root_intake["original_endpoint"],
            "Exact appended tuple and closed original")
    artifact = retained
    require(artifact == acceptance["original_artifact"] == root_intake["artifact"],
            "Accepted artifact metadata differs")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA), "Artifact identity")
    require(spec["artifact"] == {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
            "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
            "Spec artifact identity")
    require(artifact["workflow_run"]["id"] == 52118158170 and
            artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD, "Artifact run/head")
    require(plan["accepted_catalog_unchanged"] == 677 and len(plan["targets"]) == 48 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 313 and
            batch["plan_sha256"] ==
            spec["input_pins"]["original646_target_plan.json"]["sha256"] and
            batch["provider_catalog_sha256"] ==
            spec["input_pins"]["original646_provider_catalog.json"]["sha256"] and
            batch["closure_sha256"] == plan["authority"]["closure_sha256"],
            "Original48 plan, catalog and closure scope")
    require(plan["paths"]["new_target_work_child"] == "p196_native646_middle_fifteen" and
            plan["paths"]["provider_work_children"] == {
                "original645": "p196_native646_original645_copy344"} and
            plan["paths"]["accepted_staging"] == "lean" and
            MAIN_ROOT == PRIOR_ROOT == plan["paths"]["new_target_work_child"] + "/lean",
            "Original retained common staging root")
    workflow = (packet / "evidence/original_workflow.yml.txt").read_text(encoding="utf-8")
    for root in ("p196_native646_middle_fifteen", "p196_native646_original645_copy344"):
        require("            $" + "{{ runner.temp }}/" + root + "\n" in workflow,
                "Actual always-run retention root absent")
    require("          compression-level: 0\n" in workflow and
            "          include-hidden-files: true\n" in workflow,
            "Exact original upload controls")
    harness = (packet / "evidence/original_run_new_targets.py.txt").read_text(encoding="utf-8")
    for fragment in (
            '        root = work / "lean"\n',
            '                copy_new(Path(origins[row["module"]][kind + "_path"]), root / relative)\n',
            '        report["staged_pairs_before"] = inspect_pairs(root, pairs)\n',
            '        require(actual_staged == expected_staged and len(actual_staged) == 688,\n'):
        require(harness.count(fragment) == 1, "Exact executed344 staging path differs")
    require(catalog["union_pairs"] == catalog["selected_pairs"] == 344 and
            catalog["excluded_superset_modules"] == [] and
            catalog["current_tuple_authority"] == 677 and
            set(catalog["providers"]) == {"original645"} and
            len(catalog["providers"]["original645"]) == 344,
            "Exact original646 one-provider prior-input catalog")
    require(plan["provider_catalog"]["sha256"] ==
            spec["input_pins"]["original646_provider_catalog.json"]["sha256"] and
            plan["provider_catalog"]["pairs"] == plan["provider_catalog"]["selected_pairs"] == 344 and
            plan["provider_catalog"]["selected_bytes"] == 271663093 and
            plan["provider_catalog"]["provider_ids"] == ["original645"],
            "Executed selected344 plan binding")
    require(len(prior) == 344 and prior ==
            sorted(catalog["providers"]["original645"], key=lambda row: row["ordinal"]) and
            sum(row[k]["bytes"] for row in prior for k in ("source", "object")) == 271663093,
            "Unchanged prior344 metadata")
    prior_by_module = {row["module"]: row for row in prior}
    require(len(prior_by_module) == 344, "Duplicate prior module")
    originals = acceptance["successful_targets"]
    require(originals == [root_intake["accepted"]], "Published sole admitted original")
    require(originals == batch["completed_targets"] and len(originals) == 1 and
            [row["position"] for row in originals] == [1] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"][:1]] ==
            [row["module"] for row in core["pairs"][677:678]] and
            [row["ordinal"] for row in acceptance["accepted_success_summaries"]] == [678],
            "Exact successful original prefix only")
    admitted_metadata = read_pinned_json(
        packet / "root_authority/original646_accepted_prefix_metadata.json",
        spec["input_pins"]["root_authority/original646_accepted_prefix_metadata.json"]["sha256"])
    require(admitted_metadata == originals, "Exact admitted one-prefix metadata")
    original_receipt = read_pinned_json(
        packet / "root_authority/original646_success_builder_receipt.json",
        spec["input_pins"]["root_authority/original646_success_builder_receipt.json"]["sha256"])
    require(original_receipt == originals[0]["original_builder_result"] and
            spec["input_pins"]["root_authority/original646_success_builder_receipt.json"]["sha256"] ==
            originals[0]["original_builder_receipt"]["sha256"],
            "Exact original builder receipt bytes")
    for offset, admitted in enumerate(originals):
        summary = acceptance["accepted_success_summaries"][offset]
        original_plan = plan["targets"][offset]
        require(admitted["accepted_catalog_unchanged"] == 677 and
                admitted["selected_accepted_pairs"] == 344 and
                admitted["accepted_inputs_sources_tools_predecessors_unchanged"] is True and
                admitted["automatic_retry"] is False and
                admitted["source_sha256"] == original_plan["source_sha256"] and
                admitted["expected_audits"] == original_plan["expected_audits"] and
                admitted["new_job"] == {
                    "GITHUB_RUN_ID": "52118158170", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_SHA": ORIGINAL_HEAD,
                    "GITHUB_REF_NAME": "ci/ffba-middle-fifteen-native646-20261223"} and
                (summary["ordinal"], summary["module"], summary["source_bytes"],
                 summary["source_sha256"], summary["object_bytes"], summary["object_sha256"]) ==
                (678 + offset, admitted["module"], original_plan["source_bytes"],
                 admitted["source_sha256"], admitted["object_bytes"], admitted["object_sha256"]) and
                summary["audits"] == admitted["expected_audits"] and
                summary["original_builder_receipt"] == admitted["original_builder_receipt"],
                "Root-admitted exact tuples, sizes and unchanged staged344 inputs")
    new_targets = {row["module"]: row for row in originals}
    original_plans = {row["module"]: row for row in plan["targets"]}
    failed = acceptance["failed_target"]
    require(set(prior_by_module).isdisjoint(new_targets) and
            failed == batch["active_target"] == root_intake["failed"] and
            isinstance(failed, dict) and failed["position"] == 2 and
            failed["module"] == plan["targets"][1]["module"] and
            failed["source_sha256"] == plan["targets"][1]["source_sha256"] and
            failed["status"] == "FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED" and
            failed["original_builder_result"]["passed"] is False and
            [step["name"] for step in failed["original_builder_result"]["steps"]] == ["compile"] and
            failed["original_builder_result"]["steps"][0]["exit_code"] == 1 and
            batch["builder_targets"] == [row["module"] for row in plan["targets"][:2]] and
            acceptance["unattempted_targets"] ==
            [row["module"] for row in plan["targets"][2:]] and
            root_intake["summary"]["unattempted_targets"] ==
            len(acceptance["unattempted_targets"]) == 46,
            "Preserved failed second target and46 unattempted targets")
    require(len(selected) == spec["selected_pairs"] == 345 and
            spec["selected_source_object_members"] == 690 and
            spec["selected_pair_bytes"] == PAIR_BYTES and
            spec["selected_total_bytes"] == MAX_TOTAL and
            spec["opened_member_body_limit"] == 691, "Fixed selection cardinality")
    require(closure["schema"] == "p196-native647-accepted345-closure/v1" and
            closure["current_authority"] == closure["maximum_ordinal"] == 678 and
            closure["accepted_pairs"] == len(closure["pairs"]) == 345 and
            [{key: row[key] for key in
              ("ordinal", "module", "imports", "source_sha256", "object_sha256")}
             for row in selected] == closure["pairs"], "Exact current345 closure")
    identity = spec["member_identity"]
    require(identity["mode"] ==
            "UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX" and
            identity["full_zip_prefix_observed"] is False and
            identity["crc32_observed"] is False and
            identity["archive_modes_observed"] is False, "Unobserved member identity")
    guards = spec["guards"]
    require(guards["max_archive_members"] == 10000 and
            guards["max_archive_expanded_bytes"] == MAX_ARCHIVE_EXPANDED == ARTIFACT_BYTES and
            guards["max_accepted_source_or_object_member_bytes"] == MAX_MEMBER and
            guards["runtime_archive_exact_size_exception"] == RUNTIME_BYTES and
            guards["transport_disk_free_minimum_bytes"] == ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK and
            guards["all_archive_member_names_canonical_and_unique"] is True and
            guards["all_archive_member_types_regular_or_directory"] is True and
            guards["encrypted_members_allowed"] is False,
            "Explicit bounded transport guards")
    selected_modules, groups = set(), {}
    total, previous = 0, 0
    for row in selected:
        module, ordinal = row["module"], row["ordinal"]
        require(isinstance(ordinal, int) and previous < ordinal <= 678 and
                module not in selected_modules and
                core["pairs"][ordinal - 1]["module"] == module, "Selected order/module")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT
        if module in new_targets:
            origin, original_plan = new_targets[module], original_plans[module]
            provenance = "ORIGINAL646_ACCEPTED_SUCCESS_PREFIX"
            require(ordinal == 677 + origin["position"] and
                    origin["source_sha256"] == row["source_sha256"] and
                    origin["object_sha256"] == row["object_sha256"] and
                    original_plan["direct_imports"] == row["imports"] and
                    original_plan["source_sha256"] == row["source_sha256"],
                    "Original accepted target tuple")
            result = origin["original_builder_result"]
            command = result["steps"][0]["command"]
            require(result["passed"] is True and result["source_unchanged"] is True and
                    command[-3] == "-o" and command[-1] ==
                    ORIGINAL_WORK_PREFIX + MAIN_ROOT + "/" +
                    module.replace(".", "/") + ".lean" and
                    command[-2] == command[-1][:-5] + ".olean" and
                    origin["object_path"] == command[-2], "Original target byte locations")
        else:
            require(module in prior_by_module and ordinal <= 677, "Unknown prior input")
            origin = prior_by_module[module]
            provenance = "ORIGINAL646_SELECTED344_STAGED_INPUT"
            for key in ("ordinal", "module", "imports", "source_sha256", "object_sha256"):
                require(row[key] == origin[key], "Unchanged prior input tuple")
        require(row["original_location"] == row_root and
                row["provenance"] == provenance, "Retained root provenance")
        groups[provenance] = groups.get(provenance, 0) + 1
        for kind, extension in (("source", ".lean"), ("object", ".olean")):
            expected = row[kind]
            relative = module.replace(".", "/") + extension
            if module in new_targets:
                size = original_plan["source_bytes"] if kind == "source" else origin["object_bytes"]
            else:
                size = origin[kind]["bytes"]
            require(expected["relative"] == relative and
                    expected["archive_suffix"] == row_root + "/" + relative and
                    expected["original_absolute_path"] ==
                    ORIGINAL_WORK_PREFIX + row_root + "/" + relative,
                    "Exact selected source/object suffix")
            require(expected["bytes"] == size and 0 < size <= MAX_MEMBER and
                    expected["sha256"] == row[kind + "_sha256"] and
                    expected["mode"] == "0444" and expected["full_archive_member"] is None and
                    expected["crc32"] is None and expected["archive_mode"] is None and
                    expected["mode_semantics"] == "COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN",
                    "Selected bytes, copied mode or prior-observation claim")
            member_name(relative)
            member_name(expected["archive_suffix"])
            total += size
    require(groups == spec["selected_groups"] == {
        "ORIGINAL646_SELECTED344_STAGED_INPUT": 344, "ORIGINAL646_ACCEPTED_SUCCESS_PREFIX": 1},
        "Selected provenance counts")
    require(selected_modules == set(prior_by_module) | set(new_targets) and
            failed["module"] not in selected_modules and total == PAIR_BYTES,
            "Exact345 byte coverage")
    emitted = set()
    for row in selected:
        require(all(not dep.startswith("P196.") or dep in emitted for dep in row["imports"]),
                "Accepted import closure/order")
        emitted.add(row["module"])
    runtime = spec["auxiliary_runtime_archive"]
    require(runtime["archive_suffix"] == RUNTIME_SUFFIX and
            runtime["original_absolute_path"] == ORIGINAL_WORK_PREFIX + RUNTIME_SUFFIX and
            runtime["relative"] == "runtime/P196_Completion36_Runtime_51818078399.zip" and
            runtime["full_archive_member"] is None and runtime["crc32"] is None and
            runtime["archive_mode"] is None and
            runtime["mode_semantics"] == "COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN" and
            runtime["bytes"] == RUNTIME_BYTES and
            runtime["sha256"] == RUNTIME_SHA and runtime["mode"] == "0444" and
            runtime["original_artifact_id"] == 17860608186 and
            runtime["original_run_id"] == 51818078399, "Exact saved runtime archive")
    original_runtime = plan["providers"][0]["runtime_archive"]
    require([row["id"] for row in plan["providers"]] == ["original645"] and
            original_runtime["relative"] == runtime["relative"] and
            original_runtime["bytes"] == RUNTIME_BYTES and
            original_runtime["sha256"] == RUNTIME_SHA and
            runtime["archive_suffix"] ==
            plan["paths"]["provider_work_children"]["original645"] + "/" +
            original_runtime["relative"],
            "Original sole-provider runtime output")
    saved_provider = read_pinned_json(packet / "root_authority/original646_provider_projection.json",
        spec["input_pins"]["root_authority/original646_provider_projection.json"]["sha256"])
    for key, expected in plan["providers"][0]["receipt_expected"].items():
        require(type(saved_provider.get(key)) is type(expected) and
                saved_provider[key] == expected,
                "Published original646 saved provider receipt field differs: " + key)
    for key in plan["providers"][0]["zero_counters"]:
        require(type(saved_provider.get(key)) is int and saved_provider[key] == 0,
                "Published original646 saved provider executed a forbidden action")
    require(saved_provider["new_job"] == originals[0]["new_job"],
            "Published original646 saved provider job differs")
    saved_runtime = read_pinned_json(packet / "root_authority/original646_runtime_projection.json",
        spec["input_pins"]["root_authority/original646_runtime_projection.json"]["sha256"])
    require(saved_runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
            saved_runtime["runtime_archive_path"] == runtime["original_absolute_path"] and
            saved_runtime["zip_bytes"] == RUNTIME_BYTES and
            saved_runtime["zip_sha256"] == RUNTIME_SHA and
            saved_runtime["download_attempts"] == 0 and
            saved_runtime["compiler_calls"] == saved_runtime["checker_calls"] == 0,
            "Root-admitted saved runtime path and byte identity")
    member_name(runtime["relative"])
    member_name(runtime["archive_suffix"])
    require(total + RUNTIME_BYTES == MAX_TOTAL, "Fixed copied-byte total")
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
    require(receipt["opened_archive_member_bodies"] <= 691, "Selected body-open cap")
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


def copy646(packet, work):
    receipt = {
        "schema": "p196-original646-selected345-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 678,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 52118158170,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core678_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original646_gate_or_intake_reexecuted": False,
        "partial_download_policy": "The unchanged helper deletes an incomplete download; the completed ZIP, selected files, partial member manifest and failure receipt remain.",
        "new_job": {k: os.environ.get(k) for k in
                    ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_REF_NAME")},
    }
    copied = []
    try:
        spec, selected, helper = verify_inputs(packet)
        receipt["transport_disk_free_before"] = shutil.disk_usage(work).free
        require(receipt["transport_disk_free_before"] >= ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK,
                "Insufficient disk for the exact archive, selected bytes and evidence")
        token = os.environ.get("P196_GITHUB_TOKEN", "")
        require(token, "P196_GITHUB_TOKEN is absent")
        download = work / "P196_Original646_52118158170.zip"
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
                require(not (info.flag_bits & 1), "Encrypted archive member")
                kind = stat.S_IFMT(info.external_attr >> 16)
                require(kind in (0, stat.S_IFREG, stat.S_IFDIR),
                        "Nonregular archive member type")
                require((info.is_dir() and kind in (0, stat.S_IFDIR)) or
                        (not info.is_dir() and kind in (0, stat.S_IFREG)),
                        "Archive directory/type mismatch")
                require(info.filename not in names, "Duplicate archive member")
                names[info.filename] = info
                expanded += info.file_size
            require(expanded <= MAX_ARCHIVE_EXPANDED, "Archive expanded-byte cap")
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
            require(len(resolved) == 691, "Resolved selected-member count")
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
        require(len(copied) == 345 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 691,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected345_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL646_SELECTED345_AND_RUNTIME_ONLY",
            "selected345_manifest_sha256": sha(manifest),
            "copied_source_files": 345, "copied_object_files": 345,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected345_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy646_receipt.json").write_bytes(encoded(receipt))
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
    return copy646(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
