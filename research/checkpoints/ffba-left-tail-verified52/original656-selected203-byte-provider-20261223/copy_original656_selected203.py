#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original656.

Byte custody only. The exact retained artifact is downloaded once. Only the
406 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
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
ARTIFACT_ID = 18009727194
ARTIFACT_BYTES = 1367945465
ARTIFACT_SHA = "0c8232d613bbeae8d0a6c82503677fab67664a2e56e8f6506043999a6e2196b2"
CORE_SHA = "41ab922c4f60f94d8089489eac4b642c3148831a25a5573cf389ffc61e3fa4ed"
CURRENT_CORE_SHA = "21eee3546ac6dffb588bf51b350c76840752832db4983c7311f0414fd5b41ae1"
HISTORICAL_SPEC_SHA = "6df710a10ec92560186f96bcbc8f91e7d761703290303426aa265fc14b707b2b"
HISTORICAL_PAIR_BYTES = 306291128
HISTORICAL_TOTAL = 866707706
SPEC_SHA = "2406828f7a5bb91cd9b4a8f72b0686774a3b52325a18c05ff6eb5aa273bb2232"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 83797051
MAX_TOTAL = 644213629
MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native656_middle_fifteen/lean"
PRIOR_ROOT = "p196_native656_middle_fifteen/lean"
RUNTIME_SUFFIX = "p196_native656_original655_copy368/runtime/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "3c09676e102f22ff36ebe6e4494a036949665c58"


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
    current_spec = read_pinned_json(packet / "copy656_spec.json", SPEC_SHA)
    require(current_spec["schema"] == "p196-original656-selected203-byte-provider-spec/v1" and
            current_spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED",
            "Current subset spec identity")
    for relative, pin in current_spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Current pinned input differs: " + relative)
    spec = read_pinned_json(packet / "history/copy370_spec.json", HISTORICAL_SPEC_SHA)
    require(spec["schema"] == "p196-original656-selected370-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED", "Spec identity")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core707.json", CORE_SHA)
    root_intake = read_pinned_json(packet / "root_authority/original656_root_intake.json",
        spec["input_pins"]["root_authority/original656_root_intake.json"]["sha256"])
    acceptance = read_pinned_json(packet / "original656_acceptance_projection.json",
        spec["input_pins"]["original656_acceptance_projection.json"]["sha256"])
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
        spec["input_pins"]["retained_artifact_metadata.json"]["sha256"])
    plan = read_pinned_json(packet / "original656_target_plan.json",
        spec["input_pins"]["original656_target_plan.json"]["sha256"])
    catalog = read_pinned_json(packet / "original656_provider_catalog.json",
        spec["input_pins"]["original656_provider_catalog.json"]["sha256"])
    prior = read_pinned_json(packet / "prior_selected368_pairs.json",
        spec["input_pins"]["prior_selected368_pairs.json"]["sha256"])
    selected = read_pinned_json(packet / "selected370_pairs.json",
        spec["selected_manifest"]["sha256"])
    closure = read_pinned_json(packet / "accepted370_closure.json",
        spec["input_pins"]["accepted370_closure.json"]["sha256"])
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 707 and
            spec["authority"]["accepted_count"] == 707 and
            spec["authority"]["core_sha256"] == CORE_SHA, "Authority cardinality")
    prior_core = read_pinned_json(packet / "history/core705.json",
        spec["input_pins"]["history/core705.json"]["sha256"])
    require(prior_core["accepted_count"] == len(prior_core["pairs"]) == 705 and
            core["pairs"][:705] == prior_core["pairs"],
            "All705 previously accepted tuples unchanged")
    publication = read_pinned_json(packet / "root_authority/publication_commit.json",
        spec["input_pins"]["root_authority/publication_commit.json"]["sha256"])
    require(publication["sha"] == spec["authority"]["accepted_publication"] ==
            "68de8fb62c74579d21880de3c8ec83126dc1a29e" and
            publication["tree"]["sha"] == spec["authority"]["accepted_tree"] ==
            "e2f5ee02aecfe1a26082cfd98e6d24bbedb14640", "Published707 commit/tree")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 707, "Duplicate authority module")
    expected_checks = read_pinned_json(packet / "root_authority/expected_intake_check_names.json",
        spec["input_pins"]["root_authority/expected_intake_check_names.json"]["sha256"])
    original_closure = read_pinned_json(packet / "root_authority/original656_original_closure.json",
        spec["input_pins"]["root_authority/original656_original_closure.json"]["sha256"])
    root_authority = root_intake["original"]
    original_run = read_pinned_json(packet / "root_authority/original656_run_metadata.json",
        spec["input_pins"]["root_authority/original656_run_metadata.json"]["sha256"])
    require(root_intake["schema"] == "p196-root-native656-strict-original-intake/v1" and
            root_intake["status"] == "PASS_TWO_TARGET_PREFIX_ACCEPTED_FAILED_THIRD_EXCLUDED" and
            root_intake["checks_count"] == root_intake["passed"] == 86 and
            root_intake["failed"] == [] and
            [row["name"] for row in root_intake["checks"]] == expected_checks and
            len(expected_checks) == len(set(expected_checks)) == 86 and
            all(row["pass"] is True for row in root_intake["checks"]) and
            root_intake["accepted_before"] == 705 and
            root_intake["accepted_after"] == 707 and
            len(root_intake["admitted"]) == 2 and
            [row["ordinal"] for row in root_intake["admitted"]] == [706, 707] and
            core["previous_accepted_count"] == 705 and
            core["previous_core_sha256"] ==
            spec["input_pins"]["history/core705.json"]["sha256"] and
            core["root_original_intake_sha256"] ==
            spec["input_pins"]["root_authority/original656_root_intake.json"]["sha256"] and
            core["new_original_batch_complete"] is False and
            core["new_original_success_prefix_count"] == 2 and
            core["new_original_run_id"] == 52195112493 and
            root_authority["endpoint_calls"] == 1 and
            root_authority["endpoint_closed_forever"] is True and
            (root_authority["run"], root_authority["job"], root_authority["attempt"]) ==
            (52195112493, 161403654054, 1) and
            (original_run["id"], original_run["run_attempt"], original_run["head_sha"],
             original_run["head_branch"], original_run["status"], original_run["conclusion"]) ==
            (52195112493, 1, ORIGINAL_HEAD,
             "ci/ffba-middle-fifteen-native656-20261223", "completed", "failure"),
            "Published Root176 original656 accepted707 authority scope")
    require(original_closure["schema"] == "p196-root-original656-endpoint-closure/v1" and
            (original_closure["run_id"], original_closure["job_id"],
             original_closure["attempt"]) == (52195112493, 161403654054, 1) and
            original_closure["endpoint_calls"] == 1 and
            original_closure["status"] == "CLOSED_FOREVER" and
            original_closure["original_656_must_never_be_reacquired"] is True and
            original_closure["all_original_endpoints_through_656_closed"] is True and
            original_closure["strict_intake"] ==
            spec["input_pins"]["root_authority/original656_root_intake.json"] and
            original_closure["accepted_core707"] ==
            spec["input_pins"]["core707.json"],
            "Permanent original656 closure is retained, never reexecuted")
    batch = read_pinned_json(packet / "root_authority/original656_batch_projection.json",
        spec["input_pins"]["root_authority/original656_batch_projection.json"]["sha256"])
    require(batch["schema"] == "p196-native656-ordered-target-original/v1" and
            batch["status"] == "FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED" and
            batch["accepted_catalog_unchanged"] == 705 and
            batch["selected_accepted_pairs"] == batch["provider_union_pairs"] == 368 and
            batch["all368_and25_sources_tools_and_verified_prefix_unchanged"] is True and
            batch["all368_provider_pairs_runtime_zip_and_receipts_unchanged"] is True and
            batch["automatic_catalog_append"] is False and
            batch["builder_call_attempts"] == 3 and
            core["new_original_batch_receipt_scope"] ==
            "EXACT_TWO_SUCCESS_PREFIX_OF25_THIRD_FAILED_22_UNATTEMPTED" and
            core["new_original_batch_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original656_root_intake.json"]["sha256"] and
            core["new_original_console_projection_sha256"] ==
            spec["input_pins"]["root_authority/original656_batch_projection.json"]["sha256"] and
            core["new_original_result_declared_sha256"] == batch["original_result_sha256"] and
            batch["core_sha256"] == spec["input_pins"]["history/core705.json"]["sha256"],
            "Exact original656 batch and distinct Root intake/projection digest fields")
    require(acceptance["schema"] == "p196-original656-accepted707-provider-metadata-projection/v1" and
            acceptance["root_intake"] ==
            spec["input_pins"]["root_authority/original656_root_intake.json"],
            "Projection binds the complete published Root intake")
    require(acceptance["status"] == "ACCEPTED_EXACT_TWO_ORIGINAL_PREFIX_MODULES_ONLY" and
            acceptance["previous_accepted_count"] == 705 and
            acceptance["accepted_count"] == 707 and
            acceptance["accepted_ordinals"] == [706, 707] and
            acceptance["whole_batch_passed"] is False and
            acceptance["whole_batch_acceptance"] is False, "Preserved original prefix acceptance")
    require((acceptance["run"], acceptance["job"], acceptance["attempt"],
             acceptance["original_candidate"]) ==
            (52195112493, 161403654054, 1, ORIGINAL_HEAD), "Original run/job/head/attempt")
    require(acceptance["new_pairs"] == core["pairs"][705:707] and
            acceptance["accepted_prefix_unchanged"] is True and
            acceptance["original_endpoint_state"] == "CLOSED_AFTER_ONE_ACQUISITION" and
            root_authority["endpoint_closed_forever"] is True,
            "Exact appended tuples and closed original")
    artifact = retained
    require(artifact == acceptance["original_artifact"] == root_intake["artifact"],
            "Accepted artifact metadata differs")
    require(original_closure["raw"] == root_authority["raw"] and
            original_closure["decoded_log"] == root_authority["log"] and
            root_authority["intent"] ==
            spec["input_pins"]["root_authority/original656_intent.json"] and
            original_closure["console_projection"] ==
            spec["input_pins"]["root_authority/original656_batch_projection.json"] and
            original_closure["console_projection_is_not_artifact_file"] is True and
            root_intake["console_projection_is_not_artifact_result"] is True and
            original_closure["declared_artifact_original_result_sha256"] ==
            root_intake["declared_artifact_result_sha256"] == batch["original_result_sha256"],
            "Saved656 closure and distinct projection/artifact-result identities")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA), "Artifact identity")
    require(spec["artifact"] == {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
            "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
            "Spec artifact identity")
    require(artifact["workflow_run"]["id"] == 52195112493 and
            artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD, "Artifact run/head")
    require(plan["accepted_catalog_unchanged"] == 705 and len(plan["targets"]) == 25 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 163 and
            batch["plan_sha256"] ==
            spec["input_pins"]["original656_target_plan.json"]["sha256"] and
            batch["provider_catalog_sha256"] ==
            spec["input_pins"]["original656_provider_catalog.json"]["sha256"] and
            batch["closure_sha256"] == plan["authority"]["closure_sha256"],
            "Original25 plan, catalog and closure scope")
    require(plan["paths"]["new_target_work_child"] == "p196_native656_middle_fifteen" and
            plan["paths"]["provider_work_children"] == {
                "original655": "p196_native656_original655_copy368"} and
            plan["paths"]["accepted_staging"] == "lean" and
            MAIN_ROOT == PRIOR_ROOT == plan["paths"]["new_target_work_child"] + "/lean",
            "Original retained common staging root")
    workflow = (packet / "evidence/original_workflow.yml.txt").read_text(encoding="utf-8")
    for root in ("p196_native656_middle_fifteen", "p196_native656_original655_copy368"):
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
            '        require(actual_staged == expected_staged and len(actual_staged) == 736,\n'):
        require(harness.count(fragment) == 1, "Exact executed368 staging path differs")
    require(catalog["union_pairs"] == catalog["selected_pairs"] == 368 and
            catalog["excluded_superset_modules"] == [] and
            catalog["current_tuple_authority"] == 705 and
            set(catalog["providers"]) == {"original655"} and
            len(catalog["providers"]["original655"]) == 368,
            "Exact original656 one-provider prior-input catalog")
    require(plan["provider_catalog"]["sha256"] ==
            spec["input_pins"]["original656_provider_catalog.json"]["sha256"] and
            plan["provider_catalog"]["pairs"] == plan["provider_catalog"]["selected_pairs"] == 368 and
            plan["provider_catalog"]["selected_bytes"] == 304976251 and
            plan["provider_catalog"]["provider_ids"] == ["original655"],
            "Executed selected368 plan binding")
    require(len(prior) == 368 and prior ==
            sorted(catalog["providers"]["original655"], key=lambda row: row["ordinal"]) and
            sum(row[k]["bytes"] for row in prior for k in ("source", "object")) == 304976251,
            "Unchanged prior368 metadata")
    prior_by_module = {row["module"]: row for row in prior}
    require(len(prior_by_module) == 368, "Duplicate prior module")
    originals = acceptance["successful_targets"]
    require(len(originals) == len(root_intake["admitted"]) == 2,
            "Published two admitted original tuples")
    for offset, admitted_root in enumerate(root_intake["admitted"]):
        require(admitted_root["ordinal"] == 706 + offset and
                {key: admitted_root[key] for key in
                 ("module", "imports", "source_sha256", "object_sha256")} ==
                core["pairs"][705 + offset] and
                admitted_root["source_git_blob"] == plan["targets"][offset]["source_git_blob"] and
                admitted_root["source_bytes"] == plan["targets"][offset]["source_bytes"] and
                admitted_root["source_sha256"] == plan["targets"][offset]["source_sha256"] and
                admitted_root["object_bytes"] == originals[offset]["object_bytes"] and
                admitted_root["module"] == originals[offset]["module"] and
                admitted_root["source_sha256"] == originals[offset]["source_sha256"] and
                admitted_root["object_sha256"] == originals[offset]["object_sha256"] and
                admitted_root["public_audits"] == len(originals[offset]["expected_audits"]) and
                admitted_root["theorem_bodies"] == plan["targets"][offset]["theorem_body_count"] and
                admitted_root["original_builder_result"] == originals[offset]["original_builder_result"] and
                admitted_root["original_builder_receipt"] ==
                originals[offset]["original_builder_receipt"] and
                spec["input_pins"]["root_authority/original656_success" +
                                  str(offset + 1) + "_builder_receipt.json"]["sha256"] ==
                admitted_root["original_builder_receipt"]["sha256"],
                "Published admitted tuples, flat source fields and exact original receipt")
    require(originals == batch["completed_targets"] and len(originals) == 2 and
            [row["position"] for row in originals] == [1, 2] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"][:2]] ==
            [row["module"] for row in core["pairs"][705:707]] and
            [row["ordinal"] for row in acceptance["accepted_success_summaries"]] == [706, 707],
            "Exact successful original prefix only")
    admitted_metadata = read_pinned_json(
        packet / "root_authority/original656_accepted_prefix_metadata.json",
        spec["input_pins"]["root_authority/original656_accepted_prefix_metadata.json"]["sha256"])
    require(admitted_metadata == originals, "Exact admitted two-prefix metadata")
    for offset, original in enumerate(originals):
        receipt_relative = "root_authority/original656_success" + str(offset + 1) + "_builder_receipt.json"
        original_receipt = read_pinned_json(packet / receipt_relative,
            spec["input_pins"][receipt_relative]["sha256"])
        require(original_receipt == original["original_builder_result"] and
                spec["input_pins"][receipt_relative]["sha256"] ==
                original["original_builder_receipt"]["sha256"],
                "Exact original builder receipt bytes")
    for offset, admitted in enumerate(originals):
        summary = acceptance["accepted_success_summaries"][offset]
        original_plan = plan["targets"][offset]
        require(admitted["accepted_catalog_unchanged"] == 705 and
                admitted["selected_accepted_pairs"] == 368 and
                admitted["accepted_inputs_sources_tools_predecessors_unchanged"] is True and
                admitted["automatic_retry"] is False and
                admitted["source_sha256"] == original_plan["source_sha256"] and
                admitted["expected_audits"] == original_plan["expected_audits"] and
                admitted["new_job"] == {
                    "GITHUB_RUN_ID": "52195112493", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_SHA": ORIGINAL_HEAD,
                    "GITHUB_REF_NAME": "ci/ffba-middle-fifteen-native656-20261223"} and
                (summary["ordinal"], summary["module"], summary["source_bytes"],
                 summary["source_sha256"], summary["object_bytes"], summary["object_sha256"]) ==
                (706 + offset, admitted["module"], original_plan["source_bytes"],
                 admitted["source_sha256"], admitted["object_bytes"], admitted["object_sha256"]) and
                summary["audits"] == admitted["expected_audits"] and
                summary["original_builder_receipt"] == admitted["original_builder_receipt"],
                "Root-admitted exact tuples, sizes and unchanged staged368 inputs")
    new_targets = {row["module"]: row for row in originals}
    original_plans = {row["module"]: row for row in plan["targets"]}
    failed = acceptance["failed_target"]
    failed_receipt_relative = "root_authority/original656_failed3_builder_receipt.json"
    failed_receipt = read_pinned_json(packet / failed_receipt_relative,
        spec["input_pins"][failed_receipt_relative]["sha256"])
    require(set(prior_by_module).isdisjoint(new_targets) and
            failed == batch["active_target"] and isinstance(failed, dict) and
            failed["position"] == root_intake["first_failure"]["position"] == 3 and
            failed["module"] == root_intake["first_failure"]["module"] ==
            plan["targets"][2]["module"] and
            failed["source_sha256"] == plan["targets"][2]["source_sha256"] ==
            root_intake["first_failure"]["source_sha256"] and
            root_intake["first_failure"]["source_git_blob"] == plan["targets"][2]["source_git_blob"] and
            root_intake["first_failure"]["accepted"] is False and
            failed["status"] == "FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED" and
            failed_receipt == failed["original_builder_result"] and
            spec["input_pins"][failed_receipt_relative]["sha256"] ==
            failed["original_builder_receipt"]["sha256"] and
            failed_receipt["passed"] is False and
            [step["name"] for step in failed_receipt["steps"]] == ["compile"] and
            failed_receipt["steps"][0]["exit_code"] == 1 and
            failed_receipt["steps"][0]["log_sha256"] ==
            root_intake["first_failure"]["original_compile_log_sha256"] and
            batch["builder_targets"] == [row["module"] for row in plan["targets"][:3]] and
            acceptance["unattempted_targets"] ==
            [row["module"] for row in root_intake["unattempted"]] ==
            [row["module"] for row in plan["targets"][3:]] and
            [row["position"] for row in root_intake["unattempted"]] == list(range(4, 26)) and
            [row["source_sha256"] for row in root_intake["unattempted"]] ==
            [row["source_sha256"] for row in plan["targets"][3:]] and
            len(acceptance["unattempted_targets"]) == 22 and
            original_closure["accepted_positions"] == [1, 2] and
            original_closure["failed_position"] == 3 and
            original_closure["unattempted_positions"] == list(range(4, 26)),
            "Preserved failed third target and22 unattempted targets")
    require(len(selected) == spec["selected_pairs"] == 370 and
            spec["selected_source_object_members"] == 740 and
            spec["selected_pair_bytes"] == HISTORICAL_PAIR_BYTES and
            spec["selected_total_bytes"] == HISTORICAL_TOTAL and
            spec["opened_member_body_limit"] == 741, "Fixed selection cardinality")
    require(closure["schema"] == "p196-current707-accepted-closure370/v1" and
            closure["current_authority"] == closure["maximum_ordinal"] == 707 and
            closure["accepted_pairs"] == len(closure["pairs"]) == 370 and
            [{key: row[key] for key in
              ("ordinal", "module", "imports", "source_sha256", "object_sha256")}
             for row in selected] == closure["pairs"], "Exact current370 closure")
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
            guards["transport_disk_free_minimum_bytes"] == ARTIFACT_BYTES + HISTORICAL_TOTAL + 64 * BLOCK and
            guards["all_archive_member_names_canonical_and_unique"] is True and
            guards["all_archive_member_types_regular_or_directory"] is True and
            guards["encrypted_members_allowed"] is False,
            "Explicit bounded transport guards")
    selected_modules, groups = set(), {}
    total, previous = 0, 0
    for row in selected:
        module, ordinal = row["module"], row["ordinal"]
        require(isinstance(ordinal, int) and previous < ordinal <= 707 and
                module not in selected_modules and
                core["pairs"][ordinal - 1]["module"] == module, "Selected order/module")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT
        if module in new_targets:
            origin, original_plan = new_targets[module], original_plans[module]
            provenance = "ORIGINAL656_ACCEPTED_SELECTED_PREFIX"
            require(ordinal == 705 + origin["position"] and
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
            require(module in prior_by_module and ordinal <= 705, "Unknown prior input")
            origin = prior_by_module[module]
            provenance = "ORIGINAL656_SELECTED368_STAGED_INPUT"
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
        "ORIGINAL656_SELECTED368_STAGED_INPUT": 368, "ORIGINAL656_ACCEPTED_SELECTED_PREFIX": 2},
        "Selected provenance counts")
    selected_new_modules = {row["module"] for row in core["pairs"][705:707]}
    require(spec["original"]["selected_success_ordinals"] ==
            acceptance["selected_new_ordinals"] == [706, 707] and
            spec["original"]["unselected_accepted_ordinals"] ==
            acceptance["unselected_admitted_ordinals"] == [] and
            selected_new_modules == set(new_targets) and
            selected_modules == set(prior_by_module) | selected_new_modules and
            failed["module"] not in selected_modules and total == HISTORICAL_PAIR_BYTES,
            "Exact370 dependency bytes; both admitted prefix modules selected")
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
    require([row["id"] for row in plan["providers"]] == ["original655"] and
            original_runtime["relative"] == runtime["relative"] and
            original_runtime["bytes"] == RUNTIME_BYTES and
            original_runtime["sha256"] == RUNTIME_SHA and
            runtime["archive_suffix"] ==
            plan["paths"]["provider_work_children"]["original655"] + "/" +
            original_runtime["relative"],
            "Original sole-provider runtime output")
    saved_provider = read_pinned_json(packet / "root_authority/original656_provider_projection.json",
        spec["input_pins"]["root_authority/original656_provider_projection.json"]["sha256"])
    for key, expected in plan["providers"][0]["receipt_expected"].items():
        require(type(saved_provider.get(key)) is type(expected) and
                saved_provider[key] == expected,
                "Published original656 saved provider receipt field differs: " + key)
    for key in plan["providers"][0]["zero_counters"]:
        require(type(saved_provider.get(key)) is int and saved_provider[key] == 0,
                "Published original656 saved provider executed a forbidden action")
    require(saved_provider["new_job"] == originals[0]["new_job"],
            "Published original656 saved provider job differs")
    saved_runtime = read_pinned_json(packet / "root_authority/original656_runtime_projection.json",
        spec["input_pins"]["root_authority/original656_runtime_projection.json"]["sha256"])
    require(saved_runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
            saved_runtime["runtime_archive_path"] == runtime["original_absolute_path"] and
            saved_runtime["zip_bytes"] == RUNTIME_BYTES and
            saved_runtime["zip_sha256"] == RUNTIME_SHA and
            saved_runtime["provider_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original656_provider_projection.json"]["sha256"] and
            saved_runtime["transport_artifact_id"] ==
            plan["providers"][0]["receipt_expected"]["artifact_id"] and
            saved_runtime["transport_artifact_sha256"] ==
            plan["providers"][0]["receipt_expected"]["actual_zip_sha256"] and
            saved_runtime["download_attempts"] == 0 and
            saved_runtime["compiler_calls"] == saved_runtime["checker_calls"] == 0,
            "Root-admitted saved runtime path and byte identity")
    member_name(runtime["relative"])
    member_name(runtime["archive_suffix"])
    require(total + RUNTIME_BYTES == HISTORICAL_TOTAL, "Fixed copied-byte total")
    # The complete historical370 qualification above is retained as donor history.
    # Only the exact current203 subset below is returned to the existing copy loop.
    current_core = read_pinned_json(packet / "core738.json", CURRENT_CORE_SHA)
    current_admission = read_pinned_json(packet / "current/core738_admission.json",
        current_spec["input_pins"]["current/core738_admission.json"]["sha256"])
    current_prior_closure = read_pinned_json(packet / "current/prior_root_closure203.json",
        current_spec["input_pins"]["current/prior_root_closure203.json"]["sha256"])
    current_closure = read_pinned_json(packet / "current/root_closure203.json",
        current_spec["input_pins"]["current/root_closure203.json"]["sha256"])
    subset = read_pinned_json(packet / "selected203_pairs.json",
        current_spec["selected_manifest"]["sha256"])
    current_freeze = read_pinned_json(packet / "current/root_frozen_scope.json",
        current_spec["input_pins"]["current/root_frozen_scope.json"]["sha256"])
    current_records = read_pinned_json(packet / "current/root_target_records.json",
        current_spec["input_pins"]["current/root_target_records.json"]["sha256"])
    current_publication = read_pinned_json(packet / "current/root_publication.json",
        current_spec["input_pins"]["current/root_publication.json"]["sha256"])
    current_ref = read_pinned_json(packet / "current/root_actual_ref.json",
        current_spec["input_pins"]["current/root_actual_ref.json"]["sha256"])
    current_state = read_pinned_json(packet / "current/root_state240.json",
        current_spec["input_pins"]["current/root_state240.json"]["sha256"])
    require(current_core["schema"] == "p196-current-native-accepted-core738/v1" and
            current_core["accepted_count"] == len(current_core["pairs"]) == 738 and
            len({row["module"] for row in current_core["pairs"]}) == 738 and
            current_core["pairs"][:707] == core["pairs"] and
            current_core["previous_accepted_count"] == 737 and
            current_core["previous_core_sha256"] == current_prior_closure["core"]["sha256"] and
            current_spec["authority"]["accepted_count"] == 738 and
            current_spec["authority"]["core_sha256"] == CURRENT_CORE_SHA,
            "Current738 and the literal historical707 accepted prefix")
    require(current_admission["schema"] == "P196_NATIVE674_PREFIX738_ADMISSION_V1" and
            current_admission["status"] == "ESTABLISHED_LEAN_COMPILED_KERNEL_CHECKED_PUBLIC_AXIOMS_CLEAN" and
            current_admission["accepted_before"] == 737 and
            current_admission["accepted_after"] == 738 and
            current_admission["old737_ordered_tuples_preserved"] is True and
            current_admission["accepted_core"] == current_spec["input_pins"]["core738.json"] and
            current_admission["previous_core"] == current_prior_closure["core"] and
            current_admission["intake_invocations"] == current_admission["original_endpoint_calls"] == 1 and
            current_admission["replay_permitted"] is False and
            current_core["root_original_intake_sha256"] == current_admission["strict_intake"]["sha256"],
            "Saved current738 admission only; no original or intake invocation")
    require(current_closure["schema"] == "P196_NATIVE675_EXACT203_ACCEPTED_CLOSURE_CURRENT738_V1" and
            current_closure["status"] == "EXISTING_EXACT203_ORDER_AND_TUPLES_ADOPTED_CURRENT738" and
            current_closure["core"] == current_spec["input_pins"]["core738.json"] and
            current_closure["previous_exact203_metadata"] ==
            current_spec["input_pins"]["current/prior_root_closure203.json"] and
            current_closure["count"] == len(current_closure["pairs"]) == 203 and
            current_closure["pairs"] == current_prior_closure["rows"] and
            current_closure["maximum_ordinal"] == 706 and
            current_closure["metadata_tuple_joins"] == 203 and
            current_closure["accepted_proof_reexecution"] is False and
            current_closure["previous_closure_DFS_reexecuted"] is False and
            current_prior_closure["schema"] == "p196-actual-head-two-source-accepted-closure/v1" and
            current_prior_closure["count"] == 203 and current_prior_closure["native"] == 0 and
            current_prior_closure["inherited186_researched_without_replay"] is True,
            "Exact Root203 order adopted under current738 without a new closure search")
    require(current_freeze["schema"] == "P196_NATIVE675_FIXED_GLOBAL_HEADS_FROZEN_SCOPE_V1" and
            current_freeze["status"] == "FIXED_SOURCE_SCOPE_AND_BASE_CONTROLLER_PROVIDER_QUALIFICATION_PENDING" and
            current_freeze["accepted"] == 738 and current_freeze["owner"] == "root" and
            current_freeze["core"] == current_spec["input_pins"]["core738.json"] and
            current_freeze["closure"] == current_spec["input_pins"]["current/root_closure203.json"] and
            current_freeze["records"] == current_spec["input_pins"]["current/root_target_records.json"] and
            current_freeze["base"]["publication"] ==
            current_spec["input_pins"]["current/root_publication.json"] and
            current_freeze["base"]["actual_ref"] ==
            current_spec["input_pins"]["current/root_actual_ref.json"] and
            current_freeze["scope"] == current_records["scope"] ==
            {"targets": 2, "bodies": 5, "public_audits": 5, "source_bytes": 7375} and
            current_freeze["targets"] == current_records["targets"] and
            current_records["schema"] == "P196_NATIVE675_FIXED_TWO_GLOBAL_HEAD_TARGETS_V1" and
            current_records["native_status"] == "NOT_ATTEMPTED" and
            current_freeze["actions"] ==
            {"activation": 0, "candidate": 0, "intake": 0, "original": 0, "provider_execution": 0} and
            current_freeze["no_scope_expansion_without_new_freeze"] is True and
            current_freeze["branch"] == "ci/ffba-global-heads-native675-20261223" and
            current_freeze["provider_directory"] ==
            "research/checkpoints/ffba-left-tail-verified52/original656-selected203-byte-provider-20261223" and
            current_freeze["native674_closed"]["original"] ==
            current_freeze["native674_closed"]["intake"] == 1 and
            current_freeze["native674_closed"]["replay_permitted"] is False and
            current_freeze["native674_closed"]["result"] == current_admission["strict_intake"],
            "Exact frozen Native675 two-target scope and closed prior original")
    current_base = current_freeze["base"]
    require(current_base["commit"] == "f730acd1ac890998b3c5e4d67f0de8ebe275a309" and
            current_base["tree"] == "e822c68f6a354af2c8a827f31cd451356e6f9bd5" and
            current_spec["authority"]["accepted_publication"] == current_base["commit"] and
            current_spec["authority"]["accepted_tree"] == current_base["tree"] and
            current_publication["schema"] == "P196_ROOT240_PUBLICATION_READBACK_V1" and
            current_publication["status"] == "EXACT84_LEAVES_891_SIBLINGS_AND_OWNED_BRANCH_CAS_VERIFIED" and
            current_publication["accepted"] == 738 and current_publication["P196"] == "UNRESOLVED" and
            current_publication["commit"] == current_base["commit"] and
            current_publication["tree"] == current_base["tree"] and
            current_publication["native674_closed"] is True and
            current_publication["leaf_count"] == len(current_publication["registry"]) == 84 and
            current_publication["preserved_siblings"] == 891 and
            current_publication["state"] == current_spec["input_pins"]["current/root_state240.json"],
            "Current Root240 complete publication identity and exact registry")
    require(current_ref["schema"] == "P196_ROOT240_ACTUAL_REF_READBACK_V1" and
            current_ref["accepted"] == 738 and current_ref["P196"] == "UNRESOLVED" and
            current_ref["publication"] == current_base["publication"] and
            current_ref["commit"] == current_base["commit"] and
            current_ref["tree"] == current_base["tree"] and
            current_ref["actual_commit"] == current_publication["actual_commit"] and
            current_ref["actual_ref"] == current_publication["actual_ref"] and
            current_ref["actual_commit"]["sha"] == current_base["commit"] and
            current_ref["actual_commit"]["tree"]["sha"] == current_base["tree"] and
            len(current_ref["actual_commit"]["parents"]) == 1 and
            current_ref["actual_commit"]["parents"][0]["sha"] == current_publication["parent"] and
            current_ref["actual_ref"]["ref"] == "refs/heads/research/ffba-head7-current627-20261223" and
            current_ref["actual_ref"]["object"]["type"] == "commit" and
            current_ref["actual_ref"]["object"]["sha"] == current_base["commit"],
            "Actual owned Root240 commit, sole parent, tree and ref readback")
    require(current_state["schema"] == "P196_FFBA_ROOT240_NATIVE674_ACCEPTED738_AND_GLOBAL_HEADS_V1" and
            current_state["status"] == "ACTIVE_RESEARCH_NATIVE674_CLOSED_PREFIX738_ACCEPTED" and
            current_state["P196"] == "UNRESOLVED" and
            current_state["accepted"]["count"] == 738 and
            current_state["accepted"]["core"] == current_spec["input_pins"]["core738.json"] and
            current_state["accepted"]["admission"] ==
            current_spec["input_pins"]["current/core738_admission.json"] and
            current_state["accepted"]["old737_ordered_tuples_preserved"] is True and
            current_state["native674"]["replay_permitted"] is False and
            current_state["native674"]["actions"]["original"] ==
            current_state["native674"]["actions"]["intake"] == 1 and
            current_state["global_heads"]["closure"] ==
            current_spec["input_pins"]["current/prior_root_closure203.json"],
            "Current738 state and historical Root737 closure remain separately bound")
    current_tree = current_publication["checkpoint_subtree"]
    require(current_tree["truncated"] is False and
            len({entry["path"] for entry in current_tree["tree"]}) == len(current_tree["tree"]),
            "Complete unique recursive Root240 checkpoint tree")
    current_leaves = {}
    for entry in current_tree["tree"]:
        member_name(entry["path"])
        require((entry["type"], entry["mode"]) in (("blob", "100644"), ("tree", "040000")),
                "Root240 checkpoint contains only regular files and directories")
        if entry["type"] == "blob":
            current_leaves[entry["path"]] = entry
    require(set(current_leaves) == set(current_publication["registry"]) and
            all(current_leaves[path]["sha"] == pin["git_blob"] and
                current_leaves[path]["size"] == pin["bytes"]
                for path, pin in current_publication["registry"].items()),
            "Every Root240 regular leaf matches the complete actual registry")
    current_walks = current_publication["ancestor_walks"]
    current_child_sha = current_tree["sha"]
    current_sibling_count = 0
    require([walk["path"] for walk in current_walks] == [
                "research/checkpoints/ffba-left-tail-verified52",
                "research/checkpoints", "research", ""], "Exact Root240 ancestor path chain")
    for walk, child in zip(current_walks, [
            current_publication["prefix"].split("/")[-1],
            "ffba-left-tail-verified52", "checkpoints", "research"]):
        before = {entry["path"]: entry for entry in walk["old"]["tree"]}
        after = {entry["path"]: entry for entry in walk["current"]["tree"]}
        require(walk["old"]["truncated"] is False and walk["current"]["truncated"] is False and
                len(before) == len(walk["old"]["tree"]) and
                len(after) == len(walk["current"]["tree"]) and
                set(before) - {child} == set(after) - {child} and
                all(after[name] == entry for name, entry in before.items() if name != child) and
                after[child]["type"] == "tree" and after[child]["mode"] == "040000" and
                after[child]["sha"] == current_child_sha and
                sum(name != child for name in before) == walk["preserved_siblings"],
                "Every unrelated Root240 ancestor entry is literal")
        current_sibling_count += walk["preserved_siblings"]
        current_child_sha = walk["current"]["sha"]
    require(current_child_sha == current_base["tree"] and current_sibling_count == 891,
            "Complete Root240 tree chain and all891 preserved siblings")
    current_registry_routes = {
        "STATE.json": "current/root_state240.json",
        "accepted/core738.json": "core738.json",
        "accepted/ADMISSION738.json": "current/core738_admission.json",
        "global_heads/closure203.json": "current/prior_root_closure203.json",
        "head3/source/RootEightPhaseThirteenActualNineteenThirteen.lean": "current/source01.lean",
        "global_heads/source/RootEightPhaseThirteenActualTwentyThreeHeads.lean": "current/source02.lean",
        "head3/peer/INDEX.json": "current/source01_peer_index.json",
        "global_heads/peer/INDEX.json": "current/source02_peer_index.json",
    }
    require(all(current_publication["registry"][published] == current_spec["input_pins"][local]
                for published, local in current_registry_routes.items()),
            "Current provider inputs bind the exact published source and authority leaves")
    require(len(subset) == current_spec["selected_pairs"] == 203 and
            current_spec["selected_source_object_members"] == 406 and
            current_spec["selected_pair_bytes"] == PAIR_BYTES and
            current_spec["selected_total_bytes"] == MAX_TOTAL and
            current_spec["opened_member_body_limit"] == 407 and
            {key: current_spec["selected_manifest"][key] for key in
             ("bytes", "sha256", "git_blob")} == current_spec["input_pins"]["selected203_pairs.json"] and
            [{key: row[key] for key in
              ("ordinal", "module", "imports", "source_sha256", "object_sha256")}
             for row in subset] == current_closure["pairs"],
            "Exact Root203 row order and copied-byte cardinality")
    donor_by_module = {row["module"]: row for row in selected}
    subset_modules, subset_ordinals, emitted = set(), set(), set()
    subset_total, subset_groups = 0, {}
    for row in subset:
        module, ordinal = row["module"], row["ordinal"]
        require(type(ordinal) is int and 1 <= ordinal <= 706 and
                ordinal not in subset_ordinals and module not in subset_modules and
                module in donor_by_module and row == donor_by_module[module],
                "Strict subset keeps every complete reviewed donor descriptor literal")
        require(current_core["pairs"][ordinal - 1] ==
                {key: row[key] for key in ("module", "imports", "source_sha256", "object_sha256")},
                "Selected current738 tuple differs")
        require(all(not dep.startswith("P196.") or dep in emitted for dep in row["imports"]),
                "Root203 dependency order is not replaced by ordinal order")
        emitted.add(module)
        subset_modules.add(module)
        subset_ordinals.add(ordinal)
        subset_groups[row["provenance"]] = subset_groups.get(row["provenance"], 0) + 1
        subset_total += sum(row[kind]["bytes"] for kind in ("source", "object"))
    require(subset_groups == current_spec["selected_groups"] == {
                "ORIGINAL656_SELECTED368_STAGED_INPUT": 202,
                "ORIGINAL656_ACCEPTED_SELECTED_PREFIX": 1} and
            subset_ordinals & {706, 707} == {706} and 738 not in subset_ordinals and
            current_spec["original"]["selected_success_ordinals"] == [706] and
            current_spec["original"]["unselected_accepted_ordinals"] == [707] and
            current_spec["original"]["permanent_closure"] ==
            spec["original"]["permanent_closure"] and
            subset_total == PAIR_BYTES and subset_total + RUNTIME_BYTES == MAX_TOTAL,
            "Exact203 subset and preserved unselected admitted707")
    require(current_spec["historical_donor_spec"] ==
            current_spec["input_pins"]["history/copy370_spec.json"] and
            current_spec["historical_donor_spec"]["sha256"] == HISTORICAL_SPEC_SHA and
            current_spec["artifact"] == spec["artifact"] and
            current_spec["auxiliary_runtime_archive"] == runtime and
            current_freeze["provider"]["id"] == "original656" and
            current_freeze["provider"]["artifact_id"] == ARTIFACT_ID and
            current_freeze["provider"]["artifact_bytes"] == ARTIFACT_BYTES and
            current_freeze["provider"]["artifact_sha256"] == ARTIFACT_SHA and
            current_freeze["provider"]["pairs"] == 203 and
            current_freeze["provider"]["opened_member_bodies"] == 407 and
            current_freeze["provider"]["selected_proof_bytes"] == PAIR_BYTES and
            current_freeze["provider"]["runtime_zip_bytes"] == RUNTIME_BYTES and
            current_freeze["provider"]["total_copy_bytes"] == MAX_TOTAL,
            "Same single original656 archive and unchanged runtime donor")
    expected_guards = dict(guards)
    expected_guards["transport_disk_free_minimum_bytes"] = ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK
    require(current_spec["guards"] == expected_guards and
            current_spec["member_identity"]["mode"] == identity["mode"] and
            current_spec["member_identity"]["full_zip_prefix_observed"] is False and
            current_spec["member_identity"]["crc32_observed"] is False and
            current_spec["member_identity"]["archive_modes_observed"] is False,
            "Every inherited archive/member/runtime guard retained")
    target_modules = set()
    source_total = 0
    audit_total = 0
    body_total = 0
    require(len(current_records["targets"]) == 2 and
            current_closure["source_targets"] ==
            [row["module"] for row in current_records["targets"]],
            "Two exact source records in the frozen order")
    for position, target in enumerate(current_records["targets"], 1):
        relative = "current/source0" + str(position) + ".lean"
        member_name(relative)
        raw = (packet / relative).read_bytes()
        target_pin = {"bytes": target["source_bytes"], "sha256": target["source_sha256"],
                      "git_blob": target["source_git_blob"]}
        require(target["position"] == position and
                target_pin == current_spec["input_pins"][relative] ==
                current_prior_closure["sources"][position - 1] and
                len(raw) == target_pin["bytes"] and sha(raw) == target_pin["sha256"] and
                target["source_review"]["peer"] ==
                current_spec["input_pins"]["current/source0" + str(position) + "_peer_index.json"] and
                target["autoImplicit_false"] is True and target["max_heartbeats"] == 4000000,
                "Current target exact source bytes and completed source peer")
        lines = raw.decode("utf-8").splitlines()
        actual_imports = [line.split()[1] for line in lines if line.startswith("import ")]
        actual_audits = []
        current_namespaces = []
        for line in lines:
            if line.startswith("namespace "):
                current_namespaces.append(line.split()[1])
            elif line.startswith("end "):
                require(current_namespaces and current_namespaces[-1] == line.split()[1],
                        "Pinned source namespace end differs")
                current_namespaces.pop()
            elif line.startswith("#print axioms "):
                name = line.split("#print axioms", 1)[1].strip()
                actual_audits.append(".".join(current_namespaces + [name]))
        require(not current_namespaces and
                actual_imports == target["direct_imports"] and
                actual_audits == target["expected_audits"] and
                all(not dep.startswith("P196.") or
                    dep in subset_modules or dep in target_modules for dep in actual_imports) and
                target["module"] not in subset_modules and target["module"] not in target_modules,
                "Current source uses only the selected accepted set or preceding target")
        target_modules.add(target["module"])
        source_total += len(raw)
        audit_total += len(actual_audits)
        body_total += target["theorem_body_count"]
    require(source_total == 7375 and audit_total == body_total == 5,
            "Exact current two-source body, audit and byte totals")
    return current_spec, subset, helper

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
    require(receipt["opened_archive_member_bodies"] <= 407, "Selected body-open cap")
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


def copy656(packet, work):
    receipt = {
        "schema": "p196-original656-selected203-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 738,
        "historical_donor_authority_count": 707,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 52195112493,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core738_sha256": CURRENT_CORE_SHA,
        "historical_core707_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original656_gate_or_intake_reexecuted": False,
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
        download = work / "P196_Original656_52195112493.zip"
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
            require(len(resolved) == 407, "Resolved selected-member count")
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
        require(len(copied) == 203 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 407,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected203_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL656_SELECTED203_AND_RUNTIME_ONLY",
            "selected203_manifest_sha256": sha(manifest),
            "copied_source_files": 203, "copied_object_files": 203,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected203_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy656_receipt.json").write_bytes(encoded(receipt))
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
    return copy656(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
