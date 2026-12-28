#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original660.

Byte custody only. The exact retained artifact is downloaded once. Only the
752 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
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
ARTIFACT_ID = 18025925080
ARTIFACT_BYTES = 1200292108
ARTIFACT_SHA = "9ffc72fd8a3d6faecba35f4ccbf7945f4d504045a85120432400b58adb9f2104"
CORE_SHA = "0ab0f88834b388a0f26b428c3cd4da73acfdce8d5b9caa61ef88870fddca2be5"
SPEC_SHA = "650cff0cdd3a923fc04b6cf4042d68237d65c9b28de5eebf0bfae61d876b01e2"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 314806607
MAX_TOTAL = 875223185
MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native660_middle_fifteen/lean"
PRIOR_ROOT = "p196_native660_original659_copy373/lean"
RUNTIME_SUFFIX = "p196_native660_original659_copy373/runtime/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "1bfc463b656737f45d621d5f786748219b587769"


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
    spec = read_pinned_json(packet / "copy660_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original660-selected376-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED", "Spec identity")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core715.json", CORE_SHA)
    root_intake = read_pinned_json(packet / "root_authority/original660_root_intake.json",
        spec["input_pins"]["root_authority/original660_root_intake.json"]["sha256"])
    acceptance = read_pinned_json(packet / "original660_acceptance_projection.json",
        spec["input_pins"]["original660_acceptance_projection.json"]["sha256"])
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
        spec["input_pins"]["retained_artifact_metadata.json"]["sha256"])
    plan = read_pinned_json(packet / "original660_target_plan.json",
        spec["input_pins"]["original660_target_plan.json"]["sha256"])
    catalog = read_pinned_json(packet / "original660_provider_catalog.json",
        spec["input_pins"]["original660_provider_catalog.json"]["sha256"])
    current_catalog = read_pinned_json(packet / "current376_provider_catalog.json",
        spec["input_pins"]["current376_provider_catalog.json"]["sha256"])
    prior = read_pinned_json(packet / "prior_selected373_pairs.json",
        spec["input_pins"]["prior_selected373_pairs.json"]["sha256"])
    selected = read_pinned_json(packet / "selected376_pairs.json",
        spec["selected_manifest"]["sha256"])
    closure = read_pinned_json(packet / "accepted376_closure.json",
        spec["input_pins"]["accepted376_closure.json"]["sha256"])
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 715 and
            spec["authority"]["accepted_count"] == 715 and
            spec["authority"]["core_sha256"] == CORE_SHA, "Authority cardinality")
    prior_core = read_pinned_json(packet / "history/core712.json",
        spec["input_pins"]["history/core712.json"]["sha256"])
    require(prior_core["accepted_count"] == len(prior_core["pairs"]) == 712 and
            core["pairs"][:712] == prior_core["pairs"],
            "All712 previously accepted tuples unchanged")
    publication = read_pinned_json(packet / "root_authority/publication_commit.json",
        spec["input_pins"]["root_authority/publication_commit.json"]["sha256"])
    require(publication["sha"] == spec["authority"]["accepted_publication"] ==
            "8252e0a3024b75395317d4b4e346de0fd9d49086" and
            publication["tree"]["sha"] == spec["authority"]["accepted_tree"] ==
            "08e5090d0dd6b2b16ff295c2cd4fa52f2a48d883", "Published715 commit/tree")
    publication_binding = read_pinned_json(packet / "root_authority/ROOT197_PUBLICATION_BINDING.json",
        spec["input_pins"]["root_authority/ROOT197_PUBLICATION_BINDING.json"]["sha256"])
    publication_ref = read_pinned_json(packet / "root_authority/publication_ref.json",
        spec["input_pins"]["root_authority/publication_ref.json"]["sha256"])
    publication_state = read_pinned_json(packet / "root_authority/publication_state.json",
        spec["input_pins"]["root_authority/publication_state.json"]["sha256"])
    require(publication_binding["schema"] == "p196-root197-publication-binding/v1" and
            publication_binding["status"] ==
            "PASS_EXACT_24_PATHS_COMMIT_REF_STATE_AND_UNCHANGED_NONRESEARCH_SUBTREES" and
            publication_binding["all24paths_exact"] is True and
            publication_binding["nonresearch_subtrees_unchanged"] is True and
            publication_binding["intake_reexecuted"] is False and
            publication_binding["original_reacquired"] is False and
            publication_binding["commit"] == publication_ref["object"]["sha"] ==
            publication["sha"] and publication_ref["object"]["type"] == "commit" and
            publication_binding["tree"] == publication["tree"]["sha"] and
            [parent["sha"] for parent in publication["parents"]] ==
            [publication_binding["parent"]] and
            publication_binding["commit_observation"] ==
            spec["input_pins"]["root_authority/publication_commit.json"] and
            publication_binding["ref_observation"] ==
            spec["input_pins"]["root_authority/publication_ref.json"] and
            publication_binding["state_observation"] ==
            spec["input_pins"]["root_authority/publication_state.json"],
            "Actual Root197 publication commit/ref/state observations")
    published_paths = publication_binding["paths"]
    require(len(published_paths) == 24 and
            len({row["path"] for row in published_paths}) == 24 and
            all(row["mode"] == "100644" and row["type"] == "blob"
                for row in published_paths), "Exact24 publication path table")
    published_by_path = {row["path"]: row["sha"] for row in published_paths}
    publication_prefix = "research/checkpoints/ffba-left-tail-verified52/root197-native660-accepted715-20261223/"
    for suffix, relative in (
            ("CORE715.json", "core715.json"),
            ("ROOT197_ADMISSION.json", "root_authority/original660_root_admission.json"),
            ("STATE.json", "root_authority/publication_state.json"),
            ("intake/RESULTS.json", "root_authority/original660_root_intake.json"),
            ("intake/CUSTODY_CONTRACT.json", "root_authority/original660_root_custody.json"),
            ("original/ACQUISITION_CLOSURE.json", "root_authority/original660_original_closure.json"),
            ("original/ACQUISITION_INTENT.json", "root_authority/original660_intent.json"),
            ("original/TERMINAL_ARTIFACT.json", "retained_artifact_metadata.json"),
            ("original/TERMINAL_RUN.json", "root_authority/original660_run_metadata.json")):
        require(published_by_path.get(publication_prefix + suffix) ==
                spec["input_pins"][relative]["git_blob"],
                "Published current authority member differs: " + suffix)
    require(publication_state["schema"] == "p196-root197-continuation/v1" and
            publication_state["parent_commit"] == publication_binding["parent"] and
            publication_ref["ref"] == "refs/heads/" + publication_state["branch"] and
            publication_state["accepted_count"] == 715 and
            publication_state["core"] == spec["input_pins"]["core715.json"] and
            publication_state["admission"] ==
            spec["input_pins"]["root_authority/original660_root_admission.json"] and
            publication_state["previous712_tuples"] == "LITERAL_UNCHANGED" and
            publication_state["historical_originals_through660"] ==
            "PERMANENTLY_CLOSED_NO_REPLAY" and
            all(publication_state[key] == "UNRESOLVED" for key in
                ("P196", "unrestricted_First228", "original196_entry")),
            "Published Root197 exact715 authority without a signature claim")
    published_native = publication_state["native660"]
    require(published_native["status"] == "TERMINAL_FAILURE_WITH_THREE_ACCEPTED_PREFIX_MODULES" and
            published_native["intake"] ==
            spec["input_pins"]["root_authority/original660_root_intake.json"] and
            published_native["intake_calls"] == 1 and
            published_native["all182_passed"] is True and
            published_native["original_calls"] == 1 and
            published_native["original_endpoint"] == "PERMANENTLY_CLOSED" and
            (published_native["run"], published_native["job"], published_native["attempt"],
             published_native["candidate"]) == (52232775982, 161524163241, 1, ORIGINAL_HEAD) and
            published_native["admitted_ordinals"] == [713, 714, 715] and
            published_native["failed_position"] == 4 and published_native["unattempted"] == 15 and
            published_native["artifact"] == retained and
            published_native["closure"] ==
            spec["input_pins"]["root_authority/original660_original_closure.json"] and
            published_native["raw"] == root_intake["original"]["raw"] and
            published_native["decoded"] == root_intake["original"]["log"],
            "Published original660 exact three-success prefix and closed evidence")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 715, "Duplicate authority module")
    expected_checks = read_pinned_json(packet / "root_authority/expected_intake_check_names.json",
        spec["input_pins"]["root_authority/expected_intake_check_names.json"]["sha256"])
    original_closure = read_pinned_json(packet / "root_authority/original660_original_closure.json",
        spec["input_pins"]["root_authority/original660_original_closure.json"]["sha256"])
    root_authority = root_intake["original"]
    original_run = read_pinned_json(packet / "root_authority/original660_run_metadata.json",
        spec["input_pins"]["root_authority/original660_run_metadata.json"]["sha256"])
    require(root_intake["schema"] == "p196-root-native660-strict-original-intake/v1" and
            root_intake["status"] == "PASS_VERIFIED_PREFIX_ONLY_ACCEPTED" and
            root_intake["checks_count"] == root_intake["passed"] == 182 and
            root_intake["failed"] == [] and
            [row["name"] for row in root_intake["checks"]] == expected_checks and
            len(expected_checks) == len(set(expected_checks)) == 182 and
            all(row["pass"] is True for row in root_intake["checks"]) and
            root_intake["accepted_before"] == 712 and
            root_intake["accepted_after"] == 715 and
            len(root_intake["admitted"]) == 3 and
            [row["ordinal"] for row in root_intake["admitted"]] == [713, 714, 715] and
            core["previous_accepted_count"] == 712 and
            core["previous_core_sha256"] ==
            spec["input_pins"]["history/core712.json"]["sha256"] and
            core["root_original_intake_sha256"] ==
            spec["input_pins"]["root_authority/original660_root_intake.json"]["sha256"] and
            core["new_original_batch_complete"] is False and
            core["new_original_success_prefix_count"] == 3 and
            core["new_original_run_id"] == 52232775982 and
            root_intake["completed_observed"] == 3 and
            root_intake["attempts_observed"] == 4 and
            root_authority["endpoint_calls"] == 1 and
            root_authority["endpoint_closed_forever"] is True and
            root_authority["candidate"] == ORIGINAL_HEAD and
            (root_authority["run"], root_authority["job"], root_authority["attempt"]) ==
            (52232775982, 161524163241, 1) and
            (original_run["id"], original_run["run_attempt"], original_run["head_sha"],
             original_run["head_branch"], original_run["status"], original_run["conclusion"]) ==
            (52232775982, 1, ORIGINAL_HEAD,
             "ci/ffba-middle-fifteen-native660-20261223", "completed", "failure"),
            "Published Root197 original660 accepted715 authority scope")
    root_admission = read_pinned_json(packet / "root_authority/original660_root_admission.json",
        spec["input_pins"]["root_authority/original660_root_admission.json"]["sha256"])
    require(root_admission["schema"] == "p196-root-native660-admission/v1" and
            root_admission["status"] == "ACCEPTED_THREE_VERIFIED_PREFIX_ONLY" and
            root_admission["accepted_before"] == 712 and
            root_admission["accepted_after"] == 715 and
            root_admission["intake_evaluations"] == 1 and
            root_admission["all182_checks_passed"] is True and
            root_admission["intake"] ==
            spec["input_pins"]["root_authority/original660_root_intake.json"] and
            root_admission["core"] == spec["input_pins"]["core715.json"] and
            root_admission["original_endpoint_calls"] == 1 and
            root_admission["original_endpoint_permanently_closed"] is True and
            root_admission["failure"] == root_intake["first_failure"] and
            root_admission["unattempted"] == root_intake["unattempted"] and
            len(root_admission["admitted"]) == 3 and
            all(root_admission[key] == "UNRESOLVED" for key in
                ("P196", "unrestricted_First228", "original196_entry")),
            "Complete Root715 admission binds the unchanged strict182 result")
    for admitted_summary, admitted_exact in zip(
            root_admission["admitted"], root_intake["admitted"]):
        require(all(admitted_summary[key] == admitted_exact[key] for key in
                    ("ordinal", "module", "imports", "source_git_blob",
                     "source_sha256", "source_bytes", "object_sha256",
                     "object_bytes", "theorem_bodies", "public_audits")) and
                admitted_summary["axioms"] == admitted_exact["axioms"] and
                admitted_summary["original_builder_result"] ==
                admitted_exact["original_builder_result"] and
                admitted_summary["original_builder_receipt"] ==
                admitted_exact["original_builder_receipt"],
                "Root admission retains every exact713/714/715 tuple and audit name")
    custody = read_pinned_json(packet / "root_authority/original660_root_custody.json",
        spec["input_pins"]["root_authority/original660_root_custody.json"]["sha256"])
    require(original_closure["schema"] == "p196-native660-original-closure/v1" and
            (original_closure["run"], original_closure["job"],
             original_closure["attempt"], original_closure["candidate"]) ==
            (52232775982, 161524163241, 1, ORIGINAL_HEAD) and
            original_closure["endpoint_calls"] ==
            original_closure["maximum_acquisitions"] == 1 and
            original_closure["status"] == "PERMANENTLY_CLOSED" and
            original_closure["strict_intake_pending"] is True and
            original_closure["accepted_after"] == 712,
            "Permanent original660 closure preserves its pre-intake712 snapshot")
    require(custody["schema"] == "p196-root-native660-intake-custody-contract/v1" and
            custody["status"] == "CLOSED_SINGLE_ORIGINAL_READY_FOR_INTAKE" and
            custody["owner"] == "root" and
            (custody["run_id"], custody["job_id"], custody["attempt"], custody["candidate"]) ==
            (52232775982, 161524163241, 1, ORIGINAL_HEAD) and
            custody["original"]["endpoint_calls"] == 1 and
            custody["original"]["closed_forever"] is True and
            custody["original"]["intent_persisted_before_call"] is True and
            custody["activation"]["unique_ref_creations"] == 1 and
            custody["activation"]["intent_persisted_before_ref"] is True and
            custody["activation"]["ref_observed_head"] == ORIGINAL_HEAD and
            custody["activation"]["gate_status"] == "PASS" and
            all(value is True for value in custody["readbacks"].values()) and
            custody["evidence"]["acquisition_closure"] ==
            spec["input_pins"]["root_authority/original660_original_closure.json"] and
            custody["evidence"]["acquisition_intent"] ==
            spec["input_pins"]["root_authority/original660_intent.json"] and
            custody["evidence"]["run_metadata"] ==
            spec["input_pins"]["root_authority/original660_run_metadata.json"] and
            custody["evidence"]["artifact_metadata"] ==
            spec["input_pins"]["retained_artifact_metadata.json"] and
            custody["plan_identity"] == spec["input_pins"]["original660_target_plan.json"] and
            root_intake["custody_contract"] ==
            spec["input_pins"]["root_authority/original660_root_custody.json"],
            "Actual Root custody preserves once-only acquisition and activation evidence")
    batch = read_pinned_json(packet / "root_authority/original660_batch_projection.json",
        spec["input_pins"]["root_authority/original660_batch_projection.json"]["sha256"])
    require(batch["schema"] == "p196-native660-ordered-target-original/v1" and
            batch["status"] == "FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED" and
            batch["accepted_catalog_unchanged"] == 712 and
            batch["selected_accepted_pairs"] == batch["provider_union_pairs"] == 373 and
            batch["all373_and19_sources_tools_and_verified_prefix_unchanged"] is True and
            batch["all373_provider_pairs_runtime_zip_and_receipts_unchanged"] is True and
            batch["automatic_catalog_append"] is False and
            batch["builder_call_attempts"] == 4 and
            core["new_original_batch_receipt_scope"] ==
            "EXACT_THREE_SUCCESS_PREFIX_OF19_FOURTH_FAILED_15_UNATTEMPTED" and
            core["new_original_batch_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original660_root_intake.json"]["sha256"] and
            core["new_original_console_projection_sha256"] ==
            spec["input_pins"]["root_authority/original660_batch_projection.json"]["sha256"] and
            core["new_original_console_projection_encoding"] ==
            "EXACT_JSON_CONSOLE_SUBSTRING_PLUS_NEWLINE" and
            core["new_original_result_declared_sha256"] == batch["original_result_sha256"] and
            batch["core_sha256"] == spec["input_pins"]["history/core712.json"]["sha256"],
            "Exact original660 batch and distinct intake/projection digest fields")
    require(acceptance["schema"] == "p196-original660-accepted715-provider-metadata-projection/v1" and
            acceptance["root_intake"] ==
            spec["input_pins"]["root_authority/original660_root_intake.json"] and
            acceptance["root_admission"] ==
            spec["input_pins"]["root_authority/original660_root_admission.json"],
            "Projection binds the complete strict intake and Root admission")
    require(acceptance["status"] == "ACCEPTED_EXACT_THREE_ORIGINAL_PREFIX_MODULES_ONLY" and
            acceptance["previous_accepted_count"] == 712 and
            acceptance["accepted_count"] == 715 and
            acceptance["accepted_ordinals"] == [713, 714, 715] and
            acceptance["whole_batch_passed"] is False and
            acceptance["whole_batch_acceptance"] is False, "Preserved original prefix acceptance")
    require((acceptance["run"], acceptance["job"], acceptance["attempt"],
             acceptance["original_candidate"]) ==
            (52232775982, 161524163241, 1, ORIGINAL_HEAD), "Original run/job/head/attempt")
    require(acceptance["new_pairs"] == core["pairs"][712:715] and
            acceptance["accepted_prefix_unchanged"] is True and
            acceptance["original_endpoint_state"] == "CLOSED_AFTER_ONE_ACQUISITION" and
            root_authority["endpoint_closed_forever"] is True,
            "Exact appended tuple and closed original")
    artifact = retained
    require(artifact == acceptance["original_artifact"] == root_intake["artifact"],
            "Accepted artifact metadata differs")
    require(original_closure["raw"] == custody["original"]["raw_identity"] ==
            root_authority["raw"] and
            original_closure["log"] == custody["original"]["decoded_identity"] ==
            root_authority["log"] and
            original_closure["intent"] == root_authority["intent"] ==
            spec["input_pins"]["root_authority/original660_intent.json"] and
            root_intake["console_projection_is_not_artifact_result"] is True and
            root_intake["declared_artifact_result_sha256"] == batch["original_result_sha256"] and
            (custody["artifact_id"], custody["artifact_bytes"], custody["artifact_sha256"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, ARTIFACT_SHA),
            "Saved659 custody and distinct projection/artifact-result identities")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA), "Artifact identity")
    require(spec["artifact"] == {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
            "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
            "Spec artifact identity")
    require(artifact["workflow_run"]["id"] == 52232775982 and
            artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD, "Artifact run/head")
    require(plan["accepted_catalog_unchanged"] == 712 and len(plan["targets"]) == 19 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 127 and
            batch["plan_sha256"] ==
            spec["input_pins"]["original660_target_plan.json"]["sha256"] and
            batch["provider_catalog_sha256"] ==
            spec["input_pins"]["original660_provider_catalog.json"]["sha256"] and
            batch["closure_sha256"] == plan["authority"]["closure_sha256"],
            "Original19 plan, catalog and closure scope")
    require(plan["paths"]["new_target_work_child"] == "p196_native660_middle_fifteen" and
            plan["paths"]["provider_work_children"] == {
                "original659": "p196_native660_original659_copy373"} and
            plan["paths"]["accepted_staging"] == "lean" and
            MAIN_ROOT == plan["paths"]["new_target_work_child"] + "/lean" and
            PRIOR_ROOT == plan["paths"]["provider_work_children"]["original659"] + "/lean",
            "Original retained provider-copy and new-target roots")
    workflow = (packet / "evidence/original_workflow.yml.txt").read_text(encoding="utf-8")
    for root in ("p196_native660_middle_fifteen", "p196_native660_original659_copy373"):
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
            '        require(actual_staged == expected_staged and len(actual_staged) == 746,\n'):
        require(harness.count(fragment) == 1, "Exact executed373 staging path differs")
    require(catalog["union_pairs"] == catalog["selected_pairs"] == 373 and
            catalog["excluded_superset_modules"] == [] and
            catalog["current_tuple_authority"] == 712 and
            set(catalog["providers"]) == {"original659"} and
            len(catalog["providers"]["original659"]) == 373,
            "Exact original660 one-provider prior-input catalog")
    require(plan["provider_catalog"]["sha256"] ==
            spec["input_pins"]["original660_provider_catalog.json"]["sha256"] and
            plan["provider_catalog"]["pairs"] == plan["provider_catalog"]["selected_pairs"] == 373 and
            plan["provider_catalog"]["selected_bytes"] == 310945605 and
            plan["provider_catalog"]["provider_ids"] == ["original659"],
            "Executed selected373 plan binding")
    require(len(prior) == 373 and prior ==
            sorted(catalog["providers"]["original659"], key=lambda row: row["ordinal"]) and
            sum(row[k]["bytes"] for row in prior for k in ("source", "object")) == 310945605,
            "Unchanged prior373 metadata")
    prior_by_module = {row["module"]: row for row in prior}
    require(len(prior_by_module) == 373, "Duplicate prior module")
    originals = acceptance["successful_targets"]
    require(len(originals) == len(root_intake["admitted"]) == 3,
            "Published three admitted original tuples")
    for offset, admitted_root in enumerate(root_intake["admitted"]):
        require(admitted_root["ordinal"] == 713 + offset and
                {key: admitted_root[key] for key in
                 ("module", "imports", "source_sha256", "object_sha256")} ==
                core["pairs"][712 + offset] and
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
                spec["input_pins"]["root_authority/original660_success" +
                                  str(offset + 1) + "_builder_receipt.json"]["sha256"] ==
                admitted_root["original_builder_receipt"]["sha256"],
                "Published admitted tuples, flat source fields and exact original receipt")
    require(originals == batch["completed_targets"] and len(originals) == 3 and
            [row["position"] for row in originals] == [1, 2, 3] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"][:3]] ==
            [row["module"] for row in core["pairs"][712:715]] and
            [row["ordinal"] for row in acceptance["accepted_success_summaries"]] == [713, 714, 715],
            "Exact successful original prefix only")
    admitted_metadata = read_pinned_json(
        packet / "root_authority/original660_accepted_prefix_metadata.json",
        spec["input_pins"]["root_authority/original660_accepted_prefix_metadata.json"]["sha256"])
    require(admitted_metadata == originals, "Exact admitted three-prefix metadata")
    for offset, original in enumerate(originals):
        receipt_relative = "root_authority/original660_success" + str(offset + 1) + "_builder_receipt.json"
        original_receipt = read_pinned_json(packet / receipt_relative,
            spec["input_pins"][receipt_relative]["sha256"])
        require(original_receipt == original["original_builder_result"] and
                spec["input_pins"][receipt_relative]["sha256"] ==
                original["original_builder_receipt"]["sha256"],
                "Exact original builder receipt bytes")
    for offset, admitted in enumerate(originals):
        summary = acceptance["accepted_success_summaries"][offset]
        original_plan = plan["targets"][offset]
        require(admitted["accepted_catalog_unchanged"] == 712 and
                admitted["selected_accepted_pairs"] == 373 and
                admitted["accepted_inputs_sources_tools_predecessors_unchanged"] is True and
                admitted["automatic_retry"] is False and
                admitted["source_sha256"] == original_plan["source_sha256"] and
                admitted["expected_audits"] == original_plan["expected_audits"] and
                admitted["new_job"] == {
                    "GITHUB_RUN_ID": "52232775982", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_SHA": ORIGINAL_HEAD,
                    "GITHUB_REF_NAME": "ci/ffba-middle-fifteen-native660-20261223"} and
                (summary["ordinal"], summary["module"], summary["source_bytes"],
                 summary["source_sha256"], summary["object_bytes"], summary["object_sha256"]) ==
                (713 + offset, admitted["module"], original_plan["source_bytes"],
                 admitted["source_sha256"], admitted["object_bytes"], admitted["object_sha256"]) and
                summary["audits"] == admitted["expected_audits"] and
                summary["original_builder_receipt"] == admitted["original_builder_receipt"],
                "Root-admitted exact tuples, sizes and unchanged staged373 inputs")
    new_targets = {row["module"]: row for row in originals}
    original_plans = {row["module"]: row for row in plan["targets"]}
    failed = acceptance["failed_target"]
    failed_receipt_relative = "root_authority/original660_failed4_builder_receipt.json"
    failed_receipt = read_pinned_json(packet / failed_receipt_relative,
        spec["input_pins"][failed_receipt_relative]["sha256"])
    require(set(prior_by_module).isdisjoint(new_targets) and
            failed == batch["active_target"] and isinstance(failed, dict) and
            failed["position"] == root_intake["first_failure"]["position"] == 4 and
            failed["module"] == root_intake["first_failure"]["module"] ==
            plan["targets"][3]["module"] and
            failed["source_sha256"] == plan["targets"][3]["source_sha256"] ==
            root_intake["first_failure"]["source_sha256"] and
            root_intake["first_failure"]["source_git_blob"] == plan["targets"][3]["source_git_blob"] and
            root_intake["first_failure"]["accepted"] is False and
            failed["status"] == "FAILED_OR_INCOMPLETE_ORIGINAL_EVIDENCE_RETAINED" and
            failed_receipt == failed["original_builder_result"] ==
            root_intake["first_failure"]["original_builder_result"] and
            failed["original_builder_receipt"] ==
            root_intake["first_failure"]["original_builder_receipt"] and
            spec["input_pins"][failed_receipt_relative]["sha256"] ==
            failed["original_builder_receipt"]["sha256"] and
            failed_receipt["passed"] is False and
            [step["name"] for step in failed_receipt["steps"]] == ["compile"] and
            failed_receipt["steps"][0]["exit_code"] == 1 and
            batch["builder_targets"] == [row["module"] for row in plan["targets"][:4]] and
            acceptance["unattempted_targets"] ==
            [row["module"] for row in root_intake["unattempted"]] ==
            [row["module"] for row in plan["targets"][4:]] and
            [row["position"] for row in root_intake["unattempted"]] == list(range(5, 20)) and
            [row["source_sha256"] for row in root_intake["unattempted"]] ==
            [row["source_sha256"] for row in plan["targets"][4:]] and
            len(acceptance["unattempted_targets"]) == 15,
            "Preserved failed fourth target and15 unattempted targets")
    require(len(selected) == spec["selected_pairs"] == 376 and
            spec["selected_source_object_members"] == 752 and
            spec["selected_pair_bytes"] == PAIR_BYTES and
            spec["selected_total_bytes"] == MAX_TOTAL and
            spec["opened_member_body_limit"] == 753, "Fixed selection cardinality")
    require(closure["schema"] == "p196-native661-exact-accepted376-closure/v1" and
            closure["current_authority"] == spec["input_pins"]["core715.json"] and
            closure["maximum_ordinal"] == 715 and
            closure["accepted_pairs"] == len(closure["pairs"]) == 376 and
            [{key: row[key] for key in
              ("ordinal", "module", "imports", "source_sha256", "object_sha256")}
             for row in selected] == sorted(closure["pairs"], key=lambda row: row["ordinal"]) and
            len({row["ordinal"] for row in closure["pairs"]}) == 376 and
            len({row["module"] for row in closure["pairs"]}) == 376,
            "Exact current376 closure with explicit ordinal-order adapter")
    require(current_catalog["schema"] == "p196-native661-exact376-provider-catalog/v1" and
            current_catalog["current_tuple_authority"] == 715 and
            current_catalog["historical_provider_authorities"] == {"original660": 715} and
            current_catalog["selected_pairs"] == current_catalog["union_pairs"] == 376 and
            current_catalog["excluded_superset_modules"] == [] and
            current_catalog["providers"] == {"original660": selected},
            "Exact supplied376 current-provider catalog")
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
        require(isinstance(ordinal, int) and previous < ordinal <= 715 and
                module not in selected_modules and
                core["pairs"][ordinal - 1]["module"] == module, "Selected order/module")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT
        if module in new_targets:
            origin, original_plan = new_targets[module], original_plans[module]
            provenance = "ORIGINAL660_ACCEPTED_SELECTED_PREFIX"
            require(ordinal == 712 + origin["position"] and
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
            require(module in prior_by_module and ordinal <= 712, "Unknown prior input")
            origin = prior_by_module[module]
            provenance = "ORIGINAL660_SELECTED373_PROVIDER_COPY_INPUT"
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
        "ORIGINAL660_SELECTED373_PROVIDER_COPY_INPUT": 373,
        "ORIGINAL660_ACCEPTED_SELECTED_PREFIX": 3}, "Selected provenance counts")
    selected_new_modules = {row["module"] for row in core["pairs"][712:715]}
    excluded_prior_modules = set()
    excluded_admitted_modules = set()
    require(spec["original"]["selected_success_ordinals"] ==
            acceptance["selected_new_ordinals"] == [713, 714, 715] and
            spec["original"]["unselected_accepted_ordinals"] ==
            acceptance["unselected_admitted_ordinals"] == [] and
            spec["original"]["excluded_prior_input_ordinals"] ==
            acceptance["excluded_prior_input_ordinals"] == [] and
            acceptance["selected_prior_input_count"] == 373 and
            selected_new_modules == set(new_targets) and
            selected_modules == set(prior_by_module) | selected_new_modules and
            selected_modules.isdisjoint(excluded_prior_modules | excluded_admitted_modules) and
            failed["module"] not in selected_modules and total == PAIR_BYTES,
            "Exact376 closure retains all prior373 and selects only admitted713/714/715")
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
    require([row["id"] for row in plan["providers"]] == ["original659"] and
            original_runtime["relative"] == runtime["relative"] and
            original_runtime["bytes"] == RUNTIME_BYTES and
            original_runtime["sha256"] == RUNTIME_SHA and
            runtime["archive_suffix"] ==
            plan["paths"]["provider_work_children"]["original659"] + "/" +
            original_runtime["relative"],
            "Original sole-provider runtime output")
    saved_provider = read_pinned_json(packet / "root_authority/original660_provider_projection.json",
        spec["input_pins"]["root_authority/original660_provider_projection.json"]["sha256"])
    for key, expected in plan["providers"][0]["receipt_expected"].items():
        require(type(saved_provider.get(key)) is type(expected) and
                saved_provider[key] == expected,
                "Published original660 saved provider receipt field differs: " + key)
    for key in plan["providers"][0]["zero_counters"]:
        require(type(saved_provider.get(key)) is int and saved_provider[key] == 0,
                "Published original660 saved provider executed a forbidden action")
    require(saved_provider["new_job"] == originals[0]["new_job"],
            "Published original660 saved provider job differs")
    saved_runtime = read_pinned_json(packet / "root_authority/original660_runtime_projection.json",
        spec["input_pins"]["root_authority/original660_runtime_projection.json"]["sha256"])
    require(saved_runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
            saved_runtime["runtime_archive_path"] == runtime["original_absolute_path"] and
            saved_runtime["zip_bytes"] == RUNTIME_BYTES and
            saved_runtime["zip_sha256"] == RUNTIME_SHA and
            saved_runtime["provider_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original660_provider_projection.json"]["sha256"] and
            saved_runtime["transport_artifact_id"] ==
            plan["providers"][0]["receipt_expected"]["artifact_id"] and
            saved_runtime["transport_artifact_sha256"] ==
            plan["providers"][0]["receipt_expected"]["actual_zip_sha256"] and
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
    require(receipt["opened_archive_member_bodies"] <= 753, "Selected body-open cap")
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


def copy660(packet, work):
    receipt = {
        "schema": "p196-original660-selected376-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 715,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 52232775982,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core715_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original660_gate_or_intake_reexecuted": False,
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
        download = work / "P196_Original660_52232775982.zip"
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
            require(len(resolved) == 753, "Resolved selected-member count")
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
        require(len(copied) == 376 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 753,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected376_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL660_SELECTED376_AND_RUNTIME_ONLY",
            "selected376_manifest_sha256": sha(manifest),
            "copied_source_files": 376, "copied_object_files": 376,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected376_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy660_receipt.json").write_bytes(encoded(receipt))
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
    return copy660(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
