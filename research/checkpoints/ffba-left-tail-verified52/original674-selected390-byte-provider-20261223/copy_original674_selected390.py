#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original674.

Byte custody only. The exact retained artifact is downloaded once. Only the
780 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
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
ARTIFACT_ID = 18103883074
ARTIFACT_BYTES = 1262723218
ARTIFACT_SHA = "ac0caddad51e6e39ca776feb3c525c741a568049ed1b9b3bc1008edbc661e8e5"
CORE_SHA = "84e399edc5844a4c70aa3cc0a00151b6a1d9f070cf298e23bff4489184c1803f"
SPEC_SHA = "2263f01ab02b5b0519b3408906c2d33a6a0bc2789287380e730c9a61db6858ed"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 331706766
MAX_TOTAL = 892123344
MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native674_four_cell/lean"
PRIOR_ROOT = "p196_native674_four_cell/lean"
RUNTIME_SUFFIX = "p196_native674_original673_copy389/runtime/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "204370d734d30c394071c36310b9661189075089"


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
    spec = read_pinned_json(packet / "copy674_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original674-selected390-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED", "Spec identity")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    data = {relative: read_pinned_json(packet / relative, pin["sha256"])
            for relative, pin in spec["input_pins"].items() if relative.endswith(".json")}
    core = data["core740.json"]
    donor_core = data["history/core738.json"]
    freeze = data["root_authority/ROOT676_FROZEN_SCOPE.json"]
    records = data["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"]
    closure = data["accepted390_closure.json"]
    selected = data["selected390_pairs.json"]
    donor_catalog = data["saved390_donor_catalog.json"]
    prior_catalog = data["original674_provider_catalog.json"]
    plan = data["original674_target_plan.json"]
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 740 and
            donor_core["accepted_count"] == len(donor_core["pairs"]) == 738 and
            core["pairs"][:738] == donor_core["pairs"] and
            spec["authority"]["accepted_count"] == 740 and
            spec["authority"]["core_sha256"] == CORE_SHA,
            "Current740 preserves all738 donor tuples")
    require(freeze["schema"] == "P196_NATIVE676_FIXED_COMMONSOURCES_REPAIR_FOURCELL_FROZEN_SCOPE_V1" and
            freeze["status"] == "FIXED_SOURCE_SCOPE_AND_BASE_CONTROLLER_PROVIDER_QUALIFICATION_PENDING" and
            freeze["accepted"] == 740 and freeze["core"] == spec["input_pins"]["core740.json"] and
            freeze["admission"] == spec["input_pins"]["root_authority/ADMISSION740.json"] and
            freeze["base"] == spec["frozen_base"] and
            freeze["branch"] == "ci/ffba-common-four-cell-native676-20261223" and
            freeze["control_directory"] == "research/checkpoints/ffba-left-tail-verified52/native676-common-four-cell-runtime-controls-20261223" and
            freeze["provider_directory"] == "research/checkpoints/ffba-left-tail-verified52/original674-selected390-byte-provider-20261223" and
            freeze["workflow_path"] == ".github/workflows/ffba-common-four-cell-native676.yml" and
            freeze["actions"] == {"activation": 0, "candidate": 0, "intake": 0, "original": 0, "provider_execution": 0} and
            freeze["no_scope_expansion_without_new_freeze"] is True and
            freeze["scope"] == records["scope"] ==
            {"targets": 2, "bodies": 19, "public_audits": 12, "source_bytes": 44177} and
            freeze["targets"] == records["targets"] and
            freeze["records"] == spec["input_pins"]["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"] and
            freeze["closure"] == spec["input_pins"]["accepted390_closure.json"],
            "Exact current Native676 source scope and frozen base")
    require(freeze["paths"]["provider_work_children"] ==
            {"original674": "p196_native676_original674_copy390"} and
            freeze["paths"]["new_target_work_child"] == "p196_native676_common_four_cell" and
            freeze["paths"]["fresh_each"] is True and
            freeze["paths"]["separate_provider_roots"] is True and
            freeze["unchanged_resources"] == spec["unchanged_proof_resources"],
            "Separate fresh current work paths and unchanged proof resources")
    require(freeze["provider"]["id"] == "original674" and
            freeze["provider"]["pairs"] == 390 and
            freeze["provider"]["opened_member_bodies"] == 781 and
            freeze["provider"]["artifact_id"] == ARTIFACT_ID and
            freeze["provider"]["artifact_bytes"] == ARTIFACT_BYTES and
            freeze["provider"]["artifact_sha256"] == ARTIFACT_SHA and
            freeze["provider"]["selected_proof_bytes"] == PAIR_BYTES and
            freeze["provider"]["runtime_zip_bytes"] == RUNTIME_BYTES and
            freeze["provider"]["total_copy_bytes"] == MAX_TOTAL and
            freeze["provider"]["transport_disk_floor_bytes"] == ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK and
            {k: freeze["provider"]["source_selected"][k] for k in ("bytes", "sha256", "git_blob")} ==
            spec["input_pins"]["selected390_pairs.json"] and
            {k: freeze["provider"]["source_catalog"][k] for k in ("bytes", "sha256", "git_blob")} ==
            spec["input_pins"]["saved390_donor_catalog.json"],
            "Root frozen390 byte transport contract")
    publication = data["root_authority/ROOT242_PUBLICATION.json"]
    ref_receipt = data["root_authority/ROOT242_REF_RECEIPT.json"]
    require(publication["schema"] == "p196-owned-branch-checkpoint-publication/v1" and
            publication["status"] == "PASS_EXACT_ROOT242_FULL_TREE_AND_REF_READBACK" and
            publication["accepted_count"] == 740 and publication["files"] == 74 and
            publication["preserved_siblings"] == 893 and publication["no_main_mutation"] is True and
            publication["native675_status"] == "PERMANENTLY_CLOSED_ALL2_ACCEPTED_CORE740" and
            publication["commit"]["sha"] == spec["frozen_base"]["commit"] ==
            "e6205831baa5481e64302c52adc41f28495fa3bd" and
            publication["commit"]["tree"]["sha"] == spec["frozen_base"]["tree"] ==
            "f5e2625f6b71768c97dc9bfb8070d046de1c4cb2" and
            [p["sha"] for p in publication["commit"]["parents"]] == [publication["base_commit"]] and
            publication["ref"]["object"]["sha"] == publication["commit"]["sha"] and
            publication["ref"]["object"]["type"] == "commit" and
            publication["ref"]["ref"] == "refs/heads/" + publication["branch"],
            "Current Root242 complete commit/ref authority")
    require(ref_receipt["schema"] == "p196-owned-branch-ref-readback/v1" and
            ref_receipt["status"] == "PASS_EXACT_PUBLISHED_REF" and
            ref_receipt["publication"] == spec["input_pins"]["root_authority/ROOT242_PUBLICATION.json"] and
            spec["frozen_base"]["publication"] == ref_receipt["publication"] and
            spec["frozen_base"]["actual_ref"] == spec["input_pins"]["root_authority/ROOT242_REF_RECEIPT.json"] and
            ref_receipt["commit"] == publication["commit"]["sha"] and
            ref_receipt["tree"] == publication["commit"]["tree"]["sha"] and
            ref_receipt["accepted_count"] == 740 and
            ref_receipt["branch"] == publication["branch"] and
            ref_receipt["base_commit"] == publication["base_commit"] and
            ref_receipt["files"] == 74 and ref_receipt["preserved_siblings"] == 893 and
            ref_receipt["native675_permanently_closed"] is True,
            "Exact additive actual-ref readback")
    prefix = "research/checkpoints/ffba-left-tail-verified52/root242-native675-accepted740-20261223"
    require(publication["checkpoint_prefix"] == ref_receipt["checkpoint_prefix"] == prefix,
            "Exact current publication prefix")
    walks = publication["ancestor_walks"]
    require([w["path"] for w in walks] ==
            ["research/checkpoints/ffba-left-tail-verified52", "research/checkpoints", "research", ""] and
            [w["changed"] for w in walks] ==
            ["root242-native675-accepted740-20261223", "ffba-left-tail-verified52", "checkpoints", "research"] and
            [len(w["old"]["tree"]) for w in walks] == [865, 9, 2, 20] and
            [len(w["current"]["tree"]) for w in walks] == [866, 9, 2, 20] and
            [w["preserved_siblings"] for w in walks] == [865, 8, 1, 19],
            "Exact four complete current ancestor observations")
    old_child = None
    current_child = publication["checkpoint"]["sha"]
    for walk in walks:
        before, after, changed = walk["old"], walk["current"], walk["changed"]
        require(before["truncated"] is False and after["truncated"] is False and
                len({r["path"] for r in before["tree"]}) == len(before["tree"]) and
                len({r["path"] for r in after["tree"]}) == len(after["tree"]),
                "Complete unique ancestor trees")
        for row in before["tree"] + after["tree"]:
            member_name(row["path"])
            require("/" not in row["path"], "Direct ancestor entry expected")
        old_entries = {r["path"]: r for r in before["tree"]}
        new_entries = {r["path"]: r for r in after["tree"]}
        require({p: (r["mode"], r["type"], r["sha"]) for p, r in old_entries.items() if p != changed} ==
                {p: (r["mode"], r["type"], r["sha"]) for p, r in new_entries.items() if p != changed} and
                new_entries[changed]["mode"] == "040000" and
                new_entries[changed]["type"] == "tree" and
                new_entries[changed]["sha"] == current_child,
                "All unrelated entries literal and current Merkle link exact")
        require((changed not in old_entries) if old_child is None else
                (old_entries[changed]["mode"] == "040000" and
                 old_entries[changed]["type"] == "tree" and
                 old_entries[changed]["sha"] == old_child),
                "Only the current checkpoint is added")
        old_child, current_child = before["sha"], after["sha"]
    require(current_child == publication["commit"]["tree"]["sha"],
            "Complete root-tree link")
    checkpoint = publication["checkpoint"]
    require(checkpoint["truncated"] is False and
            checkpoint["sha"] == ref_receipt["checkpoint_tree"] and
            len({r["path"] for r in checkpoint["tree"]}) == len(checkpoint["tree"]),
            "Complete recursive checkpoint listing")
    leaves = {}
    for row in checkpoint["tree"]:
        member_name(row["path"])
        if row["type"] == "tree":
            require(row["mode"] == "040000", "Checkpoint tree mode")
        else:
            require(row["type"] == "blob" and row["mode"] == "100644",
                    "Regular current publication leaf")
            leaves[row["path"]] = (row["sha"], row["size"])
    require(len(leaves) == len(publication["registry"]) == 74 and
            leaves == {p: (r["git_blob"], r["bytes"]) for p, r in publication["registry"].items()},
            "All74 exact current publication leaves")
    for suffix, relative in (
            ("accepted/core740.json", "core740.json"),
            ("accepted/ADMISSION740.json", "root_authority/ADMISSION740.json"),
            ("native675/STRICT_RESULT.json", "root_authority/original675_root_intake.json")):
        require(publication["registry"][suffix] == spec["input_pins"][relative],
                "Exact published current authority: " + suffix)
    current_admission = data["root_authority/ADMISSION740.json"]
    current_intake = data["root_authority/original675_root_intake.json"]
    require(current_admission["schema"] == "P196_NATIVE675_CORE740_ADMISSION_V1" and
            current_admission["status"] == "ALL2_NEW_MODULES_ACCEPTED_ORIGINAL_AND_INTAKE_CLOSED" and
            current_admission["accepted_before"] == 738 and
            current_admission["accepted_after"] == 740 and
            current_admission["accepted_core"] == spec["input_pins"]["core740.json"] and
            current_admission["previous_core"] == spec["input_pins"]["history/core738.json"] and
            current_admission["old738_ordered_tuples_preserved"] is True and
            current_admission["original_endpoint_calls"] == current_admission["intake_invocations"] == 1 and
            current_admission["replay_permitted"] is False and
            current_admission["strict_intake"] == spec["input_pins"]["root_authority/original675_root_intake.json"] and
            [r["ordinal"] for r in current_admission["admitted"]] == [739, 740] and
            current_admission["admitted"] == current_intake["admitted"] and
            current_admission["failed_source"] is None and current_admission["unattempted"] == [],
            "Closed Native675 admission changes authority only")
    for admitted in current_admission["admitted"]:
        require({k: admitted[k] for k in ("module", "imports", "source_sha256", "object_sha256")} ==
                core["pairs"][admitted["ordinal"] - 1],
                "Current739/740 exact source/object tuple")
    require(freeze["native675_closed"]["result"] ==
            spec["input_pins"]["root_authority/original675_root_intake.json"] and
            freeze["native675_closed"]["original"] == freeze["native675_closed"]["intake"] == 1 and
            freeze["native675_closed"]["replay_permitted"] is False,
            "Current original and intake remain permanently closed")
    require(current_intake["schema"] == "p196-root-native675-strict-original-intake/v1" and
            current_intake["status"] == "PASS_ALL2_TARGET_ORIGINALS_ACCEPTED" and
            current_intake["accepted_before"] == 738 and current_intake["accepted_after"] == 740 and
            current_intake["checks_count"] == current_intake["passed"] ==
            len(current_intake["checks"]) == 158 and current_intake["failed"] == [] and
            all(r["pass"] is True for r in current_intake["checks"]) and
            current_intake["completed_observed"] == current_intake["attempts_observed"] == 2 and
            current_intake["first_failure"] is None,
            "Saved successful Native675 authority is adopted, not executed")
    root_intake = data["root_authority/original674_root_intake.json"]
    admission = data["root_authority/original674_root_admission.json"]
    custody = data["root_authority/original674_root_custody.json"]
    closed = data["root_authority/original674_original_closure.json"]
    intent = data["root_authority/original674_intent.json"]
    intake_intent = data["root_authority/original674_intake_intent.json"]
    gate = data["root_authority/original674_activation_gate.json"]
    activation_intent = data["root_authority/original674_activation_intent.json"]
    run = data["root_authority/original674_run_metadata.json"]
    job = data["root_authority/original674_job_metadata.json"]
    retained = data["retained_artifact_metadata.json"]
    batch = data["root_authority/original674_batch_projection.json"]
    require(retained["id"] == ARTIFACT_ID and retained["size_in_bytes"] == ARTIFACT_BYTES and
            retained["digest"] == "sha256:" + ARTIFACT_SHA and retained["expired"] is False and
            retained["name"] == "p196-native674-four-cell-52425160606-1" and
            retained["workflow_run"]["id"] == 52425160606 and
            retained["workflow_run"]["head_sha"] == ORIGINAL_HEAD and
            retained["workflow_run"]["head_branch"] == "ci/ffba-four-cell-native674-20261223" and
            retained["workflow_run"]["repository_id"] == retained["workflow_run"]["head_repository_id"] == 1417407400 and
            spec["artifact"] == {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
                                "sha256": ARTIFACT_SHA, "workflow_run": retained["workflow_run"]},
            "Exact immutable original674 artifact identity")
    require(run["id"] == 52425160606 and run["head_sha"] == ORIGINAL_HEAD and
            run["run_attempt"] == 1 and run["event"] == "push" and
            run["head_branch"] == "ci/ffba-four-cell-native674-20261223" and
            run["status"] == "completed" and run["conclusion"] == "failure" and
            job["id"] == 162170726160 and job["run_id"] == run["id"] and
            job["head_sha"] == ORIGINAL_HEAD and job["run_attempt"] == 1 and
            job["status"] == "completed" and job["conclusion"] == "failure",
            "Original single terminal run/job")
    require(closed["schema"] == "NATIVE674_SINGLE_ORIGINAL_CAPTURE_CLOSURE_V1" and
            closed["status"] == "ORIGINAL_CAPTURE_COMPLETE_RAW_AND_LOG_READ_BACK_NO_REPLAY" and
            closed["candidate"] == ORIGINAL_HEAD and closed["run"] == run["id"] and
            closed["job"] == job["id"] and closed["attempt"] == 1 and
            closed["original_endpoint_calls"] == 1 and closed["intake_invocations"] == 0 and
            closed["intent"] == spec["input_pins"]["root_authority/original674_intent.json"] and
            closed["terminal_run"] == run and
            closed["terminal_jobs"]["total_count"] == len(closed["terminal_jobs"]["jobs"]) == 1 and
            closed["terminal_jobs"]["jobs"][0] == job,
            "Exact closed capture and pre-intake counter")
    require(intent["schema"] == "NATIVE674_ORIGINAL_JOB_LOG_READ_INTENT_V1" and
            intent["candidate"] == ORIGINAL_HEAD and intent["run"] == run["id"] and
            intent["job"] == job["id"] and intent["attempt"] == 1 and
            intent["original_endpoint_reads_before"] == intent["intake_invocations_before"] == 0 and
            intent["run_metadata"] == run and intent["jobs_metadata"] == closed["terminal_jobs"] and
            intake_intent["schema"] == "P196_NATIVE674_SINGLE_STRICT_INTAKE_INTENT_V1" and
            intake_intent["intake_invocations_before"] == 0 and
            intake_intent["original_endpoint_calls"] == 1 and
            intake_intent["original_capture_closed"] ==
            spec["input_pins"]["root_authority/original674_original_closure.json"],
            "Preserved prior intent chronology without endpoint or intake replay")
    require(custody["schema"] == "p196-root-native674-intake-custody-contract/v1" and
            custody["status"] == "CLOSED_SINGLE_ORIGINAL_READY_FOR_INTAKE" and
            custody["owner"] == "root" and custody["candidate"] == ORIGINAL_HEAD and
            custody["run_id"] == run["id"] and custody["job_id"] == job["id"] and
            custody["attempt"] == 1 and custody["actual_intake_calls_before"] == 0 and
            custody["artifact_id"] == ARTIFACT_ID and custody["artifact_bytes"] == ARTIFACT_BYTES and
            custody["artifact_sha256"] == ARTIFACT_SHA and
            custody["plan_identity"] == spec["input_pins"]["original674_target_plan.json"] and
            custody["original"]["endpoint_calls"] == 1 and
            custody["original"]["closed_forever"] is True and
            custody["original"]["intent_persisted_before_call"] is True and
            custody["original"]["request"] ==
            {"job_id": 162170726160, "repo_full_name": "taco-jpg/p196-algorithm"} and
            custody["original"]["raw_identity"] == closed["raw_return"] and
            custody["original"]["decoded_identity"] == closed["complete_decoded_log"] and
            all(value is True for value in custody["readbacks"].values()),
            "Root-held closed original custody and complete readbacks")
    for key, relative in (
            ("acquisition_closure", "root_authority/original674_original_closure.json"),
            ("acquisition_intent", "root_authority/original674_intent.json"),
            ("activation_gate", "root_authority/original674_activation_gate.json"),
            ("activation_intent", "root_authority/original674_activation_intent.json"),
            ("artifact_metadata", "retained_artifact_metadata.json"),
            ("job_metadata", "root_authority/original674_job_metadata.json"),
            ("run_metadata", "root_authority/original674_run_metadata.json")):
        require(custody["evidence"][key] == spec["input_pins"][relative],
                "Complete original custody pin: " + key)
    require(gate["schema"] == "p196-native674-root-unique-activation-gate/v1" and
            gate["status"] == "ROOT_APPROVED_EXACT_ACTUAL_CANDIDATE_AFTER_DISTINCT_CAP3366" and
            gate["candidate"] == ORIGINAL_HEAD and gate["accepted"] == 737 and gate["selected"] == 389 and
            gate["source_body_provider_assembly_and_actual_candidate_peers_complete"] is True and
            gate["sole_parent"] == custody["base"] == plan["base_authority"]["commit"] and
            activation_intent["gate"] == spec["input_pins"]["root_authority/original674_activation_gate.json"] and
            activation_intent["candidate"] == ORIGINAL_HEAD and
            activation_intent["tree"] == gate["tree"] and
            activation_intent["create_calls_before"] == activation_intent["update_ref_calls"] == 0 and
            activation_intent["permitted_create_calls"] == 1 and
            activation_intent["expected_event"] == "push" and activation_intent["expected_run_attempt"] == 1 and
            custody["activation"]["gate_status"] == "PASS" and
            custody["activation"]["gate_record_status"] == gate["status"] and
            custody["activation"]["intent_persisted_before_ref"] is True and
            custody["activation"]["unique_ref_creations"] == 1 and
            custody["activation"]["ref_observed_head"] == ORIGINAL_HEAD,
            "Saved authorized single activation authority")
    require(root_intake["schema"] == "p196-root-native674-strict-original-intake/v1" and
            root_intake["status"] == "PASS_VERIFIED_PREFIX_ONLY_ACCEPTED" and
            root_intake["accepted_before"] == 737 and root_intake["accepted_after"] == 738 and
            root_intake["checks_count"] == root_intake["passed"] == len(root_intake["checks"]) == 139 and
            root_intake["failed"] == [] and all(r["pass"] is True for r in root_intake["checks"]) and
            len({r["name"] for r in root_intake["checks"]}) == 139 and
            root_intake["completed_observed"] == 1 and root_intake["attempts_observed"] == 2 and
            root_intake["artifact"] == retained and
            root_intake["custody_contract"] == spec["input_pins"]["root_authority/original674_root_custody.json"] and
            root_intake["original"]["candidate"] == ORIGINAL_HEAD and
            root_intake["original"]["run"] == run["id"] and root_intake["original"]["job"] == job["id"] and
            root_intake["original"]["attempt"] == 1 and
            root_intake["original"]["endpoint_calls"] == 1 and
            root_intake["original"]["endpoint_closed_forever"] is True and
            root_intake["original"]["raw"] == closed["raw_return"] and
            root_intake["original"]["log"] == closed["complete_decoded_log"] and
            root_intake["original"]["intent"] == closed["intent"],
            "Saved strict139 result and closed original identity")
    require(admission["schema"] == "P196_NATIVE674_PREFIX738_ADMISSION_V1" and
            admission["status"] == "ESTABLISHED_LEAN_COMPILED_KERNEL_CHECKED_PUBLIC_AXIOMS_CLEAN" and
            admission["accepted_before"] == 737 and admission["accepted_after"] == 738 and
            admission["accepted_core"] == spec["input_pins"]["history/core738.json"] and
            admission["admitted"] == root_intake["admitted"] and len(admission["admitted"]) == 1 and
            admission["admitted"][0]["ordinal"] == 738 and admission["old737_ordered_tuples_preserved"] is True and
            admission["artifact"] == retained and
            admission["strict_intake"] == spec["input_pins"]["root_authority/original674_root_intake.json"] and
            admission["strict_intent"] == spec["input_pins"]["root_authority/original674_intake_intent.json"] and
            admission["original_capture"] == spec["input_pins"]["root_authority/original674_original_closure.json"] and
            admission["original_endpoint_calls"] == admission["intake_invocations"] == 1 and
            admission["replay_permitted"] is False and admission["artifact_result_body_acquired"] is False and
            admission["console_projection"] == spec["input_pins"]["root_authority/original674_batch_projection.json"] and
            admission["unattempted"] == root_intake["unattempted"] and len(admission["unattempted"]) == 1,
            "Exactly accepted738 with closed original/intake")
    require(freeze["native674_closed"] ==
            {"intake": 1, "original": 1, "replay_permitted": False,
             "result": spec["input_pins"]["root_authority/original674_root_intake.json"]} and
            donor_core["root_original_intake_sha256"] ==
            spec["input_pins"]["root_authority/original674_root_intake.json"]["sha256"] and
            donor_core["new_original_console_projection_sha256"] ==
            spec["input_pins"]["root_authority/original674_batch_projection.json"]["sha256"] and
            donor_core["new_original_success_prefix_count"] == 1 and
            donor_core["new_original_batch_complete"] is False and
            donor_core["new_original_run_id"] == run["id"],
            "Immutable donor authority joined separately from current740")
    require(plan["schema"] == "p196-native674-exact-four-cell-plan/v1" and
            plan["accepted_catalog_unchanged"] == 737 and len(plan["targets"]) == 3 and
            plan["paths"]["new_target_work_child"] + "/lean" == MAIN_ROOT and
            plan["paths"]["provider_work_children"] ==
            {"original673": "p196_native674_original673_copy389"} and
            plan["resources"] == freeze["unchanged_resources"] and
            plan["acceptance"]["accepted_compile_or_checker_targets"] == [] and
            plan["acceptance"]["recompile_accepted"] is False and
            plan["acceptance"]["replay_accepted"] is False and
            plan["acceptance"]["existing_gate_or_intake_rerun"] is False and
            plan["acceptance"]["automatic_catalog_append"] is False,
            "Executed original674 plan and unchanged proof guards")
    require(batch["schema"] == "p196-native674-ordered-target-original/v1" and
            batch["status"] == "FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED" and
            batch["plan_sha256"] == spec["input_pins"]["original674_target_plan.json"]["sha256"] and
            batch["provider_catalog_sha256"] == spec["input_pins"]["original674_provider_catalog.json"]["sha256"] and
            batch["core_sha256"] == donor_core["previous_core_sha256"] and
            batch["accepted_catalog_unchanged"] == 737 and
            batch["selected_accepted_pairs"] == batch["provider_union_pairs"] == 389 and
            batch["builder_call_attempts"] == 2 and len(batch["completed_targets"]) == 1 and
            batch["all389_and3_sources_tools_and_verified_prefix_unchanged"] is True and
            batch["all389_provider_pairs_runtime_zip_and_receipts_unchanged"] is True and
            batch["automatic_catalog_append"] is False and batch["root_intake_pending"] is True and
            batch["original_result_path"] ==
            ORIGINAL_WORK_PREFIX + "p196_native674_four_cell/original_result.json" and
            batch["original_result_sha256"] == admission["artifact_result_declared_sha256"] ==
            root_intake["declared_artifact_result_sha256"] == donor_core["new_original_result_declared_sha256"] and
            root_intake["console_projection_is_not_artifact_result"] is True and
            batch["original_result_sha256"] != spec["input_pins"]["root_authority/original674_batch_projection.json"]["sha256"],
            "Saved console record remains distinct from unread artifact result bytes")
    completed = batch["completed_targets"][0]
    admitted = admission["admitted"][0]
    original_target = plan["targets"][0]
    success = data["root_authority/original674_success1_builder_receipt.json"]
    failed = data["root_authority/original674_failed2_builder_receipt.json"]
    require(completed["position"] == 1 and
            completed["module"] == admitted["module"] == original_target["module"] and
            completed["source_sha256"] == admitted["source_sha256"] == original_target["source_sha256"] and
            completed["object_sha256"] == admitted["object_sha256"] and
            completed["object_bytes"] == admitted["object_bytes"] == 708712 and
            original_target["source_bytes"] == admitted["source_bytes"] == 10507 and
            success == completed["original_builder_result"] == admitted["original_builder_result"] and
            completed["original_builder_receipt"] == admitted["original_builder_receipt"] and
            spec["input_pins"]["root_authority/original674_success1_builder_receipt.json"]["sha256"] ==
            admitted["original_builder_receipt"]["sha256"] and
            success["passed"] is True and success["source_unchanged"] is True and
            success["axiom_audit_passed"] is True and success["olean_sha256"] == admitted["object_sha256"] and
            {k: admitted[k] for k in ("module", "imports", "source_sha256", "object_sha256")} ==
            donor_core["pairs"][737] and
            completed["accepted_inputs_sources_tools_predecessors_unchanged"] is True and
            completed["automatic_retry"] is False,
            "Complete exact successful receipt bytes and accepted738 tuple")
    require(failed == batch["active_target"]["original_builder_result"] ==
            root_intake["first_failure"]["original_builder_result"] and
            failed["passed"] is False and batch["active_target"]["position"] == 2 and
            root_intake["first_failure"]["position"] == 2 and
            root_intake["first_failure"]["accepted"] is False and
            spec["input_pins"]["root_authority/original674_failed2_builder_receipt.json"]["sha256"] ==
            batch["active_target"]["original_builder_receipt"]["sha256"] ==
            root_intake["first_failure"]["original_builder_receipt"]["sha256"] and
            root_intake["unattempted"][0]["position"] == 3 and
            [r["module"] for r in records["targets"]] == [r["module"] for r in plan["targets"][1:]],
            "Failed second and unattempted third supply no accepted object")
    authority = {r["module"]: r for r in core["pairs"]}
    require(len(authority) == 740 and
            records["schema"] == "P196_NATIVE676_FIXED_COMMONSOURCES_REPAIR_FOURCELL_TARGETS_V1" and
            records["native_status"] == "NOT_ATTEMPTED" and
            [r["position"] for r in records["targets"]] == [1, 2] and
            sum(r["source_bytes"] for r in records["targets"]) == 44177 and
            sum(r["theorem_body_count"] for r in records["targets"]) == 19 and
            sum(len(r["expected_audits"]) for r in records["targets"]) == 12,
            "Exact two pending targets and no accepted target compilation")
    available = {r["module"] for r in selected}
    for target, source_input in zip(records["targets"], closure["source_inputs"]):
        module = target["module"]
        relative = "current_sources/" + module.rsplit(".", 1)[-1] + ".lean"
        pin = spec["input_pins"][relative]
        require(module not in authority and target["autoImplicit_false"] is True and
                target["max_heartbeats"] == 4000000 and
                target["source_bytes"] == pin["bytes"] and target["source_sha256"] == pin["sha256"] and
                target["source_git_blob"] == pin["git_blob"] and
                source_input == {"module": module, "direct_imports": target["direct_imports"],
                                 "imports_match": True, "source_match": True, "source": pin},
                "Current source identity/import-authority row")
        source_text = (packet / relative).read_text(encoding="utf-8")
        imports = [m for line in source_text.splitlines() if line.startswith("import ")
                   for m in line[7:].split()]
        require(imports == target["direct_imports"] and
                all(not m.startswith("P196.") or m in available for m in imports),
                "Actual current source imports and prior-target order")
        available.add(module)
    require(len(closure["source_inputs"]) == 2 and
            closure["schema"] == "p196-native676-accepted390-recursive-closure/v1" and
            closure["status"] == "EXACT_CURRENT_TWO_TARGET_SOURCE_IMPORT_CLOSURE_REUSE389_PLUS738" and
            closure["accepted_pairs"] == len(closure["pairs"]) == len(selected) == 390 and
            closure["current_authority"] == {"accepted_count": 740, **spec["input_pins"]["core740.json"]} and
            closure["frozen_base"] == spec["frozen_base"] and
            closure["scope"] == freeze["scope"] and closure["maximum_ordinal"] == 738 and
            closure["only_current_imports"] is True and closure["native675_not_selected"] == [739, 740] and
            closure["target_modules"] == [r["module"] for r in records["targets"]] and
            len({r["ordinal"] for r in closure["pairs"]}) == 390 and
            len({r["module"] for r in closure["pairs"]}) == 390,
            "Root-owned exact390 closure and current740 binding without new DFS")
    tuple_keys = ("ordinal", "module", "imports", "source_sha256", "object_sha256")
    require([{k: r[k] for k in tuple_keys} for r in selected] ==
            sorted(closure["pairs"], key=lambda r: r["ordinal"]) and
            spec["selected_pairs"] == 390 and spec["selected_source_object_members"] == 780 and
            spec["opened_member_body_limit"] == 781 and spec["selected_pair_bytes"] == PAIR_BYTES and
            spec["selected_total_bytes"] == MAX_TOTAL,
            "Exact selected cardinality and ordinal-order adapter")
    prior_closure = data["prior_accepted389_closure.json"]
    require(closure["prior389_difference"] ==
            {"added_ordinals": [738], "all_old_ordered_tuples_literal": True,
             "new_DFS_performed": False, "previous_closure": spec["input_pins"]["prior_accepted389_closure.json"],
             "previous_count": 389, "removed_ordinals": [], "unchanged_previous_pairs": 389} and
            [{k: r[k] for k in tuple_keys} for r in selected[:-1]] ==
            sorted(prior_closure["pairs"], key=lambda r: r["ordinal"]),
            "Every prior389 tuple is preserved; only admitted738 added")
    require(donor_catalog["schema"] == "p196-original674-selected390-donor-catalog/v1" and
            donor_catalog["status"] == "EXACT_SAVED_DONOR_METADATA_FUTURE_COHORT_FREEZE_PENDING" and
            donor_catalog["current_tuple_authority"] == 738 and
            donor_catalog["historical_provider_authorities"] == {"original674": 738} and
            donor_catalog["selected_pairs"] == donor_catalog["union_pairs"] == 390 and
            donor_catalog["excluded_superset_modules"] == [] and
            donor_catalog["providers"] == {"original674": selected},
            "Historical donor738 catalog retained literally; current740 joined separately")
    require(prior_catalog["schema"] == "p196-native674-single-original673-provider-catalog/v1" and
            prior_catalog["current_tuple_authority"] == 737 and
            prior_catalog["selected_pairs"] == prior_catalog["union_pairs"] == 389 and
            prior_catalog["excluded_superset_modules"] == [] and
            set(prior_catalog["providers"]) == {"original673"} and
            {k: plan["provider_catalog"][k] for k in ("bytes", "sha256", "git_blob")} ==
            spec["input_pins"]["original674_provider_catalog.json"],
            "Executed original674 exact389 input catalog")
    prior = prior_catalog["providers"]["original673"]
    prior_by_module = {r["module"]: r for r in prior}
    require(len(prior) == len(prior_by_module) == 389 and
            [{k: r[k] for k in tuple_keys} for r in selected[:-1]] ==
            [{k: r[k] for k in tuple_keys} for r in prior],
            "Exact prior source/object descriptors")
    identity = spec["member_identity"]
    require(identity["mode"] ==
            "UNIQUE_CANONICAL_REVIEWED_WORK_SUFFIXES_WITH_ONE_COMMON_ARCHIVE_PREFIX" and
            identity["full_zip_prefix_observed"] is False and identity["crc32_observed"] is False and
            identity["archive_modes_observed"] is False and
            identity["reviewed_work_roots"] ==
            ["p196_native674_four_cell/lean", "p196_native674_original673_copy389/runtime"],
            "One staged proof root, saved runtime root, and unobserved ZIP identities")
    guards = spec["guards"]
    require(guards["max_archive_members"] == 10000 and
            guards["max_archive_expanded_bytes"] == MAX_ARCHIVE_EXPANDED == ARTIFACT_BYTES and
            guards["max_accepted_source_or_object_member_bytes"] == MAX_MEMBER and
            guards["runtime_archive_exact_size_exception"] == RUNTIME_BYTES and
            guards["transport_disk_free_minimum_bytes"] == ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK and
            guards["all_archive_member_names_canonical_and_unique"] is True and
            guards["all_archive_member_types_regular_or_directory"] is True and
            guards["encrypted_members_allowed"] is False and guards["download_attempts"] == 1 and
            guards["fresh_work"] is True and guards["no_overwrite"] is True and
            guards["no_symlink_ancestry"] is True and guards["single_posix_root"] is True and
            guards["source_object_mode"] == guards["runtime_archive_mode"] == "0444" and
            guards["original_proof_or_intake_reexecution"] is False,
            "All unchanged archive/member/path/retry/resource guards")
    selected_modules, groups = set(), {}
    total, previous = 0, 0
    for row in selected:
        module, ordinal = row["module"], row["ordinal"]
        require(type(ordinal) is int and previous < ordinal <= 738 and
                module not in selected_modules and core["pairs"][ordinal - 1]["module"] == module,
                "Selected order/module")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        if ordinal == 738:
            origin = admitted
            provenance = "ORIGINAL674_ACCEPTED_PREFIX_TARGET"
            require(module == admitted["module"] and original_target["direct_imports"] == row["imports"],
                    "Exact newly admitted738 source module")
            command = success["steps"][0]["command"]
            require(command[-3] == "-o" and command[-1] ==
                    ORIGINAL_WORK_PREFIX + MAIN_ROOT + "/" + module.replace(".", "/") + ".lean" and
                    command[-2] == command[-1][:-5] + ".olean" and
                    completed["object_path"] == command[-2],
                    "Original accepted738 source/object paths")
        else:
            require(module in prior_by_module, "Unknown prior accepted input")
            origin = prior_by_module[module]
            provenance = "ORIGINAL674_SELECTED389_STAGED_ACCEPTED_INPUT"
            require(all(row[k] == origin[k] for k in tuple_keys),
                    "Unchanged prior accepted tuple")
        require(row["original_location"] == MAIN_ROOT == PRIOR_ROOT and
                row["provenance"] == provenance, "Exact actual674 staged donor root")
        groups[provenance] = groups.get(provenance, 0) + 1
        for kind, extension in (("source", ".lean"), ("object", ".olean")):
            expected = row[kind]
            relative = module.replace(".", "/") + extension
            size = (original_target["source_bytes"] if kind == "source" else admitted["object_bytes"]) if ordinal == 738 else origin[kind]["bytes"]
            require(expected["relative"] == relative and
                    expected["archive_suffix"] == MAIN_ROOT + "/" + relative and
                    expected["original_absolute_path"] == ORIGINAL_WORK_PREFIX + MAIN_ROOT + "/" + relative,
                    "Exact selected source/object suffix")
            require(expected["bytes"] == size and 0 < size <= MAX_MEMBER and
                    expected["sha256"] == row[kind + "_sha256"] and expected["mode"] == "0444" and
                    expected["full_archive_member"] is None and expected["crc32"] is None and
                    expected["archive_mode"] is None and
                    expected["mode_semantics"] == "COPIED_DESTINATION_ONLY_NOT_AN_ARCHIVE_MODE_PIN",
                    "Selected bytes, destination mode and first-observation limits")
            member_name(relative)
            member_name(expected["archive_suffix"])
            total += size
    require(groups == spec["selected_groups"] ==
            {"ORIGINAL674_SELECTED389_STAGED_ACCEPTED_INPUT": 389, "ORIGINAL674_ACCEPTED_PREFIX_TARGET": 1} and
            selected_modules == set(prior_by_module) | {admitted["module"]} and
            failed["module"] not in selected_modules and
            all(r["module"] not in selected_modules for r in root_intake["unattempted"]) and
            total == PAIR_BYTES,
            "Exactly390 accepted pairs; no failed/unattempted or Native675 additions")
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
            runtime["bytes"] == RUNTIME_BYTES and runtime["sha256"] == RUNTIME_SHA and
            runtime["mode"] == "0444" and runtime["original_artifact_id"] == 17860608186 and
            runtime["original_run_id"] == 51818078399 and
            runtime["execution"] == "COPY_BYTES_ONLY_NO_INSTALLER_OR_TOOL_CALL",
            "Exact unchanged saved runtime archive")
    require([p["id"] for p in plan["providers"]] == ["original673"] and
            plan["providers"][0]["pairs"] == 389 and
            plan["providers"][0]["runtime_archive"]["relative"] == runtime["relative"] and
            plan["providers"][0]["runtime_archive"]["bytes"] == RUNTIME_BYTES and
            plan["providers"][0]["runtime_archive"]["sha256"] == RUNTIME_SHA and
            runtime["archive_suffix"] ==
            plan["paths"]["provider_work_children"]["original673"] + "/" + runtime["relative"],
            "Actual original674 sole-provider runtime output")
    saved_provider = data["root_authority/original674_provider_receipt.json"]
    provider_console = data["root_authority/original674_provider_console.json"]
    saved_runtime = data["root_authority/original674_runtime_projection.json"]
    preflight = data["root_authority/original674_preflight_projection.json"]
    for key, expected in plan["providers"][0]["receipt_expected"].items():
        require(type(saved_provider.get(key)) is type(expected) and saved_provider[key] == expected,
                "Saved provider receipt field: " + key)
    for key in plan["providers"][0]["zero_counters"]:
        require(type(saved_provider.get(key)) is int and saved_provider[key] == 0,
                "Saved provider forbidden-action counter: " + key)
    require(saved_provider == provider_console and
            saved_provider["new_job"] == completed["new_job"] == batch["active_target"]["new_job"] and
            saved_provider["new_job"] ==
            {"GITHUB_RUN_ID": "52425160606", "GITHUB_RUN_ATTEMPT": "1",
             "GITHUB_SHA": ORIGINAL_HEAD, "GITHUB_REF_NAME": "ci/ffba-four-cell-native674-20261223"},
            "Exact saved provider scalar data and original job")
    require(saved_runtime["schema"] == "p196-native674-runtime-restoration/v1" and
            saved_runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
            saved_runtime["runtime_archive_path"] == runtime["original_absolute_path"] and
            saved_runtime["zip_bytes"] == RUNTIME_BYTES and saved_runtime["zip_sha256"] == RUNTIME_SHA and
            saved_runtime["provider_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original674_provider_receipt.json"]["sha256"] and
            saved_runtime["transport_artifact_id"] == plan["providers"][0]["receipt_expected"]["artifact_id"] and
            saved_runtime["transport_artifact_sha256"] == plan["providers"][0]["receipt_expected"]["actual_zip_sha256"] and
            saved_runtime["download_attempts"] == 0 and
            saved_runtime["compiler_calls"] == saved_runtime["checker_calls"] == 0 and
            saved_runtime["accepted_rebuilds"] == saved_runtime["accepted_replays"] == 0 and
            saved_runtime["acceptance_assessments"] == 0 and saved_runtime["automatic_retry"] is False and
            saved_runtime["lean"]["sha256"] == plan["runtime"]["lean_sha256"] and
            saved_runtime["checker"]["sha256"] == plan["runtime"]["checker_sha256"] and
            saved_runtime["new_job"] == saved_provider["new_job"] and
            preflight["schema"] == "p196-native674-static-resource-preflight/v1" and
            preflight["status"] == "PASS_STATIC_INPUTS_AST_AND_REAL_RESOURCES" and
            preflight["python_ast_only"] is True and
            preflight["compiler_calls"] == preflight["checker_calls"] ==
            preflight["payload_calls"] == preflight["project_imports"] == 0,
            "Saved runtime/preflight completed without proof execution")
    require(batch["tools_before"] == batch["tools_after"] and
            success["lean_sha256"] == failed["lean_sha256"] == plan["runtime"]["lean_sha256"] and
            success["checker_sha256"] == failed["checker_sha256"] == plan["runtime"]["checker_sha256"] and
            success["steps"][0]["command"][0] == plan["runtime"]["lean"] and
            success["steps"][1]["command"][0] == plan["runtime"]["checker"] and
            success["steps"][0]["exit_code"] == success["steps"][1]["exit_code"] == 0,
            "Saved successful receipt uses the exact unchanged runtime tools")
    receipt_authority = data["root_authority/SAVED674_RECEIPT_AND_CUSTODY_BINDING.json"]
    require(receipt_authority["schema"] == "p196-copy390-root-saved674-handoff-adoption/v1" and
            receipt_authority["source_handoff"] == spec["saved_operational_handoff"] and
            receipt_authority["current_authority"] == spec["input_pins"]["core740.json"] and
            receipt_authority["frozen_scope"] == spec["input_pins"]["root_authority/ROOT676_FROZEN_SCOPE.json"] and
            receipt_authority["artifact_result_body_not_acquired"] is True and
            receipt_authority["batch_projection_is_exact_console_record"] is True and
            receipt_authority["prior_original_and_intake_permanently_closed"] is True and
            all(type(v) is int and v == 0 for v in receipt_authority["actions"].values()),
            "Complete saved Root handoff adopted without execution")
    reconstruction = receipt_authority["receipt_reconstruction"]
    require(reconstruction["all_three_saved_digest_matches"] is True and
            reconstruction["provider_method"] == "EXISTING_TOKEN_PRESERVING_PYTHON_SORT_KEYS_INDENT2_LF" and
            reconstruction["builder_method"] ==
            "TOKEN_PRESERVING_PYTHON_INDENT2_LF_WITH_EXACT_UNCHANGED_BUILDER_INSERTION_ORDER" and
            reconstruction["provider"] == spec["input_pins"]["root_authority/original674_provider_receipt.json"] and
            reconstruction["success_builder"] == spec["input_pins"]["root_authority/original674_success1_builder_receipt.json"] and
            reconstruction["failed_builder"] == spec["input_pins"]["root_authority/original674_failed2_builder_receipt.json"] and
            root_intake["provider_receipt_reconstruction"]["identity"] == reconstruction["provider"],
            "Exact original receipt bytes retained without float reserialization")
    for source_path, operational_path in spec["saved_handoff_routes"].items():
        require(receipt_authority["source_manifest"][source_path] == spec["input_pins"][operational_path],
                "Saved complete handoff member: " + source_path)
    prior_peer = data["adopted_peers/Copy389_TAIL6048_REPORT.json"]
    prior_binding = data["adopted_peers/Copy389_TAIL6048_BINDING.json"]
    require(prior_peer["status"] == prior_binding["status"] ==
            "PASS_6048_COMPLETE_SOURCE_API_CURRENT_METADATA_AND_CUSTODY" and
            prior_peer["subjects"]["copy_original673_selected389.py"] ==
            spec["input_pins"]["adopted_peers/copy_original673_selected389.py.txt"] and
            prior_binding["subjects"] == prior_peer["subjects"] and
            len(prior_peer["complete_function_findings"]) == 12 and
            plan["providers"][0]["source_identity"] ==
            prior_peer["subjects"]["copy_original673_selected389.py"] and
            plan["providers"][0]["consumer_contract"]["sha256"] ==
            prior_peer["subjects"]["CONSUMER_INTERFACE.json"]["sha256"],
            "Executed complete Copy389 source/interface authority adopted")
    transport_delta = spec["explicit_transport_bound_delta"]
    require(transport_delta["prior_expanded_bytes"] == 1256897743 and
            transport_delta["new_expanded_bytes"] == ARTIFACT_BYTES and
            transport_delta["new_bound_equals_exact_enclosing_artifact_bytes"] is True and
            transport_delta["proof_guards"]["unchanged"] is True and
            transport_delta["proof_guards"]["max_heartbeats"] == 4000000 and
            transport_delta["proof_guards"]["rlimit_as_bytes"] == 8589934592 and
            transport_delta["proof_guards"]["rlimit_cpu_seconds"] ==
            transport_delta["proof_guards"]["subprocess_wall_timeout_seconds"] == 1200 and
            plan["upload_only_exclusions"] ==
            ["p196_native674_original673_copy389/P196_Original673_52410830284.zip"],
            "Only the exact enclosing byte bound changes; proof guards and excluded old archive remain")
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
    require(receipt["opened_archive_member_bodies"] <= 781, "Selected body-open cap")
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


def copy674(packet, work):
    receipt = {
        "schema": "p196-original674-selected390-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 740,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 52425160606,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core740_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original674_gate_or_intake_reexecuted": False,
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
        download = work / "P196_Original674_52425160606.zip"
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
            require(len(resolved) == 781, "Resolved selected-member count")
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
        require(len(copied) == 390 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 781,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected390_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL674_SELECTED390_AND_RUNTIME_ONLY",
            "selected390_manifest_sha256": sha(manifest),
            "copied_source_files": 390, "copied_object_files": 390,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected390_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy674_receipt.json").write_bytes(encoded(receipt))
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
    return copy674(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
