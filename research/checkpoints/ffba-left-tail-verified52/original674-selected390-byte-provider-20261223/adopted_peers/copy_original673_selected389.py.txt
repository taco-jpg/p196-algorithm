#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original673.

Byte custody only. The exact retained artifact is downloaded once. Only the
778 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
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
ARTIFACT_ID = 18097184020
ARTIFACT_BYTES = 1256897743
ARTIFACT_SHA = "8fbec06cc06b7ff9edfa753573606ecf7a01349f480cf7e8fd6935139bda82a0"
CORE_SHA = "ee7898296ce0c76629839e14974352e563150694028a44b7366c6727270120a6"
SPEC_SHA = "8b8135fcd6eddbe31a6d40b187738ac92bc0fcc94ad5a39d128580e0b4d76fd8"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 330987547
MAX_TOTAL = 891404125
MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native673_four_cell/lean"
PRIOR_ROOT = "p196_native673_original672_copy388/lean"
RUNTIME_SUFFIX = "p196_native673_original672_copy388/runtime/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "62c99bdd248302ff61ee7b43311106be87914257"
BASE_ORIGINAL_HEAD = "3c83ff1ed2457a947dd3e5622f8f653a273e96df"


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
    spec = read_pinned_json(packet / "copy673_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original673-selected389-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED", "Spec identity")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core737.json", CORE_SHA)
    root_intake = read_pinned_json(packet / "root_authority/original673_root_intake.json",
        spec["input_pins"]["root_authority/original673_root_intake.json"]["sha256"])
    acceptance = read_pinned_json(packet / "original673_acceptance_projection.json",
        spec["input_pins"]["original673_acceptance_projection.json"]["sha256"])
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
        spec["input_pins"]["retained_artifact_metadata.json"]["sha256"])
    plan = read_pinned_json(packet / "original673_target_plan.json",
        spec["input_pins"]["original673_target_plan.json"]["sha256"])
    catalog = read_pinned_json(packet / "original673_provider_catalog.json",
        spec["input_pins"]["original673_provider_catalog.json"]["sha256"])
    current_catalog = read_pinned_json(packet / "current389_provider_catalog.json",
        spec["input_pins"]["current389_provider_catalog.json"]["sha256"])
    prior = read_pinned_json(packet / "prior_selected388_pairs.json",
        spec["input_pins"]["prior_selected388_pairs.json"]["sha256"])
    selected = read_pinned_json(packet / "selected389_pairs.json",
        spec["selected_manifest"]["sha256"])
    closure = read_pinned_json(packet / "accepted389_closure.json",
        spec["input_pins"]["accepted389_closure.json"]["sha256"])
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 737 and
            spec["authority"]["accepted_count"] == 737 and
            spec["authority"]["core_sha256"] == CORE_SHA, "Authority cardinality")
    prior_core = read_pinned_json(packet / "history/core736.json",
        spec["input_pins"]["history/core736.json"]["sha256"])
    require(prior_core["accepted_count"] == len(prior_core["pairs"]) == 736 and
            core["pairs"][:736] == prior_core["pairs"],
            "All736 previously accepted tuples unchanged")
    base_intake = read_pinned_json(packet / "root_authority/original664_root_intake.json",
        spec["input_pins"]["root_authority/original664_root_intake.json"]["sha256"])
    base_artifact = read_pinned_json(packet / "history/original664_artifact_metadata.json",
        spec["input_pins"]["history/original664_artifact_metadata.json"]["sha256"])
    publication = read_pinned_json(packet / "root_authority/publication_commit.json",
        spec["input_pins"]["root_authority/publication_commit.json"]["sha256"])
    require(publication["sha"] == spec["frozen_base"]["commit"] ==
            "06e9a03147735e8dfd2e812a95a642755785b9fc" and
            publication["tree"]["sha"] == spec["frozen_base"]["tree"] ==
            "eed3ba77ead432bc1f99e7b4cce23b90129bf15c", "Published725 commit/tree")
    publication_binding = read_pinned_json(packet / "root_authority/ROOT212_PUBLICATION_BINDING.json",
        spec["input_pins"]["root_authority/ROOT212_PUBLICATION_BINDING.json"]["sha256"])
    publication_ref = read_pinned_json(packet / "root_authority/publication_ref.json",
        spec["input_pins"]["root_authority/publication_ref.json"]["sha256"])
    publication_state = read_pinned_json(packet / "root_authority/publication_state.json",
        spec["input_pins"]["root_authority/publication_state.json"]["sha256"])
    require(publication_binding["schema"] == "p196-root212-actual-publication/v1" and
            publication_binding["status"] == "EXACT50_LEAVES_1790_CHECKS_CORE725_PUBLISHED" and
            publication_binding["commit"] == publication and
            publication_binding["ref"] == publication_ref and
            publication_ref["object"]["sha"] == publication["sha"] and
            publication_ref["object"]["type"] == "commit" and
            [parent["sha"] for parent in publication["parents"]] ==
            [publication_state["parent_commit"]] and
            publication_binding["state"] ==
            spec["input_pins"]["root_authority/publication_state.json"] and
            publication_binding["core"] == spec["input_pins"]["history/core725.json"] and
            publication_binding["admission"] ==
            spec["input_pins"]["root_authority/original664_root_admission.json"] and
            publication_binding["native664"] ==
            {"run": 52280677256, "job": 161679954134, "activation_calls": 1,
             "original_calls": 1, "intake_calls": 1, "permanently_closed": True,
             "intake": spec["input_pins"]["root_authority/original664_root_intake.json"]} and
            publication_binding["next_native665_base"] ==
            {"commit": publication["sha"], "tree": publication["tree"]["sha"],
             "activation": 0, "scope": "UNPREPARED"} and
            len(publication_binding["checks"]) == 1790 and
            all(row["pass"] is True for row in publication_binding["checks"]),
            "Actual Root212 complete publication observations")
    publication_prefix = "research/checkpoints/ffba-left-tail-verified52/root212-core725-next6-unique-prefix-20261223/"
    require(publication_binding["prefix"] + "/" == publication_prefix,
            "Exact published checkpoint prefix")
    walk = publication_binding["tree_walk"]
    expected_walk = ["", "research", "research/checkpoints",
                     "research/checkpoints/ffba-left-tail-verified52",
                     publication_prefix[:-1], publication_prefix + "native664",
                     publication_prefix + "three_five",
                     publication_prefix + "native664/candidate_peer_parts",
                     publication_prefix + "sources"]
    require(len(walk) == 9 and [row["path"] for row in walk] == expected_walk and
            [len(row["old"]["tree"]) for row in walk[:4]] == [20, 2, 9, 835] and
            [len(row["new"]["tree"]) for row in walk[:4]] == [20, 2, 9, 836] and
            walk[0]["new"]["sha"] == publication["tree"]["sha"],
            "Complete nine-tree Root212 publication scope")
    allowed_paths = ["research", "checkpoints", "ffba-left-tail-verified52",
                     "root212-core725-next6-unique-prefix-20261223"]
    unaffected = 0
    for offset, observation in enumerate(walk[:4]):
        allowed = allowed_paths[offset]
        before, after = observation["old"], observation["new"]
        require(before["truncated"] is False and after["truncated"] is False and
                len({row["path"] for row in before["tree"]}) == len(before["tree"]) and
                len({row["path"] for row in after["tree"]}) == len(after["tree"]),
                "Complete unique ancestor trees")
        before_by_path = {row["path"]: row for row in before["tree"]}
        after_by_path = {row["path"]: row for row in after["tree"]}
        require({path: (row["mode"], row["type"], row["sha"])
                 for path, row in before_by_path.items() if path != allowed} ==
                {path: (row["mode"], row["type"], row["sha"])
                 for path, row in after_by_path.items() if path != allowed} and
                after_by_path[allowed]["mode"] == "040000" and
                after_by_path[allowed]["type"] == "tree",
                "All nonallowed ancestor entries are literal")
        unaffected += len([path for path in before_by_path if path != allowed])
        if offset < 3:
            require(before_by_path[allowed]["sha"] == walk[offset + 1]["old"]["sha"] and
                    after_by_path[allowed]["sha"] == walk[offset + 1]["new"]["sha"],
                    "Complete old/current ancestor Merkle path")
        else:
            require(allowed not in before_by_path and
                    after_by_path[allowed]["sha"] == walk[4]["new"]["sha"] ==
                    "6946d7154343ccd1a70c073993d2434dceca29bf",
                    "Only the exact Root212 checkpoint subtree is added")
    require(unaffected == 863, "Exact unaffected ancestor entry count")
    subtree_by_path = {row["path"]: row for row in walk[4:]}
    actual_leaves = {}
    for observation in walk[4:]:
        before, after = observation["old"], observation["new"]
        require(before["tree"] == [] and before["truncated"] is False and
                after["truncated"] is False and
                len({row["path"] for row in after["tree"]}) == len(after["tree"]),
                "Complete unique newly published subtrees")
        for row in after["tree"]:
            member_name(row["path"])
            require("/" not in row["path"], "Nonrecursive publication entry expected")
            path = observation["path"] + "/" + row["path"]
            if row["type"] == "tree":
                require(row["mode"] == "040000" and path in subtree_by_path and
                        row["sha"] == subtree_by_path[path]["new"]["sha"],
                        "Complete published child-tree link")
            else:
                require(row["type"] == "blob" and row["mode"] == "100644" and
                        path not in actual_leaves, "Exact regular publication leaf")
                actual_leaves[path] = (row["sha"], row["size"])
    published_paths = publication_binding["rows"]
    require(len(published_paths) == len(actual_leaves) == 50 and
            len({row["path"] for row in published_paths}) == 50 and
            all(row["mode"] == "100644" and row["type"] == "blob"
                for row in published_paths) and
            {row["path"]: (row["sha"], row["bytes"]) for row in published_paths} ==
            actual_leaves, "Exact50 actual publication leaves, modes and sizes")
    published_by_path = {row["path"]: row for row in published_paths}
    for suffix, relative in (
            ("core725.json", "history/core725.json"),
            ("core725_admission.json", "root_authority/original664_root_admission.json"),
            ("STATE.json", "root_authority/publication_state.json"),
            ("native664/intakeResult.json", "root_authority/original664_root_intake.json"),
            ("native664/custody.json", "root_authority/original664_root_custody.json"),
            ("native664/originalClosure.json", "root_authority/original664_original_closure.json"),
            ("native664/originalIntent.json", "root_authority/original664_intent.json"),
            ("native664/terminalArtifact.json", "history/original664_artifact_metadata.json"),
            ("native664/terminalRun.json", "root_authority/original664_run_metadata.json"),
            ("native664/batch_console.json", "root_authority/original664_batch_projection.json")):
        leaf = published_by_path[publication_prefix + suffix]
        pin = spec["input_pins"][relative]
        require((leaf["sha"], leaf["bytes"], leaf["sha256"]) ==
                (pin["git_blob"], pin["bytes"], pin["sha256"]),
                "Published current authority member differs: " + suffix)
    require(publication_state["schema"] == "p196-ffba-root212-continuation/v1" and
            publication_ref["ref"] == "refs/heads/" + publication_state["branch"] and
            publication_state["accepted_count"] == 725 and
            publication_state["core"] == spec["input_pins"]["history/core725.json"] and
            publication_state["admission"] ==
            spec["input_pins"]["root_authority/original664_root_admission.json"] and
            all(publication_state[key] == publication_binding[key] == "UNRESOLVED"
                for key in ("P196", "unrestricted_First228", "original196_entry")),
            "Published Root212 exact725 authority without a signature claim")
    published_native = publication_state["native664"]
    require(published_native["status"] == "CLOSED1_1_1_ALL4_TARGETS_ACCEPTED_CORE725" and
            published_native["intake_result"] ==
            spec["input_pins"]["root_authority/original664_root_intake.json"] and
            published_native["activation_calls"] == published_native["intake_calls"] ==
            published_native["original_calls"] == 1 and
            published_native["intake_checks"] == 202 and
            published_native["original_and_intake_closed_forever"] is True and
            (published_native["accepted_before"], published_native["accepted_after"]) == (721, 725) and
            published_native["core725"] == spec["input_pins"]["history/core725.json"] and
            published_native["admission725"] ==
            spec["input_pins"]["root_authority/original664_root_admission.json"] and
            (published_native["run"], published_native["job"], published_native["attempt"],
             published_native["candidate"]) == (52280677256, 161679954134, 1, BASE_ORIGINAL_HEAD) and
            published_native["admitted_ordinals"] == [722, 723, 724, 725] and
            published_native["artifact"] == base_artifact and
            published_native["original_acquisition_closure"] ==
            spec["input_pins"]["root_authority/original664_original_closure.json"] and
            published_native["raw_original"] == base_intake["original"]["raw"] and
            published_native["decoded_original"] == base_intake["original"]["log"],
            "Published original664 exact four-success result and closed evidence")
    root_scope = read_pinned_json(packet / "root_authority/ROOT674_FROZEN_SCOPE.json",
        spec["input_pins"]["root_authority/ROOT674_FROZEN_SCOPE.json"]["sha256"])
    record_packet = read_pinned_json(packet / "root_authority/ROOT_CURRENT_TARGET_RECORDS.json",
        spec["input_pins"]["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"]["sha256"])
    root_records = record_packet["targets"]
    identity_keys = ("bytes", "sha256", "git_blob")
    require(root_scope["schema"] == "p196-native674-frozen-three-target-scope/v1" and
            root_scope["status"] == "FIXED_CURRENT_SOURCE_SCOPE_PROVIDER_AND_NATIVE_PENDING" and
            root_scope["owner"] == "/root" and root_scope["repository"] == "taco-jpg/p196-algorithm" and
            root_scope["frozen_base"] == publication["sha"] and
            root_scope["frozen_tree"] == publication["tree"]["sha"] and
            root_scope["historical_base_count"] == 725 and
            root_scope["current_core"] == spec["input_pins"]["core737.json"] and
            root_scope["branch"] == "ci/ffba-four-cell-native674-20261223" and
            root_scope["records"] == spec["input_pins"]["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"] and
            root_scope["closure"] == spec["input_pins"]["accepted389_closure.json"] and
            root_scope["scope"] == {"targets": 3, "bodies": 26, "audits": 15, "source_bytes": 54374} and
            root_scope["activation_original_intake_calls"] == [0, 0, 0] and
            root_scope["activation_calls"] == root_scope["original_calls"] ==
            root_scope["intake_calls"] == root_scope["finalizer_calls"] ==
            root_scope["accepted_recompilation"] == 0 and root_scope["candidate_exists"] is False,
            "Exact Root-owned three-target scope preserves the frozen historical725 base")
    require(root_scope["constraints"] == {
                "accepted_compile_replay_calls": 0,
                "all_prior736_core_tuples_literal": True,
                "current737_joined_separately": True,
                "no_candidate_activation_before_complete_current_author_and_independent_gate": True,
                "no_reacquisition_of_closed_originals": True,
                "no_reexecution_of_closed_intakes": True,
                "prior388_selected_tuples_literal": True,
                "resource_limits_unchanged": True
            } and
            root_scope["original673"]["status"] == "CLOSED1/1/1" and
            root_scope["original673"]["strict_result"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"] and
            root_scope["original673"]["admission"] ==
            spec["input_pins"]["root_authority/original673_root_admission.json"] and
            root_scope["original673"]["custody"] ==
            spec["input_pins"]["root_authority/original673_root_custody.json"] and
            root_scope["original673"]["original_closure"] ==
            spec["input_pins"]["root_authority/original673_original_closure.json"] and
            root_scope["original673"]["receipt_table"] ==
            spec["input_pins"]["root_authority/original673_root_receipt_authority.json"] and
            (root_scope["original673"]["run"], root_scope["original673"]["job"],
             root_scope["original673"]["candidate"]) == (52410830284, 162122182367, ORIGINAL_HEAD) and
            root_scope["original673"]["artifact"] == retained,
            "Current737 binds the separate saved673 prefix1 admission")
    require(set(root_scope["selected389"]) == set(identity_keys) and
            root_scope["selected389"] == spec["input_pins"]["selected389_pairs.json"] and
            set(root_scope["provider_catalog"]) == set(identity_keys) and
            root_scope["provider_catalog"] == spec["input_pins"]["current389_provider_catalog.json"] and
            root_scope["selected_pair_bytes"] == PAIR_BYTES and
            root_scope["runtime_zip_bytes"] == RUNTIME_BYTES and
            root_scope["combined_bytes"] == MAX_TOTAL and
            root_scope["opened_archive_member_bodies"] == 779 and
            root_scope["disk_floor_bytes"] == ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK and
            root_scope["newest_archive"] == ARTIFACT_ID and
            root_scope["new_archive_layout_unobserved"] is True,
            "Exact389 selection, archive and disk envelope")
    require(record_packet["schema"] == "p196-native674-current-three-target-records/v1" and
            record_packet["frozen_base"] == publication["sha"] and
            record_packet["core"] == spec["input_pins"]["core737.json"] and
            record_packet["recursive_closure"] == spec["input_pins"]["accepted389_closure.json"] and
            record_packet["counts"] == {"targets": 3, "theorem_bodies": 26,
                                        "public_audits": 15, "source_bytes": 54374} and
            [row["position"] for row in root_records] == list(range(1, 4)) and
            [row["module"] for row in root_records] == closure["target_modules"] ==
            [row["module"] for row in plan["targets"][1:]] and
            sum(row["source_bytes"] for row in root_records) == 54374 and
            sum(row["theorem_body_count"] for row in root_records) == 26 and
            sum(len(row["expected_audits"]) for row in root_records) == 15 and
            [{"module": row["module"], "source": {"bytes": row["source_bytes"],
                 "git_blob": row["source_git_blob"], "sha256": row["source_sha256"]},
              "direct_imports": row["direct_imports"], "source_match": True, "imports_match": True}
             for row in root_records] == closure["source_inputs"] and
            root_records[0]["source_git_blob"] == root_scope["repair"]["git_blob"] and
            record_packet["removed_completed_targets"] ==
            [row["module"] for row in prior_core["pairs"][-7:]] +
            [row["module"] for row in root_intake["admitted"]] and
            record_packet["actions"] ==
            {"checker": 0, "compiler": 0, "intake": 0, "original": 0, "provider": 0, "ref": 0},
            "Exact three-source contracts and cumulative730 through737 removals")
    amendment = root_scope["source_amendment"]
    require(amendment["positions"] == [1] and
            amendment["changed_complete_bodies"] == 1 and
            amendment["literal_other_bodies"] == 6 and
            amendment["literal_public_audits"] == 3 and
            amendment["all_public_statements_literal"] is True and
            amendment["source_only_native_pending"] is True and
            root_scope["author"] == amendment["author"] and root_scope["peer"] == amendment["peer"] and
            root_records[0]["source_review"]["status"] ==
            "COMPLETE_EXACT_NARROW_SOURCE_API_REPAIR_PEER_ADOPTED_NATIVE_PENDING" and
            root_records[0]["source_review"]["current_source"] == root_scope["repair"] and
            {key: root_records[0]["source_review"][key] for key in identity_keys} == amendment["peer"] and
            {key: root_records[0]["source_review"]["binding"][key] for key in identity_keys} ==
            amendment["peer_binding"] and
            root_records[0]["source_review"]["full_peer_map"] == amendment["peer_full"] and
            root_records[0]["source_review"]["receipt"] == amendment["peer_receipt"] and
            root_records[0]["source_review"]["native_claim"] is False and
            root_records[0]["source_review"]["prior_complete_peer_adopted_not_reexecuted"] is True and
            root_records[0]["previous_source_bytes_unchanged"] is False and
            root_records[0]["source_bytes"] == plan["targets"][1]["source_bytes"] + 442 and
            root_scope["repair"] == {"bytes": root_records[0]["source_bytes"],
                                    "sha256": root_records[0]["source_sha256"],
                                    "git_blob": root_records[0]["source_git_blob"]} and
            [row["direct_imports"] for row in root_records] ==
            [row["direct_imports"] for row in plan["targets"][1:]] and
            [row["theorem_body_count"] for row in root_records] ==
            [row["theorem_body_count"] for row in plan["targets"][1:]] and
            [row["expected_audits"] for row in root_records] ==
            [row["expected_audits"] for row in plan["targets"][1:]] and
            all((row["source_git_blob"], row["source_sha256"], row["source_bytes"]) ==
                (old["source_git_blob"], old["source_sha256"], old["source_bytes"])
                for row, old in zip(root_records[1:], plan["targets"][2:])) and
            closure["standard_imports"] == ["Init", "Init.Data.List.Nat.TakeDrop", "Lean.PrivateName", "Std"] and
            closure["scope"] == record_packet["counts"],
            "Measured one-body arithmetic repair and two literal source successors")
    current_publication = read_pinned_json(packet / "root_authority/ROOT238_CURRENT_PUBLICATION.json",
        spec["input_pins"]["root_authority/ROOT238_CURRENT_PUBLICATION.json"]["sha256"])
    current_state = read_pinned_json(packet / "root_authority/ROOT238_CURRENT_STATE.json",
        spec["input_pins"]["root_authority/ROOT238_CURRENT_STATE.json"]["sha256"])
    current_ref = read_pinned_json(packet / "root_authority/ROOT238_REF_SUPPLEMENT.json",
        spec["input_pins"]["root_authority/ROOT238_REF_SUPPLEMENT.json"]["sha256"])
    current_commit = current_publication["actual_commit"]
    require(current_publication["schema"] == "p196-ffba-root238-publication-readback/v1" and
            current_publication["status"] == "EXACT_TREE_COMMIT_AND_OWNED_REF_READBACK" and
            current_state["schema"] == "p196-ffba-root238-current-continuation/v1" and
            current_publication["accepted"] == current_state["accepted"] == 737 and
            current_publication["state"] == spec["input_pins"]["root_authority/ROOT238_CURRENT_STATE.json"] and
            current_state["core"] == spec["input_pins"]["core737.json"] and
            current_state["admission"] ==
            spec["input_pins"]["root_authority/original673_root_admission.json"] and
            current_publication["commit"] == current_commit["sha"] ==
            "201ef9f4e3f4248e622a66cb5302515ec8b2a7b8" and
            current_publication["tree"] == current_commit["tree"]["sha"] ==
            "18c2b88b6895de3f5bf8f7c712bc1ad9da0ce224" and
            current_publication["parent"] == "2dacff00ef4377c0a556475cb816bc2b59fced4a" and
            [row["sha"] for row in current_commit["parents"]] == [current_publication["parent"]] and
            current_publication["native673_closed"] is True and
            current_publication["native674_activated"] is False and
            current_publication["P196"] == "UNRESOLVED" and current_state["P196"] == "UNDECIDED" and
            all(current_state[key] == "UNRESOLVED" for key in
                ("unrestricted_First228", "original196_entry", "physical_realization")),
            "Root238 exact737 publication and permanent original/intake closure")
    require(current_ref["schema"] == "p196-ffba-root238-actual-ref-readback/v1" and
            current_ref["status"] == "ACTUAL_OWNED_REF_MATCHES_VERIFIED_COMMIT" and
            current_ref["publication"] ==
            spec["input_pins"]["root_authority/ROOT238_CURRENT_PUBLICATION.json"] and
            root_scope["publication"]["actual_ref_readback"] ==
            spec["input_pins"]["root_authority/ROOT238_REF_SUPPLEMENT.json"] and
            current_ref["actual_commit"] == current_commit and
            current_ref["actual_ref"] == current_publication["actual_ref"] and
            current_ref["commit"] == current_commit["sha"] and
            current_ref["tree"] == current_commit["tree"]["sha"] and
            current_ref["parent"] == current_publication["parent"] and
            current_ref["index"] == current_publication["index"] and
            current_ref["state"] == current_publication["state"] and
            current_publication["ref_update"] == {"success": True} and
            current_ref["actual_ref"]["object"]["sha"] == current_commit["sha"] and
            current_ref["actual_ref"]["object"]["type"] == "commit" and
            current_ref["actual_ref"]["ref"] == "refs/heads/" + current_state["branch"] and
            current_publication["ref_before"]["object"]["sha"] == current_publication["parent"],
            "Complete actual ref and commit readbacks remain distinct from the update acknowledgement")
    published673 = current_state["native673"]
    require(published673["status"] == "CLOSED_VERIFIED_PREFIX_ADMISSION" and
            published673["counters"] ==
            {"activation": 1, "candidate": 1, "finalizer": 1, "intake": 1, "original": 1} and
            (published673["accepted_before"], published673["accepted_after"]) == (736, 737) and
            published673["strict"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"] and
            published673["strict_checks"] == 143 and published673["strict_failed"] == 0 and
            published673["no_endpoint_or_intake_replay"] is True and
            published673["original"] ==
            spec["input_pins"]["root_authority/original673_original_closure.json"] and
            (published673["run"], published673["job"], published673["attempt"],
             published673["candidate"]) == (52410830284, 162122182367, 1, ORIGINAL_HEAD) and
            published673["artifact"] == retained and
            published673["successful_source"] == root_intake["admitted"][0] and
            published673["first_failure"] == root_intake["first_failure"] and
            published673["unattempted"] == root_intake["unattempted"],
            "Complete saved673 publication joins one accepted target and exact four-source history")
    require(current_state["native674"]["counters"] ==
            {"activation": 0, "candidate": 0, "finalizer": 0, "intake": 0, "original": 0} and
            current_state["native674"]["branch"] == root_scope["branch"] and
            current_state["native674"]["counts"] == record_packet["counts"] and
            current_state["native674"]["closure"] == root_scope["closure"] and
            current_state["native674"]["records"] == root_scope["records"] and
            current_state["native674"]["repair_source"] == root_scope["repair"] and
            current_state["native674"]["resource_guards_unchanged"] is True and
            current_state["native674"]["provider_author"] == "/root/environment_recovery" and
            current_state["native674"]["independent_reviewer"] == "/root/left_tail_research" and
            root_scope["publication"]["commit"] == current_commit["sha"] and
            root_scope["publication"]["binding"] ==
            spec["input_pins"]["root_authority/ROOT238_CURRENT_PUBLICATION.json"] and
            root_scope["publication"]["state"] ==
            spec["input_pins"]["root_authority/ROOT238_CURRENT_STATE.json"],
            "Root238 actual current source reservations join the separate final674 freeze")
    current_contract = read_pinned_json(packet / "root_authority/COPY389_FIXED_CONTRACT.json",
        spec["input_pins"]["root_authority/COPY389_FIXED_CONTRACT.json"]["sha256"])
    require(current_contract["schema"] == "p196-native674-copy389-fixed-contract/v1" and
            current_contract["status"] == "EXACT_CURRENT_IMPORT_CLOSURE_AND_ORIGINAL673_DONORS" and
            current_state["native674"]["provider_contract"] ==
            spec["input_pins"]["root_authority/COPY389_FIXED_CONTRACT.json"] and
            current_contract["core"] == spec["input_pins"]["core737.json"] and
            current_contract["admission"] ==
            spec["input_pins"]["root_authority/original673_root_admission.json"] and
            current_contract["strict"] == spec["input_pins"]["root_authority/original673_root_intake.json"] and
            current_contract["closure"] == spec["input_pins"]["accepted389_closure.json"] and
            current_contract["selected"] == spec["input_pins"]["selected389_pairs.json"] and
            current_contract["provider_catalog"] == spec["input_pins"]["current389_provider_catalog.json"] and
            current_contract["counts"] == record_packet["counts"] and
            current_contract["proof_members"] == 778 and current_contract["opened_members"] == 779 and
            current_contract["source_object_bytes"] == PAIR_BYTES and
            current_contract["runtime_bytes"] == RUNTIME_BYTES and
            current_contract["total_copied_bytes"] == MAX_TOTAL and
            current_contract["transport_disk_floor_bytes"] == ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK and
            current_contract["donors"] == {
                "archive_prefix": None,
                "archive_prefix_status": "MUST_BE_FIRST_OBSERVED_IN_EXACT_ORIGINAL673_ZIP",
                "new737": MAIN_ROOT, "old388": PRIOR_ROOT, "runtime": RUNTIME_SUFFIX},
            "Complete fixed byte contract joins exact current identities and unobserved donor suffixes")
    current_walk = current_publication["ancestor_walks"]
    current_prefix = current_publication["prefix"]
    require(current_prefix == "research/checkpoints/ffba-left-tail-verified52/root238-accepted737-and-native674-repair-20261223" and
            len(current_walk) == 4 and [row["path"] for row in current_walk] ==
            ["", "research", "research/checkpoints", "research/checkpoints/ffba-left-tail-verified52"] and
            current_walk[0]["current"]["sha"] == current_commit["tree"]["sha"],
            "Complete actual Root238 ancestor path")
    current_allowed = ["research", "checkpoints", "ffba-left-tail-verified52",
                       "root238-accepted737-and-native674-repair-20261223"]
    current_preserved = 0
    for offset, observation in enumerate(current_walk):
        before, after = observation["old"], observation["current"]
        allowed = current_allowed[offset]
        require(before["truncated"] is False and after["truncated"] is False,
                "Complete Root238 actual ancestor observations")
        old_rows = {row["path"]: row for row in before["tree"]}
        new_rows = {row["path"]: row for row in after["tree"]}
        require(len(old_rows) == len(before["tree"]) and len(new_rows) == len(after["tree"]) and
                {path: (row["mode"], row["type"], row["sha"]) for path, row in old_rows.items() if path != allowed} ==
                {path: (row["mode"], row["type"], row["sha"]) for path, row in new_rows.items() if path != allowed} and
                new_rows[allowed]["mode"] == "040000" and new_rows[allowed]["type"] == "tree",
                "Root238 unchanged ancestor siblings")
        count = len([path for path in old_rows if path != allowed])
        require(count == observation["preserved_siblings"], "Exact per-ancestor sibling count")
        current_preserved += count
        if offset < 3:
            require(old_rows[allowed]["sha"] == current_walk[offset + 1]["old"]["sha"] and
                    new_rows[allowed]["sha"] == current_walk[offset + 1]["current"]["sha"],
                    "Root238 exact old/current Merkle path")
        else:
            require(allowed not in old_rows and
                    new_rows[allowed]["sha"] == current_publication["checkpoint_subtree"]["sha"],
                    "Exact added Root238 checkpoint subtree")
    current_subtree = current_publication["checkpoint_subtree"]
    require(current_preserved == current_publication["preserved_siblings"] == 889 and
            current_subtree["truncated"] is False and
            len({row["path"] for row in current_subtree["tree"]}) == len(current_subtree["tree"]) and
            all((row["type"], row["mode"]) in (("tree", "040000"), ("blob", "100644"))
                for row in current_subtree["tree"]),
            "Complete Root238 recursive subtree and889 literal siblings")
    current_leaves = {row["path"]: row for row in current_subtree["tree"] if row["type"] == "blob"}
    published_identities = current_publication["registry"]
    require(len(current_leaves) == len(published_identities) == current_publication["leaf_count"] == 112 and
            set(current_leaves) == set(published_identities) and
            published_identities["STATE.json"] == current_publication["state"] and
            published_identities["INDEX.json"] == current_publication["index"],
            "All112 exact regular current publication leaves")
    for suffix, identity_row in published_identities.items():
        member_name(suffix)
        leaf = current_leaves[suffix]
        require(leaf["sha"] == identity_row["git_blob"] and leaf["size"] == identity_row["bytes"],
                "Root238 complete published leaf identity: " + suffix)
    for suffix, relative in (
            ("STATE.json", "root_authority/ROOT238_CURRENT_STATE.json"),
            ("native673/core737.json", "core737.json"),
            ("native673/admission.json", "root_authority/original673_root_admission.json"),
            ("native673/strictResult.json", "root_authority/original673_root_intake.json"),
            ("native673/intakeCustody.json", "root_authority/original673_root_custody.json"),
            ("native673/acquisitionClosure.json", "root_authority/original673_original_closure.json"),
            ("native673/acquisitionIntent.json", "root_authority/original673_intent.json"),
            ("native673/activationGate.json", "root_authority/original673_activation_gate.json"),
            ("native673/activationIntent.json", "root_authority/original673_activation_intent.json"),
            ("native673/runMetadata.json", "root_authority/original673_run_metadata.json"),
            ("native673/jobMetadataFull.json", "root_authority/original673_job_metadata.json"),
            ("native673/artifactMetadata.json", "retained_artifact_metadata.json"),
            ("native673/batchConsoleProjection.json", "root_authority/original673_batch_projection.json"),
            ("native673/providerReceipt.json", "root_authority/original673_provider_projection.json"),
            ("native673/successBuilderReceipt.json", "root_authority/original673_success1_builder_receipt.json"),
            ("native673/failedBuilderReceipt.json", "root_authority/original673_failed2_builder_receipt.json"),
            ("native673/receiptAuthority.json", "root_authority/original673_root_receipt_authority.json"),
            ("native674/closure.json", "accepted389_closure.json"),
            ("native674/selected389.json", "selected389_pairs.json"),
            ("native674/providerCatalog.json", "current389_provider_catalog.json"),
            ("native674/records.json", "root_authority/ROOT_CURRENT_TARGET_RECORDS.json"),
            ("native674/copyContract.json", "root_authority/COPY389_FIXED_CONTRACT.json")):
        member_name(suffix)
        require(published_identities[suffix] == spec["input_pins"][relative],
                "Published current737/673 metadata differs: " + suffix)
    require(published_identities["native673/intakeInput.json"] ==
            {"bytes": 2600364, "git_blob": "ec0b2c1d6b66e5bc0d2fc050f7a364c18b233f10",
             "sha256": "d2c90eddfa5a272089f5037878d55de357c4dea48231a9c4e18463194f64a64b"},
            "Published exact saved673 complete intake input")
    require(published_identities["native673/originalRaw.json"] == root_intake["original"]["raw"] and
            published_identities["native673/originalLog.log"] == root_intake["original"]["log"],
            "Published original identities remain metadata only; raw/log bodies are not executable inputs")
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 737, "Duplicate authority module")
    expected_checks = read_pinned_json(packet / "root_authority/expected_intake_check_names.json",
        spec["input_pins"]["root_authority/expected_intake_check_names.json"]["sha256"])
    original_closure = read_pinned_json(packet / "root_authority/original673_original_closure.json",
        spec["input_pins"]["root_authority/original673_original_closure.json"]["sha256"])
    root_authority = root_intake["original"]
    original_run = read_pinned_json(packet / "root_authority/original673_run_metadata.json",
        spec["input_pins"]["root_authority/original673_run_metadata.json"]["sha256"])
    require(root_intake["schema"] == "p196-root-native673-strict-original-intake/v1" and
            root_intake["status"] == "PASS_VERIFIED_PREFIX_ONLY_ACCEPTED" and
            root_intake["checks_count"] == root_intake["passed"] == 143 and
            root_intake["failed"] == [] and
            [row["name"] for row in root_intake["checks"]] == expected_checks and
            len(expected_checks) == len(set(expected_checks)) == 143 and
            all(row["pass"] is True for row in root_intake["checks"]) and
            (root_intake["accepted_before"], root_intake["accepted_after"]) == (736, 737) and
            len(root_intake["admitted"]) == 1 and
            [row["ordinal"] for row in root_intake["admitted"]] == [737] and
            core["previous_accepted_count"] == 736 and
            core["previous_core_sha256"] == spec["input_pins"]["history/core736.json"]["sha256"] and
            core["root_original_intake_sha256"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"]["sha256"] and
            core["new_original_batch_complete"] is False and
            core["new_original_success_prefix_count"] == 1 and
            core["new_original_run_id"] == 52410830284 and
            root_intake["completed_observed"] == 1 and root_intake["attempts_observed"] == 2 and
            root_intake["first_failure"]["position"] == 2 and
            root_intake["first_failure"]["accepted"] is False and
            [row["position"] for row in root_intake["unattempted"]] == [3, 4] and
            root_authority["endpoint_calls"] == 1 and root_authority["endpoint_closed_forever"] is True and
            root_authority["candidate"] == ORIGINAL_HEAD and
            (root_authority["run"], root_authority["job"], root_authority["attempt"]) ==
            (52410830284, 162122182367, 1) and
            (original_run["id"], original_run["run_attempt"], original_run["head_sha"],
             original_run["head_branch"], original_run["status"], original_run["conclusion"]) ==
            (52410830284, 1, ORIGINAL_HEAD,
             "ci/ffba-four-cell-native673-20261223", "completed", "failure"),
            "Exact saved673 one-success prefix and current737 authority")
    root_admission = read_pinned_json(packet / "root_authority/original673_root_admission.json",
        spec["input_pins"]["root_authority/original673_root_admission.json"]["sha256"])
    input_transport = read_pinned_json(packet / "root_authority/original673_intake_input_transport.json",
        spec["input_pins"]["root_authority/original673_intake_input_transport.json"]["sha256"])
    require(root_admission["schema"] == "p196-native673-verified-prefix-admission/v1" and
            root_admission["status"] == "ADMITTED_EXACT_PREFIX_ONLY" and
            (root_admission["accepted_before"], root_admission["accepted_after"]) == (736, 737) and
            root_admission["prior_core"] == spec["input_pins"]["history/core736.json"] and
            root_admission["core"] == spec["input_pins"]["core737.json"] and
            root_admission["admitted"] == root_intake["admitted"] and
            root_admission["complete_accepted_prefix_literal"] is True and
            current_state["native673"]["counters"] ==
            {"activation": 1, "candidate": 1, "finalizer": 1, "intake": 1, "original": 1} and
            current_state["native673"]["no_endpoint_or_intake_replay"] is True and
            current_state["native673"]["original"] ==
            spec["input_pins"]["root_authority/original673_original_closure.json"] and
            root_admission["strict"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"] and
            root_admission["strict_input"] == input_transport["input"] and
            input_transport["schema"] == "p196-native673-input-transport-pointer/v1" and
            input_transport["method"] == "ONE_ACTUAL_COMPLETE_BLOB_FULL_READBACK" and
            input_transport["executed_by_this_provider"] is False and
            root_admission["strict_peer"] ==
            published_identities["native673/strictActualPeerRootCustody.json"] and
            published_identities["native673/strictActual.js"] ==
            {"bytes": 25089, "git_blob": "14ff42661c10144d5fdafec61f95f9d72ea86b2d",
             "sha256": "8b6b8e317343967299da8977c4e35f520c6a3513fde9ff0d67f7ef36f7d83851"} and
            input_transport["input"] == published_identities["native673/intakeInput.json"] and
            root_admission["first_failure"] == root_intake["first_failure"] and
            root_admission["unattempted"] == root_intake["unattempted"] and
            sum(row["theorem_bodies"] for row in root_admission["admitted"]) == 11 and
            sum(row["public_audits"] for row in root_admission["admitted"]) == 7 and
            all(set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
                for row in root_admission["admitted"] for axioms in row["axioms"].values()) and
            root_admission["original"]["artifact"] == retained and
            (root_admission["original"]["candidate"], root_admission["original"]["run"],
             root_admission["original"]["job"]) == (ORIGINAL_HEAD, 52410830284, 162122182367) and
            root_admission["original"]["closure"] ==
            spec["input_pins"]["root_authority/original673_original_closure.json"] and
            root_admission["original"]["raw"] == root_authority["raw"] and
            root_admission["original"]["log"] == root_authority["log"] and
            root_admission["P196"] == "UNRESOLVED" and
            all(root_intake[key] == "UNRESOLVED" for key in
                ("P196", "unrestricted_First228", "original196_entry")),
            "Complete Root737 admission binds the unchanged saved strict143 result")
    custody = read_pinned_json(packet / "root_authority/original673_root_custody.json",
        spec["input_pins"]["root_authority/original673_root_custody.json"]["sha256"])
    require(original_closure["schema"] == "p196-native673-terminal-original-acquisition-closure/v1" and
            original_closure["status"] == "FULL_RAW_AND_DECODED_ORIGINAL_SAVED_CHANNEL_CLOSED" and
            (original_closure["run"], original_closure["job"], original_closure["candidate"]) ==
            (52410830284, 162122182367, ORIGINAL_HEAD) and
            original_closure["requests"] == 1 and original_closure["intake_calls"] == 0 and
            original_closure["original_channel_closed"] is True and
            original_closure["raw_full_readback"] is True and
            original_closure["decoded_full_readback"] is True and
            original_closure["payload_paths"] == root_intake["raw_log_payload_paths"] ==
            ["raw.structuredContent.content"] and
            custody["original"]["request"] ==
            {"repo_full_name": "taco-jpg/p196-algorithm", "job_id": 162122182367} and
            custody["original"]["tool"] == "mcp__codex_apps__github_fetch_workflow_job_logs" and
            custody["base"] == publication["sha"] and
            custody["branch"] == "ci/ffba-four-cell-native673-20261223" and
            custody["activation"]["sole_parent"] == publication["sha"],
            "Permanent original673 closure retains its exact pre-intake snapshot")
    require(custody["schema"] == "p196-root-native673-intake-custody-contract/v1" and
            custody["status"] == "CLOSED_SINGLE_ORIGINAL_READY_FOR_INTAKE" and
            custody["owner"] == "root" and
            (custody["run_id"], custody["job_id"], custody["attempt"], custody["candidate"]) ==
            (52410830284, 162122182367, 1, ORIGINAL_HEAD) and
            custody["original"]["endpoint_calls"] == 1 and
            custody["original"]["closed_forever"] is True and
            custody["original"]["intent_persisted_before_call"] is True and
            custody["activation"]["unique_ref_creations"] == 1 and
            custody["activation"]["intent_persisted_before_ref"] is True and
            custody["activation"]["ref_observed_head"] == ORIGINAL_HEAD and
            custody["activation"]["gate_status"] == "PASS" and
            all(value is True for value in custody["readbacks"].values()) and
            custody["evidence"]["acquisition_closure"] ==
            spec["input_pins"]["root_authority/original673_original_closure.json"] and
            custody["evidence"]["acquisition_intent"] ==
            spec["input_pins"]["root_authority/original673_intent.json"] and
            custody["evidence"]["run_metadata"] ==
            spec["input_pins"]["root_authority/original673_run_metadata.json"] and
            custody["evidence"]["artifact_metadata"] ==
            spec["input_pins"]["retained_artifact_metadata.json"] and
            custody["evidence"]["job_metadata"] ==
            spec["input_pins"]["root_authority/original673_job_metadata.json"] and
            custody["evidence"]["activation_gate"] ==
            spec["input_pins"]["root_authority/original673_activation_gate.json"] and
            custody["evidence"]["activation_intent"] ==
            spec["input_pins"]["root_authority/original673_activation_intent.json"] and
            custody["plan_identity"] == spec["input_pins"]["original673_target_plan.json"] and
            root_intake["custody_contract"] ==
            spec["input_pins"]["root_authority/original673_root_custody.json"],
            "Actual Root custody preserves once-only acquisition and activation evidence")
    batch = read_pinned_json(packet / "root_authority/original673_batch_projection.json",
        spec["input_pins"]["root_authority/original673_batch_projection.json"]["sha256"])
    require(batch["schema"] == "p196-native673-ordered-target-original/v1" and
            batch["status"] == "FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED" and
            batch["accepted_catalog_unchanged"] == 736 and
            batch["selected_accepted_pairs"] == batch["provider_union_pairs"] == 388 and
            batch["all388_and4_sources_tools_and_verified_prefix_unchanged"] is True and
            batch["all388_provider_pairs_runtime_zip_and_receipts_unchanged"] is True and
            batch["automatic_catalog_append"] is False and
            batch["builder_call_attempts"] == 2 and batch["active_target"]["position"] == 2 and
            core["new_original_batch_receipt_scope"] ==
            "EXACT_FIRST1_OF4_TARGETS_COMPILE_KERNEL_REPLAY_AND7_PUBLIC_AXIOM_AUDITS_PASSED;TARGET2_FAILED;2_UNATTEMPTED" and
            core["new_original_batch_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"]["sha256"] and
            core["new_original_console_projection_sha256"] ==
            spec["input_pins"]["root_authority/original673_batch_projection.json"]["sha256"] and
            core["new_original_console_projection_encoding"] ==
            "EXACT_JSON_CONSOLE_SUBSTRING_PLUS_NEWLINE" and
            core["new_original_result_declared_sha256"] == batch["original_result_sha256"] and
            batch["core_sha256"] == spec["input_pins"]["history/core736.json"]["sha256"],
            "Exact original673 complete batch and distinct intake/projection digests")
    require(acceptance["schema"] == "p196-original673-accepted737-provider-metadata-projection/v1" and
            acceptance["root_intake"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"] and
            acceptance["root_admission"] ==
            spec["input_pins"]["root_authority/original673_root_admission.json"],
            "Projection binds the complete strict intake and Root admission")
    require(acceptance["status"] == "ACCEPTED_EXACT_ONE_ORIGINAL_SUCCESS_PREFIX" and
            acceptance["previous_accepted_count"] == 736 and
            acceptance["accepted_count"] == 737 and
            acceptance["accepted_ordinals"] == [737] and
            acceptance["whole_batch_passed"] is False and
            acceptance["whole_batch_acceptance"] is False, "Preserved exact one-target success-prefix acceptance")
    require((acceptance["run"], acceptance["job"], acceptance["attempt"],
             acceptance["original_candidate"]) ==
            (52410830284, 162122182367, 1, ORIGINAL_HEAD), "Original run/job/head/attempt")
    require(acceptance["new_pairs"] == core["pairs"][736:737] and
            acceptance["accepted_prefix_unchanged"] is True and
            acceptance["original_endpoint_state"] == "CLOSED_AFTER_ONE_ACQUISITION" and
            root_authority["endpoint_closed_forever"] is True,
            "Exact appended tuples and closed original")
    artifact = retained
    require(artifact == acceptance["original_artifact"] == root_intake["artifact"],
            "Accepted artifact metadata differs")
    require(original_closure["raw"] == custody["original"]["raw_identity"] ==
            root_authority["raw"] and
            original_closure["decoded_log"] == custody["original"]["decoded_identity"] ==
            root_authority["log"] and
            original_closure["intent"] ==
            spec["input_pins"]["root_authority/original673_intent.json"] and
            root_authority["intent"] ==
            spec["input_pins"]["root_authority/original673_intent.json"] and
            root_intake["console_projection_is_not_artifact_result"] is True and
            root_intake["declared_artifact_result_sha256"] == batch["original_result_sha256"] and
            (custody["artifact_id"], custody["artifact_bytes"], custody["artifact_sha256"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, ARTIFACT_SHA),
            "Saved673 custody and distinct projection/artifact-result identities")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA), "Artifact identity")
    require(spec["artifact"] == {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
            "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
            "Spec artifact identity")
    require(artifact["workflow_run"]["id"] == 52410830284 and
            artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD, "Artifact run/head")
    require(plan["accepted_catalog_unchanged"] == 736 and len(plan["targets"]) == 4 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 22 and
            batch["plan_sha256"] ==
            spec["input_pins"]["original673_target_plan.json"]["sha256"] and
            batch["provider_catalog_sha256"] ==
            spec["input_pins"]["original673_provider_catalog.json"]["sha256"] and
            batch["closure_sha256"] == plan["authority"]["closure_sha256"],
            "Original4 plan, catalog and closure scope")
    require(plan["paths"]["new_target_work_child"] == "p196_native673_four_cell" and
            plan["paths"]["provider_work_children"] == {
                "original672": "p196_native673_original672_copy388"} and
            plan["paths"]["accepted_staging"] == "lean" and
            MAIN_ROOT == plan["paths"]["new_target_work_child"] + "/lean" and
            PRIOR_ROOT == plan["paths"]["provider_work_children"]["original672"] + "/lean",
            "Original retained provider-copy and new-target roots")
    workflow = (packet / "evidence/original_workflow.yml.txt").read_text(encoding="utf-8")
    for root in ("p196_native673_four_cell", "p196_native673_original672_copy388"):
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
            '        require(actual_staged == expected_staged and len(actual_staged) == 776,\n'):
        require(harness.count(fragment) == 1, "Exact executed388 staging path differs")
    require(catalog["union_pairs"] == catalog["selected_pairs"] == 388 and
            catalog["excluded_superset_modules"] == [] and
            catalog["current_tuple_authority"] == 736 and
            set(catalog["providers"]) == {"original672"} and
            len(catalog["providers"]["original672"]) == 388,
            "Exact original673 one-provider prior-input catalog")
    require(plan["provider_catalog"]["sha256"] ==
            spec["input_pins"]["original673_provider_catalog.json"]["sha256"] and
            plan["provider_catalog"]["pairs"] == plan["provider_catalog"]["selected_pairs"] == 388 and
            plan["provider_catalog"]["selected_bytes"] == 329512977 and
            plan["provider_catalog"]["provider_ids"] == ["original672"],
            "Executed selected388 plan binding")
    require(len(prior) == 388 and prior ==
            sorted(catalog["providers"]["original672"], key=lambda row: row["ordinal"]) and
            sum(row[k]["bytes"] for row in prior for k in ("source", "object")) == 329512977,
            "Unchanged prior388 metadata")
    prior_by_module = {row["module"]: row for row in prior}
    require(len(prior_by_module) == 388, "Duplicate prior module")
    originals = acceptance["successful_targets"]
    require(len(originals) == len(root_intake["admitted"]) == 1,
            "Published one admitted original tuple")
    for offset, admitted_root in enumerate(root_intake["admitted"]):
        require(admitted_root["ordinal"] == 737 + offset and
                {key: admitted_root[key] for key in
                 ("module", "imports", "source_sha256", "object_sha256")} ==
                core["pairs"][736 + offset] and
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
                spec["input_pins"]["root_authority/original673_success" +
                                  str(offset + 1) + "_builder_receipt.json"]["sha256"] ==
                admitted_root["original_builder_receipt"]["sha256"],
                "Published admitted tuples, flat source fields and exact original receipt")
    require(originals == batch["completed_targets"] and len(originals) == 1 and
            [row["position"] for row in originals] == [1] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"][:1]] ==
            [row["module"] for row in core["pairs"][736:737]] and
            [row["ordinal"] for row in acceptance["accepted_success_summaries"]] == [737],
            "Exact completed success prefix")
    admitted_metadata = read_pinned_json(
        packet / "root_authority/original673_accepted_prefix_metadata.json",
        spec["input_pins"]["root_authority/original673_accepted_prefix_metadata.json"]["sha256"])
    require(admitted_metadata == originals, "Exact admitted one-target metadata")
    for offset, original in enumerate(originals):
        receipt_relative = "root_authority/original673_success" + str(offset + 1) + "_builder_receipt.json"
        original_receipt = read_pinned_json(packet / receipt_relative,
            spec["input_pins"][receipt_relative]["sha256"])
        require(original_receipt == original["original_builder_result"] and
                spec["input_pins"][receipt_relative]["sha256"] ==
                original["original_builder_receipt"]["sha256"],
                "Exact original builder receipt bytes")
    for offset, admitted in enumerate(originals):
        summary = acceptance["accepted_success_summaries"][offset]
        original_plan = plan["targets"][offset]
        require(admitted["accepted_catalog_unchanged"] == 736 and
                admitted["selected_accepted_pairs"] == 388 and
                admitted["accepted_inputs_sources_tools_predecessors_unchanged"] is True and
                admitted["automatic_retry"] is False and
                admitted["source_sha256"] == original_plan["source_sha256"] and
                admitted["expected_audits"] == original_plan["expected_audits"] and
                admitted["new_job"] == {
                    "GITHUB_RUN_ID": "52410830284", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_SHA": ORIGINAL_HEAD,
                    "GITHUB_REF_NAME": "ci/ffba-four-cell-native673-20261223"} and
                (summary["ordinal"], summary["module"], summary["source_bytes"],
                 summary["source_sha256"], summary["object_bytes"], summary["object_sha256"]) ==
                (737 + offset, admitted["module"], original_plan["source_bytes"],
                 admitted["source_sha256"], admitted["object_bytes"], admitted["object_sha256"]) and
                summary["audits"] == admitted["expected_audits"] and
                summary["original_builder_receipt"] == admitted["original_builder_receipt"],
                "Root-admitted exact tuples, sizes and unchanged staged388 inputs")
    new_targets = {row["module"]: row for row in originals}
    original_plans = {row["module"]: row for row in plan["targets"]}
    failed = batch["active_target"]
    require(set(prior_by_module).isdisjoint(new_targets) and
            acceptance["failed_target"] == failed and failed["position"] == 2 and
            failed["module"] == plan["targets"][1]["module"] ==
            root_intake["first_failure"]["module"] and
            failed["source_sha256"] == plan["targets"][1]["source_sha256"] ==
            root_intake["first_failure"]["source_sha256"] and
            root_intake["first_failure"]["source_git_blob"] == plan["targets"][1]["source_git_blob"] and
            failed["original_builder_result"] == root_intake["first_failure"]["original_builder_result"] and
            failed["original_builder_receipt"] == root_intake["first_failure"]["original_builder_receipt"] and
            root_intake["first_failure"]["accepted"] is False and
            batch["builder_targets"] == [row["module"] for row in plan["targets"][:2]] and
            acceptance["unattempted_targets"] == root_intake["unattempted"] ==
            [{key: row[key] for key in ("position", "module", "source_sha256")}
             for row in plan["targets"][2:]] and
            len(originals) == 1 and len(plan["targets"]) == 4 and
            len(acceptance["unattempted_targets"]) == 2,
            "Only the completed first target is admitted; target2 failed and2 remain unattempted")
    failed_receipt = read_pinned_json(packet / "root_authority/original673_failed2_builder_receipt.json",
        spec["input_pins"]["root_authority/original673_failed2_builder_receipt.json"]["sha256"])
    require(failed_receipt == failed["original_builder_result"] and
            failed_receipt["passed"] is False and
            spec["input_pins"]["root_authority/original673_failed2_builder_receipt.json"]["sha256"] ==
            failed["original_builder_receipt"]["sha256"] and failed["module"] not in new_targets,
            "Exact failed original receipt is retained without selecting its object")
    require(len(selected) == spec["selected_pairs"] == 389 and
            spec["selected_source_object_members"] == 778 and
            spec["selected_pair_bytes"] == PAIR_BYTES and
            spec["selected_total_bytes"] == MAX_TOTAL and
            spec["opened_member_body_limit"] == 779, "Fixed selection cardinality")
    require(closure["schema"] == "p196-native674-accepted389-recursive-closure/v1" and
            closure["status"] == "EXACT_CURRENT_THREE_TARGET_SOURCE_IMPORT_CLOSURE" and
            closure["current_authority"] ==
            {"accepted_count": 737, **spec["input_pins"]["core737.json"]} and
            closure["maximum_ordinal"] == 737 and
            closure["accepted_pairs"] == len(closure["pairs"]) == 389 and
            [{key: row[key] for key in
              ("ordinal", "module", "imports", "source_sha256", "object_sha256")}
             for row in selected] == sorted(closure["pairs"], key=lambda row: row["ordinal"]) and
            len({row["ordinal"] for row in closure["pairs"]}) == 389 and
            len({row["module"] for row in closure["pairs"]}) == 389,
            "Exact current389 closure with explicit ordinal-order adapter")
    require(current_catalog["schema"] == "p196-native674-single-original673-provider-catalog/v1" and
            current_catalog["current_tuple_authority"] == 737 and
            current_catalog["historical_provider_authorities"] == {"original673": 737} and
            current_catalog["selected_pairs"] == current_catalog["union_pairs"] == 389 and
            current_catalog["excluded_superset_modules"] == [] and
            current_catalog["providers"] == {"original673": selected},
            "Exact supplied389 current-provider catalog")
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
        require(isinstance(ordinal, int) and previous < ordinal <= 737 and
                module not in selected_modules and
                core["pairs"][ordinal - 1]["module"] == module, "Selected order/module")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT
        if module in new_targets:
            origin, original_plan = new_targets[module], original_plans[module]
            provenance = "ORIGINAL673_ACCEPTED_SELECTED_PREFIX"
            require(ordinal == 736 + origin["position"] and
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
            require(module in prior_by_module and ordinal <= 736, "Unknown prior input")
            origin = prior_by_module[module]
            provenance = "ORIGINAL673_SELECTED388_PROVIDER_COPY_INPUT"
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
        "ORIGINAL673_SELECTED388_PROVIDER_COPY_INPUT": 388,
        "ORIGINAL673_ACCEPTED_SELECTED_PREFIX": 1}, "Selected provenance counts")
    selected_new_modules = {row["module"] for row in core["pairs"][736:737]}
    tuple_keys = ("ordinal", "module", "imports", "source_sha256", "object_sha256")
    require(spec["original"]["selected_success_ordinals"] ==
            acceptance["selected_new_ordinals"] == [737] and
            spec["original"]["unselected_accepted_ordinals"] ==
            acceptance["unselected_admitted_ordinals"] == [] and
            spec["original"]["excluded_prior_input_ordinals"] ==
            acceptance["excluded_prior_input_ordinals"] == [] and
            spec["original"]["failed_target_position"] == 2 and
            spec["original"]["unattempted_target_count"] == 2 and
            acceptance["selected_prior_input_count"] == 388 and
            selected_new_modules == set(new_targets) and
            selected_modules == set(prior_by_module) | selected_new_modules and
            failed["module"] not in selected_modules and
            all(row["module"] not in selected_modules for row in acceptance["unattempted_targets"]) and
            closure["prior388_difference"] == {
                "previous_count": 388, "unchanged_previous_pairs": 388,
                "added_ordinals": [737], "removed_ordinals": [],
                "all_old_ordered_tuples_literal": True} and
            [{key: row[key] for key in tuple_keys} for row in selected if row["ordinal"] <= 736] ==
            [{key: row[key] for key in tuple_keys} for row in prior] and
            total == PAIR_BYTES,
            "Exact389 closure retains every prior388 tuple and appends only accepted737")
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
    require([row["id"] for row in plan["providers"]] == ["original672"] and
            original_runtime["relative"] == runtime["relative"] and
            original_runtime["bytes"] == RUNTIME_BYTES and
            original_runtime["sha256"] == RUNTIME_SHA and
            runtime["archive_suffix"] ==
            plan["paths"]["provider_work_children"]["original672"] + "/" +
            original_runtime["relative"],
            "Original sole-provider runtime output")
    saved_provider = read_pinned_json(packet / "root_authority/original673_provider_projection.json",
        spec["input_pins"]["root_authority/original673_provider_projection.json"]["sha256"])
    for key, expected in plan["providers"][0]["receipt_expected"].items():
        require(type(saved_provider.get(key)) is type(expected) and
                saved_provider[key] == expected,
                "Published original673 saved provider receipt field differs: " + key)
    for key in plan["providers"][0]["zero_counters"]:
        require(type(saved_provider.get(key)) is int and saved_provider[key] == 0,
                "Published original673 saved provider executed a forbidden action")
    require(saved_provider["new_job"] == originals[0]["new_job"],
            "Published original673 saved provider job differs")
    receipt_reconstruction = read_pinned_json(
        packet / "root_authority/original673_receipt_reconstruction.json",
        spec["input_pins"]["root_authority/original673_receipt_reconstruction.json"]["sha256"])
    require(receipt_reconstruction["schema"] ==
            "p196-native673-exact-original-receipt-reconstruction/v1" and
            receipt_reconstruction["status"] ==
            "EXACT_BOTH_ORIGINAL_BUILDER_RECEIPT_SHA256_MATCHED" and
            receipt_reconstruction["source"] == root_authority["log"] and
            receipt_reconstruction["console_projection"] ==
            spec["input_pins"]["root_authority/original673_batch_projection.json"] and
            receipt_reconstruction["artifact_result_declared_sha256"] == batch["original_result_sha256"] and
            receipt_reconstruction["console_projection_is_not_artifact_result"] is True and
            receipt_reconstruction["intake_not_reexecuted"] is True and
            receipt_reconstruction["original_not_reacquired"] is True and
            receipt_reconstruction["receipts"] ==
            [{"name": name, **spec["input_pins"][relative]}
             for name, relative in (
                 ("provider", "root_authority/original673_provider_projection.json"),
                 ("passed1", "root_authority/original673_success1_builder_receipt.json"),
                 ("failed", "root_authority/original673_failed2_builder_receipt.json"))],
            "All complete saved receipt byte identities are pinned without reserialization")
    provider_console = read_pinned_json(packet / "root_authority/original673_provider_console.json",
        spec["input_pins"]["root_authority/original673_provider_console.json"]["sha256"])
    require(provider_console == saved_provider,
            "Literal saved provider console joins the exact separately pinned receipt bytes")
    saved_runtime = read_pinned_json(packet / "root_authority/original673_runtime_projection.json",
        spec["input_pins"]["root_authority/original673_runtime_projection.json"]["sha256"])
    require(saved_runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
            saved_runtime["runtime_archive_path"] == runtime["original_absolute_path"] and
            saved_runtime["zip_bytes"] == RUNTIME_BYTES and
            saved_runtime["zip_sha256"] == RUNTIME_SHA and
            saved_runtime["provider_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original673_provider_projection.json"]["sha256"] and
            saved_runtime["transport_artifact_id"] ==
            plan["providers"][0]["receipt_expected"]["artifact_id"] and
            saved_runtime["transport_artifact_sha256"] ==
            plan["providers"][0]["receipt_expected"]["actual_zip_sha256"] and
            saved_runtime["download_attempts"] == 0 and
            saved_runtime["compiler_calls"] == saved_runtime["checker_calls"] == 0,
            "Root-admitted saved runtime path and byte identity")
    root_receipt_authority = read_pinned_json(
        packet / "root_authority/original673_root_receipt_authority.json",
        spec["input_pins"]["root_authority/original673_root_receipt_authority.json"]["sha256"])
    require(root_receipt_authority["schema"] == "p196-original673-receipt-authority/v1" and
            root_receipt_authority["accepted_source_count"] == 737 and
            root_receipt_authority["selected_provider_pairs"] == 388 and
            root_receipt_authority["added_accepted_ordinals"] == [737] and
            root_receipt_authority["first_failed_position"] == 2 and
            root_receipt_authority["unattempted"] == 2 and
            root_receipt_authority["failed_or_unattempted_objects_accepted"] is False and
            root_receipt_authority["raw_original_endpoint_reexecuted"] is False and
            root_receipt_authority["strict_intake_reexecuted"] is False and
            root_receipt_authority["core"] == spec["input_pins"]["core737.json"] and
            root_receipt_authority["admission"] ==
            spec["input_pins"]["root_authority/original673_root_admission.json"] and
            root_receipt_authority["strict"] ==
            spec["input_pins"]["root_authority/original673_root_intake.json"] and
            root_receipt_authority["original_closed"] ==
            spec["input_pins"]["root_authority/original673_original_closure.json"] and
            root_receipt_authority["provider_receipt"] ==
            spec["input_pins"]["root_authority/original673_provider_projection.json"] and
            root_receipt_authority["success_builder"] ==
            spec["input_pins"]["root_authority/original673_success1_builder_receipt.json"] and
            root_receipt_authority["failed_builder"] ==
            spec["input_pins"]["root_authority/original673_failed2_builder_receipt.json"] and
            root_receipt_authority["builder_reconstructor"] == receipt_reconstruction["builder_reconstructor"] and
            receipt_reconstruction["root_authority"] ==
            spec["input_pins"]["root_authority/original673_root_receipt_authority.json"] and
            runtime["archive_suffix"] ==
            "p196_native673_original672_copy388/runtime/P196_Completion36_Runtime_51818078399.zip" and
            PRIOR_ROOT == "p196_native673_original672_copy388/lean" and
            MAIN_ROOT == "p196_native673_four_cell/lean",
            "Exact Root-owned original673 receipt authority and actual donor roots")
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
    require(receipt["opened_archive_member_bodies"] <= 779, "Selected body-open cap")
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


def copy673(packet, work):
    receipt = {
        "schema": "p196-original673-selected389-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 737,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 52410830284,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core737_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original673_gate_or_intake_reexecuted": False,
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
        download = work / "P196_Original673_52410830284.zip"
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
            require(len(resolved) == 779, "Resolved selected-member count")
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
        require(len(copied) == 389 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 779,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected389_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL673_SELECTED389_AND_RUNTIME_ONLY",
            "selected389_manifest_sha256": sha(manifest),
            "copied_source_files": 389, "copied_object_files": 389,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected389_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy673_receipt.json").write_bytes(encoded(receipt))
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
    return copy673(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
