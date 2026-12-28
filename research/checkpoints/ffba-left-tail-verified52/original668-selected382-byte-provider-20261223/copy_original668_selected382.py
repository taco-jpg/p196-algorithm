#!/usr/bin/env python3
"""Copy fixed accepted pairs and one saved runtime ZIP from original668.

Byte custody only. The exact retained artifact is downloaded once. Only the
764 pinned accepted source/object bodies and the pinned runtime ZIP are opened.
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
ARTIFACT_ID = 18069270256
ARTIFACT_BYTES = 1226101509
ARTIFACT_SHA = "2c3deaecef14962a7e2b3dceb8088f6b2ef79f6be6a6306ffe2bc0b9d4fce502"
CORE_SHA = "e02fee1c013c58322e148e947716889a3e5629b2ca75861fc804ece4963de9d8"
SPEC_SHA = "c0cdd8de913883f3c850f9c75a72279a31196722f120eb1e4cebb93f5b819198"
DOWNLOADER_SHA = "904ed9a93afd0451d2ce4c894a4738cce52cabbc2d9759cbac70f492dd384fbb"
RUNTIME_BYTES = 560416578
RUNTIME_SHA = "52623f15a4f977229e2ee7c4fedd8725fa497917a99cd3ec2ba3a066f51b2d38"
MAX_MEMBER = 64 * 1024 * 1024
PAIR_BYTES = 322096207
MAX_TOTAL = 882512785
MAX_ARCHIVE_EXPANDED = ARTIFACT_BYTES
ORIGINAL_WORK_PREFIX = "/home/runner/work/_temp/"
MAIN_ROOT = "p196_native668_four_cell/lean"
PRIOR_ROOT = "p196_native668_original667_copy381/lean"
RUNTIME_SUFFIX = "p196_native668_original667_copy381/runtime/P196_Completion36_Runtime_51818078399.zip"
ORIGINAL_HEAD = "ddd225b4b951517e2519d4b0710b62365bce520e"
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
    spec = read_pinned_json(packet / "copy668_spec.json", SPEC_SHA)
    require(spec["schema"] == "p196-original668-selected382-byte-provider-spec/v1" and
            spec["status"] == "INACTIVE_METADATA_ONLY_NOT_EXECUTED", "Spec identity")
    for relative, pin in spec["input_pins"].items():
        member_name(relative)
        path = canonical_local(str(packet / relative))
        require(path.is_file() and path.stat().st_size == pin["bytes"] and
                file_sha(path) == pin["sha256"], "Pinned input differs: " + relative)
    core = read_pinned_json(packet / "core730.json", CORE_SHA)
    root_intake = read_pinned_json(packet / "root_authority/original668_root_intake.json",
        spec["input_pins"]["root_authority/original668_root_intake.json"]["sha256"])
    acceptance = read_pinned_json(packet / "original668_acceptance_projection.json",
        spec["input_pins"]["original668_acceptance_projection.json"]["sha256"])
    retained = read_pinned_json(packet / "retained_artifact_metadata.json",
        spec["input_pins"]["retained_artifact_metadata.json"]["sha256"])
    plan = read_pinned_json(packet / "original668_target_plan.json",
        spec["input_pins"]["original668_target_plan.json"]["sha256"])
    catalog = read_pinned_json(packet / "original668_provider_catalog.json",
        spec["input_pins"]["original668_provider_catalog.json"]["sha256"])
    current_catalog = read_pinned_json(packet / "current382_provider_catalog.json",
        spec["input_pins"]["current382_provider_catalog.json"]["sha256"])
    prior = read_pinned_json(packet / "prior_selected381_pairs.json",
        spec["input_pins"]["prior_selected381_pairs.json"]["sha256"])
    selected = read_pinned_json(packet / "selected382_pairs.json",
        spec["selected_manifest"]["sha256"])
    closure = read_pinned_json(packet / "accepted382_closure.json",
        spec["input_pins"]["accepted382_closure.json"]["sha256"])
    helper = packet / "historical_inventory_downloader.py"
    require(file_sha(helper) == DOWNLOADER_SHA, "Historical downloader differs")
    require(core["accepted_count"] == len(core["pairs"]) == 730 and
            spec["authority"]["accepted_count"] == 730 and
            spec["authority"]["core_sha256"] == CORE_SHA, "Authority cardinality")
    prior_core = read_pinned_json(packet / "history/core729.json",
        spec["input_pins"]["history/core729.json"]["sha256"])
    require(prior_core["accepted_count"] == len(prior_core["pairs"]) == 729 and
            core["pairs"][:729] == prior_core["pairs"],
            "All729 previously accepted tuples unchanged")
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
    root_scope = read_pinned_json(packet / "root_authority/ROOT669_FROZEN_SCOPE.json",
        spec["input_pins"]["root_authority/ROOT669_FROZEN_SCOPE.json"]["sha256"])
    record_packet = read_pinned_json(packet / "root_authority/ROOT_CURRENT_TARGET_RECORDS.json",
        spec["input_pins"]["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"]["sha256"])
    root_records = record_packet["targets"]
    identity_keys = ("bytes", "sha256", "git_blob")
    require(root_scope["schema"] == "p196-root-owned-native669-frozen-scope/v1" and
            root_scope["status"] == "INACTIVE_PREPARATION_AMENDED_SOURCE_SCOPE_QUALIFIED" and root_scope["owner"] == "Root" and
            root_scope["repository"] == "taco-jpg/p196-algorithm" and
            root_scope["frozen_base"] == publication["sha"] and
            root_scope["frozen_tree"] == publication["tree"]["sha"] and
            root_scope["historical_base_count"] == 725 and
            root_scope["current_core"] == spec["input_pins"]["core730.json"] and
            root_scope["branch"] == "ci/ffba-four-cell-native669-20261223" and
            root_scope["records"] == spec["input_pins"]["root_authority/ROOT_CURRENT_TARGET_RECORDS.json"] and
            root_scope["closure"] == spec["input_pins"]["accepted382_closure.json"] and
            root_scope["scope"] == {"targets": 10, "bodies": 120, "audits": 69, "source_bytes": 281108} and
            root_scope["activation_original_intake_calls"] == [0, 0, 0] and
            root_scope["activation_calls"] == root_scope["original_calls"] ==
            root_scope["intake_calls"] == root_scope["finalizer_calls"] ==
            root_scope["accepted_recompilation"] == 0 and root_scope["candidate_exists"] is False,
            "Exact Root-owned current scope preserves the frozen historical725 base")
    require(root_scope["constraints"] == {
                "accepted_compile_replay_calls": 0,
                "all120_mathematical_bodies_and69_audits_literal_to_reservation": True,
                "current730_joined_separately": True,
                "first_source_and_other4_sources_literal": True,
                "no_candidate_activation_before_complete_current_author_and_independent_gate": True,
                "no_reacquisition_of_closed_originals": True,
                "no_reexecution_of_closed_intakes": True,
                "prior381_selected_tuples_literal": True,
                "resource_limits_unchanged": True
            } and
            root_scope["original668"]["status"] == "CLOSED1/1/1" and
            root_scope["original668"]["strict_result"] ==
            spec["input_pins"]["root_authority/original668_root_intake.json"] and
            root_scope["original668"]["admission"] ==
            spec["input_pins"]["root_authority/original668_root_admission.json"] and
            root_scope["original668"]["custody"] ==
            spec["input_pins"]["root_authority/original668_root_custody.json"] and
            root_scope["original668"]["original_closure"] ==
            spec["input_pins"]["root_authority/original668_original_closure.json"] and
            (root_scope["original668"]["run"], root_scope["original668"]["job"],
             root_scope["original668"]["candidate"]) == (52338637729, 161875883813, ORIGINAL_HEAD) and
            root_scope["original668"]["artifact"] == retained,
            "Current730 is bound to the separate exact saved668 admission")
    require(set(root_scope["selected382"]) == set(identity_keys) and
            root_scope["selected382"] == spec["input_pins"]["selected382_pairs.json"],
            "Exact selected382 identity")
    require(set(root_scope["provider_catalog"]) == set(identity_keys) and
            root_scope["provider_catalog"] == spec["input_pins"]["current382_provider_catalog.json"] and
            root_scope["selected_pair_bytes"] == PAIR_BYTES and
            root_scope["runtime_zip_bytes"] == RUNTIME_BYTES and
            root_scope["combined_bytes"] == MAX_TOTAL and
            root_scope["opened_archive_member_bodies"] == 765 and
            root_scope["disk_floor_bytes"] == ARTIFACT_BYTES + MAX_TOTAL + 64 * BLOCK and
            root_scope["newest_archive"] == ARTIFACT_ID and
            root_scope["new_archive_layout_unobserved"] is True,
            "Root-authorized exact artifact, byte selection and disk envelope")
    require(record_packet["schema"] == "p196-native669-current-ten-target-records/v1" and
            record_packet["frozen_base"] == publication["sha"] and
            record_packet["core"] == spec["input_pins"]["core730.json"] and
            record_packet["recursive_closure"] == spec["input_pins"]["accepted382_closure.json"] and
            record_packet["counts"] == {"targets": 10, "theorem_bodies": 120,
                                        "public_audits": 69, "source_bytes": 281108} and
            [row["position"] for row in root_records] == list(range(1, 11)) and
            [row["module"] for row in root_records] == closure["target_modules"] ==
            [row["module"] for row in plan["targets"][1:]] and
            sum(row["source_bytes"] for row in root_records) == 281108 and
            sum(row["theorem_body_count"] for row in root_records) == 120 and
            sum(len(row["expected_audits"]) for row in root_records) == 69 and
            [{"module": row["module"], "source": {"bytes": row["source_bytes"],
                 "git_blob": row["source_git_blob"], "sha256": row["source_sha256"]},
              "direct_imports": row["direct_imports"], "source_match": True, "imports_match": True}
             for row in root_records] == closure["source_inputs"] and
            root_records[0]["source_git_blob"] == root_scope["repair"]["git_blob"] and
            record_packet["removed_completed_targets"] ==
            [row["module"] for row in root_intake["admitted"]] and
            record_packet["actions"] ==
            {"checker": 0, "compiler": 0, "intake": 0, "original": 0, "provider": 0, "ref": 0},
            "Exact current ten source contracts and full import closure")
    amendment = root_scope["source_amendment"]
    require(record_packet["source_metadata_amendment"] == closure["source_metadata_amendment"] and
            record_packet["source_metadata_amendment"]["accepted382_pairs_literal"] is True and
            record_packet["source_metadata_amendment"]["standard_import_union_literal"] is True and
            record_packet["source_metadata_amendment"]["author"] == amendment["author"] and
            record_packet["source_metadata_amendment"]["exact_delta"] == amendment["delta"] and
            record_packet["source_metadata_amendment"]["independent_peer"] == amendment["peer"] and
            record_packet["source_metadata_amendment"]["prior_reservation"] == amendment["prior_closure"] and
            amendment["positions"] == [2, 3, 5, 7, 8] and
            amendment["source_only_native_pending"] is True and
            amendment["prior_frozen_scope"] == {"bytes":5250,"sha256":"373bc8179ece14c8de9c61859d6f2eabf8619a5441ea9fbf7cb05b6df5fea7f8","git_blob":"db6973808df76a962e383a611f63010ee82dc99d"} and
            amendment["prior_records"] == {"bytes":31477,"sha256":"1d98929a36b9600a332c1a8978bbcd6f7a42cef7901d6b7d53bc2046b4e123ab","git_blob":"f0903dbd79d8001a6aefbae45d9402eb971e5c21"} and
            amendment["prior_closure"] == {"bytes":177781,"sha256":"53bd028dbed3994a98239a9dcfcf0ea307609c670d60a8484d884bed3867b9c2","git_blob":"6f8775ba2a44fecfaa87c5fbbf938f83823b155c"} and
            [[dep for dep in row["direct_imports"] if dep.startswith("P196.")] for row in root_records] ==
            [[dep for dep in row["direct_imports"] if dep.startswith("P196.")] for row in plan["targets"][1:]] and
            closure["standard_imports"] == ["Init", "Init.Data.List.Nat.TakeDrop", "Lean.PrivateName", "Std"] and
            closure["scope"] == record_packet["counts"] and
            root_scope["publication"]["commit"] == "cd4fa90b47fa50110b35b2269c52e95b9e01d19b" and
            root_scope["publication"]["binding"] ==
            spec["input_pins"]["root_authority/ROOT225_CURRENT_PUBLICATION.json"] and
            root_scope["publication"]["state"] ==
            spec["input_pins"]["root_authority/ROOT225_CURRENT_STATE.json"],
            "Five-source alias/import amendment retains accepted382 tuples and exact Root225 history")
    current_publication = read_pinned_json(packet / "root_authority/ROOT225_CURRENT_PUBLICATION.json",
        spec["input_pins"]["root_authority/ROOT225_CURRENT_PUBLICATION.json"]["sha256"])
    current_state = read_pinned_json(packet / "root_authority/ROOT225_CURRENT_STATE.json",
        spec["input_pins"]["root_authority/ROOT225_CURRENT_STATE.json"]["sha256"])
    require(current_publication["schema"] == "p196-root225-actual-publication-binding/v1" and
            current_publication["status"] == "ACTUAL_COMMIT_TREE_REF_FULL_READBACK_EXACT" and
            current_publication["accepted_count"] == current_state["accepted_count"] == 730 and
            current_publication["state"] == spec["input_pins"]["root_authority/ROOT225_CURRENT_STATE.json"] and
            current_publication["commit"]["sha"] == "cd4fa90b47fa50110b35b2269c52e95b9e01d19b" and
            current_publication["commit"]["tree"]["sha"] == "7ebf0536aec4e0ee62604b490d0ab3f1791be6c0" and
            [row["sha"] for row in current_publication["commit"]["parents"]] ==
            [current_state["parent_commit"]] == ["f1c078609a22182463469ae3408c6529c1483531"] and
            current_publication["actual_ref"]["object"]["sha"] == current_publication["commit"]["sha"] and
            current_publication["actual_ref"]["object"]["type"] == "commit" and
            current_publication["actual_ref"]["ref"] == current_publication["branch"] ==
            "refs/heads/" + current_state["branch"] and
            current_publication["all_leaves_exact"] is True and
            current_publication["native668_closed"] == [1, 1, 1] and
            current_publication["native669_actions"] == [0, 0, 0] and
            current_state["core"] == spec["input_pins"]["core730.json"] and
            current_state["admission"] == spec["input_pins"]["root_authority/original668_root_admission.json"] and
            current_state["native668"]["status"] == "CLOSED1_1_1_PREFIX1_ACCEPTED730" and
            current_state["native668"]["identities"]["intakeResult"] ==
            spec["input_pins"]["root_authority/original668_root_intake.json"] and
            current_state["next_native669"]["frozen_scope"] ==
            {"bytes":5250,"sha256":"373bc8179ece14c8de9c61859d6f2eabf8619a5441ea9fbf7cb05b6df5fea7f8","git_blob":"db6973808df76a962e383a611f63010ee82dc99d"},
            "Separate actual Root225 current730 publication preserves frozen Root212")
    current_walk = current_publication["tree_walk"]
    current_prefix = current_state["current_directory"]
    require(current_prefix == "research/checkpoints/ffba-left-tail-verified52/root225-native668-accepted730-sixsources-repair-20261223" and
            len(current_walk) == 4 and [row["path"] for row in current_walk] ==
            ["", "research", "research/checkpoints", "research/checkpoints/ffba-left-tail-verified52"] and
            current_walk[0]["new"]["sha"] == current_publication["commit"]["tree"]["sha"],
            "Complete actual Root225 ancestor path")
    current_allowed = ["research", "checkpoints", "ffba-left-tail-verified52",
                       "root225-native668-accepted730-sixsources-repair-20261223"]
    current_preserved = 0
    for offset, observation in enumerate(current_walk):
        before, after = observation["old"], observation["new"]
        allowed = current_allowed[offset]
        require(before["truncated"] is False and after["truncated"] is False and
                observation["old_tree"] == before["sha"] and observation["new_tree"] == after["sha"],
                "Complete Root225 actual ancestor observations")
        old_rows = {row["path"]: row for row in before["tree"]}
        new_rows = {row["path"]: row for row in after["tree"]}
        require(len(old_rows) == len(before["tree"]) and len(new_rows) == len(after["tree"]) and
                {path: (row["mode"], row["type"], row["sha"]) for path, row in old_rows.items() if path != allowed} ==
                {path: (row["mode"], row["type"], row["sha"]) for path, row in new_rows.items() if path != allowed} and
                new_rows[allowed]["mode"] == "040000" and new_rows[allowed]["type"] == "tree",
                "Root225 unchanged ancestor siblings")
        current_preserved += len([path for path in old_rows if path != allowed])
        if offset < 3:
            require(old_rows[allowed]["sha"] == current_walk[offset + 1]["old"]["sha"] and
                    new_rows[allowed]["sha"] == current_walk[offset + 1]["new"]["sha"],
                    "Root225 exact old/current Merkle path")
        else:
            require(allowed not in old_rows and
                    new_rows[allowed]["sha"] == current_publication["subtree"]["sha"],
                    "Exact added Root225 checkpoint subtree")
    current_subtree = current_publication["subtree"]
    require(current_preserved == current_publication["preserved_siblings"] == 876 and
            current_subtree["truncated"] is False and
            len({row["path"] for row in current_subtree["tree"]}) == len(current_subtree["tree"]),
            "Complete Root225 recursive subtree and sibling count")
    current_leaves = {row["path"]: row for row in current_subtree["tree"] if row["type"] == "blob"}
    require(len(current_leaves) == current_publication["leaf_count"] == 114 and
            all(row["mode"] == "100644" for row in current_leaves.values()),
            "All114 exact regular current publication leaves")
    for suffix, relative in (
            ("STATE.json", "root_authority/ROOT225_CURRENT_STATE.json"),
            ("native668/core730.json", "core730.json"),
            ("native668/admission.json", "root_authority/original668_root_admission.json"),
            ("native668/intake_result.json", "root_authority/original668_root_intake.json"),
            ("native668/custody.json", "root_authority/original668_root_custody.json"),
            ("native668/original_closure.json", "root_authority/original668_original_closure.json"),
            ("native668/original_intent.json", "root_authority/original668_intent.json"),
            ("native668/terminal_run.json", "root_authority/original668_run_metadata.json"),
            ("native668/terminal_job.json", "root_authority/original668_job_metadata.json"),
            ("native669/selected382_pairs.json", "selected382_pairs.json"),
            ("native669/provider_catalog.json", "current382_provider_catalog.json")):
        member_name(suffix)
        leaf, pin = current_leaves[suffix], spec["input_pins"][relative]
        require((leaf["sha"], leaf["size"]) == (pin["git_blob"], pin["bytes"]),
                "Published current730/669 metadata differs: " + suffix)
    historical_reservation = {"native669/frozen_scope.json":{"bytes":5250,"sha256":"373bc8179ece14c8de9c61859d6f2eabf8619a5441ea9fbf7cb05b6df5fea7f8","git_blob":"db6973808df76a962e383a611f63010ee82dc99d"},"native669/target_records.json":{"bytes":31477,"sha256":"1d98929a36b9600a332c1a8978bbcd6f7a42cef7901d6b7d53bc2046b4e123ab","git_blob":"f0903dbd79d8001a6aefbae45d9402eb971e5c21"},"native669/accepted382_closure.json":{"bytes":177781,"sha256":"53bd028dbed3994a98239a9dcfcf0ea307609c670d60a8484d884bed3867b9c2","git_blob":"6f8775ba2a44fecfaa87c5fbbf938f83823b155c"}}
    for suffix, pin in historical_reservation.items():
        leaf = current_leaves[suffix]
        require((leaf["sha"], leaf["size"]) == (pin["git_blob"], pin["bytes"]),
                "Exact Root225 historical Native669 reservation leaf: " + suffix)
    authority = {row["module"]: row for row in core["pairs"]}
    require(len(authority) == 730, "Duplicate authority module")
    expected_checks = read_pinned_json(packet / "root_authority/expected_intake_check_names.json",
        spec["input_pins"]["root_authority/expected_intake_check_names.json"]["sha256"])
    original_closure = read_pinned_json(packet / "root_authority/original668_original_closure.json",
        spec["input_pins"]["root_authority/original668_original_closure.json"]["sha256"])
    root_authority = root_intake["original"]
    original_run = read_pinned_json(packet / "root_authority/original668_run_metadata.json",
        spec["input_pins"]["root_authority/original668_run_metadata.json"]["sha256"])
    require(root_intake["schema"] == "p196-root-native668-strict-original-intake/v1" and
            root_intake["status"] == "PASS_VERIFIED_PREFIX_ONLY_ACCEPTED" and
            root_intake["checks_count"] == root_intake["passed"] == 147 and
            root_intake["failed"] == [] and
            [row["name"] for row in root_intake["checks"]] == expected_checks and
            len(expected_checks) == len(set(expected_checks)) == 147 and
            all(row["pass"] is True for row in root_intake["checks"]) and
            (root_intake["accepted_before"], root_intake["accepted_after"]) == (729, 730) and
            len(root_intake["admitted"]) == 1 and
            [row["ordinal"] for row in root_intake["admitted"]] == [730] and
            core["previous_accepted_count"] == 729 and
            core["previous_core_sha256"] == spec["input_pins"]["history/core729.json"]["sha256"] and
            core["root_original_intake_sha256"] ==
            spec["input_pins"]["root_authority/original668_root_intake.json"]["sha256"] and
            core["new_original_batch_complete"] is False and
            core["new_original_success_prefix_count"] == 1 and
            core["new_original_run_id"] == 52338637729 and
            root_intake["completed_observed"] == 1 and root_intake["attempts_observed"] == 2 and
            root_intake["first_failure"]["position"] == 2 and
            root_intake["first_failure"]["accepted"] is False and
            [row["position"] for row in root_intake["unattempted"]] == list(range(3, 12)) and
            root_authority["endpoint_calls"] == 1 and root_authority["endpoint_closed_forever"] is True and
            root_authority["candidate"] == ORIGINAL_HEAD and
            (root_authority["run"], root_authority["job"], root_authority["attempt"]) ==
            (52338637729, 161875883813, 1) and
            (original_run["id"], original_run["run_attempt"], original_run["head_sha"],
             original_run["head_branch"], original_run["status"], original_run["conclusion"]) ==
            (52338637729, 1, ORIGINAL_HEAD,
             "ci/ffba-four-cell-native668-20261223", "completed", "failure"),
            "Exact saved668 one-success prefix and current730 authority")
    root_admission = read_pinned_json(packet / "root_authority/original668_root_admission.json",
        spec["input_pins"]["root_authority/original668_root_admission.json"]["sha256"])
    input_transport = read_pinned_json(packet / "root_authority/original668_intake_input_transport.json",
        spec["input_pins"]["root_authority/original668_intake_input_transport.json"]["sha256"])
    require(root_admission["schema"] == "p196-native668-prefix1-root-admission/v1" and
            root_admission["status"] == "LEAN_VERIFIED_EXACT_PREFIX1_APPEND_ONLY" and
            root_admission["accepted_before"] == spec["input_pins"]["history/core729.json"] and
            root_admission["accepted_after"] == spec["input_pins"]["core730.json"] and
            root_admission["added_modules"] == root_intake["admitted"] and
            root_admission["counts"] == {"activation": 1, "original": 1, "intake": 1} and
            root_admission["closed_forever"] is True and
            root_admission["intake"]["result"] ==
            spec["input_pins"]["root_authority/original668_root_intake.json"] and
            root_admission["intake"]["input"] == input_transport["input"] and
            input_transport["method"] == "ONE_ACTUAL_COMPLETE_BLOB_FULL_READBACK" and
            root_admission["intake"]["checks"] == root_admission["intake"]["passed"] == 147 and
            root_admission["intake"]["failed"] == 0 and
            root_admission["first_failure"] == root_intake["first_failure"] and
            root_admission["unattempted"] == root_intake["unattempted"] and
            root_admission["all729_prior_pairs_and_imports_literal"] is True and
            root_admission["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"] and
            root_admission["theorem_bodies"] == 21 and root_admission["public_audits"] == 11 and
            root_admission["original"]["closure"] ==
            spec["input_pins"]["root_authority/original668_original_closure.json"] and
            root_admission["original"]["custody"] ==
            spec["input_pins"]["root_authority/original668_root_custody.json"] and
            root_admission["original"]["intent"] ==
            spec["input_pins"]["root_authority/original668_intent.json"] and
            root_admission["original"]["raw"] == root_intake["original"]["raw"] and
            root_admission["original"]["decoded"] == root_intake["original"]["log"] and
            (root_admission["original"]["run_id"], root_admission["original"]["job_id"],
             root_admission["original"]["attempt"], root_admission["original"]["candidate"]) ==
            (52338637729, 161875883813, 1, ORIGINAL_HEAD) and
            root_admission["original"]["artifact"] == root_intake["artifact"] and
            all(root_admission[key] == "UNRESOLVED" for key in
                ("P196", "unrestricted_First228", "original196_entry", "physical_realization")) and
            all(root_intake[key] == "UNRESOLVED" for key in
                ("P196", "unrestricted_First228", "original196_entry")),
            "Complete Root730 admission binds the exact saved strict147 result")
    custody = read_pinned_json(packet / "root_authority/original668_root_custody.json",
        spec["input_pins"]["root_authority/original668_root_custody.json"]["sha256"])
    require(original_closure["schema"] == "p196-native668-root-single-original-closure/v1" and
            original_closure["owner"] == "root" and
            original_closure["run_id"] == 52338637729 and
            original_closure["job_id"] == 161875883813 and
            original_closure["candidate"] == ORIGINAL_HEAD and
            original_closure["request"] ==
            {"repo_full_name": "taco-jpg/p196-algorithm", "job_id": 161875883813} and
            original_closure["endpoint_calls"] == 1 and
            original_closure["closed_forever"] is True and
            original_closure["status"] == "CLOSED_SINGLE_ORIGINAL_NEVER_REACQUIRE" and
            original_closure["intake_calls"] == 0 and
            original_closure["raw_full_readback"] is True and
            original_closure["decoded_full_readback"] is True and
            root_intake["raw_log_payload_paths"] == ["raw.structuredContent.content"],
            "Permanent original668 closure retains its exact pre-intake snapshot")
    require(custody["schema"] == "p196-root-native668-intake-custody-contract/v1" and
            custody["status"] == "CLOSED_SINGLE_ORIGINAL_READY_FOR_INTAKE" and
            custody["owner"] == "root" and
            (custody["run_id"], custody["job_id"], custody["attempt"], custody["candidate"]) ==
            (52338637729, 161875883813, 1, ORIGINAL_HEAD) and
            custody["original"]["endpoint_calls"] == 1 and
            custody["original"]["closed_forever"] is True and
            custody["original"]["intent_persisted_before_call"] is True and
            custody["activation"]["unique_ref_creations"] == 1 and
            custody["activation"]["intent_persisted_before_ref"] is True and
            custody["activation"]["ref_observed_head"] == ORIGINAL_HEAD and
            custody["activation"]["gate_status"] == "PASS" and
            all(value is True for value in custody["readbacks"].values()) and
            custody["evidence"]["acquisition_closure"] ==
            spec["input_pins"]["root_authority/original668_original_closure.json"] and
            custody["evidence"]["acquisition_intent"] ==
            spec["input_pins"]["root_authority/original668_intent.json"] and
            custody["evidence"]["run_metadata"] ==
            spec["input_pins"]["root_authority/original668_run_metadata.json"] and
            custody["evidence"]["artifact_metadata"] ==
            spec["input_pins"]["retained_artifact_metadata.json"] and
            custody["evidence"]["job_metadata"] ==
            spec["input_pins"]["root_authority/original668_job_metadata.json"] and
            custody["evidence"]["activation_gate"] ==
            spec["input_pins"]["root_authority/original668_activation_gate.json"] and
            custody["evidence"]["activation_intent"] ==
            spec["input_pins"]["root_authority/original668_activation_intent.json"] and
            custody["plan_identity"] == spec["input_pins"]["original668_target_plan.json"] and
            root_intake["custody_contract"] ==
            spec["input_pins"]["root_authority/original668_root_custody.json"],
            "Actual Root custody preserves once-only acquisition and activation evidence")
    batch = read_pinned_json(packet / "root_authority/original668_batch_projection.json",
        spec["input_pins"]["root_authority/original668_batch_projection.json"]["sha256"])
    require(batch["schema"] == "p196-native668-ordered-target-original/v1" and
            batch["status"] == "FAILED_OR_INCOMPLETE_BATCH_PREFIX_EVIDENCE_RETAINED" and
            batch["accepted_catalog_unchanged"] == 729 and
            batch["selected_accepted_pairs"] == batch["provider_union_pairs"] == 381 and
            batch["all381_and11_sources_tools_and_verified_prefix_unchanged"] is True and
            batch["all381_provider_pairs_runtime_zip_and_receipts_unchanged"] is True and
            batch["automatic_catalog_append"] is False and
            batch["builder_call_attempts"] == 2 and batch["active_target"]["position"] == 2 and
            core["new_original_batch_receipt_scope"] ==
            "EXACT_FIRST1_OF11_TARGETS_COMPILE_KERNEL_REPLAY_AND11_PUBLIC_AXIOM_AUDITS_PASSED;TARGET2_FAILED;9_UNATTEMPTED" and
            core["new_original_batch_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original668_root_intake.json"]["sha256"] and
            core["new_original_console_projection_sha256"] ==
            spec["input_pins"]["root_authority/original668_batch_projection.json"]["sha256"] and
            core["new_original_console_projection_encoding"] ==
            "EXACT_JSON_CONSOLE_SUBSTRING_PLUS_NEWLINE" and
            core["new_original_result_declared_sha256"] == batch["original_result_sha256"] and
            batch["core_sha256"] == spec["input_pins"]["history/core729.json"]["sha256"],
            "Exact original668 complete batch and distinct intake/projection digests")
    require(acceptance["schema"] == "p196-original668-accepted730-provider-metadata-projection/v1" and
            acceptance["root_intake"] ==
            spec["input_pins"]["root_authority/original668_root_intake.json"] and
            acceptance["root_admission"] ==
            spec["input_pins"]["root_authority/original668_root_admission.json"],
            "Projection binds the complete strict intake and Root admission")
    require(acceptance["status"] == "ACCEPTED_EXACT_ONE_ORIGINAL_SUCCESS_PREFIX" and
            acceptance["previous_accepted_count"] == 729 and
            acceptance["accepted_count"] == 730 and
            acceptance["accepted_ordinals"] == [730] and
            acceptance["whole_batch_passed"] is False and
            acceptance["whole_batch_acceptance"] is False, "Preserved exact one-target success-prefix acceptance")
    require((acceptance["run"], acceptance["job"], acceptance["attempt"],
             acceptance["original_candidate"]) ==
            (52338637729, 161875883813, 1, ORIGINAL_HEAD), "Original run/job/head/attempt")
    require(acceptance["new_pairs"] == core["pairs"][729:730] and
            acceptance["accepted_prefix_unchanged"] is True and
            acceptance["original_endpoint_state"] == "CLOSED_AFTER_ONE_ACQUISITION" and
            root_authority["endpoint_closed_forever"] is True,
            "Exact appended tuples and closed original")
    artifact = retained
    require(artifact == acceptance["original_artifact"] == root_intake["artifact"],
            "Accepted artifact metadata differs")
    require(original_closure["raw"] == custody["original"]["raw_identity"] ==
            root_authority["raw"] and
            original_closure["decoded"] == custody["original"]["decoded_identity"] ==
            root_authority["log"] and
            original_closure["intent"] ==
            spec["input_pins"]["root_authority/original668_intent.json"] and
            root_authority["intent"] ==
            spec["input_pins"]["root_authority/original668_intent.json"] and
            root_intake["console_projection_is_not_artifact_result"] is True and
            root_intake["declared_artifact_result_sha256"] == batch["original_result_sha256"] and
            (custody["artifact_id"], custody["artifact_bytes"], custody["artifact_sha256"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, ARTIFACT_SHA),
            "Saved668 custody and distinct projection/artifact-result identities")
    require((artifact["id"], artifact["size_in_bytes"], artifact["digest"]) ==
            (ARTIFACT_ID, ARTIFACT_BYTES, "sha256:" + ARTIFACT_SHA), "Artifact identity")
    require(spec["artifact"] == {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
            "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
            "Spec artifact identity")
    require(artifact["workflow_run"]["id"] == 52338637729 and
            artifact["workflow_run"]["head_sha"] == ORIGINAL_HEAD, "Artifact run/head")
    require(plan["accepted_catalog_unchanged"] == 729 and len(plan["targets"]) == 11 and
            sum(len(t["expected_audits"]) for t in plan["targets"]) == 80 and
            batch["plan_sha256"] ==
            spec["input_pins"]["original668_target_plan.json"]["sha256"] and
            batch["provider_catalog_sha256"] ==
            spec["input_pins"]["original668_provider_catalog.json"]["sha256"] and
            batch["closure_sha256"] == plan["authority"]["closure_sha256"],
            "Original11 plan, catalog and closure scope")
    require(plan["paths"]["new_target_work_child"] == "p196_native668_four_cell" and
            plan["paths"]["provider_work_children"] == {
                "original667": "p196_native668_original667_copy381"} and
            plan["paths"]["accepted_staging"] == "lean" and
            MAIN_ROOT == plan["paths"]["new_target_work_child"] + "/lean" and
            PRIOR_ROOT == plan["paths"]["provider_work_children"]["original667"] + "/lean",
            "Original retained provider-copy and new-target roots")
    workflow = (packet / "evidence/original_workflow.yml.txt").read_text(encoding="utf-8")
    for root in ("p196_native668_four_cell", "p196_native668_original667_copy381"):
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
            '        require(actual_staged == expected_staged and len(actual_staged) == 762,\n'):
        require(harness.count(fragment) == 1, "Exact executed381 staging path differs")
    require(catalog["union_pairs"] == catalog["selected_pairs"] == 381 and
            catalog["excluded_superset_modules"] == [] and
            catalog["current_tuple_authority"] == 729 and
            set(catalog["providers"]) == {"original667"} and
            len(catalog["providers"]["original667"]) == 381,
            "Exact original668 one-provider prior-input catalog")
    require(plan["provider_catalog"]["sha256"] ==
            spec["input_pins"]["original668_provider_catalog.json"]["sha256"] and
            plan["provider_catalog"]["pairs"] == plan["provider_catalog"]["selected_pairs"] == 381 and
            plan["provider_catalog"]["selected_bytes"] == 320977372 and
            plan["provider_catalog"]["provider_ids"] == ["original667"],
            "Executed selected381 plan binding")
    require(len(prior) == 381 and prior ==
            sorted(catalog["providers"]["original667"], key=lambda row: row["ordinal"]) and
            sum(row[k]["bytes"] for row in prior for k in ("source", "object")) == 320977372,
            "Unchanged prior381 metadata")
    prior_by_module = {row["module"]: row for row in prior}
    require(len(prior_by_module) == 381, "Duplicate prior module")
    originals = acceptance["successful_targets"]
    require(len(originals) == len(root_intake["admitted"]) == 1,
            "Published one admitted original tuple")
    for offset, admitted_root in enumerate(root_intake["admitted"]):
        require(admitted_root["ordinal"] == 730 + offset and
                {key: admitted_root[key] for key in
                 ("module", "imports", "source_sha256", "object_sha256")} ==
                core["pairs"][729 + offset] and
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
                spec["input_pins"]["root_authority/original668_success" +
                                  str(offset + 1) + "_builder_receipt.json"]["sha256"] ==
                admitted_root["original_builder_receipt"]["sha256"],
                "Published admitted tuples, flat source fields and exact original receipt")
    require(originals == batch["completed_targets"] and len(originals) == 1 and
            [row["position"] for row in originals] == [1] and
            [row["module"] for row in originals] ==
            [row["module"] for row in plan["targets"][:1]] ==
            [row["module"] for row in core["pairs"][729:730]] and
            [row["ordinal"] for row in acceptance["accepted_success_summaries"]] == [730],
            "Exact completed success prefix")
    admitted_metadata = read_pinned_json(
        packet / "root_authority/original668_accepted_prefix_metadata.json",
        spec["input_pins"]["root_authority/original668_accepted_prefix_metadata.json"]["sha256"])
    require(admitted_metadata == originals, "Exact admitted one-target metadata")
    for offset, original in enumerate(originals):
        receipt_relative = "root_authority/original668_success" + str(offset + 1) + "_builder_receipt.json"
        original_receipt = read_pinned_json(packet / receipt_relative,
            spec["input_pins"][receipt_relative]["sha256"])
        require(original_receipt == original["original_builder_result"] and
                spec["input_pins"][receipt_relative]["sha256"] ==
                original["original_builder_receipt"]["sha256"],
                "Exact original builder receipt bytes")
    for offset, admitted in enumerate(originals):
        summary = acceptance["accepted_success_summaries"][offset]
        original_plan = plan["targets"][offset]
        require(admitted["accepted_catalog_unchanged"] == 729 and
                admitted["selected_accepted_pairs"] == 381 and
                admitted["accepted_inputs_sources_tools_predecessors_unchanged"] is True and
                admitted["automatic_retry"] is False and
                admitted["source_sha256"] == original_plan["source_sha256"] and
                admitted["expected_audits"] == original_plan["expected_audits"] and
                admitted["new_job"] == {
                    "GITHUB_RUN_ID": "52338637729", "GITHUB_RUN_ATTEMPT": "1",
                    "GITHUB_SHA": ORIGINAL_HEAD,
                    "GITHUB_REF_NAME": "ci/ffba-four-cell-native668-20261223"} and
                (summary["ordinal"], summary["module"], summary["source_bytes"],
                 summary["source_sha256"], summary["object_bytes"], summary["object_sha256"]) ==
                (730 + offset, admitted["module"], original_plan["source_bytes"],
                 admitted["source_sha256"], admitted["object_bytes"], admitted["object_sha256"]) and
                summary["audits"] == admitted["expected_audits"] and
                summary["original_builder_receipt"] == admitted["original_builder_receipt"],
                "Root-admitted exact tuples, sizes and unchanged staged381 inputs")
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
            len(originals) == 1 and len(plan["targets"]) == 11 and
            len(acceptance["unattempted_targets"]) == 9,
            "Only the completed first target is admitted; target2 failed and9 remain unattempted")
    failed_receipt = read_pinned_json(packet / "root_authority/original668_failed2_builder_receipt.json",
        spec["input_pins"]["root_authority/original668_failed2_builder_receipt.json"]["sha256"])
    require(failed_receipt == failed["original_builder_result"] and
            failed_receipt["passed"] is False and
            spec["input_pins"]["root_authority/original668_failed2_builder_receipt.json"]["sha256"] ==
            failed["original_builder_receipt"]["sha256"] and failed["module"] not in new_targets,
            "Exact failed original receipt is retained without selecting its object")
    require(len(selected) == spec["selected_pairs"] == 382 and
            spec["selected_source_object_members"] == 764 and
            spec["selected_pair_bytes"] == PAIR_BYTES and
            spec["selected_total_bytes"] == MAX_TOTAL and
            spec["opened_member_body_limit"] == 765, "Fixed selection cardinality")
    require(closure["schema"] == "p196-native669-accepted382-recursive-closure/v1" and
            closure["status"] == "EXACT_CURRENT_TEN_TARGET_SOURCE_IMPORT_CLOSURE" and
            closure["current_authority"] ==
            {"accepted_count": 730, **spec["input_pins"]["core730.json"]} and
            closure["maximum_ordinal"] == 730 and
            closure["accepted_pairs"] == len(closure["pairs"]) == 382 and
            [{key: row[key] for key in
              ("ordinal", "module", "imports", "source_sha256", "object_sha256")}
             for row in selected] == sorted(closure["pairs"], key=lambda row: row["ordinal"]) and
            len({row["ordinal"] for row in closure["pairs"]}) == 382 and
            len({row["module"] for row in closure["pairs"]}) == 382,
            "Exact current382 closure with explicit ordinal-order adapter")
    require(current_catalog["schema"] == "p196-native669-exact382-provider-catalog/v1" and
            current_catalog["current_tuple_authority"] == 730 and
            current_catalog["historical_provider_authorities"] == {"original668": 730} and
            current_catalog["selected_pairs"] == current_catalog["union_pairs"] == 382 and
            current_catalog["excluded_superset_modules"] == [] and
            current_catalog["providers"] == {"original668": selected},
            "Exact supplied382 current-provider catalog")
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
        require(isinstance(ordinal, int) and previous < ordinal <= 730 and
                module not in selected_modules and
                core["pairs"][ordinal - 1]["module"] == module, "Selected order/module")
        previous = ordinal
        selected_modules.add(module)
        for key in ("module", "imports", "source_sha256", "object_sha256"):
            require(row[key] == authority[module][key], "Current accepted tuple differs")
        row_root = MAIN_ROOT if module in new_targets else PRIOR_ROOT
        if module in new_targets:
            origin, original_plan = new_targets[module], original_plans[module]
            provenance = "ORIGINAL668_ACCEPTED_SELECTED_PREFIX"
            require(ordinal == 729 + origin["position"] and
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
            require(module in prior_by_module and ordinal <= 729, "Unknown prior input")
            origin = prior_by_module[module]
            provenance = "ORIGINAL668_SELECTED381_PROVIDER_COPY_INPUT"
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
        "ORIGINAL668_SELECTED381_PROVIDER_COPY_INPUT": 381,
        "ORIGINAL668_ACCEPTED_SELECTED_PREFIX": 1}, "Selected provenance counts")
    selected_new_modules = {row["module"] for row in core["pairs"][729:730]}
    tuple_keys = ("ordinal", "module", "imports", "source_sha256", "object_sha256")
    require(spec["original"]["selected_success_ordinals"] ==
            acceptance["selected_new_ordinals"] == [730] and
            spec["original"]["unselected_accepted_ordinals"] ==
            acceptance["unselected_admitted_ordinals"] == [] and
            spec["original"]["excluded_prior_input_ordinals"] ==
            acceptance["excluded_prior_input_ordinals"] == [] and
            spec["original"]["failed_target_position"] == 2 and
            spec["original"]["unattempted_target_count"] == 9 and
            acceptance["selected_prior_input_count"] == 381 and
            selected_new_modules == set(new_targets) and
            selected_modules == set(prior_by_module) | selected_new_modules and
            failed["module"] not in selected_modules and
            all(row["module"] not in selected_modules for row in acceptance["unattempted_targets"]) and
            closure["prior381_difference"] == {
                "previous_count": 381, "unchanged_previous_pairs": 381,
                "added_ordinals": [730], "removed_ordinals": [],
                "all_old_ordered_tuples_literal": True} and
            [{key: row[key] for key in tuple_keys} for row in selected if row["ordinal"] <= 729] ==
            [{key: row[key] for key in tuple_keys} for row in prior] and
            total == PAIR_BYTES,
            "Exact382 closure retains every prior381 tuple and appends only accepted730")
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
    require([row["id"] for row in plan["providers"]] == ["original667"] and
            original_runtime["relative"] == runtime["relative"] and
            original_runtime["bytes"] == RUNTIME_BYTES and
            original_runtime["sha256"] == RUNTIME_SHA and
            runtime["archive_suffix"] ==
            plan["paths"]["provider_work_children"]["original667"] + "/" +
            original_runtime["relative"],
            "Original sole-provider runtime output")
    saved_provider = read_pinned_json(packet / "root_authority/original668_provider_projection.json",
        spec["input_pins"]["root_authority/original668_provider_projection.json"]["sha256"])
    for key, expected in plan["providers"][0]["receipt_expected"].items():
        require(type(saved_provider.get(key)) is type(expected) and
                saved_provider[key] == expected,
                "Published original668 saved provider receipt field differs: " + key)
    for key in plan["providers"][0]["zero_counters"]:
        require(type(saved_provider.get(key)) is int and saved_provider[key] == 0,
                "Published original668 saved provider executed a forbidden action")
    require(saved_provider["new_job"] == originals[0]["new_job"],
            "Published original668 saved provider job differs")
    receipt_reconstruction = read_pinned_json(
        packet / "root_authority/original668_receipt_reconstruction.json",
        spec["input_pins"]["root_authority/original668_receipt_reconstruction.json"]["sha256"])
    require(receipt_reconstruction["schema"] ==
            "p196-native668-exact-original-receipt-reconstruction/v1" and
            receipt_reconstruction["status"] ==
            "EXACT_ALL_TWO_ORIGINAL_BUILDER_RECEIPT_SHA256_MATCHED" and
            receipt_reconstruction["source"] == root_authority["log"] and
            receipt_reconstruction["console_projection"] ==
            spec["input_pins"]["root_authority/original668_batch_projection.json"] and
            receipt_reconstruction["artifact_result_declared_sha256"] == batch["original_result_sha256"] and
            receipt_reconstruction["console_projection_is_not_artifact_result"] is True and
            receipt_reconstruction["intake_not_reexecuted"] is True and
            receipt_reconstruction["original_not_reacquired"] is True and
            receipt_reconstruction["receipts"] ==
            [{"name": name, **spec["input_pins"][relative]}
             for name, relative in (
                 ("provider", "root_authority/original668_provider_projection.json"),
                 ("passed1", "root_authority/original668_success1_builder_receipt.json"),
                 ("failed", "root_authority/original668_failed2_builder_receipt.json"))],
            "All complete saved receipt byte identities are pinned without reserialization")
    provider_console = read_pinned_json(packet / "root_authority/original668_provider_console.json",
        spec["input_pins"]["root_authority/original668_provider_console.json"]["sha256"])
    require(provider_console == saved_provider,
            "Literal saved provider console joins the exact separately pinned receipt bytes")
    saved_runtime = read_pinned_json(packet / "root_authority/original668_runtime_projection.json",
        spec["input_pins"]["root_authority/original668_runtime_projection.json"]["sha256"])
    require(saved_runtime["status"] == "PASS_EXISTING_RUNTIME_RESTORED_WITHOUT_TOOL_EXECUTION" and
            saved_runtime["runtime_archive_path"] == runtime["original_absolute_path"] and
            saved_runtime["zip_bytes"] == RUNTIME_BYTES and
            saved_runtime["zip_sha256"] == RUNTIME_SHA and
            saved_runtime["provider_receipt_sha256"] ==
            spec["input_pins"]["root_authority/original668_provider_projection.json"]["sha256"] and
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
    require(receipt["opened_archive_member_bodies"] <= 765, "Selected body-open cap")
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


def copy668(packet, work):
    receipt = {
        "schema": "p196-original668-selected382-byte-copy-receipt/v1",
        "status": "IN_PROGRESS", "provider_authority_count": 730,
        "artifact_id": ARTIFACT_ID, "artifact_run_id": 52338637729,
        "artifact_head": ORIGINAL_HEAD, "expected_zip_sha256": ARTIFACT_SHA,
        "expected_zip_bytes": ARTIFACT_BYTES, "core730_sha256": CORE_SHA,
        "copy_spec_sha256": SPEC_SHA, "historical_downloader_sha256": DOWNLOADER_SHA,
        "compiler_calls": 0, "checker_calls": 0, "installer_calls": 0,
        "runtime_builds": 0, "old_intake_calls": 0, "acceptance_assessments": 0,
        "accepted_replays": 0, "original_evidence_mutations": 0, "original_log_reads": 0,
        "download_attempts": 0, "copied_pairs": 0, "selected_bytes": 0,
        "selected_pair_bytes": 0, "opened_archive_member_bodies": 0,
        "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
        "original668_gate_or_intake_reexecuted": False,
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
        download = work / "P196_Original668_52338637729.zip"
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
            require(len(resolved) == 765, "Resolved selected-member count")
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
        require(len(copied) == 382 and receipt["selected_pair_bytes"] == PAIR_BYTES and
                receipt["selected_bytes"] == MAX_TOTAL and
                receipt["opened_archive_member_bodies"] == 765,
                "Incomplete fixed retained-byte selection")
        require(file_sha(download) == ARTIFACT_SHA, "Copied whole ZIP changed")
        manifest = encoded(copied)
        (work / "selected382_members.json").write_bytes(manifest)
        receipt.update({
            "status": "PASS_BYTE_COPY_ORIGINAL668_SELECTED382_AND_RUNTIME_ONLY",
            "selected382_manifest_sha256": sha(manifest),
            "copied_source_files": 382, "copied_object_files": 382,
            "copied_runtime_archives": 1, "ready_for_new_proof_gate": False,
            "prior_authority_reused_without_reassessment": True,
        })
    except BaseException as error:
        receipt.update({"status": "FAILED_COPY_PARTIAL_EVIDENCE_RETAINED",
                        "error": safe_error(error)})
        (work / "selected382_members.partial.json").write_bytes(encoded(copied))
        return_code = 2
    else:
        return_code = 0
    finally:
        (work / "copy668_receipt.json").write_bytes(encoded(receipt))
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
    return copy668(packet, work)


if __name__ == "__main__":
    raise SystemExit(main())
