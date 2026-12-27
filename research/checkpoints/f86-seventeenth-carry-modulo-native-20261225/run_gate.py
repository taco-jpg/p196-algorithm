#!/usr/bin/env python3
"""Disabled carry-modulo Seventeenth source; exact57 accepted inputs restore-only, genuine current controls required."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import signal
import stat
import subprocess
import sys
import time
import zipfile

sys.dont_write_bytecode = True
SCHEMA = 'p196-r64-seventeenth-carry-modulo-native-v1'
TASK = 'p196-r64-seventeenth-carry-modulo-native-57-1-1'
BRANCH = 'research/f86-seventeenth-carry-modulo-native-20261225'
SCOPE = {'accepted_inputs': 57, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original56/run_gate.py', 'original56/original54/run_gate.py', 'original56/original54/original51/run_gate.py', 'original56/original54/original51/original50/run_gate.py')
EXACT_TARGETS = [['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport', 'd0b51b8d23792633c11ec4b13db817077148dd80226820063362449193b46432', 'b283b183f3dbb8ebf2b92767abefdc319a088e43aea74ab8561a6915eeacb404']]
EXACT_ENDPOINTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support'}
EXACT_TARGET_IMPORTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport']}
EXACT_SIGNATURES = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': {'explicit_arguments': 17, 'proof_premises': 14, 'conclusion_implications': 5, 'explicit_argument_names': ['t', 'ht', 'd', 'L', 'hcan', 'hL', 'hcU', 'hcT', 'hcR', 'hQ', 'hg', 'h0', 'h1', 'h2', 'hpal', 'hQone', 'hUthree'], 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support'], 'audit_print_names': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support']}}
CURRENT_SOURCE_REVIEW_COMPLETE = True
EXACT_SOURCE_AUTHORITIES = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': {'review_commit': '30a1d99751404a01025899c312c38175ee17373d', 'candidate_commit': 'a7df426dae7cec5c0927c61b0e06ada2658e9935', 'file': 'carry_source_review/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 38489, 'sha256': 'cc7007bece815c8e0fcc2d56753e7195638d64b8580490cc53b9ccfa63834bff', 'git_blob_sha1': '044153152d31aff3b41ef17fc029fddbdfece155', 'mode': '100644', 'bindings_file': 'carry_source_review/INDEPENDENT_BINDINGS.json', 'bindings_bytes': 42993, 'bindings_sha256': 'c1a9fe150178cb80f3b5234717367646d7fadb6737cdae976000a8eb5f2453bc', 'bindings_git_blob_sha1': '2b8300115f951df0989ac53ebc1872c5c940d331', 'exact_source_scope': {'new_modules': 1, 'endpoints': 1}, 'source_file': 'carry_source/OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt', 'audit_file': 'carry_source/FullTypeAudit.lean.txt', 'public_telescope_schema': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'public_telescope_kind': 'string', 'review_import_fields': {}, 'review_source': {'file': 'OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt', 'bytes': 68755, 'sha256': 'd0b51b8d23792633c11ec4b13db817077148dd80226820063362449193b46432', 'git_blob_sha1': 'ae448bc2a23872c5f51078b208a9d03458ed6b7c', 'mode': '100644'}, 'review_audit': {'file': 'FullTypeAudit.lean.txt', 'bytes': 10750, 'sha256': 'b283b183f3dbb8ebf2b92767abefdc319a088e43aea74ab8561a6915eeacb404', 'git_blob_sha1': 'f8180d8d5638dd23c02496787f2bea5bd014a0df', 'mode': '100644'}, 'check_count': 278}}
ADMISSION_COMMIT = '92a91a0a44cc529becde2a4264195cfdf4ea61db'
ACCEPTED_PREFIX = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport'


def need(ok, message):
    if not ok:
        raise RuntimeError(message)


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def regular(path):
    return path.is_file() and not path.is_symlink() and path.resolve(strict=True) == path


def unique_object(pairs):
    out = {}
    for key, value in pairs:
        need(key not in out, "Duplicate JSON key: " + key)
        out[key] = value
    return out


def read_json(path):
    return json.loads(path.read_bytes(), object_pairs_hook=unique_object)


def relative(name):
    need(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
         "Invalid relative path")
    path = Path(name)
    need(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
         "Unsafe or noncanonical relative path")
    return path


def load_helper(packet, name):
    spec = importlib.util.spec_from_file_location("r64_ten_ninth_upper_repair_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def validate_reviewed_original56(packet, pins, helper, restore):
    """Authenticate the failed two-target packet; reuse its accepted-input DATA validator only."""
    prior = packet / "original56"
    prior_pins = read_json(prior / "gate_pins.json")
    prior_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    need(regular(prior / "gate_pins.json")
         and digest(prior / "gate_pins.json") == "8ffba23d90687b311c6ef2f8695b5d63687eb8d4c69250748267dcc45cf12ce7"
         and digest(prior / "run_gate.py") == "b7b1df19bbe7998e9ff3703822943f6ca19b446575abb782f4c9d57e8672a25b"
         and prior_pins["schema"] == "p196-r64-fourteen-three-fifteenth-seventeenth-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":56,"new_modules":2,"new_endpoints":2,"native_stages":6}
         and prior_pins["limits"] == LIMITS and prior_pins["runtime"] == pins["runtime"],
         "Exact actual56 bootstrap, original resources or runtime differs")
    need(digest(prior / "INDEPENDENT_CONTROL_REVIEW.json") == "d3092cf33b20f4ec4c0701c3cd7d4147b1c7c3efeb615836ac97ab86a5a250f5"
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["candidate"]["commit"] == "0068b11efcc18411b5d5deb28f9e1ac8768a1d1e"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and prior_review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED56_HANDOFF.json"]
         and prior_review["native_acceptance"] is False,
         "Genuine prior56 inactive control authority differs")
    preservation = read_json(packet / "BASELINE56_PRESERVATION.json")
    rows = preservation["rows"]
    need(preservation["head"] == "b496fe94715f2c634f7a104bd5d25d176bedacca"
         and preservation["packet_tree"] == "e694a9ca9a2a14988834b67282f8b28526b5eadd"
         and preservation["mapping_prefix"] == "original56/"
         and len(rows) == preservation["file_count"] == 2813
         and len({r["path"] for r in rows}) == 2813
         and {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
              == {r["path"] for r in rows} == set(prior_pins["files"]) | {"gate_pins.json"}
         and not any(p.is_symlink() for p in prior.rglob("*"))
         and preservation["actual_original_outcome"] == "FAILED_AFTER_FIRST_TARGET_SUCCESS",
         "Complete actual56 graft or failed aggregate history differs")
    for row in rows:
        path = prior / relative(row["path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and hashlib.sha256(raw).hexdigest() == row["sha256"] == pins["files"]["original56/"+row["path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"]
             and (row["path"] == "gate_pins.json" or prior_pins["files"][row["path"]] == row["sha256"]),
             "Changed original56 body: "+row["path"])
    baseline = load_helper(prior,"run_gate")
    need(prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in baseline.CODE},
         "Prior56 code authority differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Extend exact56 by the admitted successful prefix; keep the next original failure unchanged."""
    old_handoff,old_manifest,old_modules,old_graph = validate_reviewed_original56(packet,pins,helper,restore)
    ap = packet / "accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(ap)
    saved = packet / "accepted_custody/original/r64-fourteen-three-fifteenth-seventeenth-native"
    run_path = saved / "evidence/run.json"
    run = read_json(run_path)
    component = read_json(packet / "ONE_ACCEPTED_COMPONENT.json")
    manifest = read_json(packet / "accepted_imports.json")
    handoff = read_json(packet / "ACCEPTED57_HANDOFF.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    old_scope = {"accepted_inputs":56,"new_modules":2,"new_endpoints":2,"native_stages":6}
    need(regular(ap) and ap.stat().st_size == 48684
         and digest(ap) == "ac601c6424e01a5a3e5803c2a89404be145e5d1d71e068d423c8e2a010976bd1"
         and acceptance["schema"] == 1 and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and type(acceptance["accepted_modules"]) is int and acceptance["accepted_modules"] == 1
         and type(acceptance["accepted_endpoints"]) is int and acceptance["accepted_endpoints"] == 1
         and acceptance["accepted_inputs_before"] == 56 and acceptance["branch_closure_count_after"] == 57
         and acceptance["admitted_scope"] == {"accepted_inputs":56,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and acceptance["global_union_count_claimed"] is False
         and acceptance["source_control_authorities"]["active_source"] == "b496fe94715f2c634f7a104bd5d25d176bedacca"
         and acceptance["source_control_authorities"]["genuine_control_review"] == "afbd3d8459ce4e74e44f20dd304f581684461898"
         and acceptance["source_control_authorities"]["genuine_source_review"] == "c5af71e85a981f36c2637736b7a00b943dac03da"
         and acceptance["source_control_authorities"]["source_review_sha256"] == digest(packet/"original56/first_review/INDEPENDENT_SOURCE_REVIEW.json"),
         "Genuine successful-prefix admission differs")
    original = acceptance["original_run"]
    need(original["head"] == "b496fe94715f2c634f7a104bd5d25d176bedacca"
         and original["run"] == 52036712608 and original["job"] == 160895761513
         and original["attempt"] == 1 and original["workflow_id"] == 469774693
         and original["scope"] == old_scope and original["status"] == original["aggregate_status"] == "failure"
         and original["actual_native_processes"] == original["native_processes_started"] == 4
         and original["planned_max_native_processes"] == 6
         and original["LOG"]["attempts_by_Root"] == 1 and original["LOG"]["closed"] is True
         and original["ART"]["attempts"] == 0 and original["ART"]["complete_original_archive_read"] is False
         and acceptance["original_selected_custody"]["commit"] == "b12865accda83f91cac2cdaa06e65a5f2dc1d9c2"
         and acceptance["original_selected_custody"]["full_ZIP_acquired"] is False
         and acceptance["root_data_review"]["checks"] == 23835 and acceptance["root_data_review"]["failed"] == 0
         and acceptance["root_data_review"]["root_actual_reproduction_exact"] is True
         and acceptance["root_data_review"]["native_execution_by_verifier"] == 0,
         "Original LOG1/ART0 custody or failed aggregate was changed")
    need(regular(run_path) and run_path.stat().st_size == 61797
         and digest(run_path) == acceptance["native_receipt"]["sha256"] == "80e24f83a046ce732d3e5f24c00fbcb1c652c00d99d888968b4bd00bb67f3f3e"
         and run["schema"] == "p196-r64-fourteen-three-fifteenth-seventeenth-native-v1-receipt"
         and run["status"] == "failed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet/"original56/gate_pins.json")
         and run["scope"] == old_scope and run["native_processes_started"] == run["native_launch_attempts"] == 4
         and len(run["targets"]) == len(acceptance["targets"]) == 1 and len(run["stages"]) == 4
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False and run["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Original four-stage failed receipt differs")
    admitted = acceptance["targets"][0]
    actual = run["targets"][0]
    endpoint = admitted["endpoints"][0]
    rel = helper.module_path(ACCEPTED_PREFIX,".olean").as_posix()
    objects = {rel:admitted["object"]["sha256"]}
    snapshot = {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
    axioms = ["propext","Classical.choice","Quot.sound"]
    need(admitted["module"] == actual["module"] == ACCEPTED_PREFIX and admitted["status"] == actual["status"] == "passed"
         and actual["object_sha256"] == admitted["object_sha256"] == objects[rel]
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint:axioms}
         and (admitted["original_binders"],admitted["original_premises"],admitted["conclusion_implications"]) == (17,14,5)
         and type(admitted["additional_public_premises"]) is list
         and admitted["additional_public_premises"] == []
         and admitted["stages"] == run["stages"][:3]
         and run["accepted_import_snapshot"] == snapshot and len(snapshot) == run["accepted_import_count"] == 56
         and [(s["module"],s["stage"]) for s in run["stages"]] ==
            [(ACCEPTED_PREFIX,s) for s in ("compile","official_replay","imported_audit")]+[(EXACT_TARGETS[0][0],"compile")],
         "Successful prefix/full17 contract or actual stage order differs")
    for index,stage in enumerate(run["stages"]):
        pc = stage["postcheck"]
        need(stage["status"] == ("passed" if index < 3 else "failed")
             and stage["returncode"] == (0 if index < 3 else 1) and stage["seconds"] > 0
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 56
             and pc["new_object_hashes"] == objects and pc["failures"] == [] and pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":56}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145 and pc["runtime"]["declared_regular_files"] == 4672
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and all(pc["runtime"][k] == [] for k in ("missing","extra","changed")),
             "Original cumulative accepted objects or runtime guards differ")
        log = saved / "evidence" / relative(stage["log"])
        need(regular(log) and digest(log) == stage["log_sha256"],"Whole original stage log differs")
        if index < 3:
            need({k:stage[k] for k in acceptance["exact_native_commands"][index]} == acceptance["exact_native_commands"][index],
                 "Exact original successful command differs")
            raw = log.read_bytes()
            if stage["stage"] == "official_replay":
                need(raw == b"","Successful original replay log must remain exactly empty")
            else:
                match = re.fullmatch(r"'"+re.escape(endpoint)+r"' depends on axioms:\s*\[(.*?)\]\s*",raw.decode(),re.DOTALL)
                need(match is not None and [x.strip() for x in match.group(1).split(",")] == axioms and b"sorryAx" not in raw,
                     "Original full endpoint axiom report differs")
    need(acceptance["failed_next_original_stage"] == run["stages"][3]
         and acceptance["failed_next"]["module"] == EXACT_TARGETS[0][0]
         and acceptance["failed_next"]["compile_returncode"] == 1
         and acceptance["failed_next"]["object"] is acceptance["failed_next"]["native_acceptance"] is None
         and acceptance["failed_next"]["official_replay"] == acceptance["failed_next"]["imported_audit"] == "not_attempted"
         and run["failure_postcheck"]["new_object_hashes"] == objects
         and run["failure_postcheck"]["status"] == run["failure_import_modes"]["status"] == run["failure_runtime_postcheck"]["status"] == "passed",
         "Failed successor or retained successful object was promoted or erased")
    accepted = component["accepted_record"]
    need(component["root_acceptance_commit"] == ADMISSION_COMMIT and accepted["module"] == ACCEPTED_PREFIX
         and accepted["imports"] == admitted["source_imports"]
         and accepted["original_acceptance"]["original_target_record"] == admitted
         and accepted["original_acceptance"]["commit"] == ADMISSION_COMMIT
         and accepted["original_acceptance"]["receipt"]["sha256"] == digest(ap)
         and accepted["original_acceptance"]["failed_next"] == acceptance["failed_next"]
         and accepted["original_acceptance"]["trace_sha256"] is accepted["original_acceptance"]["canonical_replay_key"] is None,
         "Exact new accepted record/provenance differs")
    for role in ("source","audit","object"):
        spec = admitted[role]
        root = "research/checkpoints/f86-fourteen-three-fifteenth-seventeenth-original-intake-20261225/"
        need(spec["kind"] == "repository_file" and spec["commit"] == "b12865accda83f91cac2cdaa06e65a5f2dc1d9c2"
             and spec["repository"] == "taco-jpg/p196-algorithm" and spec["path"].startswith(root)
             and spec["mode"] == "100644" and spec["original_zip_mode"] == spec["original_permission_mode"] == 420,
             "Actual saved provider or observed permission mode differs")
        local = packet / "accepted_custody" / relative(spec["path"][len(root):])
        raw = local.read_bytes()
        need(regular(local) and len(raw) == spec["bytes"] and digest(local) == spec["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == spec["git_blob_sha1"],
             "Whole original accepted product differs")
        if role != "audit":
            need(accepted[role] == {**spec,"git_blob":spec["git_blob_sha1"]},"Resolver provider lost original fields")
    source = (saved / "lean" / helper.module_path(ACCEPTED_PREFIX,".lean")).read_text()
    audit = (saved / "lean/Audits" / (ACCEPTED_PREFIX.split(".")[-1]+".lean")).read_text()
    marker = "theorem "+endpoint.rsplit(".",1)[1]
    need(source.split(marker,1)[1].split(" := by",1)[0] == admitted["complete_source_type"]
         and audit.split("\nexample",1)[1].split(" :=",1)[0] == admitted["complete_literal_audit_type"]
         and helper.imports(source) == admitted["source_imports"] and helper.imports(audit) == [ACCEPTED_PREFIX],
         "Admitted full source/audit contract differs")
    need(manifest["imports"] == old_manifest["imports"]+[accepted]
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"]
         and manifest["accepted_roots"] == old_manifest["accepted_roots"]+[ACCEPTED_PREFIX]
         and manifest["authority"] == {**old_manifest["authority"],"historical56_authority_unchanged":True,
               "current_extension":"three_fifteenth_extension_authority"}
         and all(manifest[k] == v for k,v in old_manifest.items() if k.endswith("_extension_authority")),
         "Original56 input/provider/authority records were changed")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(modules) == 57 and graph == {**old_graph,ACCEPTED_PREFIX:admitted["source_imports"]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["accepted_inputs"] == 57 and closure["new_modules"] == closure["endpoints"] == 1
         and closure["native_stages"] == 3 and closure["total_nodes"] == len(full_graph) == 58
         and closure["project_edges"] == sum(i not in ("Std","Init") for v in full_graph.values() for i in v) == 95
         and closure["standard_edges"] == sum(i in ("Std","Init") for v in full_graph.values() for i in v) == 5
         and handoff["original56_head"] == original["head"]
         and handoff["original56_manifest_sha256"] == digest(packet/"original56/accepted_imports.json")
         and handoff["accepted57_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_prefix_acceptance_commit"] == resolution["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and handoff["new_scope"] == SCOPE and handoff["new_consumers_accepted"] is False
         and handoff["all_original_accepted_stages_restore_only"] is True,
         "Exact57 closure, only new target or restore-only boundary differs")
    reached = set()
    def visit(name):
        if name in ("Std","Init") or name in reached:
            return
        need(name in full_graph,"Unbound full source import")
        reached.add(name)
        for child in full_graph[name]:
            visit(child)
    visit(EXACT_TARGETS[0][0])
    need(reached == set(full_graph),"Full transitive dependency graph differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_prior_normalization57(packet, pins, files):
    """Authenticate the complete unchanged failed57 context as DATA only."""
    preservation = read_json(packet / "CARRY_BASELINE57_PRESERVATION.json")
    rows = preservation["rows"]
    locations = {row["path"]: row["current_file"] for row in rows}
    prior_pins = read_json(packet / relative(locations["gate_pins.json"]))
    prior_review = read_json(packet / relative(locations["INDEPENDENT_CONTROL_REVIEW.json"]))
    need(preservation["head"] == "05889c54e74681e5a4af70b8d2ae9a3ee31bc15e"
         and preservation["packet_tree"] == "04bfd90e908324dfc2546ab86d05f8d8f19df30d"
         and len(rows) == len(locations) == 2955
         and set(locations) == set(prior_pins["files"]) | {"gate_pins.json"}
         and len(set(locations.values())) == 2955
         and prior_pins["schema"] == "p196-r64-seventeenth-normalization-native-v1"
         and prior_pins["enabled"] is True and prior_pins["new_scope"] == SCOPE
         and prior_pins["limits"] == LIMITS and prior_pins["runtime"] == pins["runtime"]
         and digest(packet / relative(locations["gate_pins.json"])) == "bda69745fabbcb1e7b822f2d25a1377a35d0dabea4c462d99f574f7b7e9f4f37"
         and digest(packet / relative(locations["INDEPENDENT_CONTROL_REVIEW.json"])) == "42d1f5855a4a031dbfa6d226683b5394596f536d487d5fea33c3ea16ac246d3a",
         "Exact actual failed57 context or active control bytes differ")
    need(prior_review["schema"] == 1
         and prior_review["status"] == "PASS_SEVENTEENTH_NORMALIZATION57_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["candidate"]["commit"] == "398ada978e01d706435577f73d077ef0106c7a66"
         and prior_review["approved_scope"] == SCOPE and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in CODE}
         and prior_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and prior_review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED57_HANDOFF.json"],
         "Genuine prior57 current-control approval differs")
    for row in rows:
        path = packet / relative(row["current_file"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and hashlib.sha256(raw).hexdigest() == row["sha256"] == files[row["current_file"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"]
             and (row["path"] == "gate_pins.json" or prior_pins["files"][row["path"]] == row["sha256"]),
             "Preserved actual57 body changed: "+row["path"])
    for name in ("accepted_imports.json", "runtime_manifest.json", "runtime_helpers.py",
                 "restore_imports.py", "consumer_runtime_hydrate.py", "ACCEPTED57_HANDOFF.json",
                 "EXACT_SOURCE_CLOSURE.json", "ONE_ACCEPTED_COMPONENT.json"):
        need(files[name] == prior_pins["files"][name] and locations[name] == name,
             "Original accepted57/runtime/restoration DATA changed")
    saved = packet / "prior_normalization_failure"
    original = read_json(saved / "ORIGINAL_REQUEST_SLOTS.json")
    run = read_json(saved / "original/r64-seventeenth-normalization-native/evidence/run.json")
    need(original["head"] == preservation["head"] and original["run"] == 52044631773
         and original["job"] == 160921217986 and original["attempt"] == 1
         and original["LOG"]["attempts"] == 1 and original["LOG"]["status"] == "COMPLETE_CLOSED_WHOLE_LOG_SAVED"
         and original["ART"] == {"attempts":0,"status":"UNREQUESTED",
             "artifact_id":17950355501,"metadata_bytes":48703124,
             "metadata_sha256":"6f266615a9fa88be277b0da1f7c457e8d4e93f64cbffe78670c9baed51f676da"}
         and original["aggregate_conclusion"] == "failure"
         and run["schema"] == "p196-r64-seventeenth-normalization-native-v1-receipt"
         and run["source_commit"] == preservation["head"] and run["scope"] == SCOPE
         and run["pins_sha256"] == digest(packet / relative(locations["gate_pins.json"]))
         and run["status"] == "failed" and run["native_processes_started"] == run["native_launch_attempts"] == 1
         and len(run["stages"]) == 1 and run["targets"] == []
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] == run["canonical_key_updates"] == 0,
         "Actual single failed compile or closed original slots changed")
    stage = run["stages"][0]
    log = saved / "original/r64-seventeenth-normalization-native/evidence" / relative(stage["log"])
    manifest = read_json(packet / "accepted_imports.json")
    expected = {r["module"].replace(".","/")+".olean":r["object"]["sha256"] for r in manifest["imports"]}
    pc = stage["postcheck"]
    need(stage["module"] == EXACT_TARGETS[0][0] and stage["stage"] == "compile"
         and stage["status"] == "failed" and stage["returncode"] == 1
         and stage["seconds"] == 35.45014906099999
         and regular(log) and log.stat().st_size == 1124
         and digest(log) == stage["log_sha256"] == "d38d0dd58d52a416debbe7870b476b41b5e542e8e668f93fd0bb623b984efc8b"
         and run["accepted_import_snapshot"] == expected and run["accepted_import_count"] == len(expected) == 57
         and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 57
         and pc["new_object_hashes"] == {} and pc["failures"] == pc["mode_failures"] == []
         and pc["restored_objects"] == {"status":"passed","count":57}
         and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
         and pc["runtime"]["declared_records"] == 5145 and pc["runtime"]["declared_regular_files"] == 4672
         and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
         and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
         and all(pc["runtime"][k] == [] for k in ("missing","extra","changed"))
         and run["failure_postcheck"]["new_object_hashes"] == {},
         "Actual failed-source diagnostics, accepted57 or runtime evidence differs")


def validate_current_source_boundary(packet, pins, files, targets, helper):
    """Bind the full repaired source packet, genuine review and Root authentication; preserve frozen historical pending labels."""
    binding = read_json(packet / "SOURCE_CURRENT_BINDINGS.json")
    need(binding["schema"] == 1 and binding["status"] == "ONE_GENUINE_SOURCE_REVIEW_NATIVE_PENDING"
         and binding["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and binding["target_order"] == [t["module"] for t in targets]
         and binding["native_acceptance"] is None and binding["historical_pending_labels_unchanged"] is True,
         "Current two-source authority boundary differs")
    seen = set()
    for graft in binding["grafts"]:
        prefix = graft["prefix"]
        root = packet / relative(prefix)
        expected = {r["path"] for r in graft["rows"]}
        need(len(expected) == len(graft["rows"]) == graft["file_count"]
             and {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} == expected
             and not any(p.is_symlink() for p in root.rglob("*")),
             "Whole source/review graft inventory differs")
        for row in graft["rows"]:
            name = prefix+"/"+row["path"]
            path = packet / relative(name)
            raw = path.read_bytes()
            need(name not in seen and row["mode"] == "100644" and regular(path)
                 and len(raw) == row["bytes"] and digest(path) == row["sha256"] == files[name]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
                 "Whole current source/review graft identity differs: "+name)
            seen.add(name)
    need(set(binding["graft_prefixes"]) == {g["prefix"] for g in binding["grafts"]}
         and len(binding["graft_prefixes"]) == 3
         and all(a["source_file"] in seen and a["audit_file"] in seen and a["file"] in seen
                 and a["bindings_file"] in seen for a in EXACT_SOURCE_AUTHORITIES.values()),
         "Exact complete repaired source, review and Root authentication coverage differs")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    need(resolution["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["source_reviews_are_not_native_admission"] is True
         and resolution["current_new_source_order"] == [t["module"] for t in targets]
         and resolution["current_accepted_input_count"] == 57,
         "Actual admitted predecessors and new source-only consumers are not separated")
    root = read_json(packet / "carry_root_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    review = read_json(packet / "carry_source_review/INDEPENDENT_SOURCE_REVIEW.json")
    need(files["carry_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"] == "fba769f5c67063fadd0c82e2a71a150c7da4aeef365827f4f53d476d7bd78a32"
         and root["schema"] == 1 and root["status"] == "PASS_ROOT_GENUINE_SEVENTEENTH_CARRY_MODULO_SOURCE_AUTHENTICATION"
         and root["root_owner"] == 64 and root["source"]["commit"] == review["candidate"]["commit"]
         and root["genuine_source_review"]["commit"] == "30a1d99751404a01025899c312c38175ee17373d"
         and root["genuine_source_review"]["sha256"] == files["carry_source_review/INDEPENDENT_SOURCE_REVIEW.json"]
         and root["source_binding"] == review["source"] and root["audit_binding"] == review["audit"]
         and root["complete_source_type"] == review["complete_source_type"]
         and root["complete_literal_audit_type"] == review["complete_literal_audit_type"]
         and root["root_actual_reproduction"]["independent_checks"] == 278
         and root["root_actual_reproduction"]["structural_author_records_reproduced"] == 83
         and root["root_actual_reproduction"]["saved_author_records_authenticated"] == 85
         and root["root_actual_reproduction"]["author_arithmetic_enumeration_predicates_rerun"] == 0
         and root["root_actual_reproduction"]["whole_report_byte_exact"] is True
         and root["root_whole_review_readback"]["files"] == 35
         and root["source_only_uncompiled"] is True and root["native_acceptance"] is False
         and root["control_approval"] is False
         and root["current_source_context"]["genuine_last_prefix_admission"] == ADMISSION_COMMIT,
         "Current Root carry-modulo source authentication or source-only boundary differs")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-seventeenth-carry-modulo-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    need(CURRENT_SOURCE_REVIEW_COMPLETE is True, "Current genuine source review binding is required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE56_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json",
        "ONE_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED57_HANDOFF.json",
        "CONTROLLER_DELTA.json","WORKFLOW_DELTA.json","CONFIG_DELTA.json"}
    required |= {"CARRY_BASELINE57_PRESERVATION.json", "CARRY_CONTROLLER_DELTA.json",
                 "CARRY_WORKFLOW_DELTA.json", "CARRY_CONFIG_DELTA.json",
                 "CARRY_ORIGINAL_FAILURE_BINDINGS.json", "CARRY_FINALIZATION_CONTRACT.json"}
    required |= {a[k] for a in EXACT_SOURCE_AUTHORITIES.values() for k in ("file","bindings_file")}
    need(required.issubset(files),"Missing complete frozen current authority")
    frozen = {str(packet/"gate_pins.json"):digest(packet/"gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(isinstance(expected,str) and re.fullmatch("[0-9a-f]{64}",expected) is not None
             and regular(path) and digest(path) == expected,"Frozen payload differs: "+name)
        frozen[str(path)] = expected
    need({p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file()} ==
              set(files)|{"gate_pins.json"}
         and not any(p.is_symlink() for p in packet.rglob("*"))
         and Path(__file__).resolve() == packet/"run_gate.py"
         and all(files[name] == value for name,value in EXACT_HELPERS.items()),
         "Complete packet or original runtime/restoration validators changed")
    review = read_json(packet/"INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {n:h for n,h in files.items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_SEVENTEENTH_CARRY_MODULO57_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED57_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":57},"Exact operative review/closure descriptors differ")
    claim = read_json(packet/"ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 1
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"]-claim["updatedAt"] == 900000,
         "Exact owned current task/fence issuance differs")
    helper, restore = load_helper(packet,"runtime_helpers"), load_helper(packet,"restore_imports")
    need((helper.MEMORY_BYTES,helper.WALL_SECONDS,helper.STACK_BYTES) ==
              (LIMITS["memory_bytes"],LIMITS["wall_seconds"],LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"],t["source_sha256"],t["audit_sha256"]) for t in targets] ==
              [tuple(r) for r in EXACT_TARGETS]
         and len(targets) == 1 and pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Exact single repaired target source or genuine review binding differs")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and [e["module"] for e in endpoints] == [t["module"] for t in targets]
         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],
         "Exactly one complete original17/14/five endpoint required")
    for target, endpoint in zip(targets,endpoints):
        name = target["module"]
        need(target["endpoints"] == [EXACT_ENDPOINTS[name]]
             and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_SIGNATURES[name]["audit_print_names"][0]}
             and target["audit_imports"] == [name] and target["source_imports"] == EXACT_TARGET_IMPORTS[name],
             "Exact new endpoint/import mapping changed")
        for role in ("source","audit"):
            path = packet / relative(target[role+"_file"])
            need(target[role+"_file"] in files and files[target[role+"_file"]] == target[role+"_sha256"]
                 and path.stat().st_size == target[role+"_bytes"]
                 and helper.imports(path.read_text()) == target[role+"_imports"],
                 "Current source/audit/import identity differs")
        source_text = (packet/target["source_file"]).read_text()
        audit_text = (packet/target["audit_file"]).read_text()
        short = target["endpoints"][0].rsplit(".",1)[1]
        marker = "theorem "+short
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Ambiguous complete source theorem or literal audit")
        source_type = source_text.split(marker,1)[1].split(" := by",1)[0]
        audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
        signature = EXACT_SIGNATURES[name]
        authority = EXACT_SOURCE_AUTHORITIES[name]
        source_review = read_json(packet/relative(authority["file"]))
        pair_bindings = read_json(packet/relative(authority["bindings_file"]))
        for field in ("file","bindings_file"):
            path = packet/relative(authority[field])
            prefix = "" if field == "file" else "bindings_"
            raw = path.read_bytes()
            need(regular(path) and len(raw) == authority[prefix+"bytes"]
                 and digest(path) == authority[prefix+"sha256"]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == authority[prefix+"git_blob_sha1"],
                 "Whole genuine current source review or bindings differ")
        need(source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"] == pair_bindings["candidate"]
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["module"] == name and source_review["endpoint"] == EXACT_ENDPOINTS[name]
             and source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and source_review["complete_source_type"] == source_review["full_type"] == source_type
             and source_review["complete_literal_audit_type"] == source_review["full_literal_type"] == audit_type
             and source_review["public_telescope"] == authority["public_telescope_schema"]
             and ((authority["public_telescope_kind"] == "object_text"
                   and isinstance(source_review["public_telescope"], dict)
                   and source_review["public_telescope"]["text"] == endpoint["public_telescope"])
                  or (authority["public_telescope_kind"] == "string"
                      and isinstance(source_review["public_telescope"], str)
                      and source_review["public_telescope"] == endpoint["public_telescope"]))
             and source_review["original_binders"] == signature["explicit_arguments"] == 17
             and source_review["original_premises"] == signature["proof_premises"] == 14
             and source_review["original_conclusion_implications"] == signature["conclusion_implications"] == 5
             and {key:source_review[key] for key in ("source_imports","audit_imports") if key in source_review}
                 == authority["review_import_fields"]
             and all(value == target[key] for key,value in authority["review_import_fields"].items())
             and source_review["static_verification"]["check_count"] == authority["check_count"]
             and source_review["static_verification"]["failed"] == 0
             and source_review["native_acceptance"] is source_review["new_object"] is None,
             "Actual per-target source-review schema or complete public contract differs")
        for role in ("source","audit"):
            actual = source_review[role]
            raw = (packet/target[role+"_file"]).read_bytes()
            need(actual == authority["review_"+role]
                 and actual["bytes"] == len(raw) and actual["sha256"] == hashlib.sha256(raw).hexdigest()
                 and actual["git_blob_sha1"] == hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                 and actual["mode"] == "100644",
                 "Genuine current source/audit identity does not match selected original bytes")
        need(endpoint["source_sha256"] == target["source_sha256"] and endpoint["audit_sha256"] == target["audit_sha256"]
             and endpoint["literal_type"] == source_type
             and endpoint["full_declaration"] == marker+source_type
             and endpoint["literal_type_sha256"] == hashlib.sha256(source_type.encode()).hexdigest()
             and endpoint["audit_literal_type"] == audit_type
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_type.encode()).hexdigest()
             and source_type.startswith(endpoint["public_telescope"])
             and audit_type.startswith(endpoint["public_telescope"])
             and endpoint["explicit_arguments"] == signature["explicit_arguments"]
             and endpoint["proof_premises"] == signature["proof_premises"]
             and endpoint["conclusion_implications"] == signature["conclusion_implications"]
             and [n for g in re.findall(r"\(([^()\n:]+)\s*:",endpoint["public_telescope"]) for n in g.split()] == signature["explicit_argument_names"]
             and endpoint["native_acceptance"] is None
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source_text) == signature["source_print_names"]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == signature["audit_print_names"],
             "Exact per-target full telescope, literal audit or print mapping differs")
    validate_current_source_boundary(packet,pins,files,targets,helper)
    validate_prior_normalization57(packet,pins,files)
    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)
    available = set(modules)
    for target in targets:
        need(target["module"] not in available and set(target["source_imports"]).issubset(available),
             "Target imports a later or unavailable object")
        available.add(target["module"])
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and {t["module"]:t["source_imports"] for t in targets} == handoff["target_graph"],
         "Exact sequential source graph or runtime differs")
    return helper,restore,targets,handoff,manifest,modules,graph,frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 57, "Fifty-seven original inputs were not restored")
    by_name = {row["module"]: row for row in intake["modules"]}
    plan = {}
    for name, row in modules.items():
        actual = by_name[name]
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        need(regular(source) and regular(obj)
             and digest(source) == row["source"]["sha256"]
             and digest(obj) == row["object"]["sha256"]
             and source.stat().st_size == row["source"]["bytes"]
             and obj.stat().st_size == row["object"]["bytes"]
             and helper.imports(source.read_text()) == row["imports"]
             and actual["original_acceptance"] == row["original_acceptance"]
             and stat.S_IMODE(source.stat().st_mode) == stat.S_IMODE(obj.stat().st_mode) == 0o444,
             "Restored source/object/import/provenance/mode differs: " + name)
        relative_object = helper.module_path(name, ".olean").as_posix()
        need(snapshot[relative_object] == row["object"]["sha256"], "Restored snapshot differs")
        plan[relative_object] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
        frozen[str(source)] = row["source"]["sha256"]
    need(set(snapshot) == set(plan), "Extra or missing original object")
    archive_sha = handoff["original35"]["archive"]["sha256"]
    archive = cache_root / "payloads" / archive_sha
    need(regular(archive) and digest(archive) == archive_sha
         and archive.stat().st_size == handoff["original35"]["archive"]["bytes"],
         "Original R92 archive custody differs")
    with zipfile.ZipFile(archive) as z:
        names = z.namelist()
        need(len(names) == 695 and len(set(names)) == 695, "Original R92 member inventory differs")
        for name in names:
            relative(name.rstrip("/"))
        for old in handoff["original35"]["records"]:
            selected = old["source_records"] + [old["object"]]
            if old["trace"] is not None:
                selected.append(old["trace"])
            for spec in selected:
                zi = z.getinfo(spec["path"])
                need(not zi.is_dir() and zi.file_size == spec["bytes"]
                     and stat.S_IFMT(zi.external_attr >> 16) in (0, stat.S_IFREG)
                     and stat.S_IMODE(zi.external_attr >> 16) == spec["mode"],
                     "Original selected R92 member mode/size/type differs")
            if old["trace"] is not None:
                trace = evidence_root / "original-receipts" / (old["trace"]["sha256"] + ".bin")
                need(regular(trace) and digest(trace) == old["trace"]["sha256"], "Original trace differs")
                key = hashlib.sha256(b"leanprover/lean4:v4.19.0")
                for path in (import_root / helper.module_path(old["module"], ".olean"), trace):
                    with path.open("rb") as stream:
                        for block in iter(lambda: stream.read(1048576), b""):
                            key.update(block)
                need(key.hexdigest() == old["original_provider_replay_key"],
                     "Existing original trace/object key identity differs")
            else:
                need(old["original_provider_replay_key"] is None, "Absent original key was fabricated")
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return plan, intake


def main():
    need(len(sys.argv) in (3, 4), "Usage: run_gate.py PACKET NEW_WORK_DIRECTORY [--check]")
    packet = Path(sys.argv[1]).resolve(strict=True)
    pins = read_json(packet / "gate_pins.json")
    if pins.get("enabled") is not True:
        print(json.dumps({"status": "disabled", "native_processes_started": 0}), flush=True)
        return 2
    helper, restore, targets, handoff, manifest, modules, graph, frozen = preflight(packet, pins)
    if len(sys.argv) == 4:
        need(sys.argv[3] == "--check", "Unknown preflight-only argument")
        print(json.dumps({"status": "preflight_passed", "scope": SCOPE, "native_processes_started": 0}), flush=True)
        return 0
    work = Path(sys.argv[2]).absolute()
    import_root = Path(os.environ["P196_GLOBAL39_IMPORT_ROOT"]).absolute()
    cache_root = Path(os.environ["P196_GLOBAL39_CACHE_ROOT"]).resolve(strict=True)
    runtime_root = Path(os.environ["P196_GLOBAL39_RUNTIME_ROOT"]).resolve(strict=True)
    roots = (work, import_root, cache_root, packet, runtime_root)
    need(all(p.resolve() == p for p in roots), "Physical roots must be canonical")
    need(not any(a == b or a in b.parents or b in a.parents
                 for i, a in enumerate(roots) for b in roots[i + 1:]), "Input/runtime/work roots must be disjoint")
    work.mkdir(parents=True, exist_ok=False)
    source_root, object_root, output = work / "lean", work / "objects", work / "evidence"
    for path in (source_root, object_root, output):
        path.mkdir()
    record = {"schema": SCHEMA + "-receipt", "status": "running",
              "source_commit": os.environ.get("GITHUB_SHA"), "pins_sha256": digest(packet / "gate_pins.json"),
              "targets": [], "stages": [], "native_processes_started": 0,
              "old_source_compilations": 0, "old_replays": 0, "canonical_key_updates": 0,
              "canonical_activation": False, "scope": SCOPE}
    plan, objects, runtime_context, frozen_modes = None, {}, None, {}

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        if result["restored_objects"]["status"] != "passed":
            result["status"] = "failed"
        result["mode_failures"] = [name for name, mode in frozen_modes.items()
                                  if not Path(name).is_file() or stat.S_IMODE(Path(name).stat().st_mode) != mode]
        if result["mode_failures"]:
            result["status"] = "failed"
        if runtime_context is not None:
            result["runtime"] = helper.verify_runtime_inventory(*runtime_context)
            if result["runtime"]["status"] != "passed":
                result["status"] = "failed"
        record["latest_postcheck"] = result
        save()
        need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")
        return result

    save()
    try:
        evidence_root = output / "imports"
        snapshot = restore.restore_accepted_imports(packet, cache_root, import_root, evidence_root)
        plan, intake = bind_restored(packet, cache_root, import_root, evidence_root,
                                   snapshot, handoff, manifest, modules, helper, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), original35_count=35, accepted91_count=3,
                      accepted_prior_ten_count=2, accepted_boundary_count=1, accepted_eight_count=1,
                      accepted_eight17_count=1, accepted_eleventh33_count=1,
                      accepted_twenty_count=1, accepted_nineteen_count=1,
                      accepted_qfour_count=1, accepted_qonetwo_count=1, accepted_twelve_count=1,
                      accepted_fourteen_count=1, accepted_third_column_count=1,
                      accepted_fourth_column_count=1, accepted_fourth_pruning_count=1, accepted_fifth_column_count=1,
                      accepted_generic_mirror_tail_count=1, accepted_three_zero_cut_count=1,
                      accepted_three_fifteenth_count=1,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(evidence_root / "intake.json"),
                      original_acceptance_authority=manifest["authority"],
                      original_compiler_binary_sha256=None, original_full_std_inventory=None,
                      original_unknown_runtime_fields_preserved=True)
        helper.install_links(object_root, plan)
        for target in targets:
            source = source_root / helper.module_path(target["module"], ".lean")
            audit = source_root / "Audits" / (target["module"].split(".")[-1] + ".lean")
            source.parent.mkdir(parents=True, exist_ok=True)
            audit.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(packet / target["source_file"], source)
            shutil.copyfile(packet / target["audit_file"], audit)
            frozen[str(source)], frozen[str(audit)] = target["source_sha256"], target["audit_sha256"]
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve(strict=True)
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_GLOBAL39_CHECKER"]).resolve(strict=True)
        runtime = pins["runtime"]
        need(sysroot == runtime_root / "toolchain"
             and checker == runtime_root / "checker/.lake/build/bin/lean4checker",
             "Compiler/checker are outside the exact exported runtime")
        for path, expected in ((compiler, runtime["compiler_sha256"]),
                               (sysroot / "lib/lean/libleanshared.so", runtime["libleanshared_sha256"]),
                               (checker, runtime["checker_binary_sha256"])):
            need(regular(path) and digest(path) == expected, "Pinned compiler/library/checker differs")
            frozen[str(path)] = expected
        runtime_context = helper.prepare_runtime_inventory(packet, runtime, runtime_root, output)
        record["runtime_inventory_before_native"] = helper.verify_runtime_inventory(*runtime_context)
        need(record["runtime_inventory_before_native"]["status"] == "passed",
             "Full runtime inventory failed before any native process")
        frozen_modes = {name: stat.S_IMODE(Path(name).stat().st_mode) for name in frozen}
        frozen_modes.update({str(import_root / helper.module_path(n, ".olean")): 0o444 for n in modules})
        project_path = str(object_root)
        env = dict(os.environ, LEAN_PATH=project_path, LEAN_NUM_THREADS="1")
        record.update(lean_path=project_path, project_lean_roots=[project_path],
                      runtime=runtime, version_probes=0)
        postcheck()
        limits = helper.limits
        WALL_SECONDS = helper.WALL_SECONDS
        rel = helper.rel

        def stage(target, stage_name, command, new_object=None):
            label = target["module"].split(".")[-1] + "." + stage_name
            log = output / (label + ".log")
            row = {"module": target["module"], "stage": stage_name, "command": command,
                   "cwd": str(source_root), "log": log.name, "status": "running"}
            record["stages"].append(row)
            record["native_launch_attempts"] = record.get("native_launch_attempts", 0) + 1
            save()
            started = time.monotonic()
            try:
                with log.open("wb") as stream:
                    proc = subprocess.Popen(command, cwd=source_root, env=env, stdout=stream,
                                            stderr=subprocess.STDOUT, preexec_fn=limits)
                    record["native_processes_started"] += 1
                    save()
                    try:
                        row["returncode"] = proc.wait(timeout=WALL_SECONDS)
                    except subprocess.TimeoutExpired:
                        os.killpg(proc.pid, signal.SIGKILL)
                        proc.wait()
                        row["returncode"] = 124
                        row["timeout"] = True
            except OSError as exc:
                row["status"], row["returncode"] = "launch_failed", None
                row["launch_error"] = str(exc)
                row["seconds"] = time.monotonic() - started
                row["log_sha256"] = digest(log)
                save()
                postcheck()
                raise
            row["seconds"] = time.monotonic() - started
            row["log_sha256"] = digest(log)
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            if new_object is not None and row["returncode"] == 0:
                path = object_root / rel(new_object)
                if not regular(path):
                    raise RuntimeError("Compiler succeeded without the required regular object")
                objects[new_object] = digest(path)
            row["postcheck"] = postcheck(new_object if row["returncode"] != 0 else None)
            save()
            print(json.dumps(row), flush=True)
            if row["returncode"] != 0:
                raise RuntimeError("Actual stage failure: " + label)
            return log

        flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
        for target in targets:
            name = target["module"]
            relative_object = helper.module_path(name, ".olean").as_posix()
            obj = object_root / relative(relative_object)
            obj.parent.mkdir(parents=True, exist_ok=True)
            need(not obj.exists() and not obj.is_symlink(), "Refusing an existing new target object")
            stage(target, "compile", [str(compiler), *flags, "-o", str(obj),
                                     helper.module_path(name, ".lean").as_posix()], relative_object)
            same_hash = objects[relative_object]
            stage(target, "official_replay", [str(checker), name])
            need(digest(obj) == same_hash, "Same-object replay identity changed")
            log = stage(target, "imported_audit", [str(compiler), *flags, "Audits/" + name.split(".")[-1] + ".lean"])
            axioms = helper.parse_axioms(log.read_text(), target)
            need(len(axioms) == 1, "Exact one-endpoint target audit differs")
            need(digest(obj) == same_hash, "Same-object imported audit identity changed")
            record["targets"].append({"module": name, "status": "passed", "source_sha256": target["source_sha256"],
                                      "audit_sha256": target["audit_sha256"], "object_sha256": same_hash,
                                      "trace_sha256": None, "canonical_replay_key": None,
                                      "endpoint_axioms": axioms})
            postcheck()
        need(len(record["targets"]) == 1 and len(record["stages"]) == 3
             and record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3
             and len(objects) == 1 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 1
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact one-module/one-endpoint/three-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the repaired Seventeenth original17/14/five full endpoint. Exactly57 admitted inputs remain unchanged and restore-only, including the successful ThreeFifteenth prefix. The prior aggregate and failed Seventeenth compile remain failed history. No accepted recompilation/replay, canonical key or main publication."
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = helper.check_state(object_root, plan, objects, frozen)
                record["failure_import_modes"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
