#!/usr/bin/env python3
"""Disabled normalized Fourteen62 retry: restore the same 62 accepted inputs; one unchanged full endpoint and three native stages."""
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
SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-fourteen-native-v1'
TASK = "p196-r64-fourteen62-incoming21-normalization-native-62-1-1"
NATIVE_FENCE = 1
BRANCH = "research/f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225"
SCOPE = {"accepted_inputs": 62, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original61/run_gate.py", "original61/original60/run_gate.py", "original61/original60/original59/run_gate.py", "original61/original60/original59/original58/run_gate.py", "original61/original60/original59/original58/original57/run_gate.py", "original61/original60/original59/original58/original57/original56/run_gate.py", "original61/original60/original59/original58/original57/original56/original54/run_gate.py", "original61/original60/original59/original58/original57/original56/original54/original51/run_gate.py", "original61/original60/original59/original58/original57/original56/original54/original51/original50/run_gate.py")
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion","5f6fe94d92943979b9772c4003dfdb6c5ba1dafd9ee3fc480e758c94163e520e","ecd9f3349d5661dceb706f54d10d345886a76a509bcc9759127288d17edfdfe8"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_fourteen_exclusion"}
EXACT_TARGET_IMPORTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion"]}
EXACT_SIGNATURES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion":{"explicit_arguments":17,"proof_premises":14,"conclusion_implications":5,"explicit_argument_names":["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"],"source_print_names":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_fourteen_exclusion"],"audit_print_names":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_fourteen_exclusion"]}}
CURRENT_SOURCE_REVIEW_COMPLETE = True
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion":{"review_commit":"5dea421c5adeed6725ecb178653623ec58e97ba4","candidate_commit":"bb5878c2f33d86d2a76bf75629fe86dbd8274f2b","file":"twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":57848,"sha256":"7df06bbf1837b3bb21ab6ade31376d7cbe00951d8482c9f2fe767acc443033a0","git_blob_sha1":"6e63ab610516a4baacf74c0e329f613b5ea0efa3","mode":"100644","bindings_file":"twentieth_fourteen_review/INDEPENDENT_BINDINGS.json","bindings_bytes":5284,"bindings_sha256":"420e50c94485e6379bf36474a8382f2c3cbc3cefaaf294af98f83a5b6daa7f45","bindings_git_blob_sha1":"695d27657960cd3104601c38cbfb8c47d3b97273","exact_source_scope":{"new_modules":1,"endpoints":1},"source_file":"incoming21_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion.lean.txt","audit_file":"incoming21_source/draft/FullTypeAudit.lean.txt","public_telescope_schema":"\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)","public_telescope_kind":"string","review_import_fields":{},"review_source":{"file":"draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethFourteenExclusion.lean.txt","bytes":90214,"sha256":"5f6fe94d92943979b9772c4003dfdb6c5ba1dafd9ee3fc480e758c94163e520e","git_blob_sha1":"ba4301571d315456a01d806b27137063adcd7aeb","mode":"100644"},"review_audit":{"file":"draft/FullTypeAudit.lean.txt","bytes":14746,"sha256":"ecd9f3349d5661dceb706f54d10d345886a76a509bcc9759127288d17edfdfe8","git_blob_sha1":"8ab5317c686e66ab22ce2b92518cf9370988c8af","mode":"100644"},"check_count":98,"bindings_candidate":{"commit":"bb5878c2f33d86d2a76bf75629fe86dbd8274f2b","tree":"5931be745cf32a72d12f5091acc1bec62e17c855","packet_tree":"31fa477691efac59c27cea5c8d83f93b0cdabc20","root":"research/checkpoints/f86-twentieth-fourteen62-incoming21-repair-source-20261225"}}}
CURRENT_PROVIDER_INTERFACE_COMPLETE = True
ADMISSION_COMMIT = "e74095d05e133dd9ead790c8d2a89282c375379a"
ACCEPTED_PREFIX = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion"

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


def validate_original_authority(packet, pins, helper, restore):
    """Restore the exact admitted61 baseline and append the sole actual Root-admitted Nine object."""
    binding_path = packet / "NINE61_ADMISSION_BINDING.json"
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True
         and ADMISSION_COMMIT == "e74095d05e133dd9ead790c8d2a89282c375379a"
         and digest(binding_path) == "68f67af57c70bd097b499a444832fda4ed10d1fea742ae591e0175532e20f35a",
         "Exact actual Nine admission/provider binding differs")
    binding = read_json(binding_path)
    need(binding["resolved"] is True and binding["admission"]["commit"] == ADMISSION_COMMIT
         and binding["supplier_limits"] == binding["consumer_limits"] == LIMITS
         and binding["all_original61_restore_only"] is True,
         "Actual supplier and consumer scopes differ")
    prior = packet / "original61"
    prior_pins = read_json(prior / "gate_pins.json")
    preservation = read_json(packet / "BASELINE61_PRESERVATION.json")
    rows = preservation["rows"]
    need(preservation["prepared_candidate"] == "bca92f7dc05fcfe12e8ce611bf5237aa814793bd"
         and preservation["packet_tree"] == "7c554ecc99e2ce4ea3076924a97ddcb89d865e01"
         and preservation["mapping_prefix"] == "original61/"
         and len(rows) == preservation["file_count"] == 4461
         and len({r["path"] for r in rows}) == len(rows)
         and {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
             == {r["path"] for r in rows}
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Exact successful admitted61 provider subtree differs")
    for row in rows:
        path = prior / relative(row["path"])
        raw = path.read_bytes()
        need(regular(path) and row["mode"] == "100644" and len(raw) == row["bytes"]
             and hashlib.sha256(raw).hexdigest() == row["sha256"] == pins["files"]["original61/"+row["path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Changed admitted61 baseline: "+row["path"])
    need(digest(prior/"run_gate.py") == "1bbfeb9a2481a54b82f51e4e76b69cd8ca24824ec66a4dbc8eff0e47f7445d18"
         and digest(prior/"accepted_imports.json") ==
             "7daf96fe3476e82fa81d47e68f0eabc05304f0736bd567563a16be8a4a8e2ad0",
         "Actual successful61 controller/manifest differs")
    baseline = load_helper(prior, "run_gate")
    old_handoff, old_manifest, old_modules, old_graph = baseline.validate_original_authority(
        prior, prior_pins, helper, restore)
    graft_names = set()
    for row in binding["grafts"]:
        path = packet / relative(row["path"])
        raw = path.read_bytes()
        need(row["path"] not in graft_names and regular(path) and row["mode"] == "100644"
             and len(raw) == row["bytes"]
             and hashlib.sha256(raw).hexdigest() == row["sha256"] == pins["files"][row["path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Saved actual Nine authority/member differs: "+row["path"])
        graft_names.add(row["path"])
    acceptance = read_json(packet/"nine_admission/ROOT_NATIVE_ACCEPTANCE.json")
    need(digest(packet/"nine_admission/ROOT_NATIVE_ACCEPTANCE.json") ==
             "63761ce3aa40d313be76e54ddf49b834636ee23f95e9d0dd5a1648a4fc3bb1c5"
         and acceptance["schema"] == 1
         and acceptance["status"] == "ROOT_ACCEPTED_EXACT_TWENTIETH_NINE61_NATIVE_ORIGINAL"
         and acceptance["native_acceptance"] is True and acceptance["admission_owner"] == "Root64 / bowen"
         and acceptance["scope"] == {"accepted_inputs_before":61,"newly_admitted_modules":1,
             "newly_admitted_full_endpoints":1,"admitted_source_context_after":62,"native_stages":3}
         and acceptance["limits"] == LIMITS
         and acceptance["source_authority"] == binding["source_control_authorities"]
         and acceptance["actual"] == binding["original_run"]
         and acceptance["prior_accepted_source_compilations"] == acceptance["prior_accepted_replays"] ==
             acceptance["canonical_key_updates"] == 0
         and acceptance["main_or_canonical_ref_changed"] is False,
         "Literal Root Nine admission or restoration-only scope differs")
    actual = acceptance["actual"]
    closed = acceptance["original_slots"]
    custody = acceptance["original_processing_history"]["complete_originals"]
    need(actual["head"] == binding["actual_baseline"]["head"] == "bca92f7dc05fcfe12e8ce611bf5237aa814793bd"
         and (actual["run_id"],actual["job_id"],actual["attempt"],actual["workflow_id"]) ==
             (52168817417,161318819210,1,470759613)
         and custody["commit"] == binding["custody"]["commit"] == "5d228f42455b800f2591d53d01db401cfd486624"
         and custody["root"] == binding["custody"]["root"]
         and closed["actual"] == actual and closed["closed"] is True
         and (closed["LOG"],closed["ART"],closed["decoder"],closed["verifier"]) == (1,0,1,1)
         and closed["repeated_old_original_or_native"] == 0
         and closed["verifier_check_count"] == acceptance["root_basic_original_checks"] == 14427
         and closed["verifier_failed"] == 0
         and acceptance["original_processing_history"]["permanently_closed"] is True
         and acceptance["original_processing_history"]["original_provider_counts"] ==
             {"LOG":1,"ART":0,"decoder":1,"verifier":1}
         and acceptance["execution_authority"] == acceptance["source_authority"]["execution_claim"]
         and acceptance["execution_authority"]["taskId"] ==
             "p196-r64-fourteen-three-nine-seven-twentieth-nine-native-61-1-1"
         and acceptance["execution_authority"]["fence"] == acceptance["native_task"]["fence"] ==
             acceptance["completion_task"]["fence"] == 9,
         "Actual immutable Nine run/custody or permanently closed invocation history differs")
    supplier_review = read_json(prior/"INDEPENDENT_CONTROL_REVIEW.json")
    supplier_scope = {"accepted_inputs":61,"new_modules":1,"new_endpoints":1,"native_stages":3}
    need(digest(prior/"gate_pins.json") == binding["actual_baseline"]["pins_sha256"] ==
             "ee4984930282e939a03aa96a878ca01378cdd80ad31a204c42496c7847699583"
         and digest(prior/"WORKFLOW.yml") == binding["actual_baseline"]["workflow_sha256"]
         and prior_pins["enabled"] is True and prior_pins["new_scope"] == supplier_scope
         and prior_pins["limits"] == LIMITS and prior_pins["runtime"] == pins["runtime"]
         and supplier_review["approved_scope"] == supplier_scope
         and supplier_review["approved_limits"] == LIMITS
         and supplier_review["status"] == "PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH_NINE61_SOURCE_CONTROL_REVIEW_INACTIVE"
         and supplier_review["native_acceptance"] is False
         and supplier_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and supplier_review["approved_code_sha256"] ==
             {n:prior_pins["files"][n] for n in baseline.CODE}
         and supplier_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and digest(prior/"INDEPENDENT_CONTROL_REVIEW.json") ==
             acceptance["source_authority"]["control_review"]["sha256"] ==
             prior_pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"],
         "Exact actual supplier controls, workflow, historical code map or runtime differs")
    original_review = read_json(packet/"nine_actual/INDEPENDENT_ORIGINAL_REVIEW.json")
    need(digest(packet/"nine_actual/INDEPENDENT_ORIGINAL_REVIEW.json") ==
             acceptance["current_original_review"]["sha256"]
         and original_review["status"] == "PASS_INDEPENDENT_SAVED_NINE61_NATIVE_OUTPUT_REVIEW"
         and original_review["actual"] == actual and original_review["scope"] == supplier_scope
         and original_review["static_verification"]["check_count"] ==
             acceptance["independent_actual_original_checks"] == 189
         and original_review["static_verification"]["failed"] == 0
         and original_review["root_original_verifier"]["check_count"] == 14427
         and original_review["root_original_verifier"]["failures"] == 0
         and original_review["root_original_verifier"]["reexecuted_by_reviewer"] is False
         and original_review["compiled"] is original_review["official_replay_passed"] is
             original_review["full_imported_literal_audit_passed"] is True
         and original_review["native_acceptance"] is False
         and original_review["admission_recommendation"]["eligible_for_Root_exact_endpoint_admission"] is True
         and all(original_review["execution"][k] == 0 for k in
             ("original_provider_calls","compact_decoder","original_success_verifier",
              "Lean","native","controller","project","historical_suites"))
         and digest(packet/"nine_actual/SOURCE_READBACK.json") ==
             acceptance["current_original_review"]["readback_binding"]["sha256"],
         "Genuine current saved-original review or its execution qualification differs")
    run = read_json(packet/"nine_original/r64-fourteen-three-nine-seven-twentieth-nine-native/evidence/run.json")
    contract = read_json(packet/"ACCEPTED_SUPPLIER_FULL_TYPES.json")
    component = read_json(packet/"ONE_ACCEPTED_COMPONENT.json")
    source_review = read_json(prior/"twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json")
    prior_endpoint = read_json(prior/"ENDPOINTS.json")["endpoints"][0]
    endpoint = acceptance["source"]["endpoint"]
    need(run["schema"] == "p196-r64-fourteen-three-nine-seven-twentieth-nine-native-v1-receipt"
         and run["source_commit"] == actual["head"] and run["pins_sha256"] == digest(prior/"gate_pins.json")
         and run["status"] == "passed" and run["scope"] == supplier_scope
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["stages"]) == 3 and len(run["targets"]) == 1
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] ==
             run["canonical_key_updates"] == 0 and run["canonical_activation"] is False
         and run["runtime"] == pins["runtime"],
         "Actual Nine original three-stage result differs")
    native_target = run["targets"][0]
    need(acceptance["source"]["module"] == native_target["module"] == ACCEPTED_PREFIX
         and native_target["status"] == "passed"
         and native_target["source_sha256"] == acceptance["source"]["sha256"]
         and native_target["audit_sha256"] == acceptance["audit"]["sha256"]
         and native_target["object_sha256"] == acceptance["new_object"]["sha256"]
         and component["original_native_target_record"] == native_target
         and component["admission_commit"] == ADMISSION_COMMIT
         and acceptance["complete_source_type"] == original_review["complete_source_type"] ==
             source_review["complete_source_type"] == prior_endpoint["literal_type"] == contract["complete_source_type"]
         and acceptance["complete_literal_audit_type"] == original_review["complete_literal_audit_type"] ==
             source_review["complete_literal_audit_type"] == prior_endpoint["audit_literal_type"] ==
             contract["complete_literal_audit_type"]
         and acceptance["public_telescope"] == source_review["public_telescope"] ==
             prior_endpoint["public_telescope"] == contract["public_telescope"]
         and (acceptance["original_binders"],acceptance["original_premises"],acceptance["conclusion_implications"]) == (17,14,5)
         and type(acceptance["additional_public_premises"]) is int and acceptance["additional_public_premises"] == 0
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == "8116aece4109f227756450cec7b0d808813494a1"
         and source_review["native_acceptance"] is source_review["new_object"] is None
         and source_review["new_public_premises"] == []
         and acceptance["trace_and_key"] == {"trace_sha256":None,"canonical_replay_key":None}
         and native_target["trace_sha256"] is native_target["canonical_replay_key"] is None
         and acceptance["endpoint_axioms"] == native_target["endpoint_axioms"] ==
             {endpoint:["propext","Classical.choice","Quot.sound"]},
         "Complete admitted Nine types/axioms or source-versus-native phase differs")
    snapshot = {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
    objects = {helper.module_path(ACCEPTED_PREFIX,".olean").as_posix():acceptance["new_object"]["sha256"]}
    need(len(snapshot) == run["accepted_import_count"] == acceptance["accepted_previous"]["count"] == 61
         and run["accepted_import_snapshot"] == acceptance["accepted_previous"]["object_snapshot"] == snapshot
         and acceptance["accepted_after"]["object_snapshot"] == {**snapshot,**objects}
         and acceptance["accepted_after"]["count"] == 62
         and acceptance["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and acceptance["runtime"]["actual_entries"] == 5151
         and acceptance["runtime"]["declared_records"] == 5145
         and acceptance["runtime"]["regular_files"] == 4672
         and acceptance["runtime"]["operative_runtime"] == pins["runtime"]
         and run["runtime_inventory_before_native"]["status"] == "passed"
         and run["runtime_inventory_before_native"]["manifest_sha256"] == RUNTIME_SHA
         and run["runtime_inventory_before_native"]["expected_records_sha256"] ==
             run["runtime_inventory_before_native"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
         and [(s["module"],s["stage"]) for s in run["stages"]] ==
             [(ACCEPTED_PREFIX,s) for s in ("compile","official_replay","imported_audit")],
         "Exact restored61/admitted62 snapshots, runtime or stage order differs")
    for index,stage in enumerate(run["stages"]):
        projected = acceptance["stages"][index]
        pc = stage["postcheck"]
        need(set(projected) == {"stage","seconds","command","cwd","log_identity"}
             and {k:projected[k] for k in ("stage","seconds","command","cwd")} ==
                 {k:stage[k] for k in ("stage","seconds","command","cwd")}
             and stage["status"] == "passed" and stage["returncode"] == 0
             and 0 < stage["seconds"] <= LIMITS["wall_seconds"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 61
             and pc["new_object_hashes"] == objects and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":61}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145 and pc["runtime"]["declared_regular_files"] == 4672
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and all(pc["runtime"][k] == [] for k in ("missing","extra","changed"))
             and acceptance["resource_evidence"][index] ==
                 {"stage":stage["stage"],"returncode":stage["returncode"],"seconds":stage["seconds"],
                  "postcheck_status":pc["status"],"log_sha256":stage["log_sha256"]},
             "Original actual stage projection and cumulative postconditions differ")
        log = packet/relative(binding["custody"]["evidence_prefix"])/relative(stage["log"])
        need(regular(log) and digest(log) == stage["log_sha256"] == projected["log_identity"]["sha256"]
             and log.stat().st_size == projected["log_identity"]["bytes"]
             and projected["log_identity"]["path"] ==
                 "r64-fourteen-three-nine-seven-twentieth-nine-native/evidence/"+stage["log"],
             "Original exact stage log binding differs")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"", "Original official replay emitted output")
    projection = read_json(packet/"nine_actual/ORIGINAL_COMPACT_DECODE_RECEIPT.json")
    observed = {r["path"]:r for r in projection["files"]}
    locators = read_json(packet/"NINE61_PROVIDER_LOCATORS.json")
    need(projection["status"] == "PASS_COMPLETE_COMPACT_ORIGINAL_PROJECTION_DATA"
         and projection["file_count"] == len(observed) == 9
         and projection["missing_files"] == [] and projection["native_acceptance"] is False
         and projection["provider_requests"] == 0 and locators["module"] == ACCEPTED_PREFIX
         and component["providers"] == {role:locators[role] for role in ("source","audit","object")},
         "Exact saved projection/provider binding differs")
    for role in ("source","audit","object"):
        root_field = acceptance["new_object" if role == "object" else role]
        member = root_field["path" if role == "object" else "original_custody_path"]
        row = observed[member]
        provider = locators[role]
        need(provider["kind"] == "repository_file" and provider["repository"] == "taco-jpg/p196-algorithm"
             and provider["commit"] == binding["custody"]["commit"]
             and provider["path"] == binding["custody"]["root"]+"/"+member
             and provider["mode"] == "100644" and provider["git_blob"] == provider["git_blob_sha1"]
             and all(provider[k] == row[k] for k in ("bytes","sha256","git_blob_sha1","crc32",
                 "original_zip_mode","original_zip_mode_raw","original_permission_mode"))
             and all(root_field[k] == row[k] for k in ("bytes","sha256","git_blob_sha1"))
             and row["original_zip_mode_raw"] == 33188
             and row["original_zip_mode"] == row["original_permission_mode"] == 420,
             "Actual admitted provider identity/raw-mode/permission-mode differs")
        path = packet/relative(binding["custody"]["physical_prefix"])/relative(member)
        raw = path.read_bytes()
        need(regular(path) and len(raw) == row["bytes"] and hashlib.sha256(raw).hexdigest() == row["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Saved original provider bytes differ")
    accepted = component["accepted_record"]
    need(accepted["module"] == ACCEPTED_PREFIX and accepted["imports"] == locators["imports"]
         and accepted["source"] == locators["source"] and accepted["object"] == locators["object"]
         and accepted["original_acceptance"]["full_original_root_receipt"] == acceptance
         and accepted["original_acceptance"]["cohort"] == "ACTUAL_ORIGINAL_TWENTIETH_NINE_NATIVE_61_1_1"
         and accepted["original_acceptance"]["commit"] == ADMISSION_COMMIT
         and accepted["original_acceptance"]["root_schema"] == acceptance["status"]
         and accepted["original_acceptance"]["original_native_target_record"] == native_target,
         "Accepted Nine supplier loses original authority/provenance")
    manifest = read_json(packet/"accepted_imports.json")
    delta = read_json(packet/"ACCEPTED62_MANIFEST_DELTA.json")
    reconstructed = (packet/"accepted_imports.json").read_text()
    for operation in reversed(delta["operations"]):
        need(reconstructed.count(operation["after"]) == 1, "Manifest inverse is not unique")
        reconstructed = reconstructed.replace(operation["after"],operation["before"],1)
    need(reconstructed.encode() == (prior/"accepted_imports.json").read_bytes()
         and manifest["imports"] == old_manifest["imports"]+[accepted]
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"]
         and manifest["accepted_roots"] == old_manifest["accepted_roots"]+[ACCEPTED_PREFIX]
         and manifest["authority"] == {**old_manifest["authority"],"historical61_authority_unchanged":True,
             "current_extension":"nine_extension_authority"}
         and all(manifest[k] == v for k,v in old_manifest.items() if k.endswith("_extension_authority"))
         and manifest["nine_extension_authority"]["root_native_acceptance"] == ADMISSION_COMMIT
         and manifest["nine_extension_authority"]["restoration_only"] is True,
         "Exact prior61 bytes or append-only admitted Nine extension differ")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    handoff = read_json(packet/"ACCEPTED62_HANDOFF.json")
    need(len(modules) == 62 and graph == {**old_graph,ACCEPTED_PREFIX:locators["imports"]}
         and graph == acceptance["source_graph"]
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph and closure["accepted_inputs"] == 62
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["native_stages"] == 3
         and closure["total_nodes"] == len(full_graph) == 63
         and closure["project_edges"] == sum(i not in ("Std","Init") for v in full_graph.values() for i in v) == 100
         and closure["standard_edges"] == sum(i in ("Std","Init") for v in full_graph.values() for i in v) == 5
         and handoff["original61_manifest_sha256"] == digest(prior/"accepted_imports.json")
         and handoff["accepted62_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and handoff["new_scope"] == SCOPE and handoff["new_consumers_accepted"] is False
         and handoff["all_original_accepted_stages_restore_only"] is True
         and handoff["supplier_limits"] == handoff["consumer_limits"] == LIMITS
         and handoff["expected_snapshot"] == acceptance["accepted_after"]["object_snapshot"],
         "Admitted62 graph, exact snapshot or source-only Fourteen scope differs")
    reached = set()
    def visit(name):
        if name in ("Std","Init") or name in reached:
            return
        need(name in full_graph,"Unbound full source import")
        reached.add(name)
        for child in full_graph[name]:
            visit(child)
    visit(EXACT_TARGETS[0][0])
    need(reached == set(full_graph),"Full current dependency graph differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_current_source_boundary(packet, pins, files, targets, helper):
    """Bind the exact Root private repair and genuine independent review; preserve old source and failure provenance."""
    binding = read_json(packet / "SOURCE_CURRENT_BINDINGS.json")
    need(binding["schema"] == 1 and binding["status"] == "ONE_GENUINE_SOURCE_REVIEW_NATIVE_PENDING"
         and binding["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and binding["target_order"] == [t["module"] for t in targets]
         and binding["native_acceptance"] is None and binding["historical_pending_labels_unchanged"] is True,
         "Current one-source authority boundary differs")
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
         and len(binding["graft_prefixes"]) == 2
         and all(a["source_file"] in seen and a["audit_file"] in seen and a["file"] in seen
                 and a["bindings_file"] in seen for a in EXACT_SOURCE_AUTHORITIES.values()),
         "Exact complete normalized Fourteen source and genuine independent review coverage differs")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    need(resolution["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["source_reviews_are_not_native_admission"] is True
         and resolution["current_new_source_order"] == [t["module"] for t in targets]
         and resolution["current_accepted_input_count"] == 62
         and resolution["supplier_native_accepted_now"] is True
         and resolution["supplier_native_admission"] == ADMISSION_COMMIT,
         "Actual admitted predecessors and new source-only consumers are not separated")
    review = read_json(packet / "twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json")
    need(files["twentieth_fourteen_review/INDEPENDENT_SOURCE_REVIEW.json"] ==
             "7df06bbf1837b3bb21ab6ade31376d7cbe00951d8482c9f2fe767acc443033a0"
         and review["candidate"] == EXACT_SOURCE_AUTHORITIES[targets[0]["module"]]["bindings_candidate"]
         and review["reviewer"] == {"agent":"audit_existing","role":"Independent current source/failure reviewer","source_author":"Root64"}
         and review["independence"]["current_source_authorship"] is False
         and review["independence"]["source_author_is_Root"] is True
         and review["current_findings"] == []
         and review["candidate_correction_requested"] is False
         and all(review[k] is True for k in ("whole_prior_conclusion_preserved",
             "public_statement_unchanged","public_proof_unchanged","entire_public_suffix_unchanged",
             "private_proof_changed"))
         and review["compiled"] is False and review["native_acceptance"] is False
         and review["new_object"] is None and review["control_approval"] is False
         and review["static_verification"]["check_count"] == 98
         and review["static_verification"]["failed"] == 0
         and review["author_verification"] == {"check_count":47,"failed":0,"byte_exact":True,"executions_by_reviewer":1}
         and review["scope"] == {"accepted_inputs":62,"pending_inputs":0,"new_modules":1,
             "endpoints":1,"native_stages":3,"total_nodes":63,"project_edges":100,"standard_edges":5},
         "Exact genuine normalized Fourteen source review or current source-only scope differs")
    repair = read_json(packet / "incoming21_source/EXACT_REPAIR.json")
    source = (packet / targets[0]["source_file"]).read_text()
    original = (packet / "incoming21_source/prior/FailedSource.lean.txt").read_text()
    need(source.count(repair["after"]) == original.count(repair["before"]) == 1
         and original.replace(repair["before"],repair["after"]) == source
         and source.replace(repair["after"],repair["before"]) == original
         and repair["source_line"] == 1508 and repair["private_type_unchanged"] is True
         and repair["public_type_unchanged"] is True and repair["new_axioms"] is False
         and repair["corrected_source"]["sha256"] == targets[0]["source_sha256"]
         and repair["audit_unchanged"]["sha256"] == targets[0]["audit_sha256"]
         and read_json(packet / "incoming21_source/prior/EXACT_SOURCE_CLOSURE.json") ==
             read_json(packet / "EXACT_SOURCE_CLOSURE.json"),
         "Unique private normalization or unchanged full public boundary differs")
    failure = read_json(packet / "incoming21_source/failure/FAILED_NATIVE_EVIDENCE.json")
    ledger = read_json(packet / "incoming21_source/failure/CLOSED_ORIGINAL_INVOCATION_LEDGER.json")
    closed = read_json(packet / "history/failed_active62/CLOSED_TASK_SNAPSHOT.json")
    need(failure["actual"]["head"] == "0cf887e6ef9eef95f750666000d68c5196aa7e09"
         and failure["actual"]["run_id"] == 52177365033
         and failure["actual"]["job_id"] == 161346480951
         and failure["stage"]["returncode"] == 1 and failure["source_line"] == 1508
         and failure["private_declaration"] == "incoming_twentyone_bounds"
         and failure["new_object"] is failure["replay"] is failure["imported_audit"] is False
         and failure["accepted_count_unchanged"] == 62
         and ledger["counts"] == {"original_log":1,"artifact":0,"compact_decoder":1,"original_verifier":1}
         and ledger["actual_conclusion"] == "failure" and ledger["native_admission"] is False
         and closed["closed_originals"] == ledger
         and closed["task"]["status"] == "failed" and closed["task"]["resultEventId"] == 11161,
         "Closed prior failed attempt is not preserved separately")
    isolated = read_json(packet / "incoming21_source/isolated/LEAN_VERIFICATION.json")
    need(isolated["full_endpoint_compiled"] is False and isolated["accepted_count"] == 62
         and len(isolated["stages"]) == 3 and all(x["returncode"] == 0 for x in isolated["stages"])
         and isolated["axioms"] == ["propext","Quot.sound"],
         "Private-helper evidence must not imply full endpoint native acceptance")


def preflight(packet, pins):
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None
         and type(TASK) is str and type(NATIVE_FENCE) is int,
         "Actual admitted62 provider and exact owned TwentiethFourteen claim are required")
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-fourteen-three-nine-seven-twentieth-fourteen-normalized-native-20261225.yml",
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
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE61_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","NINE61_ADMISSION_BINDING.json",
        "ONE_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED62_HANDOFF.json",
        "ACCEPTED_SUPPLIER_FULL_TYPES.json","NINE61_PROVIDER_LOCATORS.json","ACCEPTED62_MANIFEST_DELTA.json",
        "CONTROLLER_DELTA.json","WORKFLOW_DELTA.json","CONFIG_DELTA.json"}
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
         and review.get("status") == "PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH_FOURTEEN62_NORMALIZED_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED62_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":62},"Exact operative review/closure descriptors differ")
    claim = read_json(packet/"ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == NATIVE_FENCE
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == NATIVE_FENCE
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
             and pair_bindings["candidate"] == authority["bindings_candidate"]
             and set(pair_bindings["candidate"]) == {"commit","tree","root","packet_tree"}
             and pair_bindings["candidate"] == {k:source_review["candidate"][k]
                 for k in ("commit","tree","root","packet_tree")}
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
             and type(source_review["additional_public_premises"]) is int
             and source_review["additional_public_premises"] == 0
             and source_review["new_public_premises"] == []
             and source_review["native_acceptance"] is False and source_review["new_object"] is None,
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
         and len(intake["modules"]) == 62, "Sixty-two original inputs were not restored")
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
                      accepted_three_fifteenth_count=1, accepted_seventeenth_count=1, accepted_eighteenth_count=1,
                      accepted_eighteenth_case_count=1, accepted_twentieth_count=1,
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
        record["acceptance_scope"] = "Only the SevenTwentiethFourteen original17/14/five full endpoint. Exactly62 genuinely admitted inputs remain unchanged and restore-only, including NineExclusion. Historical failed attempts remain unchanged. No accepted recompilation/replay, canonical key or main publication."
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
