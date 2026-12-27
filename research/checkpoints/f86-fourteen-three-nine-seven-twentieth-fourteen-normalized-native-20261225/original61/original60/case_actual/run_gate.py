#!/usr/bin/env python3
"""Disabled Case38 repair gate: current low-carry authority, exact archived proof inverses, unchanged measured diagnostic limits."""
import fcntl
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time
import zipfile

sys.dont_write_bytecode = True
SCHEMA = 'p196-r64-eighteenth-case-declaration-progress-native-v1'
TASK = "p196-r64-eighteenth-case-declaration38-low-carry-native-59-1-1"
NATIVE_FENCE = 1
BRANCH = "research/f86-eighteenth-case-declaration38-low-carry-native-20261225"
SCOPE = {"accepted_inputs": 59, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
ORIGINAL_LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 300, 'wall_seconds': 300, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original58/run_gate.py", "original58/original57/run_gate.py", "original58/original57/original56/run_gate.py", "original58/original57/original56/original54/run_gate.py", "original58/original57/original56/original54/original51/run_gate.py", "original58/original57/original56/original54/original51/original50/run_gate.py", "history/case59_timeout_actual/run_gate.py", "history/case59_context_timeout_actual/run_gate.py", "history/scalar59_diagnostic_baseline/run_gate.py", "history/diagnostic59_actual/run_gate.py", "history/declaration39_actual/run_gate.py")
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport","6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3","9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_case_exclusion_support"}
EXACT_TARGET_IMPORTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"]}
EXACT_SIGNATURES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": {"explicit_arguments": 17, "proof_premises": 14, "conclusion_implications": 5, "explicit_argument_names": ["t", "ht", "d", "L", "hcan", "hL", "hcU", "hcT", "hcR", "hQ", "hg", "h0", "h1", "h2", "hpal", "hQone", "hUthree"], "source_print_names": ["actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_case_exclusion_support"], "audit_print_names": ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_case_exclusion_support"]}}
CURRENT_SOURCE_REVIEW_COMPLETE = True
CURRENT_DIAGNOSTIC_REVIEW_COMPLETE = True
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport":{"review_commit":"ff9289c85543b7c981d1df0e3806e03d834065e9","candidate_commit":"a223cfcb0f566c413e8e4d089dd08f42aa564d7f","file":"scalar_source_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":56335,"sha256":"27549ab7cdcb326c242ab8f7d0b292e09a5e46696d4d72efe4c6bde07dfc9276","git_blob_sha1":"8fa421a57b7e499ed65622dac1209ff521d964a4","mode":"100644","bindings_file":"scalar_source_review/REVIEW_INPUT_BINDINGS.json","bindings_bytes":32415,"bindings_sha256":"fedb5dec6cebcad5dd90338e2a58d24b6ddcc743833d2de3ded4f664e7af5870","bindings_git_blob_sha1":"ffbc6e1a15ab06b02c97074c2a00f246594533d8","exact_source_scope":{"new_modules":1,"endpoints":1},"source_file":"scalar_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt","audit_file":"scalar_source/draft/FullTypeAudit.lean.txt","public_telescope_schema":"\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)","public_telescope_kind":"string","review_import_fields":{},"review_source":{"file":"draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt","bytes":99899,"sha256":"a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7","git_blob_sha1":"0296d62a284a8d427d408aed6b280b456fdb9c45","mode":"100644","path":"research/checkpoints/f86-eighteenth-case-scalar-projection-repair-source-20261225/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"},"review_audit":{"file":"draft/FullTypeAudit.lean.txt","bytes":13914,"sha256":"9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9","git_blob_sha1":"9ca5c0f49b0bcfcfc71544c4fa6409315537b7e2","mode":"100644","path":"research/checkpoints/f86-eighteenth-case-scalar-projection-repair-source-20261225/draft/FullTypeAudit.lean.txt"},"check_count":1464,"bindings_candidate":{"commit":"a223cfcb0f566c413e8e4d089dd08f42aa564d7f","root":"research/checkpoints/f86-eighteenth-case-scalar-projection-repair-source-20261225","packet_tree":"9f54f67bf9a83eefd11f0d2a7fe0fa6e64caeb37","whole_tree":"35f57eacffb01cf1efc9ebd57e8f35f43afe0ffc"},"companion_current_candidate":"a223cfcb0f566c413e8e4d089dd08f42aa564d7f","companion_root":"research/checkpoints/f86-eighteenth-case-scalar-projection-repair-source-20261225","companion_complete_text_count":48,"companion_identity_map_file":"ACTUAL_GIT_INPUTS.json"}}
CURRENT_PROVIDER_INTERFACE_COMPLETE = True
ADMISSION_COMMIT = "d8bffbc9d22b4c529aeb0799afa286e3b28e38ad"
ACCEPTED_PREFIX = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"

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


def validate_reviewed_eighteenth58(packet, pins, helper, restore):
    """Read exact prior accepted58 DATA only; never call its main or preflight."""
    binding = read_json(packet / "EIGHTEENTH58_ADMISSION_BINDING.json")
    need(binding.get("resolved") is True and CURRENT_PROVIDER_INTERFACE_COMPLETE is True,
         "Actual Eighteenth original evidence and genuine Root admission remain unresolved")
    prior = packet / "original58"
    prior_pins = read_json(prior / "gate_pins.json")
    prior_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    expected = binding["actual_baseline"]
    preservation = read_json(packet / "BASELINE58_PRESERVATION.json")
    rows = preservation["rows"]
    need(expected["head"] == preservation["head"] == binding["original_run"]["head"]
         and expected["head"] == "5612974443bd9191dcbc5f43bc05e3c87a273f20"
         and expected["packet_tree"] == preservation["packet_tree"]
         and expected["packet_tree"] == "1674a4b75ca961547330a4408e3d18c21d5d7263"
         and preservation["mapping_prefix"] == "original58/"
         and len(rows) == preservation["file_count"] == expected["file_count"] == 3373
         and len({r["path"] for r in rows}) == len(rows)
         and {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
             == {r["path"] for r in rows}
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Exact actual Eighteenth58 bootstrap inventory differs")
    for row in rows:
        path = prior / relative(row["path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and hashlib.sha256(raw).hexdigest() == row["sha256"] == pins["files"]["original58/"+row["path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Changed prior Eighteenth58 body: "+row["path"])
    need(digest(prior/"gate_pins.json") == expected["pins_sha256"]
         and digest(prior/"run_gate.py") == "eb82bd3866206f45ba22fe44f2d15c722867ac0057647a524a0f449ec07346f2"
         and digest(prior/"WORKFLOW.yml") == "7054bca8d4314bd1aa872493810f0debf72ddd0fb2a3b648553633e7bd17a6f2"
         and prior_pins["schema"] == "p196-r64-eighteenth-carry-modulo-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":58,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and prior_pins["limits"] == ORIGINAL_LIMITS and prior_pins["runtime"] == pins["runtime"]
         and set(prior_pins["files"]) | {"gate_pins.json"} == {r["path"] for r in rows}
         and all(prior_pins["files"].get(r["path"]) == r["sha256"]
                 for r in rows if r["path"] != "gate_pins.json"),
         "Actual Eighteenth58 code, runtime, resources or map differ")
    need(digest(prior/"INDEPENDENT_CONTROL_REVIEW.json") == expected["control_review_sha256"]
         and expected["control_review_commit"] == "b22d60e9d99faf365c398d714c27ced2e4930f53"
         and expected["control_review_sha256"] == "e5f3a4d69c10ba24a32523e41c32746f99b68af905b7384d0a1fd35d94e70fe1"
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHTEENTH_CARRY_MODULO58_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["candidate"]["commit"] == "5904fa489d41acec30c233287ce84a397a18975c"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == ORIGINAL_LIMITS
         and prior_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and prior_review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED58_HANDOFF.json"]
         and prior_review["native_acceptance"] is False,
         "Genuine prior Eighteenth58 controls differ")
    baseline = load_helper(prior,"run_gate")
    need(prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in baseline.CODE},
         "Prior Eighteenth58 historical CODE mapping differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Append the exact Root-admitted Eighteenth using the actual top-level receipt schema."""
    old_handoff,old_manifest,old_modules,old_graph = validate_reviewed_eighteenth58(packet,pins,helper,restore)
    binding = read_json(packet/"EIGHTEENTH58_ADMISSION_BINDING.json")
    need(binding["resolved"] is True and binding["admission"]["commit"] == ADMISSION_COMMIT,
         "Unresolved or substituted Eighteenth admission")
    ap = packet / relative(binding["admission"]["file"])
    raw = ap.read_bytes()
    need(regular(ap) and len(raw) == binding["admission"]["bytes"]
         and digest(ap) == binding["admission"]["sha256"]
         and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == binding["admission"]["git_blob_sha1"],
         "Whole genuine Root native admission differs")
    acceptance = read_json(ap)
    original_review_path = packet / relative(binding["original_review"]["file"])
    original_review = read_json(original_review_path)
    context = read_json(packet/"eighteenth_admission/RETAINED_NATIVE_CONTEXT.json")
    admitted_graph = read_json(packet/"eighteenth_admission/ADMITTED_SOURCE_GRAPH.json")
    run_path = packet / relative(binding["custody"]["run_file"])
    run = read_json(run_path)
    component = read_json(packet/"ONE_ACCEPTED_COMPONENT.json")
    accepted = component["accepted_record"]
    manifest = read_json(packet/"accepted_imports.json")
    handoff = read_json(packet/"ACCEPTED59_HANDOFF.json")
    resolution = read_json(packet/"DEPENDENCY_ADMISSION_RESOLUTION.json")
    contract = read_json(packet/"ACCEPTED_SUPPLIER_FULL_TYPES.json")
    endpoint = contract["endpoint"]
    expected_scope = {"accepted_inputs":58,"new_modules":1,"new_endpoints":1,"native_stages":3}
    actual = acceptance["actual"]
    need(acceptance["schema"] == 1
         and acceptance["status"] == "ROOT_ACCEPTED_EXACT_EIGHTEENTH_CARRY_MODULO_NATIVE_ORIGINAL"
         and acceptance["native_acceptance"] is True
         and acceptance["admission_owner"] == {"agent":64,"owner":"bowen"}
         and acceptance["scope"] == {"accepted_inputs_before":58,"newly_admitted_modules":1,
             "newly_admitted_full_endpoints":1,"admitted_source_context_after":59,"native_stages":3}
         and acceptance["source_authority"] == binding["source_control_authorities"]
         and actual == binding["original_run"]
         and actual["original_custody"] == binding["original_selected_custody"]
         and actual["head"] == binding["actual_baseline"]["head"]
         and (actual["run_id"],actual["job_id"],actual["attempt"]) == (52065923517,160989408155,1)
         and actual["artifact"]["original_requests"] == 0
         and actual["artifact"]["whole_archive_verified"] is False
         and acceptance["prior_accepted_source_compilations"] == acceptance["prior_accepted_replays"] ==
             acceptance["canonical_key_updates"] == 0
         and acceptance["main_or_canonical_ref_changed"] is False,
         "Actual top-level Root admission schema or original identity differs")
    need(digest(original_review_path) == binding["original_review"]["sha256"] ==
             acceptance["current_original_review"]["sha256"]
         and original_review_path.stat().st_size == acceptance["current_original_review"]["bytes"]
         and acceptance["current_original_review"]["commit"] == "5021cb1795deb150b1b69ed9d0b0b59b672132e1"
         and original_review["schema"] == 1
         and original_review["status"] == "PASS_INDEPENDENT_EIGHTEENTH58_ORIGINAL_DATA_REVIEW"
         and original_review["native_acceptance"] is False
         and original_review["actual"] == actual
         and original_review["scope"] == expected_scope
         and original_review["verification"]["actual_checks"] == acceptance["independent_actual_original_checks"] == 12254
         and original_review["verification"]["actual_failed"] == 0
         and original_review["verification"]["frozen_checker_changed_after_originals"] is False
         and original_review["verification"]["reviewer_native_execution"] ==
             original_review["verification"]["reviewer_controller_or_helper_execution"] ==
             original_review["verification"]["reviewer_model_execution"] ==
             original_review["verification"]["reviewer_provider_requests"] ==
             original_review["verification"]["reviewer_ref_mutations"] == 0
         and acceptance["root_reexecuted_independent_suite"] is False,
         "Genuine independent original review differs or its role is relabelled")
    need(regular(run_path) and run_path.stat().st_size == binding["custody"]["run_bytes"]
         and digest(run_path) == binding["custody"]["run_sha256"] == context["original_controller_receipt"]["sha256"]
         and context["original_controller_receipt"]["commit"] == binding["custody"]["commit"]
         and run["schema"] == "p196-r64-eighteenth-carry-modulo-native-v1-receipt"
         and run["source_commit"] == binding["actual_baseline"]["head"]
         and run["pins_sha256"] == digest(packet/"original58/gate_pins.json")
         and run["status"] == "passed" and run["scope"] == expected_scope
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["stages"]) == 3 and len(run["targets"]) == 1
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False and run["runtime"] == pins["runtime"],
         "Original complete three-stage native receipt differs")
    native_target = run["targets"][0]
    rel = helper.module_path(ACCEPTED_PREFIX,".olean").as_posix()
    objects = {rel:acceptance["new_object"]["sha256"]}
    snapshot = {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
    need(acceptance["source"]["module"] == native_target["module"] == ACCEPTED_PREFIX
         and acceptance["source"]["endpoint"] == endpoint and native_target["status"] == "passed"
         and acceptance["source"]["sha256"] == native_target["source_sha256"] == contract["source"]["sha256"]
         and acceptance["audit"]["sha256"] == native_target["audit_sha256"] == contract["audit"]["sha256"]
         and acceptance["new_object"]["sha256"] == native_target["object_sha256"] == objects[rel]
         and acceptance["complete_source_type"] == original_review["complete_source_type"] == contract["complete_source_type"]
         and acceptance["complete_literal_audit_type"] == original_review["complete_literal_audit_type"] == contract["complete_literal_audit_type"]
         and acceptance["public_telescope"] == contract["public_telescope"]
         and (acceptance["original_binders"],acceptance["original_premises"],acceptance["conclusion_implications"]) == (17,14,5)
         and type(acceptance["additional_public_premises"]) is int
         and acceptance["additional_public_premises"] == 0
         and acceptance["trace_and_key"]["trace_sha256"] is native_target["trace_sha256"] is None
         and acceptance["trace_and_key"]["canonical_replay_key"] is native_target["canonical_replay_key"] is None
         and acceptance["trace_and_key"]["trace_absent_from_original_export_manifest"] is True
         and acceptance["endpoint_axioms"] == ["propext","Classical.choice","Quot.sound"]
         and native_target["endpoint_axioms"] == {endpoint:acceptance["endpoint_axioms"]}
         and original_review["actual_axioms"] == {endpoint:acceptance["endpoint_axioms"]}
         and len(acceptance["stages"]) == 3
         and run["accepted_import_snapshot"] == context["accepted_import_snapshot"] == snapshot
         and len(snapshot) == run["accepted_import_count"] == context["accepted_previous"]["count"] == 58
         and context["accepted_previous"]["manifest_sha256"] == digest(packet/"original58/accepted_imports.json")
         and [(s["module"],s["stage"]) for s in run["stages"]] ==
             [(ACCEPTED_PREFIX,s) for s in ("compile","official_replay","imported_audit")],
         "Original full17/14/five, exact numeric zero, axioms or accepted58 snapshot differs")
    need(acceptance["limits"] == ORIGINAL_LIMITS
         and acceptance["runtime"]["manifest"]["sha256"] == RUNTIME_SHA
         and acceptance["runtime"]["record_hash"] == RUNTIME_RECORD_SHA
         and acceptance["runtime"]["guard_entries"] == 5151
         and acceptance["runtime"]["declared_records"] == 5145
         and acceptance["runtime"]["regular_files"] == 4672,
         "Root original runtime/resource qualification differs")
    for index,stage in enumerate(run["stages"]):
        pc = stage["postcheck"]
        stage_projection = acceptance["stages"][index]
        need(set(stage_projection) == {"module","stage","command","cwd","status","returncode","seconds","log","log_sha256"}
             and {k:stage[k] for k in stage_projection} == stage_projection
             and stage["status"] == "passed" and stage["returncode"] == 0 and stage["seconds"] > 0
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 58
             and pc["new_object_hashes"] == objects and pc["failures"] == [] and pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":58}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145 and pc["runtime"]["declared_regular_files"] == 4672
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and all(pc["runtime"][k] == [] for k in ("missing","extra","changed")),
             "Original stage command, cumulative objects, modes or runtime differs")
        log = packet / relative(binding["custody"]["evidence_prefix"]) / relative(stage["log"])
        need(regular(log) and digest(log) == stage["log_sha256"],"Whole original stage log differs")
        if stage["stage"] == "imported_audit":
            target_for_axioms = {"endpoints":[endpoint],"audit_print_names":{endpoint:endpoint}}
            need(helper.parse_axioms(log.read_text(),target_for_axioms) == native_target["endpoint_axioms"],
                 "Whole original standard-axiom output differs")
    projection = read_json(packet/"eighteenth58_custody/COMPACT_PROJECTION_RECEIPT.json")
    projection_rows = {r["path"]:r for r in projection["files"]}
    providers = component["providers"]
    need(projection["file_count"] == len(projection_rows) == 9
         and projection["native_acceptance"] is False
         and projection["provider_requests"] == 0
         and component["root_acceptance_commit"] == ADMISSION_COMMIT
         and component["original_native_target_record"] == native_target
         and component["root_actual_schema"] == acceptance["status"],
         "Derived provider record is not joined to original evidence and actual Root schema")
    for role in ("source","audit","object"):
        root_field = acceptance["new_object" if role == "object" else role]
        member = root_field["path"] if role == "object" else root_field["original_custody_path"][len("selected_originals/"):]
        observed = projection_rows[member]
        expected = {"kind":"repository_file","repository":"taco-jpg/p196-algorithm",
            "commit":binding["custody"]["commit"],"path":binding["custody"]["root"]+"/selected_originals/"+member,
            "bytes":observed["bytes"],"sha256":observed["sha256"],"git_blob_sha1":observed["git_blob_sha1"],
            "mode":"100644","crc32":observed["crc32"],"original_zip_mode":observed["original_zip_mode"],
            "original_zip_mode_raw":observed["original_zip_mode_raw"],
            "original_permission_mode":observed["original_permission_mode"]}
        need(providers[role] == expected
             and root_field["bytes"] == observed["bytes"]
             and root_field["sha256"] == observed["sha256"]
             and root_field["git_blob_sha1"] == observed["git_blob_sha1"]
             and root_field["original_zip_mode_raw"] == observed["original_zip_mode_raw"] == 33188
             and root_field["original_permission_mode"] == observed["original_permission_mode"] == observed["original_zip_mode"] == 420
             and (role == "object" or observed["bytes"] == contract[role]["bytes"]),
             "Actual saved original provider, raw mode or permission mode differs")
        local = packet/"eighteenth58_custody/selected_originals"/relative(member)
        body = local.read_bytes()
        need(regular(local) and len(body) == observed["bytes"] and digest(local) == observed["sha256"]
             and hashlib.sha1(b"blob "+str(len(body)).encode()+b"\0"+body).hexdigest() == observed["git_blob_sha1"],
             "Whole actual original provider body differs")
        if role != "audit":
            need(accepted[role] == {**expected,"git_blob":expected["git_blob_sha1"]},
                 "Accepted source/object provider loses original fields")
    need(accepted["module"] == ACCEPTED_PREFIX
         and accepted["imports"] == contract["source_imports"] == admitted_graph["graph"][ACCEPTED_PREFIX]
         and accepted["original_acceptance"]["commit"] == ADMISSION_COMMIT
         and accepted["original_acceptance"]["receipt"]["sha256"] == digest(ap)
         and accepted["original_acceptance"]["root_schema"] == acceptance["status"]
         and accepted["original_acceptance"]["source_authority"] == acceptance["source_authority"]
         and accepted["original_acceptance"]["actual"] == acceptance["actual"]
         and accepted["original_acceptance"]["scope"] == acceptance["scope"]
         and accepted["original_acceptance"]["original_native_target_record"] == native_target
         and accepted["original_acceptance"]["complete_source_type"] == acceptance["complete_source_type"]
         and accepted["original_acceptance"]["complete_literal_audit_type"] == acceptance["complete_literal_audit_type"]
         and accepted["original_acceptance"]["public_telescope"] == acceptance["public_telescope"]
         and accepted["original_acceptance"]["additional_public_premises"] == 0
         and accepted["original_acceptance"]["qualifications"] == acceptance["qualifications"]
         and accepted["original_acceptance"]["trace_and_key"] == acceptance["trace_and_key"],
         "Derived accepted record loses actual Root schema, original type or qualifications")
    need(manifest["imports"] == old_manifest["imports"]+[accepted]
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"]
         and manifest["accepted_roots"] == old_manifest["accepted_roots"]+[ACCEPTED_PREFIX]
         and manifest["authority"] == {**old_manifest["authority"],"historical58_authority_unchanged":True,
             "current_extension":"eighteenth_extension_authority"}
         and all(manifest[k] == v for k,v in old_manifest.items() if k.endswith("_extension_authority")),
         "Original58 import/provider/authority records changed")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    need(len(modules) == 59 and graph == {**old_graph,ACCEPTED_PREFIX:contract["source_imports"]}
         and graph == admitted_graph["graph"] == context["source_graph"]
         and acceptance["source_closure"] == {"nodes":59,"project_edges":96,"standard_edges":5,"reachable_nodes":59,"unreachable":[]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["accepted_inputs"] == 59 and closure["new_modules"] == closure["endpoints"] == 1
         and closure["native_stages"] == 3 and closure["total_nodes"] == len(full_graph) == 60
         and closure["project_edges"] == sum(i not in ("Std","Init") for v in full_graph.values() for i in v) == 97
         and closure["standard_edges"] == sum(i in ("Std","Init") for v in full_graph.values() for i in v) == 5
         and handoff["original58_head"] == binding["actual_baseline"]["head"]
         and handoff["original58_manifest_sha256"] == digest(packet/"original58/accepted_imports.json")
         and handoff["accepted59_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_prefix_acceptance_commit"] == resolution["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and handoff["new_scope"] == SCOPE and handoff["new_consumers_accepted"] is False
         and handoff["all_original_accepted_stages_restore_only"] is True,
         "Exact admitted59 closure or new source-only target boundary differs")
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


def validate_current_source_boundary(packet, pins, files, targets, helper):
    """Bind the full repaired source packet, genuine review and Root authentication; preserve frozen historical pending labels."""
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
         and len(binding["graft_prefixes"]) == 3
         and all(a["source_file"] in seen and a["audit_file"] in seen and a["file"] in seen
                 and a["bindings_file"] in seen for a in EXACT_SOURCE_AUTHORITIES.values()),
         "Exact complete repaired source, review and Root authentication coverage differs")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    need(resolution["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["source_reviews_are_not_native_admission"] is True
         and resolution["current_new_source_order"] == [t["module"] for t in targets]
         and resolution["current_accepted_input_count"] == 59
         and resolution["supplier_native_accepted_now"] is True
         and resolution["supplier_native_admission"] == ADMISSION_COMMIT,
         "Actual admitted predecessors and new source-only consumers are not separated")
    root = read_json(packet / "scalar_root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    review = read_json(packet / "scalar_source_review/INDEPENDENT_SOURCE_REVIEW.json")
    need(files["scalar_root_source_authentication/ROOT_SOURCE_AUTHENTICATION.json"] == "0d4508d694a0837d6e40e791a406f96cef09d3e2bfb2d90c9fe183a2ff883eab"
         and pins["root_current_source_authentication"] == "c6d9a34677281d485aa4c463891a9e193bb87335"
         and root["schema"] == 1 and root["status"] == "PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"
         and root["candidate"] == review["candidate"] == {"commit":"a223cfcb0f566c413e8e4d089dd08f42aa564d7f","root":"research/checkpoints/f86-eighteenth-case-scalar-projection-repair-source-20261225","packet_tree":"9f54f67bf9a83eefd11f0d2a7fe0fa6e64caeb37","whole_tree":"35f57eacffb01cf1efc9ebd57e8f35f43afe0ffc"}
         and root["candidate_coverage"]["files"] == 247
         and root["candidate_coverage"]["bytes"] == 11145055
         and root["genuine"]["commit"] == "ff9289c85543b7c981d1df0e3806e03d834065e9"
         and root["genuine"]["packet_tree"] == "fa1a251dd2b37cdbdf31920c1d0a37ad1a1eb512"
         and (root["genuine"]["files"],root["genuine"]["bytes"],root["genuine"]["own_files"]) == (67,2527612,16)
         and root["genuine"]["main"]["sha256"] == files["scalar_source_review/INDEPENDENT_SOURCE_REVIEW.json"]
         and root["genuine"]["bindings"]["sha256"] == files["scalar_source_review/REVIEW_INPUT_BINDINGS.json"]
         and root["source"] == review["source"] and root["audit"] == review["audit"]
         and root["module"] == targets[0]["module"] and root["endpoint"] == targets[0]["endpoints"][0]
         and root["full_source_type"] == review["complete_source_type"]
         and root["full_literal_type"] == review["complete_literal_audit_type"]
         and root["public_telescope"] == review["public_telescope"]
         and root["scope"] == {"accepted_inputs":59,"pending_inputs":0,"new_modules":1,"endpoints":1,"nodes":60,"project_edges":97,"standard_edges":5,"original_binders":17,"original_premises":14,"conclusion_implications":5,"additional_public_premises":[]}
         and root["pending_dependencies"] == []
         and root["reproduction"]["status"] == "PASS_ROOT_BOUNDED_CURRENT_SOURCE_AUTHENTICATION"
         and (root["reproduction"]["Root_binding_checks"],root["reproduction"]["Root_exact_delta_checks"],
              root["reproduction"]["genuine_independent_checks"],root["reproduction"]["genuine_author_checks_exactly_reproduced"],
              root["reproduction"]["genuine_schema_checks"]) == (36,2,1464,549,31)
         and root["reproduction"]["Root_reexecuted1464"] is False
         and root["reproduction"]["Root_reexecuted549"] is False
         and root["reproduction"]["historical_suites_reexecuted"] is False
         and root["public_statement_unchanged"] is review["public_statement_unchanged"] is True
         and root["public_proof_changed"] is review["public_proof_changed"] is True
         and root["entire_public_suffix_unchanged"] is review["entire_public_suffix_unchanged"] is False
         and root["all44_declaration_headers_unchanged"] is True
         and root["unchanged_complete_declarations"] == 43 and root["unchanged_private_declarations"] == 42
         and root["unchanged_public_row_definitions"] == 1 and root["exact_proof_delta_groups"] == 27
         and root["new_private_scalar_helpers"] == 5 and root["new_private_scalar_omega"] == 9
         and root["public_omega_before"] == 48 and root["public_omega_after"] == 0
         and root["observed_hotspot"] is None and root["measured_runtime_improvement"] is None
         and root["resource_limits"] == ORIGINAL_LIMITS and root["resource_change"] is False
         and root["compiled"] is False and root["native_acceptance"] is None
         and root["approved_for_native"] is False and root["new_object"] is None,
         "Exact current scalar-projection source authentication or uncompiled boundary differs")


def validate_diagnostic_instrumentation(packet, pins, files, target, source_text, audit_text):
    """Recover exact scalar proof bytes; separately require the current direct-handle source review."""
    descriptor = read_json(packet / "CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json")
    need(descriptor["schema"] == 1 and descriptor["candidate"] == {"commit":"9eb31e62412a27013a7d6c1e2bf929142ac632c5","root":"research/checkpoints/f86-eighteenth-case-declaration-progress-source-20261225","packet_tree":"058d3857cbd6d0603a8efe5d09f2eb134905daa8","whole_tree":"43474a8ef2666d77846306498e91f02d529cb9bb"}
         and descriptor["baseline_source_commit"] == "a223cfcb0f566c413e8e4d089dd08f42aa564d7f"
         and descriptor["baseline_source_review"] == "ff9289c85543b7c981d1df0e3806e03d834065e9"
         and descriptor["baseline_Root_source_authentication"] == "c6d9a34677281d485aa4c463891a9e193bb87335"
         and descriptor["native_acceptance"] is None,
         "Exact diagnostic and original scalar authorities differ")
    delta = read_json(packet / "diagnostic_source/INSTRUMENTATION_DELTA.json")
    manifest = read_json(packet / "diagnostic_source/SOURCE_MANIFEST.json")
    logging = read_json(packet / "diagnostic_source/LOGGING_REQUIREMENTS.json")
    need(files["diagnostic_source/INSTRUMENTATION_DELTA.json"] == "634bf902f32fa6cc64c9db5a442d2874499866dc12212d5d5406b12533005548"
         and delta["schema"] == 2 and delta["status"] == "DIRECT_OS_HANDLE_APPEND_AND_FLUSH_INSERTIONS_ONLY"
         and delta["marker_count"] == len(delta["markers"]) == 50
         and delta["declared_operations"] == ["IO.FS.Handle.mk /dev/stdout in append mode",
             "Handle.putStr of a fixed literal with terminal LF", "Handle.flush on that direct handle"]
         and delta["no_tactic_changes"] is delta["no_new_premises"] is delta["baseline_proof_unchanged"] is True,
         "Exact physical marker contract differs")
    base = source_text
    for marker in delta["markers"]:
        need(base.count(marker["text"]) == 1, "Missing or duplicate fixed marker")
        base = base.replace(marker["text"], "", 1)
    original = (packet / "scalar_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt").read_bytes()
    need(base.encode() == original and len(original) == 99899
         and hashlib.sha256(original).hexdigest() == "a59c938254c9f406b380db7c078a6b546ca7432f45ed928caf62da219b721ea7",
         "Exact inverse does not recover the reviewed scalar source")
    declarations = list(re.finditer(r"(?m)^(?:private\s+)?(?:theorem|lemma|def)\s+([^\s(:]+)", base))
    need(len(declarations) == 49 and base.count("#print axioms ") == 1
         and source_text.count("#eval do\n") == 50 and "set_option Elab.async false\n" in base,
         "Synchronous declaration or marker count differs")
    forward, previous, output_lines = [], 0, []
    for i, marker in enumerate(delta["markers"]):
        position = declarations[i].start() if i < 49 else base.index("#print axioms ")
        label = ("BEGIN "+str(i+1).zfill(2)+" "+declarations[i].group(1)
                 if i < 49 else "DECLARATIONS_COMPLETE 49")
        wanted = '#eval do\n  let h ← IO.FS.Handle.mk "/dev/stdout" .append\n  h.putStr "P196_CASE59_DECLARATION_PROGRESS '+label+'\\n"\n  h.flush\n\n'
        raw = wanted.encode()
        need(marker["index"] == i+1 and marker["offset"] == len(base[:position].encode("utf-16-le"))//2
             and marker["text"] == wanted and marker["bytes"] == len(raw)
             and marker["sha256"] == hashlib.sha256(raw).hexdigest()
             and marker["git_blob_sha1"] == hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
             and marker["mode"] == "100644" and position >= previous,
             "Fixed direct-handle command or declaration boundary differs")
        forward.extend((base[previous:position], wanted))
        output_lines.append("P196_CASE59_DECLARATION_PROGRESS "+label+"\n")
        previous = position
    forward.append(base[previous:])
    need("".join(forward) == source_text and descriptor["expected_compile_marker_lines"] == output_lines
         and manifest["schema"] == 2 and manifest["status"] == "SOURCE_ONLY_UNCOMPILED_DIRECT_HANDLE_DIAGNOSTIC"
         and manifest["source"]["sha256"] == target["source_sha256"]
         and manifest["audit"]["sha256"] == target["audit_sha256"]
         and manifest["baseline"]["source"] == delta["baseline_source"]
         and manifest["source"] == {"file": delta["current_source_file"], **delta["current_source"]}
         and manifest["unchanged_declarations"] == 49 and manifest["insertion_count"] == 50
         and manifest["exact_inverse"] is manifest["imports_unchanged"] is manifest["proof_terms_unchanged"] is manifest["source_options_unchanged"] is True
         and manifest["physical_output_requires_reviewed_append_logging"] is True
         and manifest["compiled"] is False and manifest["native_acceptance"] is None
         and hashlib.sha256(audit_text.encode()).hexdigest() == "9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9",
         "Current marked source, literal audit or inverse differs")
    need(logging == {"schema":1,"platform":"Linux","source_handle_path":"/dev/stdout",
              "source_handle_mode":"append","source_handle_physical_flush":True,
              "native_log_prior_absence_required":True,"native_log_symlink_absence_required":True,
              "native_log_open_mode":"ab","inherited_fd1_must_have_O_APPEND":True,
              "inherited_fd1_must_be_regular_file":True,"no_claim_of_current_gate_activation":True},
         "Exact physical-output logging requirements differ")
    validate_current_diagnostic_review(packet, pins, files, descriptor, target, source_text, audit_text)
    return original


def validate_current_diagnostic_review(packet, pins, files, descriptor, target, source_text, audit_text):
    need(descriptor["review_commit"] == pins["diagnostic_source_review_commit"] == "f67eb39d839c802adcfcabcd2a38657a29848604"
         and pins["diagnostic_source_commit"] == "9eb31e62412a27013a7d6c1e2bf929142ac632c5"
         and files["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"] == "179618a574fc77e284efabe172fb96ea1ddf11139d511769d7310f0e6e481879"
         and files["diagnostic_source_review/INDEPENDENT_BINDINGS.json"] == "79b5b2254b4b12fb86926c13753646a1896a69cb04e517bf92ec69d49cdc42cc",
         "Current genuine diagnostic source review pins differ")
    review = read_json(packet / "diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json")
    bindings = read_json(packet / "diagnostic_source_review/INDEPENDENT_BINDINGS.json")
    seen = set()
    for graft in descriptor["grafts"]:
        prefix = graft["prefix"]
        root = packet / relative(prefix)
        expected = {row["path"] for row in graft["rows"]}
        need(len(expected) == len(graft["rows"]) == graft["file_count"]
             and {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} == expected
             and not any(p.is_symlink() for p in root.rglob("*")),
             "Current complete diagnostic graft inventory differs")
        for row in graft["rows"]:
            name = prefix+"/"+row["path"]
            path = packet / relative(name)
            raw = path.read_bytes()
            need(name not in seen and row["mode"] == "100644" and regular(path)
                 and len(raw) == row["bytes"] and digest(path) == row["sha256"] == files[name]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
                 "Whole diagnostic source/review identity differs: "+name)
            seen.add(name)
    need({g["prefix"]:g["file_count"] for g in descriptor["grafts"]} ==
             {"diagnostic_source":22,"diagnostic_source_review":41},
         "Complete current diagnostic source/review coverage differs")
    endpoint = target["endpoints"][0]
    short = endpoint.rsplit(".",1)[1]
    source_type = source_text.split("theorem "+short,1)[1].split(" := by",1)[0]
    audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
    need(review["schema"] == bindings["schema"] == 1 and review["status"] == "PASS_UNCOMPILED"
         and review["candidate"] == bindings["candidate"] == descriptor["candidate"]
         and set(review["candidate"]) == {"commit","root","packet_tree","whole_tree"}
         and review["source"] == bindings["source"] == descriptor["source"]
         and review["audit"] == bindings["audit"] == descriptor["audit"]
         and review["source"]["bytes"] == len(source_text.encode()) == target["source_bytes"]
         and review["source"]["sha256"] == target["source_sha256"]
         and review["audit"]["bytes"] == len(audit_text.encode()) == target["audit_bytes"]
         and review["audit"]["sha256"] == target["audit_sha256"]
         and review["module"] == target["module"] and review["endpoint"] == endpoint
         and review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
         and review["complete_source_type"] == review["full_type"] == source_type
         and review["complete_literal_audit_type"] == review["full_literal_type"] == audit_type
         and isinstance(review["public_telescope"], str)
         and review["public_telescope"] == EXACT_SOURCE_AUTHORITIES[target["module"]]["public_telescope_schema"]
         and (review["original_binders"],review["original_premises"],review["original_conclusion_implications"],review["conclusion_implications"]) == (17,14,5,5)
         and review["additional_public_premises"] == review["new_public_premises"] == []
         and review["whole_prior_conclusion_preserved"] is True,
         "Genuine diagnostic source identity or full original public boundary differs")
    need(review["instrumentation_only"] is review["public_statement_unchanged"] is True
         and review["public_proof_changed"] is review["entire_public_suffix_unchanged"] is False
         and review["all_declaration_headers_unchanged"] is review["all_declaration_bodies_unchanged"] is True
         and review["declarations"] == {"count":49,"private_count":47,"public_support_definitions":1,
              "public_endpoint_theorems":1,"all_headers_exact":True,"all_proof_bodies_exact":True}
         and review["instrumentation"]["marker_count"] == 50
         and review["instrumentation"]["proof_tactic_changes"] == review["instrumentation"]["new_project_imports"] == review["instrumentation"]["source_option_changes"] == 0
         and review["instrumentation"]["Elab_async"] is False
         and review["instrumentation"]["whole_inverse_to_scalar_source"] ==
             read_json(packet / "diagnostic_source/INSTRUMENTATION_DELTA.json")["baseline_source"],
         "Current instrumentation-only or complete original declaration boundary differs")
    source_rows = {row["path"]:row for g in descriptor["grafts"] if g["prefix"] == "diagnostic_source" for row in g["rows"]}
    review_rows = {row["path"]:row for g in descriptor["grafts"] if g["prefix"] == "diagnostic_source_review" for row in g["rows"]}
    need(len(bindings["current_body_coverage"]) == 22
         and len({row["path"] for row in bindings["current_body_coverage"]}) == 22
         and len(bindings["complete_review_input_bindings"]) == 30
         and len({row["path"] for row in bindings["complete_review_input_bindings"]}) == 30,
         "Current review companion coverage differs")
    for rows, expected in ((bindings["current_body_coverage"], source_rows),
                           (bindings["complete_review_input_bindings"], review_rows)):
        for row in rows:
            need(row["path"] in expected and all(row[key] == expected[row["path"]][key]
                 for key in ("bytes","sha256","git_blob_sha1","mode")),
                 "Complete current review input binding differs")
    need(bindings["main"] == {key:review_rows["INDEPENDENT_SOURCE_REVIEW.json"][key]
             for key in ("bytes","sha256","git_blob_sha1","mode")}
         and review["logging_requirements"] == read_json(packet / "diagnostic_source/LOGGING_REQUIREMENTS.json")
         and review["logging_requirements_binding"]["sha256"] == files["diagnostic_source/LOGGING_REQUIREMENTS.json"]
         and review["source_diagnostic_approval"] is True
         and review["controller_logging_guards_verified_here"] is False
         and review["diagnostic_output"]["implementation_review"] == "PASS_UNCOMPILED_WITH_MANDATORY_LOGGING_JOIN"
         and review["diagnostic_output"]["source_handles_bypass_thread_local_capture"] is True
         and review["diagnostic_output"]["append_uses_O_APPEND"] is True
         and review["diagnostic_output"]["handle_flush_calls_fflush"] is True
         and review["diagnostic_output"]["actual_markers_observed"] is False
         and review["diagnostic_output"]["actual_hotspot"] is None,
         "Source-only diagnostic logging authority differs")
    need((review["static_verification"]["check_count"],review["static_verification"]["failed"],
              review["static_verification"]["author_checks_reproduced"],review["static_verification"]["schema_checks"]) == (174,0,59,14)
         and review["static_verification"]["historical_suites_rerun"] is False
         and review["compiled"] is False
         and review["native_acceptance"] is review["new_object"] is review["control_approval"] is None,
         "Current source review is not the exact uncompiled diagnostic approval")


def validate_decl39_repair_authority(packet, pins, files, target, source_text, audit_text):
    """Bind the current proof approval, then recover the exact historical diagnostic authority."""
    descriptor = read_json(packet / "CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json")
    need(descriptor["schema"] == 1
         and descriptor["status"] == "CURRENT_DECLARATION39_PRIVATE_REPAIR_SOURCE_BINDING"
         and descriptor["candidate"] == {"commit":"cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4","root":"research/checkpoints/f86-eighteenth-case-declaration39-isolated-arithmetic-source-20261225","packet_tree":"726454f2941ca646b51a99da2bf033442a28adda","whole_tree":"a0815098dae27e896e61cc09b21cf9b2f529d728"}
         and descriptor["review_commit"] == pins["diagnostic_source_review_commit"] == "16ef8c685adee57d987e12c6ca0cbd46492b49f7"
         and pins["diagnostic_source_commit"] == descriptor["candidate"]["commit"]
         and descriptor["Root_authentication_commit"] == pins["diagnostic_root_source_authentication"] == "8eb96edd6b50ee80cc378a78526a06c473408979"
         and descriptor["private_repair_baseline_source_commit"] == "9eb31e62412a27013a7d6c1e2bf929142ac632c5"
         and descriptor["native_acceptance"] is None,
         "Current declaration39 source authority differs")
    need(files["repair_source/SOURCE_DELTA.json"] == "551cf4bdcabe8c6dd2f27101864aea006c20cf672b9235bb53f4cd7e40c5dfa7"
         and files["diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json"] == "59b8ef3ae15de780976cdb71100b6d1492ce18361717eb995513afbac86d3e79"
         and files["diagnostic_source_review/INDEPENDENT_BINDINGS.json"] == "cd1be96718f057c0aa8d94d5ea588dc415f1beb85302dc2204c22d3c63db6ebf"
         and files["diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"] == "fd6dcc70650ed90cf3c6f88bb72770de393a355dbf6bb7cf987f56ea6979031f"
         and files["declaration39_source_review_readback/SOURCE_READBACK.json"] == "d96541b00112140a0b818d50994c11ed66a1522f83cf67f0cbfc8449aef84c87",
         "Current genuine source, companion, Root or readback pin differs")
    review = read_json(packet / "diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json")
    bindings = read_json(packet / "diagnostic_source_review/INDEPENDENT_BINDINGS.json")
    root = read_json(packet / "diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    readback = read_json(packet / "declaration39_source_review_readback/SOURCE_READBACK.json")
    delta = read_json(packet / "repair_source/SOURCE_DELTA.json")
    need({g["prefix"]:g["file_count"] for g in descriptor["grafts"]} ==
             {"repair_source":94,"diagnostic_source_review":112,"diagnostic_root_authentication":1},
         "Complete current source authority graft counts differ")
    graft_rows = {}
    for graft in descriptor["grafts"]:
        prefix = graft["prefix"]
        directory = packet / relative(prefix)
        rows = {r["path"]:r for r in graft["rows"]}
        need(len(rows) == len(graft["rows"]) == graft["file_count"]
             and {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()} == set(rows)
             and not any(p.is_symlink() for p in directory.rglob("*")),
             "Current source authority inventory differs")
        for name,row in rows.items():
            path = directory / relative(name)
            raw = path.read_bytes()
            need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
                 and hashlib.sha256(raw).hexdigest() == row["sha256"] == files[prefix+"/"+name]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
                 "Current whole source authority body differs: "+prefix+"/"+name)
        graft_rows[prefix] = rows
    need(bindings["schema"] == 1 and bindings["candidate"] == review["candidate"] == descriptor["candidate"]
         and len(bindings["current_complete_coverage"]) == len(bindings["current_actual_rows"]) == 94
         and len({r["path"] for r in bindings["current_complete_coverage"]}) == 94
         and len({r["path"] for r in bindings["current_actual_rows"]}) == 94,
         "Current companion candidate or full coverage differs")
    for rows,keys in ((bindings["current_complete_coverage"],("bytes","sha256","git_blob_sha1","mode")),
                      (bindings["current_actual_rows"],("bytes","git_blob_sha1","mode"))):
        for row in rows:
            expected = graft_rows["repair_source"].get(row["path"])
            need(expected is not None and all(row[k] == expected[k] for k in keys),
                 "Current companion source identity differs")
    review_rows = readback["review_own_complete_reads"] + readback["review_aliases"]
    need(readback["status"] == "PASS_COMPLETE_GENUINE_DECLARATION39_SOURCE_REVIEW_READBACK"
         and readback["candidate"] == descriptor["candidate"]
         and readback["review"]["commit"] == descriptor["review_commit"]
         and readback["review"]["main"] == descriptor["review_main"]
         and len(review_rows) == len({r["path"] for r in review_rows}) == 112,
         "Current genuine whole-review readback differs")
    for row in review_rows:
        expected = graft_rows["diagnostic_source_review"].get(row["path"])
        need(expected is not None and all(row[k] == expected[k] for k in ("bytes","sha256","git_blob_sha1","mode")),
             "Current genuine review row differs")
    endpoint = target["endpoints"][0]
    short = endpoint.rsplit(".",1)[1]
    source_type = source_text.split("theorem "+short,1)[1].split(" := by",1)[0]
    audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
    need(review["schema"] == 1 and review["status"] == "PASS_UNCOMPILED"
         and set(review["candidate"]) == {"commit","root","packet_tree","whole_tree"}
         and review["source"] == descriptor["source"] and review["audit"] == descriptor["audit"]
         and target["source_file"] == "repair_source/"+review["source"]["file"]
         and target["audit_file"] == "repair_source/"+review["audit"]["file"]
         and review["source"]["bytes"] == len(source_text.encode()) == target["source_bytes"] == 108056
         and review["source"]["sha256"] == target["source_sha256"] == "4f01afbbb49088c0fa40beec8dce2210f2bb2ce03767446dc199e3d0a7eb914a"
         and review["audit"]["bytes"] == len(audit_text.encode()) == target["audit_bytes"] == 13914
         and review["audit"]["sha256"] == target["audit_sha256"] == "9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"
         and review["module"] == target["module"] and review["endpoint"] == endpoint
         and review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
         and review["complete_source_type"] == review["full_type"] == source_type
         and review["complete_literal_audit_type"] == review["full_literal_type"] == audit_type
         and isinstance(review["public_telescope"],str)
         and review["public_telescope"] == EXACT_SOURCE_AUTHORITIES[target["module"]]["public_telescope_schema"]
         and (review["original_binders"],review["original_premises"],review["original_conclusion_implications"],review["conclusion_implications"]) == (17,14,5,5)
         and review["additional_public_premises"] == review["new_public_premises"] == [],
         "Current genuine declaration39 source or full public type differs")
    need(review["scope"] == {"accepted_inputs":59,"pending_inputs":0,"new_modules":1,"endpoints":1,"total_nodes":60,"project_edges":97,"standard_edges":5}
         and review["public_statement_unchanged"] is review["entire_public_suffix_unchanged"] is True
         and review["private_proof_changed"] is review["instrumentation_unchanged"] is True
         and review["public_proof_changed"] is review["instrumentation_only"] is False
         and review["all_declaration_headers_unchanged"] is True
         and review["all_declaration_bodies_unchanged"] is False
         and review["declarations"] == {"total":49,"headers_unchanged":49,"other_bodies_unchanged":48,"changed_private_declaration":"future_eighteen_eighteen_scalar","changed_declaration_index":39,"new_declarations":0,"physical_markers_unchanged":50}
         and review["resources"] == LIMITS and review["resource_changes"] is False
         and review["performance_measured"] is review["compiled"] is False
         and review["native_acceptance"] is False and review["new_object"] is None
         and review["control_approval"] is False,
         "Current private-only proof repair, unchanged logging or source-only boundary differs")
    need(delta["schema"] == 1 and delta["status"] == "UNCOMPILED_TARGETED_PRIVATE_PROOF_REPAIR"
         and len(delta["operations"]) == 1 and bindings["exact_private_delta"] == delta
         and delta["exact_private_header"] is delta["unchanged_public_statement_and_proof"] is True
         and delta["unchanged_other_declarations"] == 48 and delta["unchanged_physical_markers"] == 50
         and delta["resources_changed"] is delta["performance_measured"] is False,
         "Exact current private-body delta differs")
    operation = delta["operations"][0]
    before, after = operation["before"], operation["after"]
    need(operation["declaration"] == "future_eighteen_eighteen_scalar"
         and len(before.encode()) == 1234 and hashlib.sha256(before.encode()).hexdigest() == "2a9e2ba39be8d9f8f4211e316f83df24bd28c7db4f5455027ef1315e3ec92f27"
         and len(after.encode()) == 1918 and hashlib.sha256(after.encode()).hexdigest() == "daa13f7fc19ef9160bde860d7a169c794512ecff8153664279c7bbead188ef87"
         and before.split(":= by",1)[0] == after.split(":= by",1)[0]
         and source_text.count(after) == 1,
         "Single private declaration header or reviewed proof body differs")
    original_diagnostic = source_text.replace(after,before,1)
    need(original_diagnostic.count(before) == 1
         and original_diagnostic.replace(before,after,1) == source_text
         and len(original_diagnostic.encode()) == 107372
         and hashlib.sha256(original_diagnostic.encode()).hexdigest() == "83ed632e6fa53f48a5e11b026f649c44257f6c7a4c6e59e746a3372b924bf8c7",
         "Private-body inverse does not recover the exact historical diagnostic source")
    declaration_rows = read_json(packet / "repair_source/DECLARATION_BINDINGS.json")["declarations"]
    need(len(bindings["declaration_span_bindings"]) == len(declaration_rows) == 49,
         "Current complete declaration bindings differ")
    markers = read_json(packet / "repair_source/PHYSICAL_MARKERS.json")["markers"]
    need(len(markers) == 50, "Current physical marker boundaries differ")
    for i, (actual, expected) in enumerate(zip(bindings["declaration_span_bindings"],declaration_rows)):
        need(actual["index"] == expected["index"] == i + 1
             and actual["name"] == expected["name"] == markers[i]["name"]
             and actual["same"] is (i != 38) and expected["body_changed"] is (i == 38),
             "Current declaration index/name/change semantics differ")
        for version, text in (("before",original_diagnostic),("after",source_text)):
            left, right = markers[i]["text"], markers[i+1]["text"]
            need(text.count(left) == text.count(right) == 1,
                 "Current declaration marker boundary is not unique")
            start, stop = text.index(left)+len(left), text.index(right)
            need(start <= stop, "Current declaration marker order differs")
            raw = text[start:stop].encode()
            for data, pin in ((raw,expected[version]),(b"\n"+raw,actual[version])):
                need(pin == {"bytes":len(data),"sha256":hashlib.sha256(data).hexdigest(),
                             "git_blob_sha1":hashlib.sha1(b"blob "+str(len(data)).encode()+b"\0"+data).hexdigest(),
                             "mode":"100644"},
                     "Author/reviewer declaration boundary binding differs")
    verification = review["static_verification"]
    need((verification["check_count"],verification["failed"],verification["author_current_check_count"],verification["historical_suites_rerun"]) == (253,0,516,0)
         and bindings["author_report"] == verification["author_exact_report"]
         and bindings["independent_report"] == verification["report"]
         and verification["author_exact_report"]["sha256"] == files["repair_source/AUTHOR_DATA_CHECKS.json"] == files["diagnostic_source_review/AUTHOR_DATA_REPRODUCED.json"]
         and verification["report"]["sha256"] == files["diagnostic_source_review/INDEPENDENT_DATA_CHECKS.json"],
         "Exact current genuine source DATA bindings differ")
    need(root["schema"] == 1 and root["status"] == "PASS_ROOT_AUTHENTICATION_OF_GENUINE_DECLARATION39_SOURCE_REVIEW"
         and root["candidate"] == descriptor["candidate"] and root["source"] == review["source"]
         and root["audit"] == review["audit"] and root["review_commit"] == descriptor["review_commit"]
         and root["review_binding"] == descriptor["review_main"]
         and root["readback_commit"] == "8530cc46554df3ca7ef0d423ff3dee61b62da31d"
         and root["readback_binding"]["sha256"] == files["declaration39_source_review_readback/SOURCE_READBACK.json"]
         and root["check_count"] == 32 and root["failed"] == []
         and root["private_proof_changed"] is root["instrumentation_unchanged"] is True
         and root["instrumentation_only"] is root["public_proof_changed"] is False
         and root["all_declaration_headers_unchanged"] == 49 and root["other_declaration_bodies_unchanged"] == 48
         and (root["original_binders"],root["original_premises"],root["original_conclusion_implications"]) == (17,14,5)
         and root["additional_public_premises"] == []
         and root["resources"] == review["resources"] == LIMITS
         and root["logging_requirements"] == review["logging_requirements"] ==
             read_json(packet / "repair_source/LOGGING_REQUIREMENTS.json")
         and root["compiled"] is root["native_acceptance"] is root["control_approval"] is root["performance_measured"] is False,
         "Exact current Root source authentication or unchanged operational boundary differs")
    historical = packet / "history/diagnostic59_actual"
    need(descriptor["historical_diagnostic_packet"] == "history/diagnostic59_actual"
         and digest(historical / "gate_pins.json") == "cc045967866e353e5158cce92fc723ca00dfc94ee77c960a458f6c461b1ddd13"
         and digest(historical / "TARGETS.json") == "09bddf62fe0b3a5c5e832de5a0f11dba0f70dee901f326568e93460dc850d875",
         "Historical source-validation context differs")
    historical_pins = read_json(historical / "gate_pins.json")
    historical_targets = read_json(historical / "TARGETS.json")["targets"]
    need(historical_targets == historical_pins["targets"] and len(historical_targets) == 1
         and original_diagnostic.encode() == (historical / relative(historical_targets[0]["source_file"])).read_bytes()
         and audit_text.encode() == (historical / relative(historical_targets[0]["audit_file"])).read_bytes(),
         "Exact historical target and one-body inverse differ")
    # These unchanged validators authenticate the archived 9eb/f67 source, never the current repair.
    return validate_diagnostic_instrumentation(historical, historical_pins, historical_pins["files"],
                                               historical_targets[0], original_diagnostic, audit_text)


def validate_decl38_low_carry_authority(packet, pins, files, target, source_text, audit_text):
    """Bind current private38 approval; validate prior proof authorities only on exact archived bytes."""
    descriptor = read_json(packet / "CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json")
    candidate = {"commit":"63bbc1c3d325fb9a22dfc31024a7c9d0060d7a13","root":"research/checkpoints/f86-eighteenth-case-declaration38-low-carry-source-20261225","packet_tree":"15f45ec29eac55c100260deaaa021f23e4034c6b","whole_tree":"f42644a2ba26f79e01f78a0ed9aa9669aa8cabb2"}
    need(descriptor["schema"] == 1 and descriptor["status"] == "CURRENT_DECLARATION38_LOW_CARRY_SOURCE_BINDING"
         and descriptor["candidate"] == candidate
         and descriptor["review_commit"] == pins["diagnostic_source_review_commit"] == "a4db5edbc7849fc5674db89929462462b02c20fe"
         and pins["diagnostic_source_commit"] == candidate["commit"]
         and descriptor["Root_authentication_commit"] == pins["diagnostic_root_source_authentication"] == "2a1e5621d8b9de17c9497495340c8e165aec9b72"
         and descriptor["private_repair_baseline_source_commit"] == "cbc0e5f16bcdbdf4ecae4a09042dcf630aba67f4"
         and descriptor["native_acceptance"] is None,
         "Current private38 source authority differs")
    required = {
        "repair_source/SOURCE_DELTA.json":"8394b5329f9a0b0d9eba2253cbccfc26223da3b68d4a182426d42c11b0967f67",
        "diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json":"40ad3f1e9a406630210edcdf92c214abecc0ca993538acc4740486cdae9d4749",
        "diagnostic_source_review/INDEPENDENT_BINDINGS.json":"d9fb765bd69efbdbbf37123d7a9420bd3d52de9de018c82f0209a871ad712617",
        "diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json":"925ef32e71f5183cdd1acf75cb6c91d2617131aabe700aa445d72c48ef257327",
        "declaration38_source_review_readback/SOURCE_READBACK.json":"2b5e6f132a9333eeeec4ce5b1535d0d0582d0f85edb33f9f6a3ed2f292edb9d2",
        "CURRENT_LOGGING_REQUIREMENTS.json":"05d408f3c788080476f2f5b43fcceb547bced102bf249849aaaefb1d62233074"
    }
    need(all(files.get(name) == expected and digest(packet / name) == expected for name,expected in required.items()),
         "Current source, review, Root, readback or physical logging binding differs")
    review = read_json(packet / "diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json")
    bindings = read_json(packet / "diagnostic_source_review/INDEPENDENT_BINDINGS.json")
    root = read_json(packet / "diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    readback = read_json(packet / "declaration38_source_review_readback/SOURCE_READBACK.json")
    delta = read_json(packet / "repair_source/SOURCE_DELTA.json")
    def fingerprint(raw):
        return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),
                "git_blob_sha1":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest(),
                "mode":"100644"}
    need({g["prefix"]:g["file_count"] for g in descriptor["grafts"]} ==
             {"repair_source":35,"diagnostic_source_review":51,"diagnostic_root_authentication":1},
         "Current complete source authority graft counts differ")
    graft_rows = {}
    for graft in descriptor["grafts"]:
        prefix = graft["prefix"]
        directory = packet / relative(prefix)
        rows = {r["path"]:r for r in graft["rows"]}
        need(len(rows) == len(graft["rows"]) == graft["file_count"]
             and {p.relative_to(directory).as_posix() for p in directory.rglob("*") if p.is_file()} == set(rows)
             and not any(p.is_symlink() for p in directory.rglob("*")),
             "Current source authority inventory differs")
        for name,row in rows.items():
            path = directory / relative(name)
            raw = path.read_bytes()
            actual = fingerprint(raw)
            need(regular(path) and all(row[k] == actual[k] for k in actual)
                 and actual["sha256"] == files[prefix+"/"+name],
                 "Current complete authority body differs: "+prefix+"/"+name)
        graft_rows[prefix] = rows
    need(bindings["schema"] == 1 and bindings["candidate"] == review["candidate"] == candidate
         and len(bindings["current_body_bindings"]) == 35
         and len({r["path"] for r in bindings["current_body_bindings"]}) == 35,
         "Current genuine companion candidate or coverage differs")
    for row in bindings["current_body_bindings"]:
        expected = graft_rows["repair_source"].get(row["path"])
        need(expected is not None and all(row[k] == expected[k] for k in ("bytes","sha256","git_blob_sha1","mode")),
             "Current companion complete-source identity differs")
    review_rows = readback["actual_git_identities"]
    need(readback["status"] == "PASS_COMPLETE_INDEPENDENT_SOURCE_REVIEW_READBACK"
         and readback["candidate"] == candidate
         and readback["review"]["commit"] == descriptor["review_commit"]
         and readback["review"]["packet_tree"] == descriptor["review_packet"]
         and len(review_rows) == len({r["path"] for r in review_rows}) == 51
         and readback["counts"] == {"independent":262,"author_exact":454,"schema":20,"current_candidate_files":35,"review_files":51,"fresh_own_whole_reads":13,"exact_whole_body_aliases":38}
         and readback["no_outside_root_changes"]["verified"] is True,
         "Current genuine source-review readback differs")
    for row in review_rows:
        expected = graft_rows["diagnostic_source_review"].get(row["path"])
        need(expected is not None and all(row[k] == expected[k] for k in ("bytes","sha256","git_blob_sha1","mode")),
             "Current complete genuine-review identity differs")
    endpoint = target["endpoints"][0]
    short = endpoint.rsplit(".",1)[1]
    source_type = source_text.split("theorem "+short,1)[1].split(" := by",1)[0]
    audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
    need(review["schema"] == 1 and review["status"] == "PASS_UNCOMPILED"
         and set(review["candidate"]) == {"commit","root","packet_tree","whole_tree"}
         and review["source"] == descriptor["source"] and review["audit"] == descriptor["audit"]
         and bindings["source"] == review["source"] and bindings["audit"] == review["audit"]
         and target["source_file"] == "repair_source/"+review["source"]["file"]
         and target["audit_file"] == "repair_source/"+review["audit"]["file"]
         and review["source"]["bytes"] == len(source_text.encode()) == target["source_bytes"] == 108458
         and review["source"]["sha256"] == target["source_sha256"] == "6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3"
         and review["audit"]["bytes"] == len(audit_text.encode()) == target["audit_bytes"] == 13914
         and review["audit"]["sha256"] == target["audit_sha256"] == "9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"
         and review["module"] == target["module"] and review["endpoint"] == endpoint
         and review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
         and review["complete_source_type"] == review["full_type"] == source_type
         and review["complete_literal_audit_type"] == review["full_literal_type"] == audit_type
         and isinstance(review["public_telescope"],str)
         and review["public_telescope"] == EXACT_SOURCE_AUTHORITIES[target["module"]]["public_telescope_schema"]
         and (review["original_binders"],review["original_premises"],review["original_conclusion_implications"],review["conclusion_implications"]) == (17,14,5,5)
         and review["additional_public_premises"] == review["new_public_premises"] == []
         and review["additional_public_premises_count"] == 0,
         "Current private38 source or complete public type differs")
    need(review["scope"] == {"accepted_inputs":59,"pending_inputs":0,"new_modules":1,"endpoints":1,"full_endpoints":1,"native_stages":3,"total_nodes":60,"project_edges":97,"standard_edges":5}
         and review["public_statement_unchanged"] is review["entire_public_suffix_unchanged"] is True
         and review["private_proof_changed"] is review["instrumentation_unchanged"] is True
         and review["public_proof_changed"] is review["instrumentation_only"] is False
         and review["all_declaration_headers_unchanged"] is True
         and review["all_declaration_bodies_unchanged"] is False
         and review["declarations"] == {"count":49,"unchanged_headers":49,"unchanged_other_bodies":48,"changed_index":38,"changed_name":"grand_predecessor_nineteen_bound","new_declarations":0,"proof_operations":5,"prior_declaration39_unchanged":True}
         and review["physical_marker_count"] == 50 and review["resources"] == LIMITS
         and review["resource_changes"] is review["performance_measured"] is review["compiled"] is False
         and review["native_acceptance"] is False and review["new_object"] is None
         and review["control_approval"] is False,
         "Current exact private38-only source boundary differs")
    need(delta["schema"] == 1 and delta["status"] == "UNCOMPILED_DIRECT_LOW_CARRY_PROOF_REPAIR"
         and delta["declaration"] == "grand_predecessor_nineteen_bound" and delta["declaration_index"] == 38
         and len(delta["operations"]) == 5
         and delta["public_statement_changed"] is delta["public_proof_changed"] is delta["private_headers_changed"] is False
         and delta["markers_changed"] is delta["resources_changed"] is delta["compiler_executed"] is False
         and delta["new_premises"] == [] and fingerprint(source_text.encode()) == delta["source_after"],
         "Current exact five-proof delta differs")
    prior_source = source_text
    for operation in reversed(delta["operations"]):
        before, after = operation["before"], operation["after"]
        need(fingerprint(before.encode()) == operation["before_pin"]
             and fingerprint(after.encode()) == operation["after_pin"] and prior_source.count(after) == 1,
             "Current source inverse fragment identity or uniqueness differs")
        prior_source = prior_source.replace(after,before,1)
    forward = prior_source
    for operation in delta["operations"]:
        need(forward.count(operation["before"]) == 1, "Current source forward fragment is not unique")
        forward = forward.replace(operation["before"],operation["after"],1)
    need(forward == source_text and fingerprint(prior_source.encode()) == delta["source_before"]
         and len(prior_source.encode()) == 108056
         and hashlib.sha256(prior_source.encode()).hexdigest() == "4f01afbbb49088c0fa40beec8dce2210f2bb2ce03767446dc199e3d0a7eb914a",
         "Five proof inverses do not recover exact prior39 source")
    declarations = read_json(packet / "repair_source/DECLARATION_BINDINGS.json")["declarations"]
    markers = read_json(packet / "repair_source/PHYSICAL_MARKERS.json")["markers"]
    need(len(declarations) == 49 and len(markers) == 50
         and bindings["delta"] == fingerprint((packet / "repair_source/SOURCE_DELTA.json").read_bytes())
         and bindings["declarations"] == fingerprint((packet / "repair_source/DECLARATION_BINDINGS.json").read_bytes())
         and bindings["markers"] == fingerprint((packet / "repair_source/PHYSICAL_MARKERS.json").read_bytes()),
         "Current complete declaration or physical marker bindings differ")
    for i,row in enumerate(declarations):
        need(row["index"] == i+1 and row["name"] == markers[i]["name"]
             and row["body_changed"] is (i == 37), "Current declaration change scope differs")
        spans = {}
        for version,text in (("before",prior_source),("after",source_text)):
            left,right = markers[i]["text"],markers[i+1]["text"]
            need(text.count(left) == text.count(right) == 1, "Physical declaration markers differ")
            start,stop = text.index(left)+len(left),text.index(right)
            need(start <= stop, "Physical declaration marker order differs")
            span = text[start:stop]
            need(fingerprint(span.encode()) == row[version], "Current full declaration span differs")
            spans[version] = span
        need(fingerprint(spans["before"].split(":=",1)[0].encode()) == row["header"]
             and spans["before"].split(":=",1)[0] == spans["after"].split(":=",1)[0]
             and (i == 37 or spans["before"] == spans["after"]),
             "Current declaration header or unchanged body differs")
    verification = review["static_verification"]
    need((verification["check_count"],verification["failed"],verification["historical_suites_reexecuted"]) == (262,0,0)
         and verification["author_reproduction"]["check_count"] == 454
         and verification["author_reproduction"]["failed"] == 0
         and verification["author_reproduction"]["whole_report_equal"] is True
         and verification["author_reproduction"]["report_pin"]["sha256"] == files["repair_source/AUTHOR_DATA_CHECKS.json"]
         and verification["report"]["sha256"] == files["diagnostic_source_review/INDEPENDENT_DATA_REPORT.json"]
         and bindings["current_report"]["sha256"] == verification["report"]["sha256"],
         "Current genuine bounded source DATA bindings differ")
    need(root["schema"] == 1 and root["status"] == "PASS_ROOT_AUTHENTICATION_OF_GENUINE_DECLARATION38_SOURCE_REVIEW"
         and root["candidate"] == candidate and root["source"] == review["source"] and root["audit"] == review["audit"]
         and root["review_commit"] == descriptor["review_commit"] and root["review_binding"] == descriptor["review_main"]
         and root["readback_commit"] == "704dbdc7efef1b5a5f4d2542a80766336f0d301f"
         and root["readback_binding"] == descriptor["review_readback"]["main"]
         and root["check_count"] == 34 and root["failed"] == []
         and root["independent262_rerun"] is root["author454_rerun"] is root["schema20_rerun"] is False
         and root["private_proof_changed"] is root["instrumentation_unchanged"] is True
         and root["instrumentation_only"] is root["public_proof_changed"] is False
         and root["all_declaration_headers_unchanged"] == 49 and root["other_declaration_bodies_unchanged"] == 48
         and (root["original_binders"],root["original_premises"],root["original_conclusion_implications"]) == (17,14,5)
         and root["additional_public_premises"] == []
         and root["resources"] == review["resources"] == LIMITS
         and root["logging_requirements"] == review["logging_requirements"] == read_json(packet / "CURRENT_LOGGING_REQUIREMENTS.json")
         and root["compiled"] is root["native_acceptance"] is root["control_approval"] is root["performance_measured"] is False,
         "Current genuine Root authentication or measured-resource boundary differs")
    historical = packet / "history/declaration39_actual"
    need(descriptor["historical_diagnostic_packet"] == "history/declaration39_actual"
         and digest(historical / "gate_pins.json") == "1af198e9ffe5c0f7bcf37cd09b564576f0edfc581619fd25472f29d79d010a64"
         and digest(historical / "TARGETS.json") == "103b3ef8fc755a1a8c574299c9b47d1c734021675b1f3d1f2e82fd01d9638c57",
         "Archived actual39 source-validation context differs")
    historical_pins = read_json(historical / "gate_pins.json")
    historical_targets = read_json(historical / "TARGETS.json")["targets"]
    need(historical_targets == historical_pins["targets"] and len(historical_targets) == 1
         and prior_source.encode() == (historical / relative(historical_targets[0]["source_file"])).read_bytes()
         and audit_text.encode() == (historical / relative(historical_targets[0]["audit_file"])).read_bytes(),
         "Exact prior39 target or five-proof inverse differs")
    # The unchanged prior validator authenticates only its archived source, review, Root and marker inverse.
    return validate_decl39_repair_authority(historical, historical_pins, historical_pins["files"],
                                           historical_targets[0], prior_source, audit_text)


def preflight(packet, pins):
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None
         and type(TASK) is str and type(NATIVE_FENCE) is int,
         "Actual admitted59 provider and exact owned CaseExclusion claim are required")
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-eighteenth-case-declaration38-low-carry-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    need(CURRENT_SOURCE_REVIEW_COMPLETE is True and CURRENT_DIAGNOSTIC_REVIEW_COMPLETE is True,
         "Both exact scalar authority and current diagnostic source review are required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE58_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","EIGHTEENTH58_ADMISSION_BINDING.json",
        "ONE_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED59_HANDOFF.json",
        "ACCEPTED_SUPPLIER_FULL_TYPES.json","CONTROLLER_DELTA.json","WORKFLOW_DELTA.json","CONFIG_DELTA.json"}
    required |= {a[k] for a in EXACT_SOURCE_AUTHORITIES.values() for k in ("file","bindings_file")}
    required |= {"CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json", "DIAGNOSTIC_RESOURCE_DELTA.json",
                 "diagnostic_source/INSTRUMENTATION_DELTA.json", "diagnostic_source/SOURCE_MANIFEST.json",
                 "diagnostic_source/LOGGING_REQUIREMENTS.json",
                 "diagnostic_source_review/INDEPENDENT_SOURCE_REVIEW.json",
                 "diagnostic_source_review/INDEPENDENT_BINDINGS.json"}
    required |= {"repair_source/SOURCE_DELTA.json", "repair_source/DECLARATION_BINDINGS.json",
                 "CURRENT_LOGGING_REQUIREMENTS.json",
                 "declaration38_source_review_readback/SOURCE_READBACK.json",
                 "history/declaration39_actual/gate_pins.json", "history/declaration39_actual/TARGETS.json",
                 "history/declaration39_actual/CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json",
                 "diagnostic_root_authentication/ROOT_SOURCE_AUTHENTICATION.json",
                 "declaration39_source_review_readback/SOURCE_READBACK.json",
                 "history/diagnostic59_actual/gate_pins.json", "history/diagnostic59_actual/TARGETS.json",
                 "history/diagnostic59_actual/CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json"}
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
         and review.get("status") == "PASS_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY59_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED59_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":59},"Exact operative review/closure descriptors differ")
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
              (ORIGINAL_LIMITS["memory_bytes"],ORIGINAL_LIMITS["wall_seconds"],ORIGINAL_LIMITS["stack_bytes"]),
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
        original_source_bytes = validate_decl38_low_carry_authority(packet, pins, files, target, source_text, audit_text)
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
             and pair_bindings["schema"] == 1
             and set(pair_bindings) == {"schema","current_candidate","root","complete_text_inputs",
                 "actual247_identity_map_file","historical_unselected_199_not_fresh_reads"}
             and pair_bindings["current_candidate"] == authority["companion_current_candidate"] == authority["candidate_commit"]
             and pair_bindings["root"] == authority["companion_root"] == authority["bindings_candidate"]["root"]
             and pair_bindings["actual247_identity_map_file"] == authority["companion_identity_map_file"] == "ACTUAL_GIT_INPUTS.json"
             and pair_bindings["historical_unselected_199_not_fresh_reads"] is True
             and isinstance(pair_bindings["complete_text_inputs"], list)
             and len(pair_bindings["complete_text_inputs"]) == authority["companion_complete_text_count"] == 48
             and len({row["path"] for row in pair_bindings["complete_text_inputs"]}) == 48
             and source_review["candidate"] == authority["bindings_candidate"]
             and set(source_review["candidate"]) == {"commit","root","packet_tree","whole_tree"}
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
            companion_rows = {row["path"]:row for row in pair_bindings["complete_text_inputs"]}
            need(actual["file"] in companion_rows and
                 all(companion_rows[actual["file"]][key] == actual[key]
                     for key in ("bytes","sha256","git_blob_sha1","mode")),
                 "Current companion source/audit row differs from genuine full-type review")
            raw = original_source_bytes if role == "source" else (packet/target[role+"_file"]).read_bytes()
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
         and len(intake["modules"]) == 59, "Fifty-nine original inputs were not restored")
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


def validate_diagnostic_stage_logs(packet, output, targets, helper):
    """Validate only exact diagnostic lines and retain every original log byte."""
    first_line = "P196_CASE59_NATIVE_LIMITS {\"observed_child_limits\":{\"cpu_seconds\":[300,300],\"cpus\":1,\"memory_bytes\":[8589934592,8589934592],\"stack_bytes\":[67108864,67108864]},\"parent_wall_timeout_seconds\":300,\"schema\":\"p196-case59-declaration-progress-child-limits-v1\"}\n"
    marker_lines = read_json(packet / "CURRENT_DIAGNOSTIC_SOURCE_BINDINGS.json")["expected_compile_marker_lines"]
    need(len(marker_lines) == len(set(marker_lines)) == 50, "Exact diagnostic marker list differs")
    logs = {}
    for target in targets:
        name = target["module"].split(".")[-1]
        endpoint = target["endpoints"][0]
        for stage_name in ("compile", "official_replay", "imported_audit"):
            raw = (output / (name + "." + stage_name + ".log")).read_bytes()
            text = raw.decode("utf-8")
            need(text.startswith(first_line) and text.count("P196_CASE59_NATIVE_LIMITS ") == 1,
                 "Missing, duplicated or changed actual child resource receipt")
            payload = text[len(first_line):]
            if stage_name == "compile":
                prefix = "".join(marker_lines)
                need(payload.startswith(prefix), "Compile markers are incomplete, duplicated or reordered")
                payload = payload[len(prefix):]
            if stage_name == "official_replay":
                need(payload == "", "Official replay emitted unexpected output")
            else:
                pattern = ("'" + re.escape(endpoint) +
                           r"' (?:depends on axioms: \[[^\]]*\]|does not depend on any axioms)\s*")
                need(re.fullmatch(pattern, payload) is not None,
                     "Unexpected output remains after exact diagnostic-line removal")
                helper.parse_axioms(payload, target)
            logs[stage_name] = {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}
    return {"status": "passed", "measured_resource_receipts": 3,
            "compile_markers": 50, "official_replay_remainder_bytes": 0,
            "original_log_bytes_unchanged": True, "logs": logs}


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
        def limits():
            helper.limits()
            resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
            observed = {
                "memory_bytes": list(resource.getrlimit(resource.RLIMIT_AS)),
                "cpu_seconds": list(resource.getrlimit(resource.RLIMIT_CPU)),
                "stack_bytes": list(resource.getrlimit(resource.RLIMIT_STACK)),
                "cpus": len(os.sched_getaffinity(0)),
            }
            need(observed == {
                "memory_bytes": [LIMITS["memory_bytes"]] * 2,
                "cpu_seconds": [LIMITS["cpu_seconds"]] * 2,
                "stack_bytes": [LIMITS["stack_bytes"]] * 2,
                "cpus": LIMITS["cpus"],
            }, "Actual diagnostic child limits differ")
            need(stat.S_ISREG(os.fstat(1).st_mode)
                 and (fcntl.fcntl(1, fcntl.F_GETFL) & os.O_APPEND) != 0,
                 "Diagnostic child stdout must be a regular append-only file")
            payload = ("P196_CASE59_NATIVE_LIMITS " + json.dumps({
                "schema": "p196-case59-declaration-progress-child-limits-v1",
                "observed_child_limits": observed,
                "parent_wall_timeout_seconds": LIMITS["wall_seconds"],
            }, sort_keys=True, separators=(",", ":")) + "\n").encode()
            need(os.write(1, payload) == len(payload), "Incomplete diagnostic child limit record")
        WALL_SECONDS = LIMITS["wall_seconds"]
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
                need(not log.exists() and not log.is_symlink(), "Refusing an existing diagnostic stage log")
                with log.open("ab") as stream:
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
        record["diagnostic_log_validation"] = validate_diagnostic_stage_logs(packet, output, targets, helper)
        need(len(record["targets"]) == 1 and len(record["stages"]) == 3
             and record["native_processes_started"] == 3 and record["native_launch_attempts"] == 3
             and len(objects) == 1 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 1
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact one-module/one-endpoint/three-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the CaseExclusion original17/14/five full endpoint. Exactly59 genuinely admitted inputs remain unchanged and restore-only, including Eighteenth. Historical failed attempts remain unchanged. No accepted recompilation/replay, canonical key or main publication."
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
