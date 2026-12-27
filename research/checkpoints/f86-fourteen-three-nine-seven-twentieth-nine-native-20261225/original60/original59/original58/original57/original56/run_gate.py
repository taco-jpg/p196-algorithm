#!/usr/bin/env python3
"""Disabled original17/14/five two-target gate; 56 admitted inputs restore-only and genuine current independent controls still required."""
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
SCHEMA = 'p196-r64-fourteen-three-fifteenth-seventeenth-native-v1'
TASK = 'p196-r64-fourteen-three-fifteenth-seventeenth-native-56-2-2'
BRANCH = 'research/f86-fourteen-three-fifteenth-seventeenth-native-20261225'
SCOPE = {'accepted_inputs': 56, 'new_modules': 2, 'new_endpoints': 2, 'native_stages': 6}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original54/run_gate.py', 'original54/original51/run_gate.py', 'original54/original51/original50/run_gate.py')
EXACT_TARGETS = [['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport', '01a172da73651cb0c20323bd90444a4860cc02bf207a024b04afec37542a0c87', 'fac8b0dc1cfa1d6354b265c70a0678523f232f3e100fb310b9293479f7bdda9b'], ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport', '284ea242246a0747482d40b451528b16b5b75b45cafba233f86fc402933ae73f', 'b283b183f3dbb8ebf2b92767abefdc319a088e43aea74ab8561a6915eeacb404']]
EXACT_ENDPOINTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_fifteenth_support', 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support'}
EXACT_TARGET_IMPORTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut'], 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport']}
EXACT_SIGNATURES = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport': {'explicit_arguments': 17, 'proof_premises': 14, 'conclusion_implications': 5, 'explicit_argument_names': ['t', 'ht', 'd', 'L', 'hcan', 'hL', 'hcU', 'hcT', 'hcR', 'hQ', 'hg', 'h0', 'h1', 'h2', 'hpal', 'hQone', 'hUthree'], 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_fifteenth_support'], 'audit_print_names': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_fifteenth_support']}, 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': {'explicit_arguments': 17, 'proof_premises': 14, 'conclusion_implications': 5, 'explicit_argument_names': ['t', 'ht', 'd', 'L', 'hcan', 'hL', 'hcU', 'hcT', 'hcR', 'hQ', 'hg', 'h0', 'h1', 'h2', 'hpal', 'hQone', 'hUthree'], 'source_print_names': ['actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support'], 'audit_print_names': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seventeenth_support']}}
CURRENT_SOURCE_REVIEW_COMPLETE = True
EXACT_SOURCE_AUTHORITIES = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport': {'review_commit': 'c5af71e85a981f36c2637736b7a00b943dac03da', 'candidate_commit': 'a42a05cb5db71675306a6ff5761b034103b013a8', 'file': 'first_review/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 33951, 'sha256': '16e54dc2edfd10f5f0531fa659ad4d10304846318772c367cc1633fff4f4c9d8', 'git_blob_sha1': 'a13a24a81ce880bb6850aa0be330f8f2d68eebad', 'mode': '100644', 'bindings_file': 'first_review/INDEPENDENT_BINDINGS.json', 'bindings_bytes': 145608, 'bindings_sha256': '0addcc8ba1a7758c4aa567893f864d1fb46b89fe7e905c4e9cbbb1253721e464', 'bindings_git_blob_sha1': '305832c184632416e8e26ba125443ae409ef832f', 'exact_source_scope': {'new_modules': 1, 'endpoints': 1}, 'source_file': 'first_source/OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt', 'audit_file': 'first_source/FullTypeAudit.lean.txt', 'public_telescope_schema': {'text': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'binders': 17, 'premises': 14, 'conclusion_implications': 5, 'binder_names': ['t', 'ht', 'd', 'L', 'hcan', 'hL', 'hcU', 'hcT', 'hcR', 'hQ', 'hg', 'h0', 'h1', 'h2', 'hpal', 'hQone', 'hUthree']}, 'public_telescope_kind': 'object_text', 'review_import_fields': {'source_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut'], 'audit_imports': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport']}, 'review_source': {'file': 'OuterElevenTenEightSeventeenFourteenThreeFifteenthSupport.lean.txt', 'bytes': 45288, 'sha256': '01a172da73651cb0c20323bd90444a4860cc02bf207a024b04afec37542a0c87', 'git_blob_sha1': 'cb98da58340deab71f0cb8d7994fa2db1db14259', 'mode': '100644'}, 'review_audit': {'file': 'FullTypeAudit.lean.txt', 'bytes': 9863, 'sha256': 'fac8b0dc1cfa1d6354b265c70a0678523f232f3e100fb310b9293479f7bdda9b', 'git_blob_sha1': '96616143800542d969d7ea28d3c3fc30e06e3922', 'mode': '100644'}, 'check_count': 1355}, 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport': {'review_commit': 'ff53e43fd23d9938c9502ffd681e6db540cd6e56', 'candidate_commit': '3d7608206cec5c4989f445c2ad6d47128b332f78', 'file': 'second_review/INDEPENDENT_SOURCE_REVIEW.json', 'bytes': 43398, 'sha256': 'dacbb267b54b52b953e27352eca09cabc94c72d8be1a1a90b187b10153eee0e9', 'git_blob_sha1': 'd2216dcb82bfad43a8e6247aaf3f32b72482d200', 'mode': '100644', 'bindings_file': 'second_review/INDEPENDENT_BINDINGS.json', 'bindings_bytes': 82906, 'bindings_sha256': 'fe0b0d11bfc2e2a43ad54c9ff7b2a65582924fae7a3e477eae0a239f71e339f8', 'bindings_git_blob_sha1': '5d42eb538e3713bcc114c9d75a3fcbf5de57344b', 'exact_source_scope': {'new_modules': 1, 'endpoints': 1}, 'source_file': 'second_source/OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt', 'audit_file': 'second_source/FullTypeAudit.lean.txt', 'public_telescope_schema': '\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)', 'public_telescope_kind': 'string', 'review_import_fields': {}, 'review_source': {'file': 'OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt', 'bytes': 65217, 'sha256': '284ea242246a0747482d40b451528b16b5b75b45cafba233f86fc402933ae73f', 'git_blob_sha1': '5d061b8bad1c1e3ee160ee93a9abea6b5a20d46f', 'mode': '100644'}, 'review_audit': {'file': 'FullTypeAudit.lean.txt', 'bytes': 10750, 'sha256': 'b283b183f3dbb8ebf2b92767abefdc319a088e43aea74ab8561a6915eeacb404', 'git_blob_sha1': 'f8180d8d5638dd23c02496787f2bea5bd014a0df', 'mode': '100644'}, 'check_count': 2135}}
ADMISSION_COMMIT = 'c05c9a2afab3c2f199f21abbe0805d3099344787'
ADMITTED_SCOPE_TARGETS = ['P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut', 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut']
EXACT_ACCEPTED_PAIR = {'P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut': {'source_bytes': 4455, 'source_sha256': 'c9fb3f11c44770355391ca44e8cf1d347863e483b44052a9901a4d864b669f09', 'audit_sha256': '30b67bff927b6f410baeabc4905067879810ceb192f6b7445a97af1048f0351c', 'object_bytes': 610800, 'object_sha256': 'b81e46d8a86a5f819284d046a85ee109abddd45747ecff86084ce632408ef811'}, 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeZeroCut': {'source_bytes': 32012, 'source_sha256': '52780be4faa6559f03a07d714a83daf8f73b8de88bdb69d360232d21a7ce4782', 'audit_sha256': '464c1c16b5171f67fed1ead9c33252ededa9c77cdac402d5a688d6a9978df34d', 'object_bytes': 3030696, 'object_sha256': '3cc7ea744c39d14f4ea2939d97372d915f802f177a2ec391a9bc748e01efffed'}}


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


def validate_reviewed_original54(packet, pins, helper, restore):
    """Authenticate the entire actually successful54 packet; reuse only its admitted-input validator."""
    prior = packet / "original54"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path) and prior_pins_path.stat().st_size == 477023
         and digest(prior_pins_path) == "e93d805446c5a90cb52b06dc88c8fc58102cadb506d991e7dcce7f0eb68c5b34"
         and digest(prior / "run_gate.py") == "5993beb319776cd1f5bf8e8585f00d4659ac2f8f663d33d964fb95137e634abe"
         and prior_pins["schema"] == "p196-r64-fourteen-three-zero-cut-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":54,"new_modules":2,"new_endpoints":2,"native_stages":6}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually launched54 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 476600
         and digest(review_path) == "af0b43bb76ce5001febf94e919c56d7a0761f601b5015d2abc6b211e2f76aad6"
         and review["schema"] == 1
         and review["status"] == "PASS_FOURTEEN_THREE_ZERO_CUT54_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "99c06bca8c72283cadc982b73c02356ff4798689"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED54_HANDOFF.json"]
         and prior_pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":digest(review_path)},
         "Genuine54 independent controls or immutable coverage differs")
    preservation = read_json(packet / "BASELINE54_PRESERVATION.json")
    expected = {**prior_pins["files"],"gate_pins.json":digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "e544234ae062f8cd81dfd683bb16dd33e19eb1bd"
         and preservation["baseline_packet_tree"] == "a9d3b0db21c7b1607c14842ee01d6695595726ad"
         and len(expected) == len(preservation["files"]) == 2522
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete2522-body original54 packet differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original54/"+row["original_path"],"Original54 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] == pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Exact historical54 body differs: "+row["original_path"])
    baseline = load_helper(prior,"run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"] and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] == {name:prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original54/"+name] == prior_pins["files"][name] for name in baseline.CODE),
         "Archived54 code or genuine code approval differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Restore admitted generic and ThreeZeroCut original objects without running either proof."""
    old_handoff,old_manifest,old_modules,old_graph = validate_reviewed_original54(packet,pins,helper,restore)
    acceptance_path = packet / "accepted_pair/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    saved = packet / "accepted_custody/selected_originals/r64-fourteen-three-zero-cut-native"
    run_path = saved / "evidence/run.json"
    run = read_json(run_path)
    component = read_json(packet / "TWO_ACCEPTED_COMPONENTS.json")
    manifest = read_json(packet / "accepted_imports.json")
    handoff = read_json(packet / "ACCEPTED56_HANDOFF.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    original_scope = {"accepted_inputs":54,"new_modules":2,"new_endpoints":2,"native_stages":6}
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 59474
         and digest(acceptance_path) == "452f4541cbfc80857650e75844b45e45605e5a744abeff5f9ce30491a837023e"
         and acceptance["schema"] == 1 and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and type(acceptance["accepted_modules"]) is int and acceptance["accepted_modules"] == 2
         and type(acceptance["accepted_endpoints"]) is int and acceptance["accepted_endpoints"] == 2
         and acceptance["accepted_inputs_before"] == 54 and acceptance["branch_closure_count_after"] == 56
         and acceptance["global_union_count_claimed"] is False and acceptance["admitted_scope"] == original_scope
         and acceptance["source_control_authorities"]["genuine_source_review"] == "51bed36f2cf291672eae2a2e5a7cc9bea2bc8aa2"
         and acceptance["source_control_authorities"]["genuine_control_review"] == "0cfaeaba335357d126ce502ca893867a3999cbbc"
         and acceptance["source_control_authorities"]["control_sha256"] == digest(packet/"original54/INDEPENDENT_CONTROL_REVIEW.json")
         and acceptance["source_control_authorities"]["active_source"] == "e544234ae062f8cd81dfd683bb16dd33e19eb1bd"
         and acceptance["source_control_authorities"]["generic_author"] == 179
         and acceptance["source_control_authorities"]["first_generic_native_owner"] == 64
         and acceptance["source_control_authorities"]["generic_first_native_delegation_event"] == 9935,
         "Genuine original pair admission or delegated generic authority differs")
    original,custody = acceptance["original_run"],acceptance["original_selected_custody"]
    need(original["head"] == "e544234ae062f8cd81dfd683bb16dd33e19eb1bd"
         and original["run"] == 52024986989 and original["job"] == 160857813308
         and original["attempt"] == 1 and original["workflow_id"] == 469705660
         and original["status"] == "success" and original["scope"] == original_scope
         and original["native_processes_started"] == original["native_launch_attempts"] == 6
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False and original["activation_fence"] == 1
         and original["log_attempts"] == 0 and original["artifact_attempts"] == 1
         and original["artifact_id"] == 17941874139 and original["artifact_closed"] is True
         and original["outer_bytes"] == 38385050
         and original["outer_sha256"] == "5bf72e87f76272d7add2f3e736b4df8d53a642b74ff3696a8b51fca8767f2f30"
         and original["inner_bytes"] == 39265868
         and original["inner_sha256"] == "803c4cdaac14feae6dd412a09eb220a661e9c0362ade6e1e336240d7125df9ba"
         and custody["commit"] == "f84bbee48b2bf3d121ede4c70256819d95c1e66d"
         and custody["selected_members"] == 18 and custody["whole_outer_and_inner_carriers_preserved"] is True
         and custody["full_carriers_in_this_Git_commit"] is False
         and custody["Library"]["version"] == 8
         and acceptance["root_data_review"]["checks"] == 13123
         and acceptance["root_data_review"]["root_actual_reproduction_exact"] is True
         and acceptance["root_data_review"]["native_execution_by_verifier"] == 0
         and acceptance["root_data_review"]["raw_report_git_upload_claimed"] is False
         and acceptance["original_evidence_qualifications"]["no_raw_job_log_acquisition"] is True
         and acceptance["original_evidence_qualifications"]["old_import_object_roots_not_exported"] is True
         and acceptance["original_evidence_qualifications"]["old_objects_not_rehashed_by_this_verifier"] is True
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Original pair custody, LOG0/ART1 history, export qualifications or historical nulls differ")
    need(regular(run_path) and run_path.stat().st_size == 64743
         and digest(run_path) == "acb6572ec42233fd96b9093fd1a20cdee8234664d1e21c00f8b6d04b8229e020"
         and acceptance["native_receipt"]["sha256"] == digest(run_path)
         and run["schema"] == "p196-r64-fourteen-three-zero-cut-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet/"original54/gate_pins.json")
         and run["scope"] == original_scope
         and run["native_processes_started"] == run["native_launch_attempts"] == 6
         and len(run["targets"]) == len(acceptance["targets"]) == 2 and len(run["stages"]) == 6
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False and run["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and [t["module"] for t in acceptance["targets"]] == ADMITTED_SCOPE_TARGETS
         and [t["module"] for t in run["targets"]] == ADMITTED_SCOPE_TARGETS
         and [(s["module"],s["stage"]) for s in run["stages"]] ==
              [(name,s) for name in ADMITTED_SCOPE_TARGETS for s in ("compile","official_replay","imported_audit")],
         "Exact original successful six-stage receipt differs")
    for index,(actual,admitted) in enumerate(zip(run["targets"],acceptance["targets"])):
        endpoint = admitted["endpoints"][0]
        axioms = ["propext","Quot.sound"] if index == 0 else ["propext","Classical.choice","Quot.sound"]
        signature = (16,11,0,0) if index == 0 else (17,14,5,0)
        need(actual["status"] == "passed" and len(admitted["endpoints"]) == 1
             and actual["source_sha256"] == admitted["source_sha256"]
             and actual["audit_sha256"] == admitted["audit_sha256"]
             and actual["object_sha256"] == admitted["object"]["sha256"]
             and actual["trace_sha256"] is admitted["trace_sha256"] is None
             and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
             and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint:axioms}
             and (admitted["original_binders"],admitted["original_premises"],admitted["conclusion_implications"],admitted["additional_public_premises"]) == signature,
             "Original generic/full17 accepted target contract differs")
    for index,stage in enumerate(run["stages"]):
        original_stage = acceptance["exact_native_commands"][index]
        pc = stage["postcheck"]
        log = saved / "evidence" / relative(stage["log"])
        admitted = acceptance["targets"][index//3]
        expected_objects = {helper.module_path(t["module"],".olean").as_posix():t["object"]["sha256"]
                            for t in acceptance["targets"][:index//3+1]}
        need({k:stage[k] for k in original_stage} == original_stage
             and stage["status"] == "passed" and stage["returncode"] == 0
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 54
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":54}
             and pc["new_object_hashes"] == expected_objects
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original cumulative objects, original54 or runtime stage guards differ")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"","Original same-object replay log differs")
        else:
            need(helper.parse_axioms(log.read_text(),admitted) == admitted["endpoint_axioms"]
                 and "sorryAx" not in log.read_text(),"Original generic/full17 audit axioms differ")
    need(run["accepted_import_snapshot"] == {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph,**{t["module"]:t["source_imports"] for t in acceptance["targets"]}},
         "Original54 snapshot or complete original graph differs")
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED_GENERIC_THREE_ZERO_CUT_RESTORE_ONLY"
         and component["root_acceptance_commit"] == ADMISSION_COMMIT
         and component["root_acceptance"] == acceptance
         and component["selected_modules"] == ADMITTED_SCOPE_TARGETS and len(component["rows"]) == 2,
         "Exact original pair component authority differs")
    for index,row in enumerate(component["rows"]):
        admitted = acceptance["targets"][index]
        name = admitted["module"]
        endpoint = admitted["endpoints"][0]
        spec = EXACT_ACCEPTED_PAIR[name]
        need(row["module"] == name and row["imports"] == admitted["source_imports"]
             and row["source"] == {**admitted["source"],"git_blob":admitted["source"]["git_blob_sha1"]}
             and row["object"] == {**admitted["object"],"git_blob":admitted["object"]["git_blob_sha1"]}
             and row["source"]["bytes"] == spec["source_bytes"] and row["source"]["sha256"] == spec["source_sha256"]
             and row["object"]["bytes"] == spec["object_bytes"] and row["object"]["sha256"] == spec["object_sha256"]
             and admitted["audit"]["sha256"] == spec["audit_sha256"],
             "Accepted source/object identity or resolver Git-SHA alias differs")
        expected_provenance = {
            "cohort":"ROOT_GENERIC_THREE_ZERO_CUT_ORIGINAL_BOTH",
            "commit":ADMISSION_COMMIT,"sha256":digest(acceptance_path),
            "receipt":component["receipt_provider"],"accepted_modules":2,"accepted_endpoints":2,
            "selected_target_index":index,"original_target_record":admitted,
            "source_control_authorities":acceptance["source_control_authorities"],
            "original_run":original,"original_selected_custody":custody,
            "original_target":run["targets"][index],"stages":run["stages"][3*index:3*index+3],
            "full_public_type":admitted["complete_source_type"],
            "full_audit_type":admitted["complete_literal_audit_type"],
            "public_telescope":admitted["public_telescope"],"audit":admitted["audit"],
            "endpoint_axioms":admitted["endpoint_axioms"],"trace_sha256":None,"canonical_replay_key":None,
            "qualifications":acceptance["qualifications"],
            "original_evidence_qualifications":acceptance["original_evidence_qualifications"]}
        need(row["original_acceptance"] == expected_provenance,
             "Full original pair record or qualified custody provenance differs")
        texts = {}
        for role in ("source","audit","object"):
            provider = admitted[role]
            prefix = custody["root"]+"/"
            need(provider["kind"] == "repository_file" and provider["repository"] == "taco-jpg/p196-algorithm"
                 and provider["commit"] == custody["commit"] and provider["mode"] == "100644"
                 and provider["original_zip_mode"] == 33188 and provider["original_permission_mode"] == 420
                 and provider["path"].startswith(prefix),
                 "Original product provider, full mode or permission mode differs")
            path = packet / "accepted_custody" / relative(provider["path"][len(prefix):])
            raw = path.read_bytes()
            need(regular(path) and len(raw) == provider["bytes"] and digest(path) == provider["sha256"]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == provider["git_blob_sha1"],
                 "Complete saved original source/audit/object bytes differ")
            if role != "object":
                texts[role] = raw.decode("utf-8")
        marker = "theorem "+endpoint.rsplit(".",1)[1]
        need(texts["source"].count(marker) == 1 and texts["audit"].count("\nexample") == 1
             and texts["source"].split(marker,1)[1].split(" := by",1)[0] == admitted["complete_source_type"]
             and texts["audit"].split("\nexample",1)[1].split(" :=",1)[0] == admitted["complete_literal_audit_type"]
             and helper.imports(texts["source"]) == row["imports"] and helper.imports(texts["audit"]) == [name],
             "Original full16/full17 literal types or exact imports differ")
    need(component["receipt_provider"] == {"kind":"repository_file","repository":"taco-jpg/p196-algorithm",
          "commit":ADMISSION_COMMIT,"path":"research/checkpoints/f86-fourteen-three-zero-cut-original-native-acceptance-20261225/ROOT_NATIVE_ACCEPTANCE.json",
          "bytes":59474,"sha256":digest(acceptance_path),"git_blob":"e050e20b97376a16f0517a3c2f3002b65bf3d525"},
         "Exact genuine pair receipt transport differs")
    changed = {"purpose","accepted_roots","imports","authority","pair_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == old_manifest["imports"]+component["rows"]
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"]
         and manifest["accepted_roots"] == [ADMITTED_SCOPE_TARGETS[-1]]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k:v for k,v in manifest.items() if k not in changed} == {k:v for k,v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],"historical54_authority_unchanged":True,"current_extension":"pair_extension_authority"}
         and manifest["pair_extension_authority"] == component["authority"],
         "Exact56 manifest or historical54 records/providers differ")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 54 and len(modules) == 56
         and graph == {**old_graph,**{r["module"]:r["imports"] for r in component["rows"]}}
         and target_graph == EXACT_TARGET_IMPORTS
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["pending_admission_inputs"],
              closure["new_modules"],closure["endpoints"],closure["native_stages"]) == (56,0,0,2,2,6)
         and closure["total_nodes"] == len(full_graph) == 58
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 95
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact56-input/two-target source closure differs")
    reached,active = set(),set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std","Unexpected external dependency")
            return
        need(n in full_graph and n not in active,"Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    visit(EXACT_TARGETS[-1][0])
    need(reached == set(full_graph),"Unreachable extra admitted input")
    need(handoff["status"] == "GENUINE_ACCEPTED56_INPUT_BINDING"
         and handoff["original54_manifest_sha256"] == digest(packet/"original54/accepted_imports.json")
         and handoff["accepted56_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_pair_acceptance_commit"] == ADMISSION_COMMIT
         and handoff["original54_records_and_providers_unchanged"] is True
         and handoff["new_consumers_accepted"] is False
         and resolution["status"] == "EXPLICIT_PAIR_NATIVE_ADMISSION_TWO_NEW_SOURCE_ONLY"
         and resolution["current_accepted_rows"] == component["rows"]
         and resolution["current_target_modules"] == [t[0] for t in EXACT_TARGETS]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact56 handoff or explicit dependency admission resolution differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_current_source_boundary(packet, pins, files, targets, helper):
    """Bind both full source packets and genuine reviews; preserve frozen historical pending labels."""
    binding = read_json(packet / "SOURCE_CURRENT_BINDINGS.json")
    need(binding["schema"] == 1 and binding["status"] == "TWO_GENUINE_SOURCE_REVIEWS_NATIVE_PENDING"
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
         and len(binding["graft_prefixes"]) == 4
         and all(a["source_file"] in seen and a["audit_file"] in seen and a["file"] in seen
                 and a["bindings_file"] in seen for a in EXACT_SOURCE_AUTHORITIES.values()),
         "Exact complete source and independent-review coverage differs")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    need(resolution["root_pair_acceptance_commit"] == ADMISSION_COMMIT
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["source_reviews_are_not_native_admission"] is True
         and resolution["current_new_source_order"] == [t["module"] for t in targets]
         and resolution["current_accepted_input_count"] == 56,
         "Actual admitted predecessors and new source-only consumers are not separated")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-fourteen-three-fifteenth-seventeenth-native-20261225.yml",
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
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE54_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","accepted_pair/ROOT_NATIVE_ACCEPTANCE.json",
        "TWO_ACCEPTED_COMPONENTS.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED56_HANDOFF.json",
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
         and review.get("status") == "PASS_FOURTEEN_THREE_FIFTEENTH_SEVENTEENTH56_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED56_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":56},"Exact operative review/closure descriptors differ")
    claim = read_json(packet/"ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 2
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 2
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
         and len(targets) == 2 and pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Exact two-target sources or genuine review binding differs")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 2 and [e["module"] for e in endpoints] == [t["module"] for t in targets]
         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],
         "Exactly two complete original17/14/five endpoints required")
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
         and len(intake["modules"]) == 56, "Fifty-six original inputs were not restored")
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
        need(len(record["targets"]) == 2 and len(record["stages"]) == 6
             and record["native_processes_started"] == 6 and record["native_launch_attempts"] == 6
             and len(objects) == 2 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 2
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact one-module/one-endpoint/three-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only ThreeFifteenth then ThreeNineSeventeenth, both unchanged original17/14/five full endpoints. Exactly56 admitted inputs remain unchanged and are restore-only, including the original generic and ThreeZeroCut objects. Stop at first failure, preserving earlier successful objects/receipts for separate original admission. No accepted recompilation/replay, canonical key or main publication."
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
