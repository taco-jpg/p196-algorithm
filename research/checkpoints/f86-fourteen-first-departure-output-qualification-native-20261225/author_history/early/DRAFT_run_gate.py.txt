#!/usr/bin/env python3
"""Two full original17/14/five endpoints: FirstDeparture then ZeroExclusion; exact54 inputs restore-only."""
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
SCHEMA = 'p196-r64-fourteen-first-departure-output-qualification-native-v1'
TASK = 'p196-r64-first-departure-output-qualification-native-54-2-2'
BRANCH = 'research/f86-fourteen-first-departure-output-qualification-native-20261225'
SCOPE = {'accepted_inputs': 54, 'new_modules': 2, 'new_endpoints': 2, 'native_stages': 6}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
EXACT_HELPERS = {"runtime_helpers.py":"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429","restore_imports.py":"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802","consumer_runtime_hydrate.py":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original53/run_gate.py', 'original53/original51/run_gate.py', 'original53/original51/original50/run_gate.py')
EXACT_TARGETS = [['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture', 'cadd1294c6a1d51d5b18911baee9c065cea16822488aa443b45a24a9f7892795', '2b09a25df596f913775c758ecd7352ea5f713228ef2ce257eb8377d464424757'], ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion', 'e93d89917c425f31a7e2419b2b6b39417164224ec877c0c334b12238f7b330cd', 'f509cc7e4f193c129d03422fd416ca10a869d24edcea72c97c7c34eb4d42b58a']]
EXACT_ENDPOINTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture.actual196_0001000_ten_eight_seventeen_fourteen_nine_first_departure', 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_zero_exclusion'}
EXACT_TARGET_IMPORTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning'], 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion': ['P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport']}
EXACT_SOURCE_AUTHORITIES = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture': {'review_commit': 'becef1a0f5c6abc34314e11eb7d59de9f931a165', 'candidate_commit': '3eace8e1e0403e68addb29a4ec0f254998597f6c', 'file': 'current_source_review/INDEPENDENT_SOURCE_REVIEW.json', 'mode': '100644', 'bytes': 31787, 'sha256': '17748b5353d179e3d17cac424483eb84b7b47bc2f446bff9e6360ac6211c9339', 'git_blob_sha1': '52023ba3fdc7464063e9f6bd495c88fcc01b621b', 'bindings_file': 'current_source_review/INDEPENDENT_BINDINGS.json', 'bindings_bytes': 39456, 'bindings_sha256': '207adb5c0d6071180868ba32298d462cc340c7d9a3bb77962faf4dd40ff7e9bc', 'bindings_git_blob_sha1': 'a6d238252ffcb04fd4d69b8b5120124e2b229505', 'source_file': 'current_source/draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt', 'audit_file': 'current_source/draft/FullTypeAudit.lean.txt', 'source_root': 'current_source', 'contract_file': 'contracts/first_departure.json', 'exact_source_scope': {'new_modules': 1, 'endpoints': 1}, 'complete_source_type_field': 'complete_source_type', 'complete_literal_audit_type_field': 'complete_literal_audit_type', 'initial_LF_retained': True, 'static_verification': {'status': 'PASS', 'check_count': 408, 'failed': 0, 'exact_author_check_count': 65, 'author_record_join_checks_included_in_independent_count': 65, 'current_whole_bodies': 17, 'supplemental_whole_bodies': 10, 'checker': 'INDEPENDENT_DATA_CHECKER.js', 'report': 'INDEPENDENT_DATA_CHECKS.json', 'reproduction': 'REPRODUCE_REVIEW.mjs'}, 'root_authentication_file': 'current_root_authentication/ROOT_SOURCE_AUTHENTICATION.json', 'root_authentication_commit': 'b7c6112b224ab4b1c7bb19b9bbbf4d48e0512a9c', 'root_authentication_root': 'research/checkpoints/f86-fourteen-first-departure-output-root-source-authentication-20261225', 'root_authentication_identity': {'mode': '100644', 'bytes': 3521, 'sha256': '8a30e0fec2145f7c578dd707559b83c123dff62b7ccd9a00e4be0d810c6ec5eb', 'git_blob_sha1': '0796d0a0ed2790bc0fdad172047021d6edece8f8'}, 'root_authentication_status': 'PASS_ROOT_GENUINE_FIRST_DEPARTURE_SOURCE_AUTHENTICATION', 'retention_field': 'full_prior_conclusion_retained'}, 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion': {'review_commit': '6caf9f4208373ddc0690077e4d3e632161782a2f', 'candidate_commit': '86cf384f9b1d826dc91af1c67f653a6ce0380ab8', 'file': 'source_reviews/zero_exclusion/INDEPENDENT_SOURCE_REVIEW.json', 'mode': '100644', 'bytes': 29044, 'sha256': '15c286bdfbd6d5321da54838483341322365757d011e719d600448de0e23f6b3', 'git_blob_sha1': '4b3b8d273aeca8f2a23a9207a10ec3d3da80f0ae', 'bindings_file': 'source_reviews/zero_exclusion/INDEPENDENT_BINDINGS.json', 'bindings_bytes': 56062, 'bindings_sha256': '076d73dc8f1d88d37bc312dc84580c729b01849659ee7f04b133ee7d16ecda0a', 'bindings_git_blob_sha1': '9acadc499ecdb69e04c8efbcb100c769966ed051', 'source_file': 'source_zero_exclusion/current/OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean', 'audit_file': 'source_zero_exclusion/current/AUDIT_OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion.lean', 'source_root': 'source_zero_exclusion/current', 'contract_file': 'contracts/zero_exclusion.json', 'exact_source_scope': {'new_modules': 1, 'endpoints': 1}, 'complete_source_type_field': 'complete_source_type', 'complete_literal_audit_type_field': 'complete_literal_audit_type', 'initial_LF_retained': True, 'static_verification': {'check_count': 2311, 'failed': 0, 'base_checks': 2011, 'current_checks': 300, 'checker': 'INDEPENDENT_DATA_CHECKER.js', 'report': 'INDEPENDENT_DATA_CHECKS.json', 'report_pin': {'bytes': 262230, 'sha256': '189048a274c9ca941cbf27dca49c08faad3b33bda0f50deba94a97828c6ee108', 'git_blob_sha1': '212ef0c219d4693498f1d7ba0b5da9e7ab6d9336'}, 'metadata': 'INDEPENDENT_DATA_METADATA.json', 'entrypoint': 'REPRODUCE_REVIEW.cjs'}, 'root_authentication_file': 'source_authentication/zero_exclusion/ROOT_SOURCE_AUTHENTICATION.json', 'root_authentication_commit': 'fdc2311b74a14a5ed7900cb43f80265ca2f9042d', 'root_authentication_root': 'research/checkpoints/f86-fourteen-four-fifteenth-zero-root-source-authentication-20261225', 'root_authentication_identity': {'mode': '100644', 'bytes': 2825, 'sha256': '840129c6a06e62e3c3e0c7aba86080d2b495c88261b2601c4e19a24b0f42104f', 'git_blob_sha1': 'bbfddb907913eea32a7ca4b8373d8f4be5ceaa30'}, 'root_authentication_status': 'PASS_ROOT_GENUINE_ZERO_EXCLUSION_SOURCE_AUTHENTICATION', 'retention_field': 'retained_entire_prior_conclusion'}}
EXACT_CONTRACTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenNineFirstDeparture': 'contracts/first_departure.json', 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthZeroExclusion': 'contracts/zero_exclusion.json'}
EXACT_SOURCE_GROUPS = [('source_first_departure', '8a3f56d27b9e020b5f7e699ebd1edbb1dfa54117', 99), ('source_reviews/first_departure', 'c316f27393fec1cda87ea45242e46da1a657c95e', 18), ('source_zero_exclusion/base', '2bdad5ae398f34653b3b7aacdf42f586d6fa43bb', 83), ('source_zero_exclusion/current', 'e60b8f99c10cc67cd9d1435f21cb70222c217430', 11), ('source_reviews/zero_exclusion', '44b83ca343757d01ef4a092792e43bba0b29446d', 16), ('current_source', 'c81c59263da322d1c0cebb1af537dd4e6fbbdc43', 17), ('current_source_review', 'f6051751cd88dd2493118b157ddceb38eaf6bf21', 20), ('current_root_authentication', '12b714ed9d5419b452c5badf9f8d25badddf45a8', 5), ('failed_attempt', '7cce3005a269a35e2bf83a62c1ebb6e1079c91af', 20), ('failed_initial', '42e819edf5bea88fadf1e25cff60981b9144b936', 2)]
EXACT_GRAPH_COUNTS = {'total_nodes': 56, 'project_edges': 92, 'standard_edges': 5}
BASELINE_COMMIT = '96b18a6568c7eb9bda98c561ee67f2b3c73d7a28'
ADMISSION_COMMIT = '1977277128bb8d9d11e9682f1daced59f68da2ab'
EXACT_ADMISSION = {'mode': '100644', 'bytes': 37108, 'sha256': '195118c7514caff5d1f03b89ee585fa4b61afae9c5091feb02c432810f42300c', 'git_blob_sha1': '2bfa01011daf7502acabc042b0388fb08f05c302', 'provider': {'kind': 'repository_file', 'repository': 'taco-jpg/p196-algorithm', 'commit': '1977277128bb8d9d11e9682f1daced59f68da2ab', 'path': 'research/checkpoints/f86-fourteen-four-fifteenth-original-native-acceptance-20261225/ROOT_NATIVE_ACCEPTANCE.json', 'mode': '100644', 'bytes': 37108, 'sha256': '195118c7514caff5d1f03b89ee585fa4b61afae9c5091feb02c432810f42300c', 'git_blob_sha1': '2bfa01011daf7502acabc042b0388fb08f05c302'}}
ACCEPTED_FIFTEENTH_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport'
FORBIDDEN_FIFTH_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport'
EXACT_FIFTEENTH = {'source_sha256': '355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c', 'audit_sha256': 'fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1', 'object_sha256': 'aa6c91bda0a71e4c3d84cb0a398277cad3d229bd903ebbe08a9e1bdf01625558'}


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


def validate_reviewed_original53(packet, pins, helper, restore):
    """Authenticate all2558 actual baseline bodies and reuse only its admitted53 authority."""
    prior = packet / "original53"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "ad42993a5118f7d6ced7636c92c0dbaa5308f1eac9c6318578b720c5ee7e5456"
         and digest(prior / "run_gate.py") == "89f458ef3139581d729ad28b4c23443e8e9ec519d045ad5eabae29f71621306f"
         and prior_pins["schema"] == "p196-r64-fourteen-four-fifteenth-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":53,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually launched53 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 492880
         and digest(review_path) == "2a937c35bc0e64cd629862d28adf838c26937bf1c464e5f0e8fa0a93a48d91ef"
         and review["schema"] == 1
         and review["status"] == "PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "f379a7083db425d3fb9b78fed4ae48238c77914f"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED53_HANDOFF.json"]
         and prior_pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":digest(review_path)},
         "Genuine current53 independent control approval differs")
    preservation = read_json(packet / "BASELINE53_PRESERVATION.json")
    expected = {**prior_pins["files"],"gate_pins.json":digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "96b18a6568c7eb9bda98c561ee67f2b3c73d7a28"
         and preservation["baseline_packet_tree"] == "5bea42199bd07c65db947415b21ce9718d01e5a6"
         and len(expected) == len(preservation["files"]) == 2558
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete2558-body original53 boundary differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original53/"+row["original_path"],"Original53 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] == pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Exact historical original53 body differs: "+row["original_path"])
    baseline = load_helper(prior,"run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"] and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] == {name:prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original53/"+name] == prior_pins["files"][name] for name in baseline.CODE),
         "Archived53 code or genuine code approval differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Restore original53 plus only the originally admitted Fifteenth object."""
    old_handoff, old_manifest, old_modules, old_graph = validate_reviewed_original53(packet,pins,helper,restore)
    saved = packet/"admitted_fifteenth"
    acceptance_path, run_path = saved/"ROOT_NATIVE_ACCEPTANCE.json",saved/"run.json"
    acceptance, run = read_json(acceptance_path),read_json(run_path)
    component = read_json(packet/"FIFTEENTH_ACCEPTED_COMPONENT.json")
    manifest = read_json(packet/"accepted_imports.json")
    resolution = read_json(packet/"DEPENDENCY_ADMISSION_RESOLUTION.json")
    handoff = read_json(packet/"ACCEPTED54_HANDOFF.json")
    original_scope = {"accepted_inputs":53,"new_modules":1,"new_endpoints":1,"native_stages":3}
    axioms = ["propext","Classical.choice","Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == EXACT_ADMISSION["bytes"]
         and digest(acceptance_path) == EXACT_ADMISSION["sha256"]
         and acceptance["schema"] == 1 and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and type(acceptance["accepted_modules"]) is int and acceptance["accepted_modules"] == 1
         and type(acceptance["accepted_endpoints"]) is int and acceptance["accepted_endpoints"] == 1
         and acceptance["accepted_inputs_before"] == 53 and acceptance["branch_closure_count_after"] == 54
         and acceptance["global_union_count_claimed"] is False and acceptance["admitted_scope"] == original_scope
         and acceptance["source_control_authorities"]["genuine_control_review"] == "1aaf72fe2df47766049d1e122ce8320bda666595"
         and acceptance["source_control_authorities"]["control_sha256"] == digest(packet/"original53/INDEPENDENT_CONTROL_REVIEW.json")
         and acceptance["source_control_authorities"]["active_source"] == BASELINE_COMMIT,
         "Genuine original Fifteenth admission or actual count schema differs")
    original,custody = acceptance["original_run"],acceptance["original_selected_custody"]
    need(original["head"] == BASELINE_COMMIT and original["run"] == 52022362060
         and original["job"] == 160849428518 and original["attempt"] == 1
         and original["workflow_id"] == 469689799 and original["status"] == "success"
         and original["scope"] == original_scope and original["activation_fence"] == 1
         and original["native_processes_started"] == original["native_launch_attempts"] == 3
         and original["old_source_compilations"] == original["old_replays"] == original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False and original["log_attempts"] == 0
         and original["artifact_attempts"] == 1 and original["artifact_id"] == 17941650355
         and original["artifact_closed"] is True
         and original["outer_bytes"] == 37849006
         and original["outer_sha256"] == "30cf701dad088b83fa7a766e5b1fa9b91ae2b5157fb2b03c68294a6b96566a1f"
         and original["inner_bytes"] == 38735268
         and original["inner_sha256"] == "0738eefa629cb7586b60fe658ec62150dce98f9fa7050134afee29cf407d7649"
         and custody["commit"] == "5482d2455fd98e4dbd9f5b659ed499ec297c2883"
         and custody["selected_members"] == 12 and custody["complete_binary_objects_freshly_read"] == 1
         and custody["whole_outer_and_inner_carriers_preserved"] is True
         and custody["full_carriers_in_this_Git_commit"] is False
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None
         and acceptance["original_evidence_qualifications"]["no_current_raw_job_log_acquisition"] is True
         and acceptance["original_evidence_qualifications"]["old_import_object_roots_not_exported"] is True
         and acceptance["original_evidence_qualifications"]["old_objects_not_rehashed_by_this_verifier"] is True,
         "Original Fifteenth custody, counters or historical unknowns differ")
    need(regular(run_path) and run_path.stat().st_size == 53416
         and digest(run_path) == "265bdc9ebca3861fd4ed1f30549aea7b4905b5d21d006c3f167bbdedadaf22dd"
         and acceptance["native_receipt"]["sha256"] == digest(run_path)
         and run["schema"] == "p196-r64-fourteen-four-fifteenth-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == BASELINE_COMMIT
         and run["pins_sha256"] == digest(packet/"original53/gate_pins.json")
         and run["scope"] == original_scope and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["targets"]) == len(acceptance["targets"]) == 1 and len(run["stages"]) == 3
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False and run["runtime"] == acceptance["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Exact original three-stage successful receipt differs")
    admitted,actual = acceptance["targets"][0],run["targets"][0]
    name,endpoint = admitted["module"],admitted["endpoints"][0]
    need(name == ACCEPTED_FIFTEENTH_MODULE and len(admitted["endpoints"]) == 1
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == admitted["source_sha256"] == EXACT_FIFTEENTH["source_sha256"]
         and actual["audit_sha256"] == admitted["audit_sha256"] == EXACT_FIFTEENTH["audit_sha256"]
         and actual["object_sha256"] == admitted["object"]["sha256"] == EXACT_FIFTEENTH["object_sha256"]
         and admitted["object"]["bytes"] == 2092800
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint:axioms}
         and (admitted["original_binders"],admitted["original_premises"],admitted["conclusion_implications"],admitted["additional_public_premises"]) == (17,14,5,0)
         and [(s["module"],s["stage"]) for s in run["stages"]] == [(name,s) for s in ("compile","official_replay","imported_audit")]
         and admitted["stages"] == run["stages"],
         "Original Fifteenth same-object or full public-type admission differs")
    for stage,command in zip(run["stages"],acceptance["exact_native_commands"]):
        pc = stage["postcheck"]
        log = saved/"logs"/relative(stage["log"])
        need({k:stage[k] for k in command} == command and stage["status"] == "passed" and stage["returncode"] == 0
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 53
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":53}
             and pc["new_object_hashes"] == {helper.module_path(name,".olean").as_posix():admitted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Saved original stage or original53/runtime postguards differ")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"","Original same-object replay log differs")
        else:
            need(helper.parse_axioms(log.read_text(),admitted) == admitted["endpoint_axioms"]
                 and "sorryAx" not in log.read_text(),"Original full audit axiom output differs")
    need(run["accepted_import_snapshot"] == {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph,name:admitted["source_imports"]},
         "Original53 input snapshot or complete original graph differs")
    row = component["row"]
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED_FIFTEENTH_RESTORE_ONLY"
         and component["root_acceptance_commit"] == ADMISSION_COMMIT and component["root_acceptance"] == acceptance
         and component["Fifth_dependency"] is False and row["module"] == name
         and row["imports"] == admitted["source_imports"]
         and row["source"] == admitted["source"] and row["object"] == admitted["object"],
         "Exact original Fifteenth component differs")
    expected_provenance = {
        "cohort":"ROOT_FIFTEENTH_ORIGINAL_NATIVE_ADMISSION","commit":ADMISSION_COMMIT,
        "sha256":digest(acceptance_path),"receipt":component["receipt_provider"],
        "accepted_modules":1,"accepted_endpoints":1,
        "source_control_authorities":acceptance["source_control_authorities"],
        "original_run":original,"original_selected_custody":custody,
        "original_target":actual,"stages":run["stages"],
        "full_public_type":admitted["complete_source_type"],"full_audit_type":admitted["complete_literal_audit_type"],
        "public_telescope":admitted["public_telescope"],"audit":admitted["audit"],"endpoint_axioms":admitted["endpoint_axioms"],
        "trace_sha256":None,"canonical_replay_key":None,
        "original_evidence_qualifications":acceptance["original_evidence_qualifications"],"qualifications":acceptance["qualifications"]}
    need(row["original_acceptance"] == expected_provenance,"Original Fifteenth full provenance or evidence qualifications differ")
    for role in ("source","audit","object"):
        provider = admitted[role]
        need(provider["kind"] == "repository_file" and provider["repository"] == "taco-jpg/p196-algorithm"
             and provider["commit"] == custody["commit"] and provider["mode"] == "100644"
             and provider["original_zip_mode"] == 33188 and provider["original_permission_mode"] == 420,
             "Original full POSIX mode and separate permission mode or immutable provider differ")
    texts = {}
    for role in ("source","audit"):
        path = saved/(role+".lean.txt"); raw = path.read_bytes(); provider = admitted[role]
        need(regular(path) and len(raw) == provider["bytes"] and digest(path) == provider["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == provider["git_blob_sha1"],
             "Complete accepted Fifteenth source or audit bytes differ")
        texts[role] = raw.decode("utf-8")
    marker = "theorem "+endpoint.rsplit(".",1)[1]
    need(texts["source"].count(marker) == 1 and texts["audit"].count("\nexample\n") == 1
         and texts["source"].split(marker,1)[1].split(" := by",1)[0] == admitted["complete_source_type"]
         and texts["audit"].split("\nexample",1)[1].split(" :=",1)[0] == admitted["complete_literal_audit_type"]
         and helper.imports(texts["source"]) == row["imports"] and helper.imports(texts["audit"]) == [name]
         and component["receipt_provider"] == EXACT_ADMISSION["provider"],
         "Full admitted17/14/five type, imports or receipt transport differs")
    changed = {"purpose","accepted_roots","imports","authority","fifteenth_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == old_manifest["imports"]+[row]
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"]
         and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k:v for k,v in manifest.items() if k not in changed} == {k:v for k,v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],"historical53_authority_unchanged":True,"current_extension":"fifteenth_extension_authority"}
         and manifest["fifteenth_extension_authority"] == component["authority"],
         "Exact54 resolver manifest or original53 records/providers differ")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 53 and len(modules) == 54 and graph == {**old_graph,name:row["imports"]}
         and target_graph == EXACT_TARGET_IMPORTS and FORBIDDEN_FIFTH_MODULE not in full_graph
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["pending_admission_inputs"],closure["new_modules"],closure["endpoints"],closure["native_stages"]) == (54,0,0,2,2,6)
         and closure["total_nodes"] == len(full_graph) == EXACT_GRAPH_COUNTS["total_nodes"]
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == EXACT_GRAPH_COUNTS["project_edges"]
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == EXACT_GRAPH_COUNTS["standard_edges"],
         "Exact54-input/two-target source closure differs")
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
        active.remove(n);reached.add(n)
    for target in EXACT_TARGETS:
        visit(target[0])
    need(reached == set(full_graph),"Unreachable extra accepted input")
    need(handoff["status"] == "GENUINE_ACCEPTED54_FIFTEENTH_INPUT_BINDING"
         and handoff["original53_manifest_sha256"] == digest(packet/"original53/accepted_imports.json")
         and handoff["accepted54_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_fifteenth_acceptance_commit"] == ADMISSION_COMMIT
         and handoff["original53_records_and_providers_unchanged"] is True
         and handoff["Fifth_dependency"] is False and handoff["new_consumers_accepted"] is False
         and resolution["status"] == "EXPLICIT_ADMITTED54_TWO_SOURCE_ONLY_TARGETS"
         and resolution["current_accepted_row"] == row
         and resolution["current_target_modules"] == [t[0] for t in EXACT_TARGETS]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Current54 handoff or explicit dependency resolution differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_current_source_boundary(packet, pins, files, targets, helper):
    bindings = read_json(packet/"SOURCE_CURRENT_BINDINGS.json")
    need(bindings["status"] == "EXACT_TWO_GENUINELY_REVIEWED_SOURCE_PACKETS"
         and bindings["authorities"] == EXACT_SOURCE_AUTHORITIES
         and bindings["old_source_freeze_labels_unchanged"] is True
         and bindings["target_native_acceptance"] is None
         and [(g["prefix"],g["packet_tree"],len(g["files"])) for g in bindings["groups"]] == EXACT_SOURCE_GROUPS,
         "Complete source/review groups or genuine authorities differ")
    for group in bindings["groups"]:
        source_root = packet/relative(group["prefix"])
        need({p.relative_to(source_root).as_posix() for p in source_root.rglob("*") if p.is_file()} ==
                  {r["path"] for r in group["files"]}
             and not any(p.is_symlink() for p in source_root.rglob("*")),
             "Current source/review subtree contains extra or missing bodies")
        for spec in group["files"]:
            need(spec["current_path"] == group["prefix"]+"/"+spec["path"],"Current source path substitution differs")
            path = packet/relative(spec["current_path"]);raw = path.read_bytes()
            need(regular(path) and spec["mode"] == "100644" and len(raw) == spec["bytes"]
                 and digest(path) == spec["sha256"] == files[spec["current_path"]]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == spec["git_blob_sha1"],
                 "Exact current source or genuine review body differs: "+spec["current_path"])
    for filename,delta_file,original in (("run_gate.py","CONTROLLER_DELTA.json","original53/run_gate.py"),
                                        ("WORKFLOW.yml","WORKFLOW_DELTA.json","original53/WORKFLOW.yml")):
        delta = read_json(packet/delta_file);restored = (packet/filename).read_text()
        need(delta["baseline"] == BASELINE_COMMIT and delta["baseline_file"] == original,
             "Current exact inverse provenance differs")
        for group in reversed(delta["groups"]):
            need(restored.count(group["after"]) == group["occurrences"],"Exact inverse occurrence differs: "+filename)
            restored = restored.replace(group["after"],group["before"])
        need(restored.encode() == (packet/original).read_bytes(),"Whole actual53 inverse differs: "+filename)
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == len(targets) == 2,"Exactly two current complete endpoints required")
    for target,endpoint in zip(targets,endpoints):
        name = target["module"]
        contract = read_json(packet/EXACT_CONTRACTS[name])
        review = read_json(packet/EXACT_SOURCE_AUTHORITIES[name]["file"])
        need(contract == endpoint
             and contract["literal_type"] == review["complete_source_type"]
             and contract["audit_literal_type"] == review["complete_literal_audit_type"]
             and contract["public_telescope"] == review["public_telescope"]
             and contract["additional_public_premises"] == 0
             and contract["entire_prior_conclusion_retained"] is True
             and contract["native_acceptance"] is None,
             "Exact complete source/literal audit contract differs")
    first = read_json(packet/"source_first_departure/EXACT_SOURCE_CLOSURE.json")
    zero = read_json(packet/"source_zero_exclusion/base/EXACT_SOURCE_CLOSURE.json")
    zero_current = read_json(packet/"source_zero_exclusion/current/INHERITED_SOURCE_CLOSURE.json")
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    resolution = read_json(packet/"DEPENDENCY_ADMISSION_RESOLUTION.json")
    old51 = read_json(packet/"original53/original51/accepted_imports.json")
    graph51 = {r["module"]:r["imports"] for r in old51["imports"]}
    need(first["accepted_graph"] == zero["accepted_graph"] == graph51
         and zero_current == zero
         and (first["accepted_inputs"],first["pending_inputs"],first["new_modules"],first["endpoints"]) == (51,2,1,1)
         and (zero["accepted_inputs"],zero["pending_inputs"],zero["new_modules"],zero["endpoints"]) == (51,3,1,1)
         and (first["total_nodes"],first["project_edges"],first["standard_edges"]) == (54,90,5)
         and (zero["total_nodes"],zero["project_edges"],zero["standard_edges"]) == (55,91,5)
         and first["native_acceptance"] is zero["native_acceptance"] is None
         and first["new_object"] is zero["new_object"] is None
         and {**first["accepted_graph"],**first["pending_graph"]} ==
              {n:ds for n,ds in closure["accepted_graph"].items() if n != ACCEPTED_FIFTEENTH_MODULE}
         and {**zero["accepted_graph"],**zero["pending_graph"]} == closure["accepted_graph"]
         and {**first["graph"],**zero["graph"]} == closure["graph"]
         and resolution["historical_source_closures"] == {"first_departure":first,"zero_exclusion":zero}
         and resolution["current_source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and resolution["current_fifteenth_admission"]["commit"] == ADMISSION_COMMIT
         and resolution["current_fifteenth_admission"]["sha256"] == digest(packet/"admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json")
         and resolution["current_fourth_pruning_admission"]["commit"] == "f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3"
         and resolution["Fifth_dependency"] is False,
         "Historical source-only labels or explicit current native admission joins differ")


def validate_output_qualification_revision(packet, pins):
    history = read_json(packet/"ACTUAL54_BASELINE_PRESERVATION.json")
    old_pins = read_json(packet/"prior_failed54/gate_pins.json")
    old_review = read_json(packet/"prior_failed54/INDEPENDENT_CONTROL_REVIEW.json")
    need(history["baseline_commit"] == "efa1e15406cf1a6f769a479aec0f32d1ca5c2e2a"
         and history["baseline_packet_tree"] == "2a6b4a0c946109e468becf5d5394c9ac27a0c37b"
         and history["baseline_file_count"] == len(history["rows"]) == 2870
         and digest(packet/"prior_failed54/gate_pins.json") ==
             "bd9506655fbed23c42984211bc515a2bea3c370a55111a96227e82bed75f0269"
         and digest(packet/"prior_failed54/INDEPENDENT_CONTROL_REVIEW.json") ==
             "5a744486d925c48213c8dff52c954a9dd53ba1415837ee912969db1490e4b5eb"
         and old_pins["enabled"] is True and old_pins["new_scope"] == SCOPE
         and old_review["schema"] == 1
         and old_review["status"] == "PASS_FOURTEEN_FIRST_DEPARTURE_ZERO_EXCLUSION54_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == SCOPE and old_review["approved_limits"] == LIMITS
         and old_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in old_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"},
         "Exact failed54 baseline or genuine historical approval differs")
    need({r["path"] for r in history["rows"]} == set(old_pins["files"])|{"gate_pins.json"},
         "Historical failed54 complete path inventory differs")
    for row in history["rows"]:
        original, retained = row["path"], row["retained_at"]
        expected = ("bd9506655fbed23c42984211bc515a2bea3c370a55111a96227e82bed75f0269"
                    if original == "gate_pins.json" else old_pins["files"][original])
        need(row["mode"] == "100644" and row["sha256"] == expected
             and retained in pins["files"] and pins["files"][retained] == expected,
             "Overwritten or inherited failed54 body is not preserved: "+original)
    source = packet/"current_source/draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt"
    original = packet/"source_first_departure/draft/OuterElevenTenEightSeventeenFourteenNineFirstDeparture.lean.txt"
    restored = source.read_text()
    operations = read_json(packet/"current_source/REPAIR_OPERATIONS.json")
    need(len(operations) == 3 and [x["kind"] for x in operations] ==
             ["identifier_qualification","identifier_qualification","provenance_comment"],
         "Exact output qualification repair scope differs")
    for operation in reversed(operations):
        need(restored.count(operation["replacement"]) == 1,"Repair inverse occurrence differs")
        restored = restored.replace(operation["replacement"],operation["old"])
    need(restored.encode() == original.read_bytes() == (packet/"current_source/original/Source.lean.txt").read_bytes()
         and (packet/"current_source/draft/FullTypeAudit.lean.txt").read_bytes() ==
             (packet/"source_first_departure/draft/FullTypeAudit.lean.txt").read_bytes()
         and pins["targets"][1] == old_pins["targets"][1]
         and pins["source_authorities"][pins["targets"][1]["module"]] ==
             old_pins["source_authorities"][pins["targets"][1]["module"]]
         and (packet/"accepted_imports.json").read_bytes() ==
             (packet/"prior_failed54/accepted_imports.json").read_bytes(),
         "Proof inverse, unchanged audit/ZeroExclusion or exact54 provider records differ")
    failure_root = packet/"failed_attempt"
    run = read_json(failure_root/"projected_originals/r64-fourteen-first-departure-zero-exclusion-native/evidence/run.json")
    slots = read_json(failure_root/"ORIGINAL_REQUEST_SLOTS.json")
    need(run["status"] == "failed" and run["source_commit"] == history["baseline_commit"]
         and run["pins_sha256"] == digest(packet/"prior_failed54/gate_pins.json")
         and run["scope"] == SCOPE and run["targets"] == [] and len(run["stages"]) == 1
         and run["native_launch_attempts"] == run["native_processes_started"] == 1
         and run["stages"][0]["module"] == pins["targets"][0]["module"]
         and run["stages"][0]["stage"] == "compile"
         and run["stages"][0]["status"] == "failed" and run["stages"][0]["returncode"] == 1
         and run["failure_postcheck"]["status"] == "passed"
         and run["failure_postcheck"]["accepted_import_count"] == 54
         and run["failure_postcheck"]["new_object_hashes"] == {}
         and run["failure_runtime_postcheck"]["status"] == "passed"
         and run["failure_runtime_postcheck"]["actual_entries"] == 5151
         and run["failure_runtime_postcheck"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
         and slots["actual_run"] == 52032595975 and slots["actual_job"] == 160882392092
         and slots["actual_head"] == history["baseline_commit"] and slots["attempt"] == 1
         and slots["LOG"]["attempts"] == 1 and slots["ART"]["attempts"] == 0
         and slots["current_native_outcome"]["accepted_new_endpoints"] == 0
         and slots["current_native_outcome"]["subsequent_target_executed"] is False,
         "Actual failed original history or closed original acquisition counters differ")
    for filename, delta_file in (("run_gate.py","OUTPUT_QUALIFICATION_CONTROLLER_DELTA.json"),
                                 ("WORKFLOW.yml","OUTPUT_QUALIFICATION_WORKFLOW_DELTA.json")):
        delta = read_json(packet/delta_file)
        need(delta["baseline_commit"] == history["baseline_commit"]
             and delta["baseline_file"] == "prior_failed54/"+filename,
             "Current whole-inverse provenance differs")
        text = (packet/filename).read_text()
        for group in reversed(delta["groups"]):
            need(text.count(group["after"]) == group["occurrences"],"Current inverse occurrence differs")
            text = text.replace(group["after"],group["before"])
        need(text.encode() == (packet/delta["baseline_file"]).read_bytes(),
             "Current whole inverse does not restore the actual failed54 body")
    current_review = read_json(packet/EXACT_SOURCE_AUTHORITIES[pins["targets"][0]["module"]]["file"])
    need(current_review["scope"]["accepted_inputs"] == 53
         and current_review["scope"]["pending_inputs"] == 0
         and pins["new_scope"]["accepted_inputs"] == 54,
         "Minimal FirstDeparture53 source cone and paired54 native cone were conflated")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-fourteen-first-departure-output-qualification-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE53_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","admitted_fifteenth/ROOT_NATIVE_ACCEPTANCE.json",
        "FIFTEENTH_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED54_HANDOFF.json",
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
         and review.get("status") == "PASS_FOURTEEN_FIRST_DEPARTURE_OUTPUT_QUALIFICATION54_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED54_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":54},"Exact operative review/closure descriptors differ")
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
         and len(targets) == 2 and pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Exact FirstDeparture/ZeroExclusion sources or genuine review bindings differ")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 2 and [e["module"] for e in endpoints] == [t["module"] for t in targets]
         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],
         "Exactly two complete original17/14/five endpoints required")
    for target, endpoint in zip(targets,endpoints):
        name = target["module"]
        need(target["endpoints"] == [EXACT_ENDPOINTS[name]]
             and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_ENDPOINTS[name]}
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
        authority = EXACT_SOURCE_AUTHORITIES[name]
        source_review = read_json(packet/authority["file"])
        need(files[authority["file"]] == authority["sha256"]
             and (packet/authority["file"]).stat().st_size == authority["bytes"]
             and files[authority["bindings_file"]] == authority["bindings_sha256"]
             and (packet/authority["bindings_file"]).stat().st_size == authority["bindings_bytes"]
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["source"]["sha256"] == target["source_sha256"]
             and source_review["source"]["bytes"] == target["source_bytes"]
             and source_review["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == target["audit_bytes"]
             and source_review["module"] == name and source_review["endpoint"] == target["endpoints"][0]
             and source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and source_review["complete_source_type"] == source_type
             and source_review["complete_literal_audit_type"] == audit_type
             and source_review["public_telescope"] == endpoint["public_telescope"]
             and (source_review["original_binders"],source_review["original_premises"],
                  source_review["conclusion_implications"]) == (17,14,5)
             and source_review["static_verification"] == authority["static_verification"]
             and source_review[authority["retention_field"]] is True
             and source_review["new_public_premises"] == 0
             and source_review["native_acceptance"] is None,
             "Genuine current per-target source review or full-type schema differs")
        auth_path = packet/authority["root_authentication_file"]
        auth = read_json(auth_path)
        need(regular(auth_path) and digest(auth_path) == authority["root_authentication_identity"]["sha256"]
             and auth_path.stat().st_size == authority["root_authentication_identity"]["bytes"]
             and auth["status"] == authority["root_authentication_status"]
             and auth["review_commit"] == authority["review_commit"]
             and auth["candidate"]["commit"] == authority["candidate_commit"]
             and auth["source"]["sha256"] == target["source_sha256"]
             and auth["audit"]["sha256"] == target["audit_sha256"]
             and auth["native_acceptance"] is False and auth["control_approval"] is False,
             "Exact separate Root source authentication differs")
        need(endpoint["source_sha256"] == target["source_sha256"] and endpoint["audit_sha256"] == target["audit_sha256"]
             and endpoint["literal_type"] == source_type
             and endpoint["full_declaration"] == marker+source_type
             and endpoint["literal_type_sha256"] == hashlib.sha256(source_type.encode()).hexdigest()
             and endpoint["audit_literal_type"] == audit_type
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_type.encode()).hexdigest()
             and source_type.startswith(endpoint["public_telescope"])
             and audit_type.startswith(endpoint["public_telescope"])
             and len(re.findall(r"\([A-Za-z][A-Za-z0-9_]* :",endpoint["public_telescope"])) == 17
             and len(re.findall(r"\(h[A-Za-z0-9_]* :",endpoint["public_telescope"])) == 14
             and (endpoint["original_binders"],endpoint["original_premises"],endpoint["conclusion_implications"]) == (17,14,5)
             and len(endpoint["literal_support"]) == 12 and endpoint["entire_prior_conclusion_retained"] is True
             and endpoint["native_acceptance"] is None
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source_text) == [short]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == target["endpoints"],
             "Literal source/audit expansion, full original scope or axiom-print target differs")
    validate_output_qualification_revision(packet,pins)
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
         and len(intake["modules"]) == 54, "Fifty-four original inputs were not restored")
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
                      accepted_fourth_column_count=1, accepted_fourth_pruning_count=1, accepted_four_fifteenth_count=1,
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
        record["acceptance_scope"] = "Only FirstDeparture then ZeroExclusion, two full original17/14/five endpoints and six sequential stages. Exactly54 admitted inputs include original Fifteenth and exclude Fifth. Stop at first failure and preserve earlier successful objects/receipts for separate admission. No accepted recompilation/replay, model execution, canonical key or main publication."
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
