#!/usr/bin/env python3
"""One repaired original17/14 Eight18 consumer; fifty-one accepted inputs restore without execution."""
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
SCHEMA = 'p196-r64-eight18-fourteenth-unused-parameters-native-v1'
ORIGINAL38_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth",
     "d216a0bec7c1d85e5cc99f511846f69d7e222064c1e020f3a7d8951150274d54",
     "2c465142991d3e8098b78f0683aff7df7a9b0909eebe2a8d0df966838cc1a575"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper",
     "d00ebdacfa8b8ce1c082c71ac2c75a9fd4992bfc9b266ffc52043bf6e9c4dc77",
     "213b1bacedcb3ab8e0efcb01d1e5d595e160ccfb0114591784eb8f91bd4282db"),
)
ORIGINAL38_SCOPE = {"accepted_inputs": 38, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
PRIOR48_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero", "2cca002b18c7f1fc73ed43c3609ecd6288f3da16c9d2ad93ac3fc2296e2b8db4", "9e55e614914be923f48891e8ac8b5d5bc84fee88e83315301be9509eda7e12b5"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenThirteenthSupport", "8497e2bc7887e92875ebda249e6ac97ce0048a4bd4a86fe1009d3807f4dcbe2f", "9a22f985ed13854f71d154566b9117c461421d57471052be1f2331d7e32bcb11"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion", "4e34893314ae6c6d5d21309e9ee4eb13720e6b80d7204e376fa8e4b72cc72865", "dcf6310db129a052def9eeae1ccf17c7c06edf0ba8b7cd0d55e1a5572cfcbd89"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport", "ebce775b1b8fbd5e5d72fc9c9db964dd2069e92299d91ab8fc7e20ac8ddabf46", "fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9"),
)
PRIOR49_TARGETS = (
    ('P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenThirteenthSupport', '3f07e20aacfba30d15fcd85df297361e9a7a79bf391886f3643206b416905f87', '9a22f985ed13854f71d154566b9117c461421d57471052be1f2331d7e32bcb11'),
    ('P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenExclusion', '4e34893314ae6c6d5d21309e9ee4eb13720e6b80d7204e376fa8e4b72cc72865', 'dcf6310db129a052def9eeae1ccf17c7c06edf0ba8b7cd0d55e1a5572cfcbd89'),
    ('P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport', 'ebce775b1b8fbd5e5d72fc9c9db964dd2069e92299d91ab8fc7e20ac8ddabf46', 'fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9'),
)
EXACT_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport","22877a0c76c987ad380f5ec53f6231640312e53ff5552376200f1764d6f89a14","fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9"),
)
TWELFTH_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero'
TWELFTH_ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTwelfthZero.actual196_0001000_ten_eight_eighteen_twelfth_zero'
TWELFTH_ADMISSION_PACKET_TREE = 'c6f68489681d7f022f535c5addd2eb822ebfee46'
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport.actual196_0001000_ten_eight_eighteen_fourteenth_support"}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenFourteenthSupport":{"review_commit":"33408c72f4e448ed09b5b16be001fa1895bb5bfd","file":"unused_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":34708,"sha256":"304e3601bf8921dddeccbcee9e1e061c334b0824dcb27f9945f131b39e39aa9a","candidate_commit":"68734c56359dfce5433e1661fba8cf7e5e65661b","public_file":"unused_review/INDEPENDENT_PUBLIC_TYPES.json","public_sha256":"5f0984d92e09d5390f7924089331b5120f61e74ee499a2cd79490793e5a48d33","check_count":422,"exact_source_scope":{"new_modules":1,"endpoints":1}}}

EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
TASK = 'p196-r64-fourteenth-unused-native-51-1-1'
BRANCH = 'research/f86-eight18-fourteenth-unused-parameters-native-20261225'
SCOPE = {"accepted_inputs":51,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
CODE = ["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original46/run_gate.py","original46/runtime_helpers.py","original46/restore_imports.py","original46/consumer_runtime_hydrate.py","original46/original45/run_gate.py","original46/original45/runtime_helpers.py","original46/original45/restore_imports.py","original46/original45/consumer_runtime_hydrate.py","original46/original45/original43/run_gate.py","original46/original45/original43/original42/run_gate.py","original46/original45/original43/original42/original41/run_gate.py","original46/original45/original43/original42/original41/prior/original40/run_gate.py","original46/original45/prior/accepted44/run_gate.py","prior/five_actual/run_gate.py","prior/equalities51_actual/run_gate.py"]
HISTORICAL47_CODE = ["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original46/run_gate.py","original46/runtime_helpers.py","original46/restore_imports.py","original46/consumer_runtime_hydrate.py","original46/original45/run_gate.py","original46/original45/runtime_helpers.py","original46/original45/restore_imports.py","original46/original45/consumer_runtime_hydrate.py","original46/original45/original43/run_gate.py","original46/original45/original43/original42/run_gate.py","original46/original45/original43/original42/original41/run_gate.py","original46/original45/original43/original42/original41/prior/original40/run_gate.py","original46/original45/prior/accepted44/run_gate.py"]
HISTORICAL48_CODE = ["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original46/run_gate.py","original46/runtime_helpers.py","original46/restore_imports.py","original46/consumer_runtime_hydrate.py","original46/original45/run_gate.py","original46/original45/runtime_helpers.py","original46/original45/restore_imports.py","original46/original45/consumer_runtime_hydrate.py","original46/original45/original43/run_gate.py","original46/original45/original43/original42/run_gate.py","original46/original45/original43/original42/original41/run_gate.py","original46/original45/original43/original42/original41/prior/original40/run_gate.py","original46/original45/prior/accepted44/run_gate.py","prior/five_actual/run_gate.py"]
HISTORICAL49_CODE = ["run_gate.py","runtime_helpers.py","restore_imports.py","consumer_runtime_hydrate.py","original46/run_gate.py","original46/runtime_helpers.py","original46/restore_imports.py","original46/consumer_runtime_hydrate.py","original46/original45/run_gate.py","original46/original45/runtime_helpers.py","original46/original45/restore_imports.py","original46/original45/consumer_runtime_hydrate.py","original46/original45/original43/run_gate.py","original46/original45/original43/original42/run_gate.py","original46/original45/original43/original42/original41/run_gate.py","original46/original45/original43/original42/original41/prior/original40/run_gate.py","original46/original45/prior/accepted44/run_gate.py","prior/five_actual/run_gate.py"]
EXACT_HELPERS = {
    "runtime_helpers.py": "9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429",
    "restore_imports.py": "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802",
    "consumer_runtime_hydrate.py": "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",
}
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ORIGINAL43_CONTROLLER_SHA = 'cad7305405ea08b58669e149f07c385d6479683a9cf7206ae5f3052f2506dc1c'
ORIGINAL43_PINS_SHA = '3164316a8a0f2685473052435ed38b91ffdd700879b894adc77b053710e31e56'
EIGHT49_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext'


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


ZEROTAIL_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail'
ZEROTAIL_ENDPOINT = ZEROTAIL_MODULE + '.actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail'
SEVEN_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenZeroTwelfthSeven'
SEVEN_ENDPOINT = SEVEN_MODULE + '.actual196_0001000_ten_eight_eighteen_zero_twelfth_seven'


def validate_reviewed_original46(packet, pins, helper, restore):
    """Reuse the exact admitted46 boundary and its genuine current control approval."""
    prior = packet / "original46"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "226d24f98859e0b05c6a0903a9c61f15544d8f12f6d4b5027257025bfbecd1a6"
         and digest(prior / "run_gate.py") == "21a292e6707d769c1210ef61235d1065a05ebd23dc78d05ac8b64e12ebba757a"
         and prior_pins["schema"] == "p196-r64-eight18-zero-tail-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs": 46, "new_modules": 1,
              "new_endpoints": 1, "native_stages": 3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually launched accepted46 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 331012
         and digest(review_path) == "29ef6dc5b28afd67aaaca0a82f7bd763a04f6662d4768fe34e742be4f30026dc"
         and review["schema"] == 1
         and review["status"] == "PASS_EIGHT18_ZEROTAIL46_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "531206148a075e436bf081faf5ef797c441fb0fd"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n: h for n, h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED46_HANDOFF.json"]
         and review["approved_operative_closure"] == prior_pins["closure"]
         and prior_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": digest(review_path)},
         "Genuine original46 independent control approval differs")
    preservation = read_json(packet / "BASELINE46_PRESERVATION.json")
    expected = {**prior_pins["files"], "gate_pins.json": digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "33dc4f42f68c26c26f772d69eff9e4b7a6f00ead"
         and preservation["baseline_packet_tree"] == "3e686f8413b9955b0a7f67470e96a72e4af831c5"
         and len(expected) == len(preservation["files"]) == 2066
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete2066-body original46 boundary differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original46/" + row["original_path"],
             "Historical original46 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path)
             and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] ==
                  pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"],
             "Exact historical accepted46 body differs: " + row["original_path"])
    baseline = load_helper(prior, "run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"] and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] ==
              {name: prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original46/" + name] == prior_pins["files"][name]
                 for name in baseline.CODE),
         "Archived original46 code or code approval differs")
    return baseline.validate_original_authority(prior, prior_pins, helper, restore)


def validate_original47_authority(packet, pins, helper, restore):
    """Append only Root's admitted original ZeroTail object to the unchanged accepted46 closure."""
    old_handoff, old_manifest, old_modules, old_graph = (
        validate_reviewed_original46(packet, pins, helper, restore))
    acceptance_path = packet / "accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "ZEROTAIL_ACCEPTED_COMPONENT.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    run_path = packet / "accepted_zero_tail/run.json"
    run = read_json(run_path)
    manifest = read_json(packet / "prior/five_actual/accepted_imports.json")
    handoff = read_json(packet / "ACCEPTED47_HANDOFF.json")
    name, endpoint = ZEROTAIL_MODULE, ZEROTAIL_ENDPOINT
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 16596
         and digest(acceptance_path) == "cd14973922b0f89bf481a73502e0e8cc7daab8ebfc10dca4582d43777eac6f61"
         and acceptance["schema"] == 1
         and acceptance["status"] == "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"
         and acceptance["accepted_modules"] == [name]
         and acceptance["accepted_endpoints"] == [endpoint]
         and acceptance["accepted_inputs_before"] == 46
         and acceptance["branch_closure_count_after"] == 47
         and acceptance["global_union_count_claimed"] is False
         and acceptance["source_control_authorities"] == {
              "source": "635a98cc7b08e84f38dfd44d6eb1113252e01fa0",
              "genuine_source_review": "d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19",
              "genuine_control_review": "2b8bc91c7a1fea4dda496beff250162eef20bff9",
              "control_sha256": "29ef6dc5b28afd67aaaca0a82f7bd763a04f6662d4768fe34e742be4f30026dc"},
         "Genuine repaired ZeroTail admission or its current source/control authorities differ")
    original = acceptance["original_run"]
    custody = acceptance["original_selected_custody"]
    need(original["head"] == "33dc4f42f68c26c26f772d69eff9e4b7a6f00ead"
         and original["run"] == 51975975701 and original["job"] == 160701300326
         and original["attempt"] == 1 and original["workflow_id"] == 469366964
         and original["status"] == "success"
         and original["scope"] == {"accepted_inputs": 46, "new_modules": 1,
              "new_endpoints": 1, "native_stages": 3}
         and original["native_processes_started"] == 3
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False
         and original["log_attempts"] == 1 and original["artifact_attempts"] == 0
         and custody["commit"] == "31ca7aa4a07e5df06f3e674306e46502982086a2"
         and custody["selected_members"] == 9 and custody["full_archive_custody"] is False
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Original ZeroTail identity, selected custody qualification or historical nulls differ")
    need(regular(run_path) and run_path.stat().st_size == 47411
         and digest(run_path) == "5094412e0e0ff9f54d9f83b01dca7bea2bc57db7d12dee4c179ce8c359bb99ca"
         and run["status"] == "passed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet / "original46/gate_pins.json")
         and run["scope"] == original["scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and run["old_source_compilations"] == run["old_replays"] ==
              run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["runtime"] == acceptance["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Exact admitted ZeroTail original three-stage receipt differs")
    need(len(acceptance["targets"]) == 1, "Ambiguous admitted ZeroTail target")
    admitted = acceptance["targets"][0]
    actual = run["targets"][0]
    need(admitted["module"] == name and admitted["endpoints"] == [endpoint]
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == admitted["source_sha256"] ==
              "8e16e5407a3d7e2f109592178c772c3625a7d00210a15327863a213434562aba"
         and actual["audit_sha256"] == admitted["audit_sha256"] ==
              "874eabf232df94b8b80704ac1244f3b104c4f4dd0bae2f4001a3ecd2c7301611"
         and actual["object_sha256"] == admitted["object"]["sha256"] ==
              "29125a8eacf44f3e8efb471d0bca297843612ab4e88692421fbcaeae3d28ae6d"
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint: axioms}
         and [(s["module"], s["stage"]) for s in run["stages"]] ==
              [(name, s) for s in ("compile", "official_replay", "imported_audit")],
         "Admitted ZeroTail source/object/full audit or stage order differs")
    for index, stage in enumerate(run["stages"]):
        original_stage = acceptance["exact_native_commands"][index]
        pc = stage["postcheck"]
        log = packet / "accepted_zero_tail" / (stage["stage"] + ".log")
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and {k: stage[k] for k in original_stage} == original_stage
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed"
             and pc["accepted_import_count"] == pc["actual_link_count"] == 46
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 46}
             and pc["new_object_hashes"] ==
                  {helper.module_path(name, ".olean").as_posix(): admitted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] ==
                  pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original ZeroTail exact stage, accepted46 or runtime preservation differs")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"", "Original official replay log differs")
        else:
            need(helper.parse_axioms(log.read_text(), admitted) == {endpoint: axioms}
                 and "sorryAx" not in log.read_text(), "Original full ZeroTail axiom output differs")
    need(run["accepted_import_snapshot"] ==
              {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
               for n, r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph, name: admitted["source_imports"]},
         "Original ZeroTail exact46 object/source boundary differs")
    row = component["row"]
    need(component["schema"] == 1
         and component["status"] == "GENUINE_ACCEPTED_ZEROTAIL_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and component["root_acceptance_commit"] == "737e1e0ed6a7d3c3aa5d3bbeed31aba769ee442d"
         and row["module"] == name and row["imports"] == admitted["source_imports"]
         and row["original_acceptance"]["commit"] == component["root_acceptance_commit"]
         and row["original_acceptance"]["sha256"] == digest(acceptance_path)
         and row["original_acceptance"]["source_control_authorities"] ==
              acceptance["source_control_authorities"]
         and row["original_acceptance"]["original_run"] == original
         and row["original_acceptance"]["original_selected_custody"] == custody
         and row["original_acceptance"]["stages"] == run["stages"]
         and row["original_acceptance"]["trace_sha256"] is None
         and row["original_acceptance"]["canonical_replay_key"] is None
         and row["original_acceptance"]["qualifications"] == acceptance["qualifications"],
         "Exact admitted ZeroTail row or original custody/null qualifications differ")
    saved = read_json(packet / "accepted_zero_tail/ORIGINAL_PROJECTION_BINDINGS.json")
    product_files = {
        "source": "accepted_zero_tail/Source.lean.txt",
        "audit": "accepted_zero_tail/FullTypeAudit.lean.txt",
        "object": "accepted_zero_tail/OuterElevenTenEightEighteenQFiveNineZeroTail.olean"}
    saved_paths = {
        "source": "r64-eight18-zero-tail-native/lean/" + helper.module_path(name, ".lean").as_posix(),
        "audit": "r64-eight18-zero-tail-native/lean/Audits/" + name.split(".")[-1] + ".lean",
        "object": "r64-eight18-zero-tail-native/objects/" + helper.module_path(name, ".olean").as_posix()}
    for role, file in product_files.items():
        path = packet / file
        raw = path.read_bytes()
        pin = saved[saved_paths[role]]
        need(regular(path) and len(raw) == pin["bytes"] and digest(path) == pin["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  pin["git_blob_sha1"]
             and pin["original_zip_mode"] == 420 and pin["mode"] == "100644",
             "Retained ZeroTail original complete bytes/modes differ: " + role)
        if role in ("source", "object"):
            need(row[role] == {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
                 "commit": custody["commit"], "path": custody["root"] + "/selected_originals/" + saved_paths[role],
                 "bytes": pin["bytes"], "sha256": pin["sha256"], "git_blob": pin["git_blob_sha1"],
                 "original_mode": pin["original_zip_mode"]},
                 "Exact original ZeroTail saved-Git provider differs")
    source = (packet / product_files["source"]).read_text()
    audit = (packet / product_files["audit"]).read_text()
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    need(source.count(marker) == 1 and audit.count("\nexample\n") == 1
         and source.split(marker, 1)[1].split(" := by", 1)[0] == admitted["full_public_type"]
         and audit.split("\nexample", 1)[1].split(" :=", 1)[0] == admitted["full_audit_type"]
         and helper.imports(source) == row["imports"]
         and helper.imports(audit) == [name]
         and source == (packet / "source_chain/reference/zero_tail/Source.lean.txt").read_text(),
         "Complete admitted ZeroTail original17/14/five source/audit types differ")
    changed = {"purpose", "accepted_roots", "imports", "authority", "zero_tail_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] ==
              "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True
         and manifest["imports"] == old_manifest["imports"] + [row]
         and manifest["providers"] == old_manifest["providers"]
         and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] ==
              manifest["context_conflicts"] == []
         and {k: v for k, v in manifest.items() if k not in changed} ==
              {k: v for k, v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],
              "historical46_authority_unchanged": True, "current_extension": "zero_tail_extension_authority"}
         and manifest["zero_tail_extension_authority"] == component["authority"],
         "Exact47 resolver manifest or original46 authority differs")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "prior/five_actual/EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 46 and len(modules) == 47
         and graph == {**old_graph, name: row["imports"]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph
         and closure["accepted_inputs"] == 47 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 5 and closure["native_stages"] == 15
         and closure["total_nodes"] == len(full_graph) == 52
         and closure["project_edges"] ==
              sum(helper.project(d) for ds in full_graph.values() for d in ds) == 88
         and closure["standard_edges"] ==
              sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact47-input/five-target/52-node source closure differs")
    reached, active = set(), set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std", "Unexpected external dependency")
            return
        need(n in full_graph and n not in active, "Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    for target in pins["targets"]:
        need(all(dep in reached or dep in modules or dep == "Std"
                 for dep in target["source_imports"]),
             "A new source imports a not-yet-produced target")
        visit(target["module"])
    need(reached == set(full_graph), "Unreachable extra accepted input")
    need(handoff["status"] == "GENUINE_ACCEPTED47_INPUT_BINDING"
         and handoff["original46_manifest_sha256"] == digest(packet / "original46/accepted_imports.json")
         and handoff["accepted47_manifest_sha256"] == digest(packet / "prior/five_actual/accepted_imports.json")
         and handoff["root_zero_tail_acceptance_commit"] == component["root_acceptance_commit"]
         and handoff["original46_records_and_providers_unchanged"] is True
         and handoff["new_consumers_accepted"] is False
         and resolution["status"] == "EXPLICIT_ZEROTAIL_ORIGINAL_ADMISSION_FIVE_TARGETS_STILL_UNCOMPILED"
         and resolution["current_accepted_row"] == row
         and resolution["current_target_modules"] == [t["module"] for t in pins["targets"]]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact47 source/input/dependency-resolution handoff differs")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph



def validate_reviewed_original47(packet, pins, helper, restore):
    """Authenticate the exact failed aggregate baseline; reuse only its accepted47 input boundary."""
    prior = packet / "prior/five_actual"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "587acb81f5b84bc7ae02f6ffb05a569f9b917a3efdc86b99f384e87f85ff099c"
         and digest(prior / "run_gate.py") == "a74678e6fc16528f2e0d253664d5a0d2704613dc5dc6b31b3745d7d7215d4c78"
         and prior_pins["schema"] == "p196-r64-eight18-seven-fourteenth-repaired-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs": 47, "new_modules": 5,
              "new_endpoints": 5, "native_stages": 15}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actual ffda47 baseline metadata differs")
    need(regular(review_path) and review_path.stat().st_size == 425512
         and digest(review_path) == "dddcc17a5a4641fc0ac27693b37f7161c7956838a8b2c4cc9c7e4759faf5d8df"
         and review["schema"] == 1
         and review["status"] == "PASS_EIGHT18_SEVEN_FOURTEENTH_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "73c0bfead61b02d44c4d7fcf568e43d5405b7e1b"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n: h for n, h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED47_HANDOFF.json"]
         and review["approved_operative_closure"] == prior_pins["closure"]
         and prior_pins["control_review"] ==
              {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": digest(review_path)},
         "Genuine prior47 source/control approval differs")
    preservation = read_json(packet / "ACTUAL47_BASELINE_PRESERVATION.json")
    expected = {**prior_pins["files"], "gate_pins.json": digest(prior_pins_path)}
    need(preservation["baseline_commit"] == "ffda28338edc3a97118b97b9b44aa9757c2832b5"
         and preservation["baseline_packet_tree"] == "8ae6adf0284e4b253c8cdbe2bc3d8fdc6eecf751"
         and preservation["baseline_file_count"] == len(expected) == len(preservation["files"]) == 2497
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and len({r["current_path"] for r in preservation["files"]}) == 2497,
         "Complete actual2497-body baseline preservation differs")
    for row in preservation["files"]:
        need(row["current_path"] in (row["original_path"], "prior/five_actual/" + row["original_path"]),
             "Historical actual47 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path)
             and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] ==
                  pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"],
             "Retained actual47 body differs: " + row["original_path"])
    need(review["approved_code_sha256"] ==
              {name: prior_pins["files"][name] for name in HISTORICAL47_CODE},
         "Exact prior seventeen-code approval differs")
    return validate_original47_authority(packet, prior_pins, helper, restore)


def validate_original48_authority(packet, pins, helper, restore):
    """Append only the genuinely admitted Seven original; the four selected repairs remain new."""
    old_handoff, old_manifest, old_modules, old_graph = (
        validate_reviewed_original47(packet, pins, helper, restore))
    acceptance_path = packet / "accepted_seven/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "SEVEN_ACCEPTED_COMPONENT.json")
    resolution = read_json(packet / "SEVEN_DEPENDENCY_ADMISSION_RESOLUTION.json")
    adapter = read_json(packet / "SEVEN_PROVIDER_ADAPTER.json")
    run_path = packet / "accepted_seven/run.json"
    run = read_json(run_path)
    manifest = read_json(packet / "prior/alias48_actual/accepted_imports.json")
    handoff = read_json(packet / "ACCEPTED48_HANDOFF.json")
    name, endpoint = SEVEN_MODULE, SEVEN_ENDPOINT
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 27015
         and digest(acceptance_path) == "76698ca876b09e815f42ac4c479d9579be658dbf1e89139eb18a81d2e8a8c51f"
         and acceptance["schema"] == 1
         and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_PREFIX_ADMISSION"
         and acceptance["root_owner"] == 64
         and acceptance["accepted_modules"] == 1
         and acceptance["accepted_endpoints"] == 1
         and [t["module"] for t in acceptance["targets"]] == [name]
         and [e for t in acceptance["targets"] for e in t["endpoints"]] == [endpoint]
         and acceptance["accepted_inputs_before"] == 47
         and acceptance["branch_closure_count_after"] == 48
         and acceptance["global_union_count_claimed"] is False
         and acceptance["admitted_scope"] ==
              {"accepted_inputs": 47, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and acceptance["source_control_authorities"]["genuine_source_review"] ==
              "bb9d2a047f0f15ec94fe71f1cf6447a0943adf7b"
         and acceptance["source_control_authorities"]["genuine_control_review"] ==
              "99005eeb6609f1fc4f428118015f7fe8bfe13d93"
         and acceptance["source_control_authorities"]["control_sha256"] ==
              "dddcc17a5a4641fc0ac27693b37f7161c7956838a8b2c4cc9c7e4759faf5d8df",
         "Genuine Seven original-prefix admission differs")
    original, custody = acceptance["original_run"], acceptance["original_selected_custody"]
    need(original["head"] == "ffda28338edc3a97118b97b9b44aa9757c2832b5"
         and original["run"] == 51995445634 and original["job"] == 160763127793
         and original["attempt"] == 1 and original["workflow_id"] == 469509513
         and original["status"] == "failure"
         and original["scope"] == {"accepted_inputs": 47, "new_modules": 5,
              "new_endpoints": 5, "native_stages": 15}
         and original["native_processes_started"] == 4
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False
         and original["log_attempts"] == 1 and original["artifact_attempts"] == 0
         and original["activation_fence"] == 1 and original["intake_completion_fence"] == 2
         and custody["commit"] == "55a1974406bc41c354db7e4a15c6d0ebf742566c"
         and custody["selected_members"] == 18 and custody["full_archive_custody"] is False
         and acceptance["excluded_target"]["module"] == PRIOR48_TARGETS[0][0]
         and acceptance["excluded_target"]["status"] == "FAILED_COMPILE_NOT_ACCEPTED"
         and [r["module"] for r in acceptance["unattempted_targets"]] ==
              [r[0] for r in PRIOR48_TARGETS[1:]]
         and all(r["status"] == "NOT_ATTEMPTED_NOT_ACCEPTED" and r["native_stages"] == 0
                 and r["object"] is None for r in acceptance["unattempted_targets"])
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Seven prefix versus failed aggregate or historical unknown qualification differs")
    need(regular(run_path) and digest(run_path) == pins["files"]["accepted_seven/run.json"]
         and run["status"] == "failed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet / "prior/five_actual/gate_pins.json")
         and run["scope"] == original["scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 4
         and len(run["targets"]) == 1 and len(run["stages"]) == 4
         and run["old_source_compilations"] == run["old_replays"] ==
              run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["runtime"] == acceptance["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Exact original failed aggregate receipt differs")
    need(len(acceptance["targets"]) == 1, "Ambiguous Seven prefix admission")
    admitted, actual = acceptance["targets"][0], run["targets"][0]
    need(admitted["module"] == name and admitted["endpoints"] == [endpoint]
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == admitted["source_sha256"] ==
              "31a40ebf93629a07eb1486713f62612a5908ebfe97a97943d9475b8fd529a961"
         and actual["audit_sha256"] == admitted["audit_sha256"] ==
              "5c76e78456981327b45f0bb38ac313c50b6355001b1ab16fc80dffd87d9e3aa7"
         and actual["object_sha256"] == admitted["object"]["sha256"] ==
              "d00b627f507d801d439ee9ab4004214d846dd3f13c017968f4ce9896f0a32b7f"
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint: axioms}
         and [(s["module"], s["stage"]) for s in run["stages"]] ==
              [(name, s) for s in ("compile", "official_replay", "imported_audit")] +
              [(PRIOR48_TARGETS[0][0], "compile")],
         "Seven same-object stages or excluded failed target differ")
    for index, stage in enumerate(run["stages"][:3]):
        original_stage = acceptance["exact_native_commands"][index]
        pc = stage["postcheck"]
        log = packet / "accepted_seven" / (stage["stage"] + ".log")
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and {k: stage[k] for k in original_stage} == original_stage
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed"
             and pc["accepted_import_count"] == pc["actual_link_count"] == 47
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 47}
             and pc["new_object_hashes"] ==
                  {helper.module_path(name, ".olean").as_posix(): admitted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] ==
                  pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original successful Seven stage/input/runtime preservation differs")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"", "Original Seven replay log differs")
        else:
            need(helper.parse_axioms(log.read_text(), admitted) == {endpoint: axioms}
                 and "sorryAx" not in log.read_text(), "Original successful Seven axiom output differs")
    failed = run["stages"][3]
    need(failed["status"] == "failed" and failed["returncode"] == 1
         and failed["log_sha256"] == "e09a8a55111f63eff6e70b0503c5d9f2feb1168deae579a1f00dee0acffe7839"
         and failed["postcheck"]["status"] == "passed"
         and run["accepted_import_snapshot"] ==
              {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
               for n, r in old_modules.items()}
         and run["latest_postcheck"] == failed["postcheck"],
         "Original failure or accepted47 preservation differs")
    row, raw_row = component["row"], component["raw_source_record"]
    source_packet = read_json(packet / "current_repair/INPUT_BINDINGS.json")
    need(component["schema"] == 1
         and component["status"] == "GENUINE_ACCEPTED_SEVEN_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and component["root_acceptance_commit"] == "8d7ee726bbca1c4dd3ae6cddbdaac75e507106f7"
         and raw_row == source_packet["accepted_records"][47]
         and raw_row["original_target_record"] == admitted
         and raw_row["module"] == name and raw_row["imports"] == admitted["source_imports"]
         and raw_row["original_acceptance"]["commit"] == component["root_acceptance_commit"]
         and raw_row["original_acceptance"]["sha256"] == digest(acceptance_path)
         and raw_row["original_acceptance"]["original"] == original
         and raw_row["original_acceptance"]["qualifications"] == acceptance["qualifications"]
         and raw_row["trace_sha256"] is None and raw_row["canonical_replay_key"] is None
         and row == {**raw_row,
              "source": {**raw_row["source"], "git_blob": raw_row["source"]["git_blob_sha1"],
                         "original_mode": raw_row["source"]["original_zip_mode"]},
              "object": {**raw_row["object"], "git_blob": raw_row["object"]["git_blob_sha1"]}}
         and adapter["original_source_record"] == raw_row and adapter["operative_record"] == row
         and adapter["original47_records_or_providers_changed"] is False
         and adapter["all_original_seven_fields_preserved"] is True
         and adapter["resolver_unchanged"] is True,
         "Explicit Seven provenance/resolver adapter differs")
    product_files = {"source": "accepted_seven/Source.lean.txt",
                     "audit": "accepted_seven/FullTypeAudit.lean.txt",
                     "object": "accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"}
    for role, file in product_files.items():
        path = packet / file
        raw = path.read_bytes()
        spec = admitted[role]
        need(regular(path) and len(raw) == spec["bytes"] and digest(path) == spec["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  spec["git_blob_sha1"]
             and spec["original_zip_mode"] == 420 and spec["mode"] == "100644",
             "Retained Seven original whole product identity differs: " + role)
        if role in ("source", "object"):
            need(row[role]["kind"] == "repository_file"
                 and row[role]["repository"] == "taco-jpg/p196-algorithm"
                 and row[role]["commit"] == custody["commit"]
                 and row[role]["bytes"] == spec["bytes"] and row[role]["sha256"] == spec["sha256"]
                 and row[role]["git_blob"] == spec["git_blob_sha1"]
                 and row[role]["original_mode"] == 420,
                 "Seven original saved-Git provider identity differs")
    source = (packet / product_files["source"]).read_text()
    audit = (packet / product_files["audit"]).read_text()
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    need(source.count(marker) == 1 and audit.count("\nexample\n") == 1
         and source.split(marker, 1)[1].split(" := by", 1)[0] == admitted["full_public_type"]
         and audit.split("\nexample", 1)[1].split(" :=", 1)[0] == admitted["full_audit_type"]
         and helper.imports(source) == row["imports"] and helper.imports(audit) == [name]
         and source == (packet / "sources/OuterElevenTenEightEighteenZeroTwelfthSeven.lean.txt").read_text(),
         "Accepted Seven complete original17/14/five contract differs")
    changed = {"purpose", "accepted_roots", "imports", "authority", "seven_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] ==
              "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True
         and manifest["imports"] == old_manifest["imports"] + [row]
         and manifest["providers"] == old_manifest["providers"]
         and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] ==
              manifest["context_conflicts"] == []
         and {k: v for k, v in manifest.items() if k not in changed} ==
              {k: v for k, v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],
              "historical47_authority_unchanged": True, "current_extension": "seven_extension_authority"}
         and manifest["seven_extension_authority"] == component["authority"],
         "Exact48 resolver manifest or original47 records/context differ")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "prior/alias48_actual/EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 47 and len(modules) == 48
         and graph == {**old_graph, name: row["imports"]}
         and name not in target_graph
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph
         and closure["accepted_inputs"] == 48 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 4 and closure["native_stages"] == 12
         and closure["total_nodes"] == len(full_graph) == 52
         and closure["project_edges"] ==
              sum(helper.project(d) for ds in full_graph.values() for d in ds) == 88
         and closure["standard_edges"] ==
              sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact48-input/four-target/52-node source closure differs")
    reached, active = set(), set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std", "Unexpected external dependency")
            return
        need(n in full_graph and n not in active, "Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    for target in pins["targets"]:
        need(all(dep in reached or dep in modules or dep == "Std"
                 for dep in target["source_imports"]),
             "A current new source imports a not-yet-produced target")
        visit(target["module"])
    need(reached == set(full_graph), "Unreachable extra accepted input")
    need(handoff["status"] == "GENUINE_ACCEPTED48_INPUT_BINDING"
         and handoff["original47_manifest_sha256"] ==
              digest(packet / "prior/five_actual/accepted_imports.json")
         and handoff["accepted48_manifest_sha256"] == digest(packet / "prior/alias48_actual/accepted_imports.json")
         and handoff["root_seven_acceptance_commit"] == component["root_acceptance_commit"]
         and handoff["original47_records_and_providers_unchanged"] is True
         and handoff["new_consumers_accepted"] is False
         and resolution["status"] ==
              "EXPLICIT_SEVEN_PREFIX_ADMISSION_FOUR_REPAIRED_TARGETS_STILL_UNCOMPILED"
         and resolution["current_accepted_row"] == row
         and resolution["current_target_modules"] == [t["module"] for t in pins["targets"]]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact current48 source/input/dependency-resolution handoff differs")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph

def validate_original49_authority(packet, pins, helper, restore):
    """Restore the admitted original TwelfthZero; only its three remaining consumers are new."""
    prior = packet / "prior/alias48_actual"
    prior_pins = read_json(prior / "gate_pins.json")
    prior_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    need(digest(prior / "gate_pins.json") ==
              "614758ba37b8fe3f4bbcbcea0674bcc1b0fbbd8d19c6b4ed866fd7dcc7b4dc1b"
         and prior_pins["schema"] == "p196-r64-eight18-alias-repair-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs": 48, "new_modules": 4,
              "new_endpoints": 4, "native_stages": 12}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS
         and digest(prior / "run_gate.py") ==
              "ec704caa329fcf636f3faac606630286302a15dc50bcf75d00356028557702b4",
         "Exact actual alias48 baseline differs")
    need(digest(prior / "INDEPENDENT_CONTROL_REVIEW.json") ==
              "c0fe854c90d18dacc0ee2bee98abbe6c50b106f5fc64cc89e5ef18c539dd881f"
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHT18_ALIAS_REPAIR48_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["candidate"]["commit"] == "be7dd4fd86473e649c066b7de38236df559dbdfa"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_code_sha256"] == {n: prior_pins["files"][n] for n in HISTORICAL48_CODE}
         and prior_review["approved_immutable_input_sha256"] ==
              {n: h for n, h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and prior_review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED48_HANDOFF.json"]
         and prior_review["approved_operative_closure"] == prior_pins["closure"]
         and prior_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": digest(prior / "INDEPENDENT_CONTROL_REVIEW.json")},
         "Genuine complete alias48 controls approval differs")
    preservation = read_json(packet / "ACTUAL_ALIAS48_BASELINE_PRESERVATION.json")
    expected = {**prior_pins["files"], "gate_pins.json": digest(prior / "gate_pins.json")}
    need(preservation["baseline_commit"] == "2ba372005161b11fd639de27e7e833b940f2a10a"
         and preservation["baseline_packet_tree"] == "1453e5a78aca5fce28650c8980709f407e6ecac0"
         and preservation["baseline_file_count"] == len(expected) == len(preservation["files"]) == 3013
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and len({r["current_path"] for r in preservation["files"]}) == 3013,
         "Complete actual alias48 preservation differs")
    for item in preservation["files"]:
        need(item["current_path"] in (item["original_path"], "prior/alias48_actual/" + item["original_path"]),
             "Unexpected historical alias48 path substitution")
        path = packet / relative(item["current_path"])
        raw = path.read_bytes()
        need(item["mode"] == "100644" and regular(path) and len(raw) == item["bytes"]
             and digest(path) == item["sha256"] == expected[item["original_path"]] ==
                  pins["files"][item["current_path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  item["git_blob_sha1"], "Historical alias48 body differs: " + item["original_path"])
    old_handoff, old_manifest, old_modules, old_graph = (
        validate_original48_authority(packet, prior_pins, helper, restore))
    acceptance_path = packet / "accepted_twelfth/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "TWELFTH_ACCEPTED_COMPONENT.json")
    adapter = read_json(packet / "TWELFTH_PROVIDER_ADAPTER.json")
    resolution = read_json(packet / "TWELFTH_DEPENDENCY_ADMISSION_RESOLUTION.json")
    original_root = packet / "alias_attempt/selected_originals/r64-eight18-alias-repair-native"
    run_path = original_root / "evidence/run.json"
    run = read_json(run_path)
    name, endpoint = TWELFTH_MODULE, TWELFTH_ENDPOINT
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 34213
         and digest(acceptance_path) == "d352817a8d206e389167a5fa3df0d587625970b2239956d3ec7feceeaf2fd20e"
         and acceptance["schema"] == 1 and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and acceptance["P196"] == "UNDECIDED" and acceptance["root_owner"] == 64
         and acceptance["accepted_modules"] == acceptance["accepted_endpoints"] == 1
         and acceptance["accepted_inputs_before"] == 48 and acceptance["branch_closure_count_after"] == 49
         and acceptance["global_union_count_claimed"] is False
         and acceptance["admitted_scope"] == {"accepted_inputs": 48, "new_modules": 1,
              "new_endpoints": 1, "native_stages": 3}
         and acceptance["source_control_authorities"]["genuine_source_review"] ==
              "9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2"
         and acceptance["source_control_authorities"]["genuine_control_review"] ==
              "cfeb8af0ca01acd1af7d9f40a5e491de9acce547"
         and acceptance["source_control_authorities"]["control_sha256"] ==
              digest(prior / "INDEPENDENT_CONTROL_REVIEW.json")
         and acceptance["root_data_review"]["checks"] == 9352
         and acceptance["root_data_review"]["native_execution_by_verifier"] == 0,
         "Exact Root TwelfthZero original admission differs")
    original, custody = acceptance["original_run"], acceptance["original_selected_custody"]
    need(original["run"] == 52022083425 and original["job"] == 160848540719
         and original["attempt"] == 1 and original["head"] == "2ba372005161b11fd639de27e7e833b940f2a10a"
         and original["scope"] == prior_pins["new_scope"] and original["status"] == "failure"
         and original["native_processes_started"] == original["native_launch_attempts"] == 4
         and original["log_attempts"] == original["artifact_attempts"] == 1
         and original["artifact_closed"] is True and original["artifact_id"] == 17940823419
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False
         and custody["commit"] == "35b11e69eb1705e7766b41d86c74a6b3e46dbe0c"
         and custody["packet_tree"] == "74b06b648cea93f45e5d2814fc8236a9560f5bf4"
         and custody["selected_members"] == 19 and custody["full_carriers_in_this_Git_commit"] is False
         and acceptance["failed_next"]["module"] == PRIOR49_TARGETS[0][0]
         and acceptance["failed_next"]["compile_returncode"] == 1
         and acceptance["failed_next"]["later_modules_unattempted"] == 2
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Actual failed aggregate, closed original slots or historical unknowns differ")
    need(regular(run_path) and run_path.stat().st_size == acceptance["native_receipt"]["bytes"]
         and digest(run_path) == acceptance["native_receipt"]["sha256"] ==
              "53df61c8920a0b9518fe829fccab73375b49c70eb2152df9c9d05fcca2f86bb1"
         and run["status"] == "failed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(prior / "gate_pins.json")
         and run["scope"] == prior_pins["new_scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 4
         and run["runtime"] == acceptance["runtime"] == pins["runtime"]
         and len(run["targets"]) == 1 and len(run["stages"]) == 4
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] ==
              run["canonical_key_updates"] == 0 and run["canonical_activation"] is False
         and run["accepted_import_snapshot"] ==
              {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"] for n, r in old_modules.items()},
         "Exact original four-stage receipt or accepted48 snapshot differs")
    need(len(acceptance["targets"]) == 1, "Ambiguous TwelfthZero admission")
    admitted, actual = acceptance["targets"][0], run["targets"][0]
    need(admitted["module"] == name and admitted["endpoints"] == [endpoint]
         and all(admitted[k] == v for k, v in prior_pins["targets"][0].items())
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == admitted["source"]["sha256"]
         and actual["audit_sha256"] == admitted["audit"]["sha256"]
         and actual["object_sha256"] == admitted["object"]["sha256"] ==
              "857b9cbe98b16eeeafc1438aa53f7283cb9c97436c318345b57b264caf92ad06"
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint: axioms}
         and admitted["stages"] == run["stages"][:3]
         and acceptance["failed_next_original_stage"] == run["stages"][3]
         and run["latest_postcheck"] == run["stages"][3]["postcheck"]
         and [(s["module"], s["stage"]) for s in run["stages"]] ==
              [(name, s) for s in ("compile", "official_replay", "imported_audit")] +
              [(PRIOR49_TARGETS[0][0], "compile")],
         "Original same-object prefix versus failed/unattempted successors differs")
    for index, stage in enumerate(run["stages"]):
        pc = stage["postcheck"]
        log = original_root / "evidence" / stage["log"]
        need(regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 48
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 48}
             and pc["new_object_hashes"] == {helper.module_path(name, ".olean").as_posix(): admitted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145 and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original accepted48/object/runtime preservation differs")
        if index < 3:
            command = acceptance["exact_native_commands"][index]
            need(stage["status"] == "passed" and stage["returncode"] == 0
                 and {k: stage[k] for k in command} == command,
                 "Original successful native command differs")
            if index < 2:
                need(log.read_bytes() == b"", "Original TwelfthZero compile/replay output differs")
            else:
                need(helper.parse_axioms(log.read_text(), admitted) == {endpoint: axioms}
                     and "sorryAx" not in log.read_text(), "Original TwelfthZero imported audit differs")
        else:
            need(stage["status"] == "failed" and stage["returncode"] == 1
                 and stage["log_sha256"] == "97b016d3031779bc3937cc9041ef35c59810850be152e1808603bc3242afb260",
                 "Original failed Thirteenth diagnostic differs")
    row, raw_row = component["row"], component["raw_source_record"]
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED_TWELFTH_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and component["root_acceptance_commit"] == "2ce58e951367a85a4e502c1ff9096873ae1da20c"
         and raw_row["module"] == name and raw_row["imports"] == admitted["source_imports"]
         and raw_row["source"] == admitted["source"] and raw_row["object"] == admitted["object"]
         and raw_row["original_target_record"] == admitted
         and raw_row["original_acceptance"] == component["authority"]
         and component["authority"]["commit"] == component["root_acceptance_commit"]
         and component["authority"]["sha256"] == digest(acceptance_path)
         and component["authority"]["original"] == original
         and component["authority"]["qualifications"] == acceptance["qualifications"]
         and raw_row["trace_sha256"] is None and raw_row["canonical_replay_key"] is None
         and row == {**raw_row,
              "source": {**raw_row["source"], "git_blob": raw_row["source"]["git_blob_sha1"],
                         "original_mode": raw_row["source"]["original_permission_mode"]},
              "object": {**raw_row["object"], "git_blob": raw_row["object"]["git_blob_sha1"],
                         "original_mode": raw_row["object"]["original_permission_mode"]}}
         and adapter["original_record"] == raw_row and adapter["operative_record"] == row
         and adapter["all_original_fields_preserved"] is True and adapter["resolver_unchanged"] is True,
         "Exact TwelfthZero provider/mode adapter differs")
    for role, spec in ((r, admitted[r]) for r in ("source", "audit", "object")):
        file = component["product_files"][role]
        path = packet / relative(file)
        raw = path.read_bytes()
        need(regular(path) and len(raw) == spec["bytes"] and digest(path) == spec["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == spec["git_blob_sha1"]
             and spec["kind"] == "repository_file" and spec["repository"] == "taco-jpg/p196-algorithm"
             and spec["commit"] == custody["commit"] and spec["mode"] == "100644"
             and spec["original_zip_mode"] == 33188 and spec["original_permission_mode"] == 420,
             "Exact original TwelfthZero source/audit/object identity or dual mode differs")
    source = (packet / component["product_files"]["source"]).read_text()
    audit = (packet / component["product_files"]["audit"]).read_text()
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    need(source.count(marker) == 1 and audit.count("\nexample\n") == 1
         and source.split(marker, 1)[1].split(" := by", 1)[0] == admitted["complete_source_type"]
         and audit.split("\nexample", 1)[1].split(" :=", 1)[0] == admitted["complete_literal_audit_type"]
         and helper.imports(source) == row["imports"] and helper.imports(audit) == [name]
         and admitted["original_binders"] == 17 and admitted["original_premises"] == 14
         and admitted["conclusion_implications"] == 5 and admitted["additional_public_premises"] == 0,
         "Accepted TwelfthZero full original17/14/five literal contract differs")
    manifest = read_json(packet / "prior/thirteenth49_actual/accepted_imports.json")
    changed = {"purpose", "accepted_roots", "imports", "authority", "twelfth_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] and manifest["enabled"] is True
         and manifest["imports"] == old_manifest["imports"] + [row]
         and manifest["providers"] == old_manifest["providers"] and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k: v for k, v in manifest.items() if k not in changed} ==
              {k: v for k, v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],
              "historical48_authority_unchanged": True, "current_extension": "twelfth_extension_authority"}
         and manifest["twelfth_extension_authority"] == component["authority"],
         "Exact49 manifest or unchanged48 records/providers differ")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "prior/thirteenth49_actual/EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 48 and len(modules) == 49 and graph == {**old_graph, name: row["imports"]}
         and name not in target_graph and len(target_graph) == 3
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph and closure["accepted_inputs"] == 49
         and closure["pending_inputs"] == 0 and closure["new_modules"] == closure["endpoints"] == 3
         and closure["native_stages"] == 9 and closure["total_nodes"] == len(full_graph) == 52
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 88
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact49 plus three-target closure differs")
    reached, active = set(), set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std", "Unexpected external dependency")
            return
        need(n in full_graph and n not in active, "Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    for target in pins["targets"]:
        need(all(dep in reached or dep in modules or dep == "Std" for dep in target["source_imports"]),
             "A selected source imports a not-yet-produced target")
        visit(target["module"])
    handoff = read_json(packet / "prior/thirteenth49_actual/ACCEPTED49_HANDOFF.json")
    need(reached == set(full_graph) and handoff["status"] == "GENUINE_ACCEPTED49_INPUT_BINDING"
         and handoff["original48_manifest_sha256"] == digest(prior / "accepted_imports.json")
         and handoff["accepted49_manifest_sha256"] == digest(packet / "prior/thirteenth49_actual/accepted_imports.json")
         and handoff["root_twelfth_acceptance_commit"] == component["root_acceptance_commit"]
         and handoff["original48_records_and_providers_unchanged"] is True
         and handoff["new_consumers_accepted"] is False
         and resolution["current_accepted_row"] == row
         and resolution["current_target_modules"] == [t["module"] for t in pins["targets"]]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact current49 handoff/dependency resolution differs")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph


def validate_original_authority(packet, pins, helper, restore):
    """Join the genuine two-prefix admission to the exact reviewed failed49 boundary."""
    prior = packet / "prior/thirteenth49_actual"
    old_pins = read_json(prior / "gate_pins.json")
    old_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    need(digest(prior / "gate_pins.json") == "48fbb585a0888dc1c5dfc043e671e1566d6419bff8146113dd632aeddf0844c4"
         and old_pins["schema"] == "p196-r64-eight18-thirteenth-reflexivity-native-v1"
         and old_pins["enabled"] is True
         and old_pins["new_scope"] == {"accepted_inputs": 49, "new_modules": 3, "new_endpoints": 3, "native_stages": 9}
         and old_pins["runtime"] == pins["runtime"] and old_pins["limits"] == LIMITS
         and digest(prior / "run_gate.py") == "d00cf756567b9be9c160c8e7d2087738d609ca8d6ae5f780f0dab5ad47ff6134",
         "Actual failed49 controller/pins/scope differ")
    need(digest(prior / "INDEPENDENT_CONTROL_REVIEW.json") == "fc6ade57e60d697762f7c228abfec7c32cc27e74a6083c3c129e2faafaf65aba"
         and old_review["schema"] == 1
         and old_review["status"] == "PASS_EIGHT18_THIRTEENTH_REFLEXIVITY49_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["candidate"]["commit"] == "0b3f70cd30611feebc0c46d4087a420eecefcc9c"
         and old_review["approved_scope"] == old_pins["new_scope"] and old_review["approved_limits"] == LIMITS
         and old_review["approved_code_sha256"] == {n: old_pins["files"][n] for n in HISTORICAL49_CODE}
         and old_review["approved_immutable_input_sha256"] == {n: h for n, h in old_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_review["approved_workflow_sha256"] == old_pins["files"]["WORKFLOW.yml"]
         and old_review["approved_input_handoff_sha256"] == old_pins["files"]["ACCEPTED49_HANDOFF.json"]
         and old_review["approved_operative_closure"] == old_pins["closure"]
         and old_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": digest(prior / "INDEPENDENT_CONTROL_REVIEW.json")},
         "Genuine complete original49 controls approval differs")
    preservation = read_json(packet / "ACTUAL49_BASELINE_PRESERVATION.json")
    expected = {**old_pins["files"], "gate_pins.json": digest(prior / "gate_pins.json")}
    need(preservation["baseline_commit"] == "0fc34613ca3976f04d8abe8151bc84bba21d8288"
         and preservation["baseline_packet_tree"] == "2d7618288a95c8794b1704d5a16da1e614f348fe"
         and preservation["baseline_file_count"] == len(expected) == len(preservation["files"]) == 3152
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and len({r["current_path"] for r in preservation["files"]}) == 3152,
         "Complete3152-body actual49 preservation differs")
    for row in preservation["files"]:
        need(row["current_path"] in (row["original_path"], "prior/thirteenth49_actual/" + row["original_path"]), "Unexpected original49 path")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] == pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == row["git_blob_sha1"],
             "Exact original49 byte/mode differs: " + row["original_path"])
    old_handoff, old_manifest, old_modules, old_graph = validate_original49_authority(packet, old_pins, helper, restore)
    ap = packet / "accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"
    admission = read_json(ap)
    component = read_json(packet / "PREFIX_ACCEPTED_COMPONENTS.json")
    adapter = read_json(packet / "PREFIX_PROVIDER_ADAPTER.json")
    resolution = read_json(packet / "PREFIX_DEPENDENCY_ADMISSION_RESOLUTION.json")
    origin = packet / "actual49_attempt/selected_originals/r64-eight18-thirteenth-reflexivity-native"
    run_path = origin / "evidence/run.json"
    run = read_json(run_path)
    need(regular(ap) and ap.stat().st_size == 87852
         and digest(ap) == "3a335e83200fe47c60101f9b57fd002da42e9d5cba265079b4c8160bb7021b85"
         and admission["schema"] == 1 and admission["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and admission["P196"] == "UNDECIDED" and admission["root_owner"] == 64
         and admission["accepted_modules"] == admission["accepted_endpoints"] == 2
         and admission["accepted_inputs_before"] == 49 and admission["branch_closure_count_after"] == 51
         and admission["global_union_count_claimed"] is False
         and admission["admitted_scope"] == {"accepted_inputs": 49, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
         and admission["source_control_authorities"]["genuine_control_review"] == "f034369240477529718ddacb953dd20ee530de87"
         and admission["source_control_authorities"]["control_sha256"] == digest(prior / "INDEPENDENT_CONTROL_REVIEW.json")
         and admission["root_data_review"]["checks"] == 16330
         and admission["root_data_review"]["root_actual_reproduction_exact"] is True
         and admission["root_data_review"]["native_execution_by_verifier"] == 0,
         "Exact Root two-prefix native admission differs")
    original, custody = admission["original_run"], admission["original_selected_custody"]
    need(original["run"] == 52028941647 and original["job"] == 160870449541 and original["attempt"] == 1
         and original["head"] == "0fc34613ca3976f04d8abe8151bc84bba21d8288"
         and original["scope"] == old_pins["new_scope"] and original["status"] == original["aggregate"] == "failure"
         and original["native_processes_started"] == original["native_launch_attempts"] == 7
         and original["log_attempts"] == 0 and original["artifact_attempts"] == 1
         and original["artifact_closed"] is True and original["artifact_id"] == 17944101848
         and custody["commit"] == "e00231b31c77f954b165b01433c7efeaf93e563e"
         and custody["selected_members"] == 27 and custody["exact_additions"] == 38
         and custody["full_carriers_in_this_Git_commit"] is False
         and admission["failed_next"]["module"] == EXACT_TARGETS[0][0]
         and admission["failed_next"]["source"]["sha256"] == PRIOR49_TARGETS[2][1]
         and admission["failed_next"]["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and admission["failed_next"]["object"] is None
         and admission["failed_next"]["replay_attempted"] is admission["failed_next"]["imported_audit_attempted"] is False
         and admission["original_compiler_binary_sha256"] is admission["original_full_std_inventory"] is None,
         "Actual failed aggregate, exact prefix and historical unknowns differ")
    need(run_path.stat().st_size == admission["native_receipt"]["bytes"] == 66749
         and digest(run_path) == admission["native_receipt"]["sha256"] == "62acc09a4e74e0b29293951d8113a28f76550d6cff70ff812d51a30a65608987"
         and run["status"] == "failed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(prior / "gate_pins.json") and run["scope"] == old_pins["new_scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 7
         and run["runtime"] == admission["runtime"] == pins["runtime"]
         and len(run["targets"]) == 2 and len(run["stages"]) == 7
         and run["old_source_compilations"] == run["old_replays"] == run["version_probes"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False
         and run["accepted_import_snapshot"] == {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"] for n, r in old_modules.items()},
         "Original seven-stage receipt or49-object snapshot differs")
    need(component["root_acceptance_commit"] == "80cb2942d676005f5e678a35b413d922b9d90b7a"
         and component["root_acceptance"] == admission
         and len(admission["targets"]) == len(component["components"]) == len(adapter["records"]) == 2,
         "Ambiguous two-prefix admission")
    rows = []
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    for index, (admitted, actual, item, adapted) in enumerate(zip(admission["targets"], run["targets"], component["components"], adapter["records"])):
        name, endpoint = admitted["module"], admitted["endpoints"][0]
        need(name == PRIOR49_TARGETS[index][0] and all(admitted[k] == v for k, v in old_pins["targets"][index].items())
             and actual["module"] == name and actual["status"] == "passed"
             and actual["source_sha256"] == admitted["source"]["sha256"]
             and actual["audit_sha256"] == admitted["audit"]["sha256"]
             and actual["object_sha256"] == admitted["object"]["sha256"]
             and actual["trace_sha256"] is admitted["trace_sha256"] is None
             and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
             and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint: axioms}
             and admitted["stages"] == run["stages"][index * 3:index * 3 + 3],
             "Original successful prefix differs")
        row, raw_row = item["row"], item["raw_source_record"]
        need(raw_row["module"] == name and raw_row["imports"] == admitted["source_imports"]
             and raw_row["source"] == admitted["source"] and raw_row["object"] == admitted["object"]
             and raw_row["original_target_record"] == admitted and raw_row["original_acceptance"] == component["authority"]
             and component["authority"]["commit"] == component["root_acceptance_commit"]
             and component["authority"]["sha256"] == digest(ap)
             and component["authority"]["original"] == original and component["authority"]["qualifications"] == admission["qualifications"]
             and raw_row["trace_sha256"] is raw_row["canonical_replay_key"] is None
             and row == {**raw_row, "source": {**raw_row["source"], "git_blob": raw_row["source"]["git_blob_sha1"], "original_mode": raw_row["source"]["original_permission_mode"]},
                  "object": {**raw_row["object"], "git_blob": raw_row["object"]["git_blob_sha1"], "original_mode": raw_row["object"]["original_permission_mode"]}}
             and adapted == {"original_record": raw_row, "operative_record": row}
             and adapter["all_original_fields_preserved"] is True and adapter["resolver_unchanged"] is True,
             "Original provider fields or documented dual-mode adapter differ")
        for role in ("source", "audit", "object"):
            spec = admitted[role]
            path = packet / relative(item["product_files"][role])
            raw = path.read_bytes()
            need(regular(path) and len(raw) == spec["bytes"] and digest(path) == spec["sha256"]
                 and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == spec["git_blob_sha1"]
                 and spec["kind"] == "repository_file" and spec["repository"] == "taco-jpg/p196-algorithm"
                 and spec["commit"] == custody["commit"] and spec["mode"] == "100644"
                 and spec["original_zip_mode"] == 33188 and spec["original_permission_mode"] == 420,
                 "Exact admitted prefix source/audit/object differs")
        source = (packet / item["product_files"]["source"]).read_text()
        audit = (packet / item["product_files"]["audit"]).read_text()
        marker = "theorem " + endpoint.rsplit(".", 1)[1]
        need(source.count(marker) == 1 and audit.count("\nexample\n") == 1
             and source.split(marker, 1)[1].split(" := by", 1)[0] == admitted["complete_source_type"]
             and audit.split("\nexample", 1)[1].split(" :=", 1)[0] == admitted["complete_literal_audit_type"]
             and helper.imports(source) == row["imports"] and helper.imports(audit) == [name]
             and admitted["original_binders"] == 17 and admitted["original_premises"] == 14
             and admitted["conclusion_implications"] == 5 and admitted["additional_public_premises"] == 0,
             "Admitted full original17/14/five literal contract differs")
        rows.append(row)
    expected_stages = [(r["module"], s) for r in rows for s in ("compile", "official_replay", "imported_audit")] + [(EXACT_TARGETS[0][0], "compile")]
    need([(s["module"], s["stage"]) for s in run["stages"]] == expected_stages
         and admission["failed_next_original_stage"] == run["stages"][6]
         and run["latest_postcheck"] == run["stages"][6]["postcheck"],
         "Original seven-stage order differs")
    for index, stage in enumerate(run["stages"]):
        pc = stage["postcheck"]
        log = origin / "evidence" / relative(stage["log"])
        cumulative = rows[:1 if index < 3 else 2]
        need(regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 49
             and pc["failures"] == pc["mode_failures"] == [] and pc["restored_objects"] == {"status": "passed", "count": 49}
             and pc["new_object_hashes"] == {helper.module_path(r["module"], ".olean").as_posix(): r["object"]["sha256"] for r in cumulative}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145 and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original49/cumulative-prefix/runtime preservation differs")
        if index < 6:
            command = admission["exact_native_commands"][index]
            need(stage["status"] == "passed" and stage["returncode"] == 0 and {k: stage[k] for k in command} == command,
                 "Original successful native command differs")
            if index in (0, 1, 4):
                need(log.read_bytes() == b"", "Original empty native output differs")
            else:
                admitted = admission["targets"][index // 3]
                need(helper.parse_axioms(log.read_text(), admitted) == admitted["endpoint_axioms"]
                     and "sorryAx" not in log.read_text(), "Original allowed-axiom output differs")
        else:
            need(stage["status"] == "failed" and stage["returncode"] == 1
                 and stage["log_sha256"] == "2f54f269f1111034ce22a37831bcf984c8740dc2b8bef88e50aeea5b08b2d3bf",
                 "Original failed Fourteenth diagnostic differs")
    manifest = read_json(packet / "accepted_imports.json")
    changed = {"purpose", "accepted_roots", "imports", "authority", "prefix_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] and manifest["enabled"] is True
         and manifest["imports"] == old_manifest["imports"] + rows
         and manifest["providers"] == old_manifest["providers"] and manifest["accepted_roots"] == [rows[-1]["module"]]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k: v for k, v in manifest.items() if k not in changed} == {k: v for k, v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"], "historical49_authority_unchanged": True, "current_extension": "prefix_extension_authority"}
         and manifest["prefix_extension_authority"] == component["authority"],
         "Exact51 manifest or unchanged49 records/providers differ")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 49 and len(modules) == 51
         and graph == {**old_graph, **{r["module"]: r["imports"] for r in rows}}
         and all(r["module"] not in target_graph for r in rows) and len(target_graph) == 1
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["accepted_inputs"] == 51 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["native_stages"] == 3
         and closure["total_nodes"] == len(full_graph) == 52
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 88
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact51 plus single-target source closure differs")
    reached, active = set(), set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std", "Unexpected external dependency")
            return
        need(n in full_graph and n not in active, "Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    for target in pins["targets"]:
        need(all(d in modules or d == "Std" for d in target["source_imports"]), "Selected source imports an unaccepted target")
        visit(target["module"])
    handoff = read_json(packet / "ACCEPTED51_HANDOFF.json")
    need(reached == set(full_graph) and handoff["status"] == "GENUINE_ACCEPTED51_INPUT_BINDING"
         and handoff["original49_manifest_sha256"] == digest(prior / "accepted_imports.json")
         and handoff["accepted51_manifest_sha256"] == digest(packet / "accepted_imports.json")
         and handoff["root_prefix_acceptance_commit"] == component["root_acceptance_commit"]
         and handoff["original49_records_and_providers_unchanged"] is True and handoff["new_consumer_accepted"] is False
         and resolution["current_accepted_rows"] == rows and resolution["current_target_modules"] == [t["module"] for t in pins["targets"]]
         and resolution["historical_source_freeze_labels_unchanged"] is True and resolution["native_acceptance_of_new_target"] is None,
         "Exact51 dependency handoff differs")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph


def validate_unused_successor(packet, pins):
    """Authenticate the actual failed51 baseline and the five-name current repair as DATA."""
    files = pins["files"]
    prefix = "prior/equalities51_actual/"
    prior_pins_path = packet / (prefix + "gate_pins.json")
    prior_review_path = packet / (prefix + "INDEPENDENT_CONTROL_REVIEW.json")
    need(digest(prior_pins_path) == "0eb1bf5eff300c9e48d1f538c281548b346b31e36cc2e112093dfc2086bc1128"
         and digest(prior_review_path) == "a0be5fc8994b07c021be5474b212069a688934953a26218fe5ecfeac9d6e6b09",
         "Exact genuine failed51 activation/controls are absent")
    old_pins, old_review = read_json(prior_pins_path), read_json(prior_review_path)
    old_files = old_pins["files"]
    old_requirements = read_json(packet / (prefix + "CONTROL_REVIEW_REQUIREMENTS.json"))
    old_code = old_requirements["approved_code_files"]
    need(old_pins["enabled"] is True and old_pins["new_scope"] == SCOPE
         and old_pins["native_task_fence"] == 2
         and len(old_files) == 3280 and len(old_code) == 18
         and old_review["schema"] == 1
         and old_review["status"] == "PASS_EIGHT18_FOURTEENTH_EQUALITIES51_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == SCOPE and old_review["approved_limits"] == LIMITS
         and old_review["approved_code_sha256"] == {name: old_files[name] for name in old_code}
         and old_review["approved_immutable_input_sha256"] ==
              {name: value for name, value in old_files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_review["approved_workflow_sha256"] == old_files["WORKFLOW.yml"]
         and old_review["approved_input_handoff_sha256"] == old_files["ACCEPTED51_HANDOFF.json"]
         and old_review["approved_operative_closure"] == old_pins["closure"]
         and old_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": old_files["INDEPENDENT_CONTROL_REVIEW.json"]},
         "Complete genuine prior51 control composition differs")
    preservation = read_json(packet / "UNUSED_BASELINE_PRESERVATION.json")
    old_rows = read_json(packet / "UNUSED_BASELINE_ROWS.json")["rows"]
    need(preservation["commit"] == "95bcbef832f8d75b6e41ce50956346c382ade14a"
         and preservation["packet_tree"] == "dc29b7f98b7c5ad59b95ab7bbca7b9383d52676c"
         and len(old_rows) == len(preservation["mapping"]) == 3281
         and {r["path"] for r in old_rows} == set(old_files) | {"gate_pins.json"}
         and {r["path"] for r in preservation["mapping"]} == {r["path"] for r in old_rows},
         "Complete actual51 baseline preservation differs")
    mapped = {r["path"]: r["current_path"] for r in preservation["mapping"]}
    for row in old_rows:
        name = row["path"]
        expected = (digest(prior_pins_path) if name == "gate_pins.json" else old_files[name])
        chosen = mapped[name]
        need(row["mode"] == "100644" and row["sha256"] == expected
             and chosen in files and files[chosen] == expected
             and regular(packet / relative(chosen))
             and (packet / chosen).stat().st_size == row["bytes"],
             "Original51 body is not preserved: " + name)
    need(pins["limits"] == old_pins["limits"] and pins["runtime"] == old_pins["runtime"]
         and pins["toolchain"] == old_pins["toolchain"] and pins["new_scope"] == old_pins["new_scope"]
         and files["accepted_imports.json"] == old_files["accepted_imports.json"]
         and files["ACCEPTED51_HANDOFF.json"] == old_files["ACCEPTED51_HANDOFF.json"]
         and all(files[n] == old_files[n] for n in EXACT_HELPERS),
         "Unchanged51 providers/runtime/resources differ")
    source = (packet / pins["targets"][0]["source_file"]).read_text()
    failed_source = (packet / "unused_source/prior/FailedSource.lean.txt").read_text()
    delta = read_json(packet / "unused_source/REPAIR_OPERATIONS.json")
    expected_operations = [
        {"theorem": "raw_first_fourteen_scalar", "old": "hr", "new": "_hr", "offset": 19985},
        {"theorem": "raw_second_fourteen_scalar", "old": "hu", "new": "_hu", "offset": 22785},
        {"theorem": "eighteen_after_eight", "old": "hc", "new": "_hc", "offset": 26360},
        {"theorem": "third_u15_nine_scalar", "old": "hp", "new": "_hp", "offset": 28993},
        {"theorem": "third_u15_nine_scalar", "old": "hP", "new": "_hP", "offset": 29008},
    ]
    need(delta["operations"] == expected_operations and delta["whole_inverse"] is True
         and hashlib.sha256(failed_source.encode()).hexdigest() == old_pins["targets"][0]["source_sha256"]
         and len(source.encode()) == len(failed_source.encode()) + 5,
         "Exact five unused-parameter repair differs")
    restored = source
    for operation in reversed(delta["operations"]):
        index, before, after = operation["offset"], operation["old"], operation["new"]
        need(restored[index:index + len(after)] == after, "Exact private-name inverse token differs")
        restored = restored[:index] + before + restored[index + len(after):]
    need(restored == failed_source, "Whole source inverse differs")
    authority = EXACT_SOURCE_AUTHORITIES[pins["targets"][0]["module"]]
    source_review = read_json(packet / authority["file"])
    root_auth = read_json(packet / "unused_root_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    need(root_auth["schema"] == 1
         and root_auth["status"] == "PASS_ROOT_GENUINE_FOURTEENTH_UNUSED_PARAMETER_SOURCE_AUTHENTICATION"
         and root_auth["root_owner"] == 64
         and root_auth["source_commit"] == "68734c56359dfce5433e1661fba8cf7e5e65661b"
         and root_auth["genuine_review"]["commit"] == "33408c72f4e448ed09b5b16be001fa1895bb5bfd"
         and root_auth["genuine_review"]["sha256"] == authority["sha256"]
         and root_auth["genuine_review"]["bytes"] == authority["bytes"]
         and root_auth["source"] == source_review["source"]
         and root_auth["audit"] == source_review["audit"]
         and root_auth["complete_source_type"] == source_review["complete_source_type"]
         and root_auth["complete_literal_audit_type"] == source_review["complete_literal_audit_type"]
         and root_auth["actual_root_reproduction"]["independent_checks"] == 422
         and root_auth["actual_root_reproduction"]["exact_author_records"] == 44
         and root_auth["actual_root_reproduction"]["operative_schema_checks"] == 19
         and root_auth["actual_root_reproduction"]["whole_report_byte_identical"] is True
         and root_auth["native_acceptance"] is False and root_auth["native_execution"] == 0,
         "Genuine current Root source authentication differs")
    failure = read_json(packet / "actual_equalities51_failure/original/r64-eight18-fourteenth-equalities-native/evidence/run.json")
    failed_log = packet / "actual_equalities51_failure/original/r64-eight18-fourteenth-equalities-native/evidence/OuterElevenTenEightEighteenFourteenthSupport.compile.log"
    need(failure["source_commit"] == "95bcbef832f8d75b6e41ce50956346c382ade14a"
         and failure["status"] == "failed" and failure["targets"] == []
         and len(failure["stages"]) == failure["native_processes_started"] == 1
         and failure["stages"][0]["module"] == pins["targets"][0]["module"]
         and failure["stages"][0]["stage"] == "compile"
         and failure["stages"][0]["returncode"] == 1
         and failure["stages"][0]["log_sha256"] == digest(failed_log)
         and failed_log.read_text().count(": error: unused variable ") == 5
         and failed_log.read_text().count(": error:") == 5
         and "sorryAx" not in failed_log.read_text(),
         "Actual failed51 original history differs")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == []
         and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") ==
              ".github/workflows/research-f86-eight18-fourteenth-unused-parameters-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
         "Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {
        "ACCEPTED47_HANDOFF.json", "ACCEPTED48_HANDOFF.json", "ACTUAL_NATIVE_CLAIM.json", "BASELINE46_PRESERVATION.json",
        "ACCEPTED49_HANDOFF.json", "CURRENT_NATIVE_ADMISSION_BINDING.json",
        "ACCEPTED51_HANDOFF.json", "ACTUAL49_BASELINE_PRESERVATION.json",
        "PREFIX_ACCEPTED_COMPONENTS.json", "PREFIX_PROVIDER_ADAPTER.json", "PREFIX_DEPENDENCY_ADMISSION_RESOLUTION.json",
        "CURRENT_EQUALITIES_SOURCE_BINDINGS.json", "CURRENT_EQUALITIES_SOURCE_GRAFT.json",
        "CURRENT_EQUALITIES_REVIEW_BINDINGS.json", "CURRENT_EQUALITIES_REVIEW_GRAFT.json",
        "UNUSED_BASELINE_PRESERVATION.json", "UNUSED_BASELINE_ROWS.json",
        "UNUSED_SOURCE_BINDINGS.json", "UNUSED_SOURCE_GRAFT.json",
        "UNUSED_REVIEW_BINDINGS.json", "UNUSED_REVIEW_GRAFT.json",
        "UNUSED_ROOT_AUTH_BINDINGS.json", "UNUSED_ROOT_AUTH_GRAFT.json",
        "UNUSED_FAILURE_BINDINGS.json", "UNUSED_FAILURE_GRAFT.json",
        "ACTUAL49_ATTEMPT_BODY_BINDINGS.json", "ACTUAL49_ATTEMPT_GRAFT.json",
        "PREFIX_ADMISSION_BODY_BINDINGS.json", "PREFIX_ADMISSION_GRAFT.json",
        "prior/thirteenth49_actual/gate_pins.json", "prior/thirteenth49_actual/run_gate.py",
        "prior/thirteenth49_actual/INDEPENDENT_CONTROL_REVIEW.json",
        "prior/thirteenth49_actual/accepted_imports.json", "prior/thirteenth49_actual/EXACT_SOURCE_CLOSURE.json",
        "prior/thirteenth49_actual/ACCEPTED49_HANDOFF.json",
        "TWELFTH_ACCEPTED_COMPONENT.json", "TWELFTH_PROVIDER_ADAPTER.json",
        "TWELFTH_DEPENDENCY_ADMISSION_RESOLUTION.json", "ACTUAL_ALIAS48_BASELINE_PRESERVATION.json",
        "REFLEXIVITY_SOURCE_BODY_BINDINGS.json", "REFLEXIVITY_SOURCE_GRAFT.json",
        "ALIAS_ATTEMPT_BODY_BINDINGS.json", "ALIAS_ATTEMPT_GRAFT.json",
        "TWELFTH_ADMISSION_BODY_BINDINGS.json", "TWELFTH_ADMISSION_GRAFT.json",
        "prior/alias48_actual/gate_pins.json", "prior/alias48_actual/run_gate.py",
        "prior/alias48_actual/INDEPENDENT_CONTROL_REVIEW.json",
        "prior/alias48_actual/accepted_imports.json", "prior/alias48_actual/EXACT_SOURCE_CLOSURE.json",
        "ZEROTAIL_ACCEPTED_COMPONENT.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "ENDPOINTS.json", "EXACT_SOURCE_CLOSURE.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "WORKFLOW.yml", "accepted_imports.json", "runtime_manifest.json",
        "original46/gate_pins.json", "original46/INDEPENDENT_CONTROL_REVIEW.json",
        "accepted_zero_tail/run.json", "accepted_zero_tail/Source.lean.txt",
        "accepted_zero_tail/FullTypeAudit.lean.txt",
        "accepted_zero_tail/OuterElevenTenEightEighteenQFiveNineZeroTail.olean",
        "accepted_zero_tail/ROOT_NATIVE_ACCEPTANCE.json",
        "DEPENDENCY_ADMISSION_RESOLUTION.json", "CURRENT_SOURCE_BODY_BINDINGS.json",
        "SOURCE_REVIEW_BINDING.json", "SOURCE_CHAIN_GRAFT.json",
        "CURRENT_REPAIR_BODY_BINDINGS.json", "CURRENT_REPAIR_GRAFT.json",
        "ALIAS_SOURCE_BODY_BINDINGS.json", "ALIAS_SOURCE_GRAFT.json",
        "ACTUAL_F4_BASELINE_PRESERVATION.json", "prior/alias_failed_f4/gate_pins.json",
        "prior/alias_failed_f4/INDEPENDENT_CONTROL_REVIEW.json",
        "ALIAS_ROOT_AUTHENTICATION.json", "ALIAS_ORIGINAL_FAILURE_BINDINGS.json",
        "ACTUAL47_BASELINE_PRESERVATION.json", "prior/five_actual/gate_pins.json",
        "prior/five_actual/INDEPENDENT_CONTROL_REVIEW.json",
        "prior/five_actual/accepted_imports.json", "prior/five_actual/EXACT_SOURCE_CLOSURE.json",
        "SEVEN_ACCEPTED_COMPONENT.json", "SEVEN_PROVIDER_ADAPTER.json",
        "SEVEN_DEPENDENCY_ADMISSION_RESOLUTION.json", "SOURCE_INPUT_INTERFACE.json",
        "accepted_seven/ROOT_NATIVE_ACCEPTANCE.json", "accepted_seven/run.json",
        "accepted_seven/Source.lean.txt", "accepted_seven/FullTypeAudit.lean.txt",
        "accepted_seven/OuterElevenTenEightEighteenZeroTwelfthSeven.olean"
    }
    prior_pins_path = packet / "original46/gate_pins.json"
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "226d24f98859e0b05c6a0903a9c61f15544d8f12f6d4b5027257025bfbecd1a6",
         "Exact original46 metadata pins absent")
    required.update("original46/" + name for name in read_json(prior_pins_path)["files"])
    required.update(row["file"] for row in EXACT_SOURCE_AUTHORITIES.values())
    required.update(row["public_file"] for row in EXACT_SOURCE_AUTHORITIES.values())
    need(required.issubset(files), "Missing frozen immutable authorities")
    actual_files = {p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file()}
    need(actual_files == set(files) | {"gate_pins.json"}
         and not any(p.is_symlink() for p in packet.rglob("*")),
         "Current packet has extra, missing or linked files")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(re.fullmatch("[0-9a-f]{64}", expected) is not None and regular(path)
             and digest(path) == expected, "Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name, value in EXACT_HELPERS.items()),
         "Previously accepted imported validators changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_EIGHT18_FOURTEENTH_UNUSED_PARAMETERS51_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED51_HANDOFF.json"]
         and review.get("approved_operative_closure") == pins["closure"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 51},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] > 0
         and claim["fence"] == pins.get("native_task_fence") == 1
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] > 0,
         "Exact owned task/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS)
         and len(targets) == 1, "Exact one repaired source/audit pair differs")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and len({r["endpoint"] for r in endpoints}) == 1
         and [(r["module"], r["endpoint"]) for r in endpoints] == list(EXACT_ENDPOINTS.items()),
         "One complete original endpoint differs")
    need(pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Genuine source-review authorities differ")
    for target, endpoint in zip(targets, endpoints):
        need(target["endpoints"] == [EXACT_ENDPOINTS[target["module"]]]
             and target["audit_print_names"] ==
                  {EXACT_ENDPOINTS[target["module"]]: EXACT_ENDPOINTS[target["module"]]},
             "Exact target endpoint mapping differs")
        for role in ("source", "audit"):
            path = packet / relative(target[role + "_file"])
            need(target[role + "_file"] in files
                 and files[target[role + "_file"]] == target[role + "_sha256"]
                 and path.stat().st_size == target[role + "_bytes"]
                 and helper.imports(path.read_text()) == target[role + "_imports"],
                 "Selected source/audit bytes or original imports differ")
        need(target["audit_imports"] == [target["module"]],
             "Audit does not import exactly its selected module")
        authority = EXACT_SOURCE_AUTHORITIES[target["module"]]
        review_path = packet / relative(authority["file"])
        source_review = read_json(review_path)
        public_path = packet / relative(authority["public_file"])
        public = read_json(public_path)
        source_text = (packet / target["source_file"]).read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Full literal endpoint/audit is ambiguous")
        literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
        audit_literal = audit_text.split("\nexample", 1)[1].split(" :=", 1)[0]
        need(literal.startswith("\n") and not literal.startswith("\n\n")
             and audit_literal.startswith("\n") and not audit_literal.startswith("\n\n"),
             "Genuine complete types retain exactly one initial LF")
        telescope = literal.split(" :\n", 1)[0]
        need(authority["sha256"] == files[authority["file"]]
             and review_path.stat().st_size == authority["bytes"]
             and digest(public_path) == authority["public_sha256"]
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["module"] == public["module"] == target["module"]
             and source_review["endpoint"] == public["endpoint"] == target["endpoints"][0]
             and source_review["exact_source_scope"] == authority["exact_source_scope"]
             and source_review["source"]["sha256"] == public["source"]["sha256"] == target["source_sha256"]
             and source_review["source"]["bytes"] == public["source"]["bytes"] == target["source_bytes"]
             and source_review["audit"]["sha256"] == public["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == public["audit"]["bytes"] == target["audit_bytes"]
             and source_review["original_binders"] == public["original_binders"] ==
                  endpoint["original_binders"] == 17
             and source_review["original_premises"] == public["original_premises"] ==
                  endpoint["original_premises"] == 14
             and source_review["conclusion_implications"] == public["conclusion_implications"] ==
                  endpoint["conclusion_implications"] == 5
             and source_review["complete_source_type"] == public["complete_source_type"] ==
                  endpoint["literal_type"] == literal
             and source_review["complete_literal_audit_type"] == public["complete_literal_audit_type"] ==
                  endpoint["audit_literal_type"] == audit_literal
             and source_review["public_telescope"] == public["public_telescope"] ==
                  endpoint["public_telescope"] == telescope
             and audit_literal.split(" :\n", 1)[0] == telescope
             and source_review["static_verification"]["check_count"] == authority["check_count"]
             and source_review["native_acceptance"] is False
             and source_review["current_source_scope"] == {"accepted_inputs": 51, "pending_inputs": 0,
                  "new_modules": 1, "endpoints": 1, "prospective_native_stages": 3}
             and source_review["exact_closure"] == {"accepted_inputs": 51, "new_modules": 1,
                  "total_nodes": 52, "project_edges": 88, "standard_edges": 5}
             and source_review["current_accepted_boundary"] == read_json(packet / "CURRENT_NATIVE_ADMISSION_BINDING.json")
             and source_review["current_accepted_boundary"]["commit"] == "80cb2942d676005f5e678a35b413d922b9d90b7a"
             and source_review["current_accepted_boundary"]["bytes"] == 87852
             and source_review["current_accepted_boundary"]["sha256"] == files["accepted_prefix/ROOT_NATIVE_ACCEPTANCE.json"],
             "Actual genuine source schema, original17/14/five or literal audit differs")
        need(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit_text) ==
                  [target["audit_print_names"][n] for n in target["endpoints"]]
             and hashlib.sha256(literal.encode()).hexdigest() == endpoint["literal_type_sha256"]
             and hashlib.sha256(audit_literal.encode()).hexdigest() == endpoint["audit_literal_type_sha256"],
             "Exact imported endpoint reports or full type hashes differ")
    source_bodies = read_json(packet / "CURRENT_SOURCE_BODY_BINDINGS.json")
    graft = read_json(packet / "SOURCE_CHAIN_GRAFT.json")
    need(graft["source_review_commit"] == "8bcacab6fa5a32bb31fe3334016a700b1cba7b9d"
         and graft["packet_tree"] == "9d6b51a77b776c5bb2f1d29f9cc00d2e5fac5b7b"
         and graft["files"] == len(source_bodies["rows"]) == 131
         and graft["all_original_source_freeze_statuses_unchanged"] is True
         and source_bodies["current_prefix"] == "source_chain/"
         and {p.relative_to(packet / "source_chain").as_posix()
              for p in (packet / "source_chain").rglob("*") if p.is_file()} ==
                  {r["path"] for r in source_bodies["rows"]},
         "Complete source-chain historical/genuine-review graft differs")
    for row in source_bodies["rows"]:
        selected = packet / "source_chain" / relative(row["path"])
        raw = selected.read_bytes()
        need(row["mode"] == "100644" and regular(selected) and len(raw) == row["bytes"]
             and digest(selected) == row["sha256"] == files["source_chain/" + row["path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"], "Complete source/history bytes differ: " + row["path"])
    repair_bodies = read_json(packet / "CURRENT_REPAIR_BODY_BINDINGS.json")
    repair_graft = read_json(packet / "CURRENT_REPAIR_GRAFT.json")
    need(repair_graft["source_commit"] == "843d9f45c944cba4fdb0f9b76717e162a21fe8a8"
         and repair_graft["source_review_commit"] == "020145166ecd658765efa40cfcab9c79aef8c172"
         and repair_graft["packet_tree"] == "db9d79d9ca8f573fcc7004c6d7963b0be3a5ef20"
         and repair_graft["files"] == len(repair_bodies["rows"]) == 191
         and repair_graft["original_source_and_all_genuine_review_bytes_unchanged"] is True
         and repair_bodies["current_prefix"] == "current_repair/"
         and {p.relative_to(packet / "current_repair").as_posix()
              for p in (packet / "current_repair").rglob("*") if p.is_file()} ==
                  {r["path"] for r in repair_bodies["rows"]},
         "Complete current191-body repair/source-review graft differs")
    for row in repair_bodies["rows"]:
        selected = packet / "current_repair" / relative(row["path"])
        raw = selected.read_bytes()
        need(row["mode"] == "100644" and regular(selected) and len(raw) == row["bytes"]
             and digest(selected) == row["sha256"] == files["current_repair/" + row["path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"], "Complete current repair byte identity differs: " + row["path"])
    alias_bodies = read_json(packet / "ALIAS_SOURCE_BODY_BINDINGS.json")
    alias_graft = read_json(packet / "ALIAS_SOURCE_GRAFT.json")
    need(alias_graft["source_commit"] == "06c137f97eb7fcbb8ae73628387175cebbdaa088"
         and alias_graft["source_review_commit"] == "9664b94219ee40203ccd9a9ac2c4fb4388b9f8d2"
         and alias_graft["packet_tree"] == "2fe749139d122cdd57db87ee123197741da4e440"
         and alias_graft["files"] == len(alias_bodies["rows"]) == 112
         and alias_graft["original_source_and_all_genuine_review_bytes_unchanged"] is True
         and alias_bodies["current_prefix"] == "alias_source/"
         and {p.relative_to(packet / "alias_source").as_posix()
              for p in (packet / "alias_source").rglob("*") if p.is_file()} ==
                  {r["path"] for r in alias_bodies["rows"]},
         "Complete current112-body alias repair/source-review graft differs")
    for row in alias_bodies["rows"]:
        selected = packet / "alias_source" / relative(row["path"])
        raw = selected.read_bytes()
        need(row["mode"] == "100644" and regular(selected) and len(raw) == row["bytes"]
             and digest(selected) == row["sha256"] == files["alias_source/" + row["path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"], "Complete current alias repair byte identity differs: " + row["path"])
    for map_file, graft_file, prefix, commit, count, tree in (
        ("REFLEXIVITY_SOURCE_BODY_BINDINGS.json", "REFLEXIVITY_SOURCE_GRAFT.json", "reflexivity_source",
         "2292b81c3defb7364fef3c9dc20ee0ee6770f4bf", 35, "2683b135f7ee43d36974e3cc8738daab03bedad6"),
        ("ALIAS_ATTEMPT_BODY_BINDINGS.json", "ALIAS_ATTEMPT_GRAFT.json", "alias_attempt",
         "35b11e69eb1705e7766b41d86c74a6b3e46dbe0c", 36, "74b06b648cea93f45e5d2814fc8236a9560f5bf4"),
        ("TWELFTH_ADMISSION_BODY_BINDINGS.json", "TWELFTH_ADMISSION_GRAFT.json", "accepted_twelfth",
         "2ce58e951367a85a4e502c1ff9096873ae1da20c", 3, TWELFTH_ADMISSION_PACKET_TREE),
        ("CURRENT_EQUALITIES_SOURCE_BINDINGS.json", "CURRENT_EQUALITIES_SOURCE_GRAFT.json", "current_source",
         "8e3e37b5dac881c40c34d7fa38b398f17c3b6fc7", 11, "394ae54b1a6560c4b22ff09f00e40ad54376674e"),
        ("CURRENT_EQUALITIES_REVIEW_BINDINGS.json", "CURRENT_EQUALITIES_REVIEW_GRAFT.json", "current_review",
         "4c4e9d8ac0ec8852a2d350f1abe45b4b59a00306", 20, "4f247a94c1585374764e2f86e7b2ae9850bf2f3e"),
        ("ACTUAL49_ATTEMPT_BODY_BINDINGS.json", "ACTUAL49_ATTEMPT_GRAFT.json", "actual49_attempt",
         "e00231b31c77f954b165b01433c7efeaf93e563e", 38, "1e9e1f03a5a28ccf502d8983eff2729aad70a187"),
        ("PREFIX_ADMISSION_BODY_BINDINGS.json", "PREFIX_ADMISSION_GRAFT.json", "accepted_prefix",
         "80cb2942d676005f5e678a35b413d922b9d90b7a", 4, "2348f6bf84c5c35183315dfc9d346c3f3993ec88"),
        ("UNUSED_SOURCE_BINDINGS.json", "UNUSED_SOURCE_GRAFT.json", "unused_source",
         "68734c56359dfce5433e1661fba8cf7e5e65661b", 12, "248e5e221c6397287688bcf35e1aeba42f209fcd"),
        ("UNUSED_REVIEW_BINDINGS.json", "UNUSED_REVIEW_GRAFT.json", "unused_review",
         "33408c72f4e448ed09b5b16be001fa1895bb5bfd", 35, "7d1260f19f77ab87f81c1ece63b30676d77acb7f"),
        ("UNUSED_ROOT_AUTH_BINDINGS.json", "UNUSED_ROOT_AUTH_GRAFT.json", "unused_root_authentication",
         "341d0ce58ccb19947925d75d2390a6821e38fa39", 3, "6764bd83e554b86cb186d1604a05de078ab23444"),
        ("UNUSED_FAILURE_BINDINGS.json", "UNUSED_FAILURE_GRAFT.json", "actual_equalities51_failure",
         "70ef7e33308f10886980d5b094d423002b5f6c9e", 11, "12effc08869e59f10a4e90a662c9bc3df7fe3747"),
    ):
        body_map, receipt = read_json(packet / map_file), read_json(packet / graft_file)
        need(receipt["commit"] == commit and receipt["packet_tree"] == tree
             and receipt["files"] == len(body_map["rows"]) == count
             and body_map["current_prefix"] == prefix + "/"
             and {p.relative_to(packet / prefix).as_posix() for p in (packet / prefix).rglob("*")
                  if p.is_file()} == {r["path"] for r in body_map["rows"]},
             "Complete current source/admission/original-data graft differs: " + prefix)
        for item in body_map["rows"]:
            path = packet / prefix / relative(item["path"])
            raw = path.read_bytes()
            need(item["mode"] == "100644" and regular(path) and len(raw) == item["bytes"]
                 and digest(path) == item["sha256"] == files[prefix + "/" + item["path"]]
                 and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                      item["git_blob_sha1"], "Exact current graft body differs: " + prefix + "/" + item["path"])

    contracts = read_json(packet / "TARGET_CONTRACTS.json")["targets"]
    need([r["module"] for r in contracts] == [t["module"] for t in targets],
         "Current single repaired contract differs")
    for target, contract in zip(targets, contracts):
        source = (packet / target["source_file"]).read_bytes()
        audit = (packet / target["audit_file"]).read_bytes()
        need(source == (packet / "unused_source" / contract["source_graft_file"]).read_bytes()
             and audit == (packet / "unused_source" / contract["audit_graft_file"]).read_bytes()
             and (packet / EXACT_SOURCE_AUTHORITIES[target["module"]]["file"]).read_bytes() ==
                  (packet / "unused_review" / contract["review_graft_file"]).read_bytes()
             and len(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", source.decode("utf-8"))) ==
                  contract["compile_print_axioms"]
             and len(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit.decode("utf-8"))) ==
                  contract["audit_print_axioms"] == 1,
             "Current source/audit copies or actual compile-output contract differ")
    bindings = read_json(packet / "SOURCE_REVIEW_BINDING.json")
    need(bindings["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and bindings["ordered_targets"] == [t["module"] for t in targets]
         and bindings["historical_source_freeze_labels_unchanged"] is True
         and bindings["current_new_target_native_acceptance"] is None
         and bindings["new_accepted_proof_execution"] == 0,
         "Exact current source-review/selection handoff differs")
    validate_unused_successor(packet, pins)
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 51, "Fifty-one original accepted inputs were not restored")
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
    for added in (modules[EIGHT49_MODULE], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen'], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport'], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport'], modules[ZEROTAIL_MODULE], modules[SEVEN_MODULE], modules[TWELFTH_MODULE], modules[PRIOR49_TARGETS[0][0]], modules[PRIOR49_TARGETS[1][0]]):
        for role in ("source", "object"):
            spec = added[role]
            cached = cache_root / "payloads" / spec["sha256"]
            need(spec["kind"] == "repository_file" and regular(cached)
                 and cached.stat().st_size == spec["bytes"] and digest(cached) == spec["sha256"],
                 "Exact original accepted repository-file cache differs: " + role)
            git_hash = hashlib.sha1(b"blob " + str(spec["bytes"]).encode() + b"\0")
            with cached.open("rb") as stream:
                for block in iter(lambda: stream.read(1048576), b""):
                    git_hash.update(block)
            need(git_hash.hexdigest() == spec["git_blob"], "Original accepted repository-file Git identity differs: " + role)
            frozen[str(cached)] = spec["sha256"]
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
                      accepted_eight49_count=1, accepted_eight18_count=1, accepted_tenth_count=1, accepted_qfive_count=1,
                      accepted_zero_tail_count=1, accepted_seven_count=1, accepted_twelfth_zero_count=1,
                      accepted_thirteenth_count=1, accepted_fourteen_exclusion_count=1,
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
        record["acceptance_scope"] = "Only repaired FourteenthSupport full original17/14/five endpoint; all51 accepted inputs including ThirteenthSupport and FourteenExclusion restored unchanged, no canonical ledger/key or main publication."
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
