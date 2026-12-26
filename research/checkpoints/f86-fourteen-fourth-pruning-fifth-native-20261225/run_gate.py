#!/usr/bin/env python3
"""Three sequential full original17/14/five consumers: FourthColumn, Q14Pruning, FifthColumn. All51 admitted inputs, including original ThirdColumn, are restored without proof execution."""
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
SCHEMA = 'p196-r64-fourteen-fourth-pruning-fifth-native-v1'
TASK = 'p196-r64-fourteen-fourth-pruning-fifth-native-51-3-3'
BRANCH = 'research/f86-fourteen-fourth-pruning-fifth-native-20261225'
SCOPE = {"accepted_inputs":51,"new_modules":3,"new_endpoints":3,"native_stages":9}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original50/run_gate.py")
EXACT_HELPERS = {"runtime_helpers.py":"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429","restore_imports.py":"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802","consumer_runtime_hydrate.py":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn","14db258ffd0b19a0624b12661eed964146adec38d0af57ff1bfa37c7f3b4f2d2","7f40b1458a82331f5f6795075078359745ca72de34aec1cc6f8157c48c7c4a28"],["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning","cd23294944f5cbaa3a301a90002dddedc24b47d7d97d75b3a8be30c1c895f4a9","01d084ef82ba303d7465e331f61dcdc34dea181993f57d6dc40d941b0ee41720"],["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport","80181fa617107aec798e75da3085a183b3a7bdb1b03073e7e2c1fda22fafc7b7","766c6317529d295aed36bf0f8972da80b79152f817675e93e26a843cda488c90"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn.actual196_0001000_ten_eight_seventeen_fourteen_fourth_column","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning.actual196_0001000_ten_eight_seventeen_fourteen_fourth_column_pruning","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport.actual196_0001000_ten_eight_seventeen_fourteen_fifth_column_support"}
EXACT_TARGET_IMPORTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn"],"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn"],"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning"]}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn":{"review_commit":"dd0ee8a5f0887e848955cedbdd7a969816df2a1f","candidate_commit":"363357c48db1515fbefd12f348633f98bf5a5e4d","file":"source_current/pending/Fourth/INDEPENDENT_SOURCE_REVIEW.json","bytes":28226,"sha256":"a4c3ea367a38f4bd4562af5dde5063f4a4c06496418ca5ae364bea21800a5664","git_blob_sha1":"e2f2d12fb1fe6084c8ca13d95e9b7b75503bae4a","bindings_file":"source_current/pending/Fourth/INDEPENDENT_BINDINGS.json","bindings_bytes":49548,"bindings_sha256":"1ef978dd2c73031e97719bc76da7b9afb9b0921109c41be56785a1938461cc6a","bindings_git_blob_sha1":"1ae00ff8bad10d991fce413080c8df793ebec50d","exact_source_scope":{"new_modules":1,"endpoints":1},"complete_source_type_field":"complete_source_type","complete_literal_audit_type_field":"complete_literal_audit_type","public_telescope_field":"public_telescope","original_binders_field":"original_binders","original_premises_field":"original_premises","conclusion_implications_field":"conclusion_implications","source_file":"source_current/prior_fourth/OuterElevenTenEightSeventeenFourteenFourthColumn.lean","audit_file":"source_current/prior_fourth/AUDIT_OuterElevenTenEightSeventeenFourteenFourthColumn.lean"},"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning":{"review_commit":"956e92af31cd297cfb0ce98cd2ec0026141a02a0","candidate_commit":"b7289d7408a3ec8b7ec3b8a90bc07bdb506d6c01","file":"source_current/pending/Pruning/INDEPENDENT_SOURCE_REVIEW.json","bytes":28359,"sha256":"71e06e3d5ea016ab12e74eff770352a58029a286ab68e66197576f7b344280ad","git_blob_sha1":"a15bb6bde2f49fcc1646779acc4d7951385996f0","bindings_file":"source_current/pending/Pruning/INDEPENDENT_BINDINGS.json","bindings_bytes":28757,"bindings_sha256":"14611d2e0a1d84e3bea9a16d6f4f5ab925ba21e1e6d904e87b6556cd76228822","bindings_git_blob_sha1":"dc4f3e79244e1c0d7406a1886d7f0663fd1337f6","exact_source_scope":{"new_modules":1,"endpoints":1},"complete_source_type_field":"complete_source_type","complete_literal_audit_type_field":"complete_literal_audit_type","public_telescope_field":"public_telescope","original_binders_field":"original_binders","original_premises_field":"original_premises","conclusion_implications_field":"conclusion_implications","source_file":"source_current/pending/Pruning/Source.lean.txt","audit_file":"source_current/pending/Pruning/Audit.lean.txt"},"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport":{"review_commit":"84faa131db999f5033f6bf4b3d50eb908213077a","candidate_commit":"50716550426330ad6ba890cdf3160c104632f531","file":"source_current/current_fifth_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":30987,"sha256":"31f3c17fd1d6eeb62f7d6185aa1a1f1a7c3a24706dd701c6744369abffb1f71e","git_blob_sha1":"a2f5fc881ea16a00e913b493936de53263f7bf3d","bindings_file":"source_current/current_fifth_review/INDEPENDENT_BINDINGS.json","bindings_bytes":154792,"bindings_sha256":"8bfcaacf2b2d9fc97a30339a7b544c08c45d2d54a7c4e0b70b8d799617303fc8","bindings_git_blob_sha1":"1707bde3384ac99ecd2b937b1f4a5565504df03b","exact_source_scope":{"new_modules":1,"endpoints":1},"complete_source_type_field":"complete_source_type","complete_literal_audit_type_field":"complete_literal_audit_type","public_telescope_field":"public_telescope","original_binders_field":"original_binders","original_premises_field":"original_premises","conclusion_implications_field":"conclusion_implications","source_file":"source_current/OuterElevenTenEightSeventeenFourteenFifthColumnSupport.lean","audit_file":"source_current/AUDIT_OuterElevenTenEightSeventeenFourteenFifthColumnSupport.lean"}}
EXACT_CONTRACTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn":"source_current/prior_fourth/CURRENT_ENDPOINT_CONTRACT.json","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning":"source_current/pending/Pruning/CURRENT_ENDPOINT_CONTRACT.json","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport":"source_current/CURRENT_ENDPOINT_CONTRACT.json"}
EXACT_RETENTION_KEYS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn":"retained_full_previous_conclusions","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning":"retained_entire_fourth_conclusion","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport":"retained_entire_pruning_conclusion"}
THIRD_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn'
THIRD_ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThirdColumn.actual196_0001000_ten_eight_seventeen_fourteen_third_column'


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


def validate_reviewed_original50(packet, pins, helper, restore):
    """Authenticate the exact accepted50 gate and reuse its original input authority."""
    prior = packet / "original50"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "3fd83e07ae9e777965c242d506c967d478c1a39557af2b18158d4f1ce17bba7f"
         and digest(prior / "run_gate.py") == "7ec49d703b5882546f5e77d286eb07a1831545f35f831834902d3aeeb14a4ca3"
         and prior_pins["schema"] == "p196-r64-fourteen-third-column-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":50,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually launched accepted50 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 404072
         and digest(review_path) == "b0aa60bdf6ad6481beda6cc65601111299cf3a180efa9486638410e6107362f8"
         and review["schema"] == 1
         and review["status"] == "PASS_FOURTEEN_THIRD_COLUMN50_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "b61b5d294e89f4be7a0b04e2437ae61dfa48ec51"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED50_HANDOFF.json"]
         and prior_pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":digest(review_path)},
         "Genuine accepted50 independent control approval differs")
    preservation = read_json(packet / "BASELINE50_PRESERVATION.json")
    expected = {**prior_pins["files"],"gate_pins.json":digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "1e29247b64bb17ecbb956800844514164753bdc3"
         and preservation["baseline_packet_tree"] == "f120180957e0ddd5979ce4842c5198f30040f69a"
         and len(expected) == len(preservation["files"]) == 2229
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete2229-body original49 boundary differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original50/"+row["original_path"],"Original50 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] == pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Exact historical accepted50 body differs: "+row["original_path"])
    baseline = load_helper(prior,"run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"] and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] == {name:prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original50/"+name] == prior_pins["files"][name] for name in baseline.CODE),
         "Archived accepted50 code or code approval differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Append only the genuinely admitted original ThirdColumn object; restore all51 without proof execution."""
    old_handoff, old_manifest, old_modules, old_graph = validate_reviewed_original50(packet,pins,helper,restore)
    acceptance_path = packet / "ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "THIRD_ACCEPTED_COMPONENT.json")
    manifest = read_json(packet / "accepted_imports.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    handoff = read_json(packet / "ACCEPTED51_HANDOFF.json")
    custody_root = packet / "selected_custody"
    prefix = "selected_originals/r64-fourteen-third-column-native/"
    run_path = custody_root / prefix / "evidence/run.json"
    run = read_json(run_path)
    name, endpoint = THIRD_MODULE, THIRD_ENDPOINT
    axioms = ["propext","Classical.choice","Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 22137
         and digest(acceptance_path) == "0f88c45f5b780062bbf9b389d4494a45d088ead7b0811030ec3cd84e5e187380"
         and acceptance["schema"] == 1
         and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and acceptance["accepted_modules"] == acceptance["accepted_endpoints"] == 1
         and acceptance["accepted_inputs_before"] == 50 and acceptance["branch_closure_count_after"] == 51
         and acceptance["global_union_count_claimed"] is False
         and acceptance["admitted_scope"] == {"accepted_inputs":50,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and acceptance["source_control_authorities"]["genuine_source_review"] == "b568a091038ad26a1f957cf95ae7071ac2d71d60"
         and acceptance["source_control_authorities"]["genuine_control_review"] == "78164cada82a735f77e049a846429a92a23a0236"
         and acceptance["source_control_authorities"]["control_sha256"] == digest(packet/"original50/INDEPENDENT_CONTROL_REVIEW.json"),
         "Genuine original ThirdColumn original admission differs")
    original,custody = acceptance["original_run"],acceptance["original_selected_custody"]
    need(original["head"] == "1e29247b64bb17ecbb956800844514164753bdc3"
         and original["run"] == 51999213758 and original["job"] == 160775213218
         and original["attempt"] == 1 and original["workflow_id"] == 469535778
         and original["status"] == "success"
         and original["scope"] == {"accepted_inputs":50,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and original["native_processes_started"] == 3
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False
         and original["log_attempts"] == 1 and original["artifact_attempts"] == 0
         and custody["commit"] == "12da51bfd3a2ae595c46524fd09081efaa304511"
         and custody["selected_members"] == 9 and custody["full_archive_custody"] is False
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Original selected successful custody or historical unknown fields differ")
    need(regular(run_path) and run_path.stat().st_size == 50692
         and digest(run_path) == "58ec554fad1cd676f8b4ad021230e41a373e97d40564b6502a64df341a6a1edb"
         and run["schema"] == "p196-r64-fourteen-third-column-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet/"original50/gate_pins.json")
         and run["scope"] == original["scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and run["old_source_compilations"] == run["old_replays"] ==
              run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False and run["runtime"] == acceptance["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Exact original original ThirdColumn successful run differs")
    need(len(acceptance["targets"]) == 1,"Ambiguous admitted ThirdColumn target")
    admitted,actual = acceptance["targets"][0],run["targets"][0]
    need(admitted["module"] == name and admitted["endpoints"] == [endpoint]
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == admitted["source_sha256"] ==
              "3aa17fe71594824f6153cceddd4d3332d482651fbb76f4be87e31f0e2fb24a31"
         and actual["audit_sha256"] == admitted["audit_sha256"] ==
              "a4fd192a6ee4452c2b40b99e619bb849d35d912bbca6b56189b8b7d30e4150bf"
         and actual["object_sha256"] == admitted["object"]["sha256"] ==
              "e7a2f6ee5dbea1cbe5eaf05d4c083528c747ccd60f1d6f723440c25afb8778ce"
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint:axioms}
         and [(s["module"],s["stage"]) for s in run["stages"]] ==
              [(name,s) for s in ("compile","official_replay","imported_audit")],
         "Admitted ThirdColumn same-object/full-audit original differs")
    for index,stage in enumerate(run["stages"]):
        original_stage = acceptance["exact_native_commands"][index]
        pc = stage["postcheck"]
        log = custody_root / prefix / "evidence" / relative(stage["log"])
        need({k:stage[k] for k in original_stage} == original_stage
             and stage["status"] == "passed" and stage["returncode"] == 0
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 50
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":50}
             and pc["new_object_hashes"] == {helper.module_path(name,".olean").as_posix():admitted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original exact stage or accepted50/runtime preservation differs")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"","Original same-object replay log differs")
        else:
            need(helper.parse_axioms(log.read_text(),admitted) == {endpoint:axioms}
                 and "sorryAx" not in log.read_text(),"Original ThirdColumn full axiom output differs")
    need(run["accepted_import_snapshot"] == {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph,name:admitted["source_imports"]},
         "Original exact49 object/source boundary differs")
    row = component["row"]
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED_THIRD_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and component["root_acceptance_commit"] == "d2bba2f512ddcb61104cb56683a7eb53519301fb"
         and row["module"] == name and row["imports"] == admitted["source_imports"]
         and row["original_acceptance"]["commit"] == component["root_acceptance_commit"]
         and row["original_acceptance"]["sha256"] == digest(acceptance_path)
         and row["original_acceptance"]["source_control_authorities"] == acceptance["source_control_authorities"]
         and row["original_acceptance"]["original_run"] == original
         and row["original_acceptance"]["original_selected_custody"] == custody
         and row["original_acceptance"]["original_target"] == actual
         and row["original_acceptance"]["stages"] == run["stages"]
         and row["original_acceptance"]["qualifications"] == acceptance["qualifications"]
         and row["original_acceptance"]["trace_sha256"] is None
         and row["original_acceptance"]["canonical_replay_key"] is None,
         "Exact admitted ThirdColumn row or original failure qualifications differ")
    saved = read_json(custody_root/"SELECTED_BODY_BINDINGS.json")["files"]
    relative_paths = {"source":"lean/"+helper.module_path(name,".lean").as_posix(),
                      "audit":"lean/Audits/"+name.split(".")[-1]+".lean",
                      "object":"objects/"+helper.module_path(name,".olean").as_posix()}
    texts = {}
    for role,rel in relative_paths.items():
        path = custody_root / prefix / rel
        raw = path.read_bytes()
        pin = saved["r64-fourteen-third-column-native/"+rel]
        need(regular(path) and len(raw) == pin["bytes"] and digest(path) == pin["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == pin["git_blob_sha1"]
             and pin["original_zip_mode"] == 420 and pin["mode"] == "100644",
             "Retained complete original ThirdColumn bytes/modes differ: "+role)
        provider = {"kind":"repository_file","repository":"taco-jpg/p196-algorithm",
                    "commit":custody["commit"],"path":custody["root"]+"/"+prefix+rel,
                    "bytes":pin["bytes"],"sha256":pin["sha256"],"git_blob":pin["git_blob_sha1"],"original_mode":420}
        need((row[role] if role != "audit" else row["original_acceptance"]["audit"]) == provider,
             "Exact saved original ThirdColumn Git provider differs: "+role)
        if role != "object":
            texts[role] = raw.decode("utf-8")
    marker = "theorem "+endpoint.rsplit(".",1)[1]
    need(texts["source"].count(marker) == 1 and texts["audit"].count("\nexample\n") == 1
         and texts["source"].split(marker,1)[1].split(" := by",1)[0] == admitted["full_public_type"]
         and texts["audit"].split("\nexample",1)[1].split(" :=",1)[0] == admitted["full_audit_type"]
         and row["original_acceptance"]["full_public_type"] == admitted["full_public_type"]
         and row["original_acceptance"]["full_audit_type"] == admitted["full_audit_type"]
         and helper.imports(texts["source"]) == row["imports"] and helper.imports(texts["audit"]) == [name],
         "Complete admitted ThirdColumn original17/14/five source/audit types differ")
    changed = {"purpose","accepted_roots","imports","authority","third_column_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == old_manifest["imports"]+[row]
         and manifest["providers"] == old_manifest["providers"] and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k:v for k,v in manifest.items() if k not in changed} == {k:v for k,v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],"historical50_authority_unchanged":True,"current_extension":"third_column_extension_authority"}
         and manifest["third_column_extension_authority"] == component["authority"],
         "Exact51 resolver manifest or original50 authority differs")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 50 and len(modules) == 51
         and graph == {**old_graph,name:row["imports"]} == run["source_graph"]
         and target_graph == EXACT_TARGET_IMPORTS
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["pending_admission_inputs"],
              closure["new_modules"],closure["endpoints"],closure["native_stages"]) == (51,0,0,3,3,9)
         and closure["total_nodes"] == len(full_graph) == 54
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 90
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact51-input/three-target source closure differs")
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
    need(reached == set(full_graph),"Unreachable extra input")
    need(handoff["status"] == "GENUINE_ACCEPTED51_INPUT_BINDING"
         and handoff["original50_manifest_sha256"] == digest(packet/"original50/accepted_imports.json")
         and handoff["accepted51_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_third_acceptance_commit"] == component["root_acceptance_commit"]
         and handoff["original50_records_and_providers_unchanged"] is True and handoff["new_consumers_accepted"] is False
         and resolution["status"] == "EXPLICIT_THIRD_NATIVE_ADMISSION_FOURTH_PRUNING_FIFTH_SOURCE_ONLY"
         and resolution["current_accepted_row"] == row and resolution["current_target_modules"] == [t[0] for t in EXACT_TARGETS]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact51 input/dependency-resolution handoff differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_current_source_boundary(packet, pins, files, targets, helper):
    bindings = read_json(packet/"SOURCE_CURRENT_BINDINGS.json")
    need(bindings["candidate_commit"] == "50716550426330ad6ba890cdf3160c104632f531"
         and bindings["candidate_packet_tree"] == "f22597d9c9436e72374b59a3930ddd0f085f6013"
         and bindings["fifth_review_commit"] == "84faa131db999f5033f6bf4b3d50eb908213077a"
         and bindings["complete_fifth_candidate_files"] == 57
         and bindings["genuine_fifth_review_selected_files"] == 2
         and len(bindings["files"]) == 59
         and len({r["path"] for r in bindings["files"]}) == 59
         and bindings["historical_source_metadata_unchanged"] is True,
         "Exact complete Fifth candidate and selected genuine source-review bodies differ")
    source_root = packet/"source_current"
    need({p.relative_to(source_root).as_posix() for p in source_root.rglob("*") if p.is_file()} ==
              {r["path"] for r in bindings["files"]},
         "Current source/review subtree has extra or missing bodies")
    for spec in bindings["files"]:
        need(spec["current_path"] == "source_current/"+spec["path"],"Current source path substitution differs")
        path = packet/relative(spec["current_path"])
        raw = path.read_bytes()
        need(regular(path) and spec["mode"] == "100644" and len(raw) == spec["bytes"]
             and digest(path) == spec["sha256"] == files[spec["current_path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == spec["git_blob_sha1"],
             "Exact current source or genuine review body differs: "+spec["path"])
    for filename,delta_file,original in (("run_gate.py","CONTROLLER_DELTA.json","original50/run_gate.py"),
                                        ("WORKFLOW.yml","WORKFLOW_DELTA.json","original50/WORKFLOW.yml")):
        delta = read_json(packet/delta_file)
        restored = (packet/filename).read_text()
        for group in reversed(delta["groups"]):
            need(restored.count(group["after"]) == group["occurrences"],"Exact inverse occurrence differs: "+filename)
            restored = restored.replace(group["after"],group["before"])
        need(restored.encode() == (packet/original).read_bytes(),"Whole actual ThirdColumn50 inverse differs: "+filename)
    old_endpoint = read_json(packet/"original50/ENDPOINTS.json")["endpoints"][0]
    endpoint_rows = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoint_rows) == len(targets) == 3,"Exactly three current complete endpoints required")
    for target,endpoint in zip(targets,endpoint_rows):
        contract = read_json(packet/EXACT_CONTRACTS[target["module"]])
        need(endpoint == {**contract,"literal_support":old_endpoint["literal_support"],
                          "tuple_coordinates":old_endpoint["tuple_coordinates"]}
             and contract["additional_public_premises"] == 0 and contract["native_acceptance"] is None,
             "Whole frozen source contract or original Twelve support changed")
    source_freeze = read_json(source_root/"EXACT_SOURCE_CLOSURE.json")
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    resolution = read_json(packet/"DEPENDENCY_ADMISSION_RESOLUTION.json")
    admission = read_json(packet/"ROOT_NATIVE_ACCEPTANCE.json")
    need(source_freeze["graph"] == closure["graph"]
         and source_freeze["accepted_graph"] == closure["accepted_graph"]
         and {**source_freeze["pending_graph"],**source_freeze["target_graph"]} == closure["target_graph"]
         and source_freeze["accepted_inputs"] == 51 and source_freeze["pending_inputs"] == 2
         and source_freeze["new_modules"] == source_freeze["endpoints"] == 1
         and (source_freeze["total_nodes"],source_freeze["project_edges"],source_freeze["standard_edges"]) == (54,90,5)
         and source_freeze["native_acceptance"] is None and source_freeze["new_object"] is None
         and resolution["historical_fifth_source_closure"] == source_freeze
         and resolution["current_source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and resolution["current_native_admission"]["commit"] == "d2bba2f512ddcb61104cb56683a7eb53519301fb"
         and resolution["current_native_admission"]["sha256"] == digest(packet/"ROOT_NATIVE_ACCEPTANCE.json")
         and admission["targets"][0]["module"] == THIRD_MODULE,
         "Historical source-only labels or explicit current Third admission join differ")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-fourteen-fourth-pruning-fifth-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE50_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","ORIGINAL_SELECTED_CUSTODY_BINDINGS.json","ROOT_NATIVE_ACCEPTANCE.json",
        "THIRD_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED51_HANDOFF.json",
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
         and review.get("status") == "PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED51_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":51},"Exact operative review/closure descriptors differ")
    claim = read_json(packet/"ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 3
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 3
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
         and len(targets) == 3 and pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Exact Fourth, Pruning, Fifth sources or genuine review bindings differ")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 3 and [e["module"] for e in endpoints] == [t["module"] for t in targets]
         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],
         "Exactly three ordered complete original17/14 endpoints required")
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
             and source_review["native_acceptance"] is None,
             "Genuine current per-target source review or full-type schema differs")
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
             and len(endpoint["literal_support"]) == 12 and endpoint[EXACT_RETENTION_KEYS[name]] is True
             and endpoint["native_acceptance"] is None
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source_text) == [short]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == target["endpoints"],
             "Literal source/audit expansion, full original scope or axiom-print target differs")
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
         and len(intake["modules"]) == 51, "Fifty-one original inputs were not restored")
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
        need(len(record["targets"]) == 3 and len(record["stages"]) == 9
             and record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9
             and len(objects) == 3 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 3
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact one-module/one-endpoint/three-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the three full original17/14/five endpoints FourthColumn, Q14Pruning, FifthColumn in that order. Exactly51 admitted inputs, including original ThirdColumn, remain unchanged. Stop at the first failed stage and retain every earlier new object. All historical failures remain preserved. No accepted theorem/model reexecution, canonical ledger/key or main publication."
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
