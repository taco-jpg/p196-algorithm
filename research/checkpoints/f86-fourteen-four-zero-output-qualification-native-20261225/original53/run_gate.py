#!/usr/bin/env python3
"""One full original17/14/five Fifteenth consumer; all53 admitted inputs, including original Fourth/Pruning, restore without proof execution."""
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
SCHEMA = 'p196-r64-fourteen-four-fifteenth-native-v1'
TASK = 'p196-r64-fourteen-four-fifteenth-native-53-1-1'
BRANCH = 'research/f86-fourteen-four-fifteenth-native-20261225'
SCOPE = {"accepted_inputs":53,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
EXACT_HELPERS = {"runtime_helpers.py":"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429","restore_imports.py":"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802","consumer_runtime_hydrate.py":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original51/run_gate.py', 'original51/original50/run_gate.py')
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport","355417f57566cd8866c35595f420408ef2d5e22a7bd367ab11ab35b655f7bd3c","fc93bacd6c155bfe6013f1270893316f2069e660ccee7c2423f43c414f0ad1c1"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.actual196_0001000_ten_eight_seventeen_fourteen_four_fifteenth_support"}
EXACT_TARGET_IMPORTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning"]}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport":{"review_commit":"88779732c1e0cfe8334961c7ffa4f8dec2fcc33a","candidate_commit":"82be700eac045dd95701d657bbb0c2463ad88db1","file":"source_current/INDEPENDENT_SOURCE_REVIEW.json","mode":"100644","bytes":41548,"sha256":"c3db1811edb6b7d753b4e19f2552a0941c2ac5f5b69d95c66b8e1fd2e04b949f","git_blob_sha1":"4554f24dcf34abdd3b34fdd26b6e8f23c4b8fdf3","bindings_file":"source_current/INDEPENDENT_BINDINGS.json","bindings_bytes":133185,"bindings_sha256":"f6e178d91107eb34f2772afb5032961cbf9c2df28b67134ec7548038b59a32a0","bindings_git_blob_sha1":"74d9bde22e38d2155efee4ff718f63ba6ea99e42","exact_source_scope":{"new_modules":1,"endpoints":1},"complete_source_type_field":"complete_source_type","complete_literal_audit_type_field":"complete_literal_audit_type","public_telescope_field":"public_telescope","original_binders_field":"original_binders","original_premises_field":"original_premises","conclusion_implications_field":"conclusion_implications","source_file":"source_current/OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean","audit_file":"source_current/AUDIT_OuterElevenTenEightSeventeenFourteenFourFifteenthSupport.lean"}}
EXACT_CONTRACTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport":"CURRENT_ENDPOINT_CONTRACT.json"}
EXACT_RETENTION_KEYS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourFifteenthSupport":"retained_entire_pruning_conclusion"}
ADMISSION_COMMIT = 'f2127f41d18ac88a128ac2e1d67f8c4a5ad375d3'
ADMITTED_SCOPE_TARGETS = ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFifthColumnSupport"]
EXACT_ACCEPTED_PAIR = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumn":{"source_bytes":35711,"source_sha256":"14db258ffd0b19a0624b12661eed964146adec38d0af57ff1bfa37c7f3b4f2d2","audit_sha256":"7f40b1458a82331f5f6795075078359745ca72de34aec1cc6f8157c48c7c4a28","object_bytes":4428328,"object_sha256":"e1dbeac37c8f794f8e6fe57c88219d4f72d280b90cc5e85c15dd725f9ac954fe"},"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenFourthColumnPruning":{"source_bytes":20326,"source_sha256":"cd23294944f5cbaa3a301a90002dddedc24b47d7d97d75b3a8be30c1c895f4a9","audit_sha256":"01d084ef82ba303d7465e331f61dcdc34dea181993f57d6dc40d941b0ee41720","object_bytes":1159648,"object_sha256":"1f5421762b6fd5cb887c26cc87f1045645e3ea46b00faecd3cd07eb5ba7e07fe"}}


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


def validate_reviewed_original51(packet, pins, helper, restore):
    """Authenticate all2392 actual baseline bodies and reuse only its admitted51 authority."""
    prior = packet / "original51"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "5e92cb6503c0cf57b9e736ae2879e05f1092e675772a0a8dd50d50325132dbe4"
         and digest(prior / "run_gate.py") == "b891d95a32bd338ef7074ab17e15768a6e3d27dfe03a151cdc6c8fb5f765b3fb"
         and prior_pins["schema"] == "p196-r64-fourteen-fourth-pruning-fifth-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":51,"new_modules":3,"new_endpoints":3,"native_stages":9}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually launched51 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 480215
         and digest(review_path) == "0d2a917ac9a5de61481a90542d785d83babb6f7b362bba1fa9942e02487d5a43"
         and review["schema"] == 1
         and review["status"] == "PASS_FOURTEEN_FOURTH_PRUNING_FIFTH51_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "f487785ca322247a5619571dd81078dc2d433a60"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED51_HANDOFF.json"]
         and prior_pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json","sha256":digest(review_path)},
         "Genuine current51 independent control approval differs")
    preservation = read_json(packet / "BASELINE51_PRESERVATION.json")
    expected = {**prior_pins["files"],"gate_pins.json":digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "cfda06fa3779c6067bacbcefa00816abbfbdb824"
         and preservation["baseline_packet_tree"] == "08972354fc6233d505e7478869e0ecee3512d046"
         and len(expected) == len(preservation["files"]) == 2392
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete2392-body original51 boundary differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original51/"+row["original_path"],"Original51 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] == pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Exact historical original51 body differs: "+row["original_path"])
    baseline = load_helper(prior,"run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"] and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] == {name:prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original51/"+name] == prior_pins["files"][name] for name in baseline.CODE),
         "Archived51 code or genuine code approval differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Select only admitted Fourth/Pruning from the genuine three-target original receipt."""
    old_handoff, old_manifest, old_modules, old_graph = validate_reviewed_original51(packet,pins,helper,restore)
    saved = packet / "admitted_fourth_pruning"
    acceptance_path = saved / "ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "FOURTH_PRUNING_ACCEPTED_COMPONENTS.json")
    manifest = read_json(packet / "accepted_imports.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    handoff = read_json(packet / "ACCEPTED53_HANDOFF.json")
    run_path = saved / "run.json"
    run = read_json(run_path)
    axioms = ["propext","Classical.choice","Quot.sound"]
    original_scope = {"accepted_inputs":51,"new_modules":3,"new_endpoints":3,"native_stages":9}
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 94096
         and digest(acceptance_path) == "a76e9fd4eae66995badc2e44fc30368d69cac6b597141600fa6ecf9188e020d8"
         and acceptance["schema"] == 1 and acceptance["status"] == "GENUINE_ROOT_ORIGINAL_NATIVE_ADMISSION"
         and type(acceptance["accepted_modules"]) is int and acceptance["accepted_modules"] == 3
         and type(acceptance["accepted_endpoints"]) is int and acceptance["accepted_endpoints"] == 3
         and acceptance["accepted_inputs_before"] == 51 and acceptance["branch_closure_count_after"] == 54
         and acceptance["global_union_count_claimed"] is False and acceptance["admitted_scope"] == original_scope
         and acceptance["source_control_authorities"]["genuine_control_review"] == "c5a1edaa9073f523e9641d1d86bb25c5cff72d50"
         and acceptance["source_control_authorities"]["control_sha256"] == digest(packet/"original51/INDEPENDENT_CONTROL_REVIEW.json")
         and acceptance["source_control_authorities"]["active_source"] == "cfda06fa3779c6067bacbcefa00816abbfbdb824",
         "Genuine original three-module admission or exact count schema differs")
    original,custody = acceptance["original_run"],acceptance["original_selected_custody"]
    need(original["head"] == "cfda06fa3779c6067bacbcefa00816abbfbdb824"
         and original["run"] == 52013113350 and original["job"] == 160819869876
         and original["attempt"] == 1 and original["workflow_id"] == 469633120
         and original["status"] == "success" and original["scope"] == original_scope
         and original["native_processes_started"] == original["native_launch_attempts"] == 9
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False and original["activation_fence"] == 3
         and original["log_attempts"] == original["artifact_attempts"] == 1
         and original["artifact_id"] == 17936834861 and original["artifact_closed"] is True
         and original["log_outcome"] == "Transport closed, no complete raw log string; no retry."
         and custody["commit"] == "995217f497f6863b875322cf1db2f0be5c6da6e3"
         and custody["selected_members"] == 22 and custody["full_archive_custody"] is True
         and custody["absent_members"] == []
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Original admission, lost-console qualification or historical unknowns differ")
    need(regular(run_path) and run_path.stat().st_size == 74565
         and digest(run_path) == "970a697c13523ad176a0f335c2e08b3112a2c0bab0df435ee722c29e1d4b383a"
         and acceptance["native_receipt"]["sha256"] == digest(run_path)
         and run["schema"] == "p196-r64-fourteen-fourth-pruning-fifth-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet/"original51/gate_pins.json")
         and run["scope"] == original_scope
         and run["native_processes_started"] == run["native_launch_attempts"] == 9
         and len(run["targets"]) == len(acceptance["targets"]) == 3 and len(run["stages"]) == 9
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False and run["runtime"] == acceptance["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and [t["module"] for t in acceptance["targets"]] == ADMITTED_SCOPE_TARGETS
         and [t["module"] for t in run["targets"]] == ADMITTED_SCOPE_TARGETS
         and [(s["module"],s["stage"]) for s in run["stages"]] ==
              [(name,s) for name in ADMITTED_SCOPE_TARGETS for s in ("compile","official_replay","imported_audit")],
         "Exact original nine-stage successful receipt differs")
    for actual,admitted in zip(run["targets"],acceptance["targets"]):
        endpoint = admitted["endpoints"][0]
        need(actual["status"] == "passed" and len(admitted["endpoints"]) == 1
             and actual["source_sha256"] == admitted["source_sha256"]
             and actual["audit_sha256"] == admitted["audit_sha256"]
             and actual["object_sha256"] == admitted["object"]["sha256"]
             and actual["trace_sha256"] is admitted["trace_sha256"] is None
             and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
             and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint:axioms}
             and (admitted["original_binders"],admitted["original_premises"],admitted["conclusion_implications"],admitted["additional_public_premises"]) == (17,14,5,0),
             "Original target same-object/full-type admission differs")
    for index,stage in enumerate(run["stages"]):
        original_stage = acceptance["exact_native_commands"][index]
        pc = stage["postcheck"]
        log = saved / "logs" / relative(stage["log"])
        admitted = acceptance["targets"][index//3]
        expected_objects = {helper.module_path(t["module"],".olean").as_posix():t["object"]["sha256"]
                            for t in acceptance["targets"][:index//3+1]}
        need({k:stage[k] for k in original_stage} == original_stage
             and stage["status"] == "passed" and stage["returncode"] == 0
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 51
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":51}
             and pc["new_object_hashes"] == expected_objects
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Saved original stage or original51/runtime postguards differ")
        if stage["stage"] == "official_replay":
            need(log.read_bytes() == b"","Original same-object replay log differs")
        else:
            need(helper.parse_axioms(log.read_text(),admitted) == admitted["endpoint_axioms"]
                 and "sorryAx" not in log.read_text(),"Original full audit axiom output differs")
    need(run["accepted_import_snapshot"] == {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph,**{t["module"]:t["source_imports"] for t in acceptance["targets"]}},
         "Original51 input snapshot or full original source graph differs")
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED_FOURTH_PRUNING_RESTORE_ONLY"
         and component["root_acceptance_commit"] == ADMISSION_COMMIT
         and component["root_acceptance"] == acceptance
         and component["selected_modules"] == ADMITTED_SCOPE_TARGETS[:2]
         and len(component["rows"]) == 2 and component["Fifth_dependency"] is False,
         "Exact selected original pair admission differs")
    for index,row in enumerate(component["rows"]):
        admitted = acceptance["targets"][index]
        name = admitted["module"]
        endpoint = admitted["endpoints"][0]
        spec = EXACT_ACCEPTED_PAIR[name]
        need(row["module"] == name and row["imports"] == admitted["source_imports"]
             and row["source"] == admitted["source"] and row["object"] == admitted["object"]
             and row["source"]["bytes"] == spec["source_bytes"] and row["source"]["sha256"] == spec["source_sha256"]
             and row["object"]["bytes"] == spec["object_bytes"] and row["object"]["sha256"] == spec["object_sha256"]
             and admitted["audit"]["sha256"] == spec["audit_sha256"],
             "Exact selected accepted source/object identity differs")
        expected_provenance = {
            "cohort":"ROOT_THREE_TARGET_ORIGINAL_SELECTED_PAIR",
            "commit":ADMISSION_COMMIT,"sha256":digest(acceptance_path),
            "receipt":component["receipt_provider"],
            "accepted_modules":3,"accepted_endpoints":3,"selected_target_index":index,
            "source_control_authorities":acceptance["source_control_authorities"],
            "original_run":original,"original_selected_custody":custody,
            "original_target":run["targets"][index],"stages":run["stages"][3*index:3*index+3],
            "full_public_type":admitted["complete_source_type"],
            "full_audit_type":admitted["complete_literal_audit_type"],
            "public_telescope":admitted["public_telescope"],
            "audit":admitted["audit"],"endpoint_axioms":admitted["endpoint_axioms"],
            "trace_sha256":None,"canonical_replay_key":None,
            "qualifications":acceptance["qualifications"]}
        need(row["original_acceptance"] == expected_provenance,
             "Selected original pair full provenance or historical qualifications differ")
        for role in ("source","audit","object"):
            provider = admitted[role]
            need(provider["kind"] == "repository_file" and provider["repository"] == "taco-jpg/p196-algorithm"
                 and provider["commit"] == custody["commit"] and provider["mode"] == "100644"
                 and provider["original_zip_mode"] == 33188 and provider["original_permission_mode"] == 420,
                 "Original full POSIX mode and separate permission mode or immutable provider differ")
        texts = {}
        for role,folder in (("source","sources"),("audit","audits")):
            path = saved / folder / (admitted["label"]+".lean.txt")
            raw = path.read_bytes(); provider = admitted[role]
            need(regular(path) and len(raw) == provider["bytes"] and digest(path) == provider["sha256"]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == provider["git_blob_sha1"],
                 "Complete saved accepted source/audit bytes differ")
            texts[role] = raw.decode("utf-8")
        marker = "theorem "+endpoint.rsplit(".",1)[1]
        need(texts["source"].count(marker) == 1 and texts["audit"].count("\nexample\n") == 1
             and texts["source"].split(marker,1)[1].split(" := by",1)[0] == admitted["complete_source_type"]
             and texts["audit"].split("\nexample",1)[1].split(" :=",1)[0] == admitted["complete_literal_audit_type"]
             and helper.imports(texts["source"]) == row["imports"] and helper.imports(texts["audit"]) == [name],
             "Full original accepted17/14/five type or source import differs")
    receipt_provider = component["receipt_provider"]
    need(receipt_provider == {"kind":"repository_file","repository":"taco-jpg/p196-algorithm",
          "commit":ADMISSION_COMMIT,"path":"research/checkpoints/f86-fourteen-fourth-pruning-fifth-original-native-acceptance-20261225/ROOT_NATIVE_ACCEPTANCE.json",
          "bytes":94096,"sha256":digest(acceptance_path),"git_blob":"a62ef905c681d33d67980dc23022aeb107843101"},
         "Exact genuine acceptance receipt transport differs")
    changed = {"purpose","accepted_roots","imports","authority","fourth_pruning_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == old_manifest["imports"]+component["rows"]
         and manifest["providers"] == old_manifest["providers"] and manifest["records"] == old_manifest["records"]
         and manifest["accepted_roots"] == [ADMITTED_SCOPE_TARGETS[1]]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k:v for k,v in manifest.items() if k not in changed} == {k:v for k,v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],"historical51_authority_unchanged":True,"current_extension":"fourth_pruning_extension_authority"}
         and manifest["fourth_pruning_extension_authority"] == component["authority"],
         "Exact53 resolver manifest or historical51 records/providers differ")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 51 and len(modules) == 53
         and graph == {**old_graph,**{r["module"]:r["imports"] for r in component["rows"]}}
         and ADMITTED_SCOPE_TARGETS[2] not in full_graph and target_graph == EXACT_TARGET_IMPORTS
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["pending_admission_inputs"],
              closure["new_modules"],closure["endpoints"],closure["native_stages"]) == (53,0,0,1,1,3)
         and closure["total_nodes"] == len(full_graph) == 54
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 90
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Minimal53-input/one-target source closure differs")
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
    visit(EXACT_TARGETS[0][0])
    need(reached == set(full_graph),"Unreachable extra accepted input")
    need(handoff["status"] == "GENUINE_ACCEPTED53_INPUT_BINDING"
         and handoff["original51_manifest_sha256"] == digest(packet/"original51/accepted_imports.json")
         and handoff["accepted53_manifest_sha256"] == digest(packet/"accepted_imports.json")
         and handoff["root_pair_acceptance_commit"] == ADMISSION_COMMIT
         and handoff["original51_records_and_providers_unchanged"] is True
         and handoff["Fifth_dependency"] is False and handoff["new_consumer_accepted"] is False
         and resolution["status"] == "EXPLICIT_FOURTH_PRUNING_NATIVE_ADMISSION_FIFTEENTH_SOURCE_ONLY"
         and resolution["current_accepted_rows"] == component["rows"]
         and resolution["current_target_modules"] == [t[0] for t in EXACT_TARGETS]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact53 handoff or explicit dependency resolution differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_current_source_boundary(packet, pins, files, targets, helper):
    bindings = read_json(packet/"SOURCE_CURRENT_BINDINGS.json")
    need(bindings["candidate_commit"] == "82be700eac045dd95701d657bbb0c2463ad88db1"
         and bindings["candidate_packet_tree"] == "1516be083e15c4417b47ff3750759c4f4156b562"
         and bindings["review_commit"] == "88779732c1e0cfe8334961c7ffa4f8dec2fcc33a"
         and bindings["review_packet_tree"] == "3a914b8486b5d7e6d1436b9b1b2e11ba7762ae46"
         and bindings["complete_candidate_files"] == 34 and bindings["complete_review_additions"] == 8
         and len(bindings["files"]) == 42 and len({r["path"] for r in bindings["files"]}) == 42
         and bindings["historical_source_metadata_unchanged"] is True,
         "Complete Fifteenth candidate and genuine source review differ")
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
    for filename,delta_file,original in (("run_gate.py","CONTROLLER_DELTA.json","original51/run_gate.py"),
                                        ("WORKFLOW.yml","WORKFLOW_DELTA.json","original51/WORKFLOW.yml")):
        delta = read_json(packet/delta_file)
        restored = (packet/filename).read_text()
        for group in reversed(delta["groups"]):
            need(restored.count(group["after"]) == group["occurrences"],"Exact inverse occurrence differs: "+filename)
            restored = restored.replace(group["after"],group["before"])
        need(restored.encode() == (packet/original).read_bytes(),"Whole actual51 inverse differs: "+filename)
    endpoint_rows = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoint_rows) == len(targets) == 1,"Exactly one current complete endpoint required")
    contract = read_json(packet/"CURRENT_ENDPOINT_CONTRACT.json")
    frozen_contract = read_json(source_root/"SOURCE_CONTRACT.json")
    old_endpoint = read_json(packet/"original51/ENDPOINTS.json")["endpoints"][0]
    need(endpoint_rows[0] == contract
         and contract["literal_support"] == old_endpoint["literal_support"]
         and contract["tuple_coordinates"] == old_endpoint["tuple_coordinates"]
         and contract["literal_type"] == frozen_contract["full_public_type"]
         and contract["audit_literal_type"] == frozen_contract["full_literal_audit_type"]
         and contract["module"] == frozen_contract["module"]
         and contract["endpoint"] == frozen_contract["endpoint"]
         and contract["additional_public_premises"] == 0 and contract["native_acceptance"] is None
         and frozen_contract["entire_parent_conclusion_retained"] is True
         and frozen_contract["no_new_universal_premise"] is True
         and frozen_contract["original_support_rows_deleted"] == 0,
         "Frozen full Fifteenth contract or retained original support changed")
    source_freeze = read_json(source_root/"EXACT_SOURCE_CLOSURE.json")
    closure = read_json(packet/"EXACT_SOURCE_CLOSURE.json")
    resolution = read_json(packet/"DEPENDENCY_ADMISSION_RESOLUTION.json")
    admission = read_json(packet/"admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json")
    old_graph = read_json(packet/"original51/EXACT_SOURCE_CLOSURE.json")["accepted_graph"]
    need(source_freeze["graph"] == closure["graph"]
         and source_freeze["accepted_graph"] == old_graph
         and {**source_freeze["accepted_graph"],**source_freeze["pending_graph"]} == closure["accepted_graph"]
         and source_freeze["target_graph"] == closure["target_graph"]
         and source_freeze["accepted_inputs"] == 51 and source_freeze["pending_inputs"] == 2
         and source_freeze["new_modules"] == source_freeze["endpoints"] == 1
         and (source_freeze["total_nodes"],source_freeze["project_edges"],source_freeze["standard_edges"]) == (54,90,5)
         and source_freeze["native_acceptance"] is None and source_freeze["new_object"] is None
         and resolution["historical_fifteenth_source_closure"] == source_freeze
         and resolution["current_source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and resolution["current_native_admission"]["commit"] == ADMISSION_COMMIT
         and resolution["current_native_admission"]["sha256"] == digest(packet/"admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json")
         and [t["module"] for t in admission["targets"][:2]] == list(source_freeze["pending_graph"])
         and resolution["Fifth_dependency"] is False,
         "Historical source-only labels or explicit current pair admission join differ")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-fourteen-four-fifteenth-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE51_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","admitted_fourth_pruning/ROOT_NATIVE_ACCEPTANCE.json",
        "FOURTH_PRUNING_ACCEPTED_COMPONENTS.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED53_HANDOFF.json",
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
         and review.get("status") == "PASS_FOURTEEN_FOUR_FIFTEENTH53_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED53_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":53},"Exact operative review/closure descriptors differ")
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
         "Exact Fifteenth source or genuine review binding differs")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and [e["module"] for e in endpoints] == [t["module"] for t in targets]
         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],
         "Exactly one complete original17/14 endpoint required")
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
             and source_review["static_verification"]["check_count"] == 963
             and source_review["static_verification"]["current_whole_files"] == 34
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
         and len(intake["modules"]) == 53, "Fifty-three original inputs were not restored")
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
                      accepted_fourth_column_count=1, accepted_fourth_pruning_count=1,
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
        record["acceptance_scope"] = "Only the one full original17/14/five FourteenFourFifteenth endpoint. Exactly53 admitted inputs, including original Fourth and Pruning, remain unchanged. Fifth is not an input. Stop at the first failed stage and preserve all actual evidence. No accepted theorem/model reexecution, canonical ledger/key or main publication."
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
