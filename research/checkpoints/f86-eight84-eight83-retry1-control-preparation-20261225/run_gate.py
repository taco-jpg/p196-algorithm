#!/usr/bin/env python3
"""Only Eight84 then Eight83; forty-six admitted inputs restored without proof execution."""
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
SCHEMA = "p196-r64-eight16-eightyfour-eightythree-native-v1"
TASK = "p196-r64-eight16-eightyfour-eightythree-native-46-2-2"
BRANCH = "research/f86-eight16-eightyfour-eightythree-retry1-native-20261225"
SCOPE = json.loads("{\"accepted_inputs\":46,\"new_modules\":2,\"new_endpoints\":2,\"native_stages\":6}")
LIMITS = json.loads("{\"memory_bytes\":8589934592,\"cpu_seconds\":1200,\"wall_seconds\":1200,\"cpus\":1,\"stack_bytes\":67108864}")
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "preseed_chain.py")
EXACT_HELPERS = json.loads("{\"runtime_helpers.py\":\"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429\",\"restore_imports.py\":\"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802\",\"consumer_runtime_hydrate.py\":\"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867\"}")
EXACT_TARGETS = json.loads("[[\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport\",\"9a7777420ce986a6fa7cb668fe0f9118e16a82f85608ad6dfbb1988856634bf0\",\"0e219c6d0bf5938801c33141928ce07db75d8c4c84ea0e70152a531667f61f87\"],[\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport\",\"795f68fac43dc2d1c471d05896e297bc860ac1f10e5b9d33201298e72b2925d6\",\"344047e61040d4ec94164ef4231a2a35145f968c27daf05f8d27a6fe99fe7404\"]]")
EXACT_ENDPOINTS = json.loads("{\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport\":\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_four\",\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport\":\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_three\"}")
EXACT_SOURCE_AUTHORITIES = json.loads("{\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport\":{\"schema\":1,\"file\":\"carry_index_review/INDEPENDENT_SOURCE_REVIEW_84.json\",\"bytes\":45048,\"sha256\":\"315ad9634314b4c3383bfd31dc3fb67a2b817e1260ae28015b9fd6d595dd6286\",\"git_blob_sha1\":\"851b76e16ff07b50b059e54a77f82421978d3f7f\",\"mode\":\"100644\",\"review_commit\":\"24f60ca9eb3affa3b7cfe92ccdcb2be0d594eb58\",\"candidate_commit\":\"6569f3cc1f37889a68fcc884a134a2e2a51cc89b\",\"packet_prefix\":\"carry_index_source\",\"source_file\":\"carry_index_source/draft/OuterElevenTenEightSixteenEightyFourSupport.lean.txt\",\"audit_file\":\"carry_index_source/draft/OuterElevenTenEightSixteenEightyFourSupport.audit.lean.txt\",\"original_binders\":17,\"original_premises\":14,\"conclusion_implications\":5,\"review_status\":\"PASS_UNCOMPILED\",\"classification\":\"OBSERVED_ERROR_REPAIR\",\"original_native_attempts\":1,\"current_native_attempts\":0,\"complete_theorem_headers\":23,\"historical_by_pattern_matches\":22},\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport\":{\"schema\":1,\"file\":\"carry_index_review/INDEPENDENT_SOURCE_REVIEW_83.json\",\"bytes\":58194,\"sha256\":\"b523c3822a3d27bb5df0fab91bbdd337857f1d217da53612aebe32dc1232914f\",\"git_blob_sha1\":\"01c22c2115e96b539f8fef515513865a4dc83a44\",\"mode\":\"100644\",\"review_commit\":\"24f60ca9eb3affa3b7cfe92ccdcb2be0d594eb58\",\"candidate_commit\":\"6569f3cc1f37889a68fcc884a134a2e2a51cc89b\",\"packet_prefix\":\"carry_index_source\",\"source_file\":\"carry_index_source/draft/OuterElevenTenEightSixteenEightyThreeSupport.lean.txt\",\"audit_file\":\"carry_index_source/draft/OuterElevenTenEightSixteenEightyThreeSupport.audit.lean.txt\",\"original_binders\":17,\"original_premises\":14,\"conclusion_implications\":5,\"review_status\":\"PASS_UNCOMPILED\",\"classification\":\"STATIC_ONLY_PREVENTIVE_REPAIR\",\"original_native_attempts\":0,\"current_native_attempts\":0,\"complete_theorem_headers\":42,\"historical_by_pattern_matches\":41}}")
EXACT_ADMITTED_MODULES = json.loads("[\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen\",\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh\",\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport\"]")
ROOT_ADMISSION = json.loads("{\"commit\":\"1ac2858c27029f8b59831ef59f09e1a9655972d9\",\"root\":\"research/checkpoints/f86-eight16-original-native-acceptance-20261225\",\"file\":\"admission/root_acceptance/ROOT_NATIVE_ACCEPTANCE.json\",\"bytes\":74647,\"sha256\":\"19594412b91f2a24fe1d376f3a0d9de90f801a24acf1bfb71737c1ced8042def\",\"git_blob_sha1\":\"178d30d46429d02bdc3529b60e0fded39596eaeb\",\"mode\":\"100644\",\"status\":\"ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT\"}")
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ORIGINAL43_PINS_SHA = "18d3d18a67e24750d1a5776e62d29f1e7658fba6975c1f66cdcc991a76a2a3fa"
ORIGINAL43_CONTROLLER_SHA = "2a3e77efb74d4c17b49978de6cbd32d01b5e8f400756a46861bee8544bc38d68"
ORIGINAL43_REVIEW_SHA = "3d6bcfcea45979242d6de179df804d869e03c98e61f5c52fb1f4e02cb9872e61"
RECOVERY_PREFIX = "admission/original_recovery/original/"
ORIGINAL_WORK = "r64-eight16-symbolic-chain-native"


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


def exact_body(packet, name, spec):
    path = packet / relative(name)
    need(regular(path), "Exact regular immutable body required: " + name)
    raw = path.read_bytes()
    git_blob = spec.get("git_blob_sha1", spec.get("git_blob"))
    need(len(raw) == spec["bytes"] and hashlib.sha256(raw).hexdigest() == spec["sha256"]
         and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == git_blob,
         "Exact immutable byte/Git identity differs: " + name)
    return raw


def validate_original_authority(packet, pins, helper, restore):
    oldroot = packet / "original43"
    need(digest(oldroot / "gate_pins.json") == ORIGINAL43_PINS_SHA
         and digest(oldroot / "run_gate.py") == ORIGINAL43_CONTROLLER_SHA
         and digest(oldroot / "INDEPENDENT_CONTROL_REVIEW.json") == ORIGINAL43_REVIEW_SHA,
         "Exact original43 active pins/code/genuine review differs")
    oldpins = read_json(oldroot / "gate_pins.json")
    oldreview = read_json(oldroot / "INDEPENDENT_CONTROL_REVIEW.json")
    need(oldpins["enabled"] is True and oldpins["new_scope"] ==
         {"accepted_inputs": 43, "new_modules": 3, "new_endpoints": 3, "native_stages": 9}
         and oldreview["schema"] == 1
         and oldreview["status"] == "PASS_EIGHT16_SYMBOLIC_CHAIN_RETRY1_43_SOURCE_CONTROL_REVIEW_INACTIVE"
         and oldreview["approved_scope"] == oldpins["new_scope"]
         and oldreview["approved_limits"] == LIMITS
         and oldreview["approved_code_sha256"] ==
             {name: oldpins["files"][name] for name in CODE if name != "preseed_chain.py"}
         and oldreview["approved_immutable_input_sha256"] ==
             {name: value for name, value in oldpins["files"].items()
              if name != "INDEPENDENT_CONTROL_REVIEW.json"}
         and oldreview["approved_workflow_sha256"] == oldpins["files"]["WORKFLOW.yml"]
         and oldreview["approved_input_handoff_sha256"] == oldpins["files"]["ACCEPTED43_HANDOFF.json"],
         "Prior genuine complete control approval is not bound exactly")
    oldnames = {name[11:] for name in pins["files"] if name.startswith("original43/")}
    need(oldnames == set(oldpins["files"]) | {"gate_pins.json"} and len(oldnames) == 1572
         and all(pins["files"]["original43/" + name] == sha for name, sha in oldpins["files"].items()),
         "Original whole1572-file packet was changed or incompletely archived")
    # Only the unchanged historical DATA authority validator is called.
    # Its preflight, main, restore, runtime and native paths are not invoked.
    old = load_helper(oldroot, "run_gate")
    handoff43, oldmanifest, oldmodules, oldgraph = old.validate_original_authority(
        oldroot, oldpins, helper, restore)
    need(len(oldmodules) == 43, "Original accepted43 authority changed")
    admission = read_json(packet / ROOT_ADMISSION["file"])
    exact_body(packet, ROOT_ADMISSION["file"], ROOT_ADMISSION)
    independent = read_json(packet / "admission/independent_data_review/INDEPENDENT_ACTUAL_DATA_REVIEW.json")
    need(digest(packet / "admission/independent_data_review/INDEPENDENT_ACTUAL_DATA_REVIEW.json") ==
             "ca388c61a49723afcdb29f2858fde5edd516625744e5295635af945bc2d80167"
         and independent["status"] == "PASS_INDEPENDENT_ORIGINAL_NINE_STAGE_DATA_REVIEW"
         and independent["verification"]["semantic_checks"] == 17375
         and independent["verification"]["authority_and_publication_checks"] == 38
         and independent["verification"]["failed_checks"] == 0,
         "Genuine independent original DATA review differs")
    need(admission["schema"] == 1
         and admission["status"] == "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"
         and admission["accepted_by"] == "root64 /root"
         and admission["accepted_modules"] == EXACT_ADMITTED_MODULES
         and admission["original_scope"] == oldpins["new_scope"]
         and admission["subsequent_accepted_input_count"] == 46
         and admission["resource_limits"] == LIMITS
         and admission["runtime"] == oldpins["runtime"] == pins["runtime"]
         and admission["original_native_controls"]["commit"] ==
             "3e1a4b790d6808f49bf295dc5a8899ac6e7c24c7"
         and admission["original_native_controls"]["operative_review"]["sha256"] == ORIGINAL43_REVIEW_SHA
         and admission["independent_root_evidence"]["semantic_checks"] == 17375
         and admission["independent_root_evidence"]["authority_checks"] == 38
         and admission["independent_root_evidence"]["failed_checks"] == 0
         and admission["independent_root_evidence"]["complete_original_objects_decoded_rehashed"] == 3
         and admission["audit_prefix_qualification"]["exception_count"] == 2
         and admission["audit_prefix_qualification"]["historical_failure_is_preserved"] is True
         and admission["new_native_executions_by_acceptance"] == admission["new_model_evaluations"] == 0
         and admission["original_compiler_binary_sha256"] is None
         and admission["original_full_std_inventory"] is None
         and admission["trace_sha256"] is None and admission["canonical_replay_key"] is None,
         "Root current native admission or original qualifications differ")
    root_checks = read_json(packet / "admission/root_acceptance/ROOT_ACTUAL_DATA_CHECKS.json")
    root_authority_checks = read_json(packet / "admission/root_acceptance/ROOT_AUTHORITY_DATA_CHECKS.json")
    need(root_checks["check_count"] == 17375 and root_checks["failed_checks"] == 0
         and len(root_checks["checks"]) == 17375
         and all(row["passed"] is True for row in root_checks["checks"])
         and len(root_authority_checks) == 38
         and all(row["passed"] is True for row in root_authority_checks),
         "Root complete DATA check bodies differ")
    run = read_json(packet / RECOVERY_PREFIX / ORIGINAL_WORK / "evidence/run.json")
    intake = read_json(packet / RECOVERY_PREFIX / ORIGINAL_WORK / "evidence/imports/intake.json")
    need(run["status"] == "passed" and run["source_commit"] ==
             "8846db7772af640235e7355e0a093a13a84d7059"
         and run["scope"] == oldpins["new_scope"] and run["pins_sha256"] == ORIGINAL43_PINS_SHA
         and run["native_processes_started"] == run["native_launch_attempts"] == 9
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False and run["runtime"] == pins["runtime"]
         and run["accepted_import_count"] == 43 and len(run["accepted_import_links"]) == 43
         and run["accepted_import_snapshot"] ==
             {helper.module_path(name, ".olean").as_posix(): row["object"]["sha256"]
              for name, row in oldmodules.items()}
         and run["original_acceptance_authority"] == oldmanifest["authority"]
         and intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 43
         and intake["manifest_sha256"] == oldpins["files"]["accepted_imports.json"],
         "Actual original43 run/intake or source/object snapshot differs")
    for row, original in zip(intake["modules"], oldmanifest["imports"]):
        need(row["module"] == original["module"] and row["original_acceptance"] == original["original_acceptance"],
             "Original accepted input identity/unknown/null fields changed")
    need([(row["module"], row["stage"]) for row in run["stages"]] ==
         [(name, stage) for name in EXACT_ADMITTED_MODULES
          for stage in ("compile", "official_replay", "imported_audit")],
         "Actual original nine-stage sequence differs")
    manifest = read_json(packet / "accepted_imports.json")
    extension = read_json(packet / "CHAIN3_INPUT_RECORDS.json")
    newrows = extension["records"]
    need(extension["root_native_admission"] == ROOT_ADMISSION
         and len(newrows) == 3 and [r["module"] for r in newrows] == EXACT_ADMITTED_MODULES
         and manifest["imports"] == oldmanifest["imports"] + newrows
         and manifest["accepted_roots"] == oldmanifest["accepted_roots"] + EXACT_ADMITTED_MODULES
         and manifest["chain3_extension_authority"]["root_native_admission"] == ROOT_ADMISSION,
         "Exact accepted43 plus three original objects differs")
    old_projection = dict(manifest)
    del old_projection["chain3_extension_authority"]
    old_projection["imports"] = old_projection["imports"][:43]
    old_projection["accepted_roots"] = oldmanifest["accepted_roots"]
    old_projection["purpose"] = oldmanifest["purpose"]
    need(old_projection == oldmanifest, "An unrelated historical manifest/authority/provider field changed")
    cumulative = {}
    for index, (row, accepted, result) in enumerate(zip(newrows, admission["targets"], run["targets"])):
        name = row["module"]
        need(name == accepted["module"] == result["module"]
             and row["imports"] == accepted["source_imports"] == run["source_graph"][name]
             and result["status"] == "passed"
             and result["trace_sha256"] is None and result["canonical_replay_key"] is None
             and result["endpoint_axioms"] == accepted["endpoint_axioms"]
             and row["original_acceptance"]["native_acceptance_authority"] == ROOT_ADMISSION
             and row["original_acceptance"]["root_accepted_target"] == accepted
             and row["original_acceptance"]["original_target"] == result
             and row["original_acceptance"]["original_trace_sha256"] is None
             and row["original_acceptance"]["original_provider_replay_key"] is None
             and row["original_acceptance"]["canonical_acceptance_key"] is None
             and row["original_acceptance"]["old_source_compilations"] ==
                 row["original_acceptance"]["old_replays"] == 0,
             "Admitted original target/type/axiom/null authority differs")
        for role in ("source", "object"):
            spec, expected = row[role], accepted[role]
            need(spec == {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
                          "commit": "f5d120363c63386ff6cb3a8e4213c277a262995e",
                          "path": expected["repository_path"], "bytes": expected["bytes"],
                          "sha256": expected["sha256"], "git_blob": expected["git_blob_sha1"],
                          "original_mode": 420},
                 "Exact admitted source/object provider descriptor differs")
            exact_body(packet, RECOVERY_PREFIX + expected["original_path"], spec)
        source = (packet / RECOVERY_PREFIX / accepted["source"]["original_path"]).read_text()
        audit = (packet / RECOVERY_PREFIX / accepted["audit"]["original_path"]).read_text()
        exact_body(packet, RECOVERY_PREFIX + accepted["audit"]["original_path"], accepted["audit"])
        marker = "theorem " + accepted["endpoint"].rsplit(".", 1)[1]
        need(source.count(marker) == 1 and audit.count("\nexample") == 1
             and marker + source.split(marker, 1)[1].split(" := by", 1)[0] == accepted["full_declaration"]
             and audit.split("\nexample", 1)[1].split(" :=", 1)[0] == accepted["full_literal_audit_type"]
             and accepted["original_binders"] == 17 and accepted["original_premises"] == 14
             and accepted["conclusion_implications"] == 5
             and helper.imports(source) == row["imports"]
             and helper.imports(audit) == [name]
             and result["source_sha256"] == row["source"]["sha256"]
             and result["audit_sha256"] == accepted["audit"]["sha256"]
             and result["object_sha256"] == row["object"]["sha256"],
             "Original admitted complete source/literal audit differs")
        cumulative[helper.module_path(name, ".olean").as_posix()] = row["object"]["sha256"]
        stages = run["stages"][index * 3:index * 3 + 3]
        need(row["original_acceptance"]["original_stage_records"] == stages,
             "Selected original stage records changed")
        for original_stage in stages:
            post = original_stage["postcheck"]
            runtime = post["runtime"]
            need(original_stage["returncode"] == 0 and original_stage["status"] == "passed"
                 and post["status"] == "passed" and post["failures"] == [] and post["mode_failures"] == []
                 and post["accepted_import_count"] == post["actual_link_count"] == 43
                 and post["restored_objects"] == {"status": "passed", "count": 43}
                 and post["new_object_hashes"] == cumulative
                 and runtime["status"] == "passed" and runtime["actual_entries"] == 5151
                 and runtime["declared_records"] == 5145 and runtime["declared_regular_files"] == 4672
                 and runtime["missing"] == runtime["extra"] == runtime["changed"] == []
                 and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] == RUNTIME_RECORD_SHA,
                 "Original cumulative object/43-input/5151-runtime guard failed")
            log = packet / RECOVERY_PREFIX / ORIGINAL_WORK / "evidence" / original_stage["log"]
            need(regular(log) and digest(log) == original_stage["log_sha256"],
                 "Exact original stage log differs")
        need(helper.parse_axioms((packet / RECOVERY_PREFIX / ORIGINAL_WORK / "evidence" /
                                  stages[2]["log"]).read_text(),
                                 {"endpoints": [accepted["endpoint"]],
                                  "audit_print_names": {accepted["endpoint"]: accepted["endpoint"]}}) ==
             accepted["endpoint_axioms"],
             "Exact original allowed axiom report differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    need(len(modules) == 46 and manifest["old_source_compilations"] == manifest["old_replays"] == 0
         and manifest["canonical_key_updates"] == 0,
         "Exact accepted46 restoration scope differs")
    saved = read_json(packet / "ACCEPTED46_HANDOFF.json")
    need(saved["scope"] == SCOPE and saved["root_native_admission"] == ROOT_ADMISSION
         and saved["accepted_graph"] == graph
         and saved["target_graph"] == {t["module"]: t["source_imports"] for t in pins["targets"]}
         and saved["accepted46_manifest"]["sha256"] == pins["files"]["accepted_imports.json"]
         and saved["extension_records"]["sha256"] == pins["files"]["CHAIN3_INPUT_RECORDS.json"],
         "Exact current input handoff differs")
    return {"original35": handoff43["original35"], "target_graph": saved["target_graph"]}, manifest, modules, graph


def validate_current_sources(packet, pins, targets, helper, graph):
    authority = read_json(packet / "SOURCE_AUTHORITIES.json")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(authority["targets"] == pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and len(endpoints) == 2
         and [(e["module"], e["endpoint"]) for e in endpoints] == list(EXACT_ENDPOINTS.items()),
         "Exact current source-review/endpoint authority differs")
    for index, (target, endpoint) in enumerate(zip(targets, endpoints)):
        spec = EXACT_SOURCE_AUTHORITIES[target["module"]]
        review = read_json(packet / spec["file"])
        exact_body(packet, spec["file"], spec)
        need(review["schema"] == 1 and review["status"] == "PASS_UNCOMPILED"
             and review["candidate"]["commit"] == spec["candidate_commit"]
             and review["module"] == target["module"] and review["endpoint"] == target["endpoints"][0]
             and review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
             and review["original_binders"] == 17 and review["original_premises"] == 14,
             "Genuine current source-review schema/type scope differs")
        need(review["conclusion_implications"] == 5
             and review["scope"] == {
                 "accepted_inputs": 46, "selected_in_current_source_packet": 2,
                 "full_endpoints_in_packet": 2, "current_graph_nodes": 48,
                 "project_edges": 84, "standard_edges": 5, "current_native_acceptance": False}
             and review["classification"] ==
                 ("OBSERVED_ERROR_REPAIR" if index == 0 else "STATIC_ONLY_PREVENTIVE_REPAIR")
             and review["original_native_attempts"] == (1 if index == 0 else 0)
             and review["current_native_attempts"] == 0
             and review["complete_theorem_header_count"] == (23 if index == 0 else 42)
             and review["historical_author_by_pattern_count"] == (22 if index == 0 else 41)
             and review["source_delta"]["exact_groups"] == 2
             and review["source_delta"]["only_inserted_change_commands"] is True
             and review["source_delta"]["full_inverse_passed"] is True
             and review["static_verification"]["check_count"] == 899
             and review["static_verification"]["failed"] == []
             and all(value == 0 for value in review["execution"].values()),
             "Exact genuine current carry-index source receipt or classification differs")
        for role in ("source", "audit"):
            path = packet / relative(target[role + "_file"])
            need(pins["files"][target[role + "_file"]] == target[role + "_sha256"]
                 and path.stat().st_size == target[role + "_bytes"]
                 and review[role]["sha256"] == target[role + "_sha256"]
                 and review[role]["bytes"] == target[role + "_bytes"]
                 and path.read_bytes() == (packet / spec[role + "_file"]).read_bytes()
                 and helper.imports(path.read_text()) == target[role + "_imports"],
                 "Current reviewed full source/audit/import bytes differ")
        need(target["audit_imports"] == [target["module"]]
             and target["endpoints"] == [EXACT_ENDPOINTS[target["module"]]]
             and target["audit_print_names"] == {target["endpoints"][0]: target["endpoints"][0]},
             "Exact one-endpoint imported audit mapping differs")
        source = (packet / target["source_file"]).read_text()
        audit = (packet / target["audit_file"]).read_text()
        marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
        need(source.count(marker) == 1 and audit.count("\nexample") == 1
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == target["endpoints"],
             "Full endpoint/audit ambiguity")
        literal = source.split(marker, 1)[1].split(" := by", 1)[0]
        audit_literal = audit.split("\nexample", 1)[1].split(" :=", 1)[0]
        need(literal == review["complete_source_type"] == endpoint["literal_type"]
             and audit_literal == review["complete_literal_audit_type"] == endpoint["audit_literal_type"]
             and endpoint["original_binders"] == 17 and endpoint["original_premises"] == 14
             and endpoint["conclusion_implications"] == 5,
             "Original full17/14/five implication contract or literal audit changed")
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    combined = dict(graph)
    combined.update({t["module"]: t["source_imports"] for t in targets})
    project = [{"from": name, "to": child} for name, children in combined.items()
               for child in children if child not in ("Std", "Init")]
    standard = [{"from": name, "to": child} for name, children in combined.items()
                for child in children if child in ("Std", "Init")]
    need(closure["accepted_inputs"] == 46 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 2 and closure["native_stages"] == 6
         and closure["ordered_targets"] == [t["module"] for t in targets]
         and closure["graph"] == combined and len(combined) == 48
         and closure["project_edges"] == project and len(project) == 84
         and closure["standard_edges"] == standard and len(standard) == 5,
         "Current46 plus ordered two-target closure differs")
    available = set(graph) | {"Std", "Init"}
    for target in targets:
        need(target["module"] not in available and set(target["source_imports"]) <= available,
             "New target order would require recompiling an accepted or future module")
        available.add(target["module"])


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [], "Disabled or changed native scope/resources")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
         "Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "CURRENT_LEASE_SNAPSHOT.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "ACCEPTED46_HANDOFF.json", "CHAIN3_INPUT_RECORDS.json", "SOURCE_AUTHORITIES.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "CACHE_CHAIN3_TRANSPORT.json", "CACHE_TRANSPORT_BINDING.json", "CACHE_PRESEED.py.txt",
        "original43/gate_pins.json", "original43/run_gate.py",
        "original43/INDEPENDENT_CONTROL_REVIEW.json",
        "admission/root_acceptance/ROOT_NATIVE_ACCEPTANCE.json",
        "admission/root_acceptance/ROOT_ACTUAL_DATA_CHECKS.json",
        "admission/root_acceptance/ROOT_AUTHORITY_DATA_CHECKS.json",
        "admission/independent_data_review/INDEPENDENT_ACTUAL_DATA_REVIEW.json",
        "admission/original_recovery/RECOVERY_REPORT.json",
    }
    required.update(row["file"] for row in EXACT_SOURCE_AUTHORITIES.values())
    need(required.issubset(files), "Missing frozen immutable authority")
    actual_files = set()
    for base, dirs, names in os.walk(packet, followlinks=False):
        for name in dirs:
            need(not (Path(base) / name).is_symlink(), "Linked packet directory")
        for name in names:
            path = Path(base) / name
            need(regular(path), "Nonregular packet file")
            actual_files.add(path.relative_to(packet).as_posix())
    need(actual_files == set(files) | {"gate_pins.json"}, "Extra or missing immutable packet file")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(re.fullmatch("[0-9a-f]{64}", expected) is not None and regular(path)
             and digest(path) == expected and stat.S_IMODE(path.stat().st_mode) == 0o644,
             "Frozen payload byte/mode differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name, value in EXACT_HELPERS.items()),
         "Previously accepted imported helpers changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_EIGHT84_EIGHT83_46_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED46_HANDOFF.json"],
         "Complete independent current controls/input/transport approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 46},
         "Operative two-field review/closure binding differs")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 1
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1
         and claim["status"] == "active" and claim["resultEventId"] is None
         and claim["updatedAt"] == 1798292488490 and claim["expiresAt"] == 1798293388490,
         "Exact genuine native task issuance/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"])
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and digest(packet / "runtime_manifest.json") == RUNTIME_SHA,
         "Original native resource/runtime inventory differs")
    targets = pins["targets"]
    need([[t["module"], t["source_sha256"], t["audit_sha256"]] for t in targets] == EXACT_TARGETS
         and len(targets) == 2, "Exact reviewed two-target source/audit order differs")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    validate_current_sources(packet, pins, targets, helper, graph)
    cache = read_json(packet / "CACHE_CHAIN3_TRANSPORT.json")
    expected_items = []
    for index, row in enumerate(manifest["imports"][43:], 43):
        for role in ("source", "object"):
            spec = row[role]
            expected_items.append({"module": row["module"], "manifest_index": index, "role": role,
                                   "provider": spec, "packet_file": RECOVERY_PREFIX +
                                   spec["path"].split("/original/", 1)[1]})
    need(cache["files"] == expected_items
         and cache["original_root_admission"] == ROOT_ADMISSION
         and cache["required_existing_original49_payloads"] ==
             [manifest["imports"][42][role]["sha256"] for role in ("source", "object")]
         and cache["final_payload_count_before_restoration"] == 8
         and cache["target_output_mode"] == 292 and cache["source_transport_mode"] == 420
         and cache["original_endpoint_actions"] == cache["old_proof_actions"] == 0,
         "Exact six saved-original preseed bindings differ")
    transport = read_json(packet / "CACHE_TRANSPORT_BINDING.json")
    original_block = (packet / "original43/WORKFLOW.yml").read_text().split(
        "          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n", 1)[1].split(
        "          P196_EIGHT49_CACHE_PRESEED\n", 1)[0]
    original_script = "".join(line[10:] + "\n" for line in original_block.splitlines())
    adapted = original_script.replace("r64-eight16-symbolic-chain-native-cache",
                                      "r64-eight16-eightyfour-eightythree-native-cache")
    adapted = adapted.replace(
        'source_relative = "current_source/reference/accepted_sources/',
        'source_relative = "original43/current_source/reference/accepted_sources/')
    adapted = adapted.replace('CARRIER_RELATIVE = "object_cache_carrier"',
                              'CARRIER_RELATIVE = "original43/object_cache_carrier"')
    need(original_script.count("r64-eight16-symbolic-chain-native-cache") == 2
         and original_script.count('source_relative = "current_source/reference/accepted_sources/') == 1
         and original_script.count('CARRIER_RELATIVE = "object_cache_carrier"') == 1
         and (packet / "CACHE_PRESEED.py.txt").read_text() == adapted
         and transport["unchanged_restorer_sha256"] == EXACT_HELPERS["restore_imports.py"]
         and transport["new_chain_preseed_sha256"] == files["preseed_chain.py"]
         and transport["original_root_admission"] == ROOT_ADMISSION,
         "Exact approved original49 transport adaptation differs")
    workflow = (packet / "WORKFLOW.yml").read_text()
    block = ("          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n" +
             "".join("          " + line + "\n" for line in adapted.splitlines()) +
             "          P196_EIGHT49_CACHE_PRESEED\n")
    command = ('          python3 "$P196_TEN_CONTINUATIONS_PACKET/preseed_chain.py" '
               '"$P196_TEN_CONTINUATIONS_PACKET" '
               '"$RUNNER_TEMP/r64-eight16-eightyfour-eightythree-native-cache"\n')
    need(workflow.count(block) == 1 and workflow.count(command) == 1
         and workflow.index(block) > workflow.index(" --check\n")
         and workflow.index(command) > workflow.index(block) + len(block) - 1
         and workflow.index(command) < workflow.index("      - name: Restore the exact previously exported runtime"),
         "Exact original-only DATA transport order differs")
    need(pins["runtime"] == read_json(packet / "original43/gate_pins.json")["runtime"],
         "Current runtime/provider authority changed")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 46, "Forty-six original inputs were not restored")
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
    added = modules["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]
    for role in ("source", "object"):
        spec = added[role]
        cached = cache_root / "payloads" / spec["sha256"]
        need(spec["kind"] == "repository_file" and regular(cached)
             and cached.stat().st_size == spec["bytes"] and digest(cached) == spec["sha256"],
             "Exact accepted49 original repository-file cache differs: " + role)
        git_hash = hashlib.sha1(b"blob " + str(spec["bytes"]).encode() + b"\0")
        with cached.open("rb") as stream:
            for block in iter(lambda: stream.read(1048576), b""):
                git_hash.update(block)
        need(git_hash.hexdigest() == spec["git_blob"], "Original accepted49 Git identity differs: " + role)
        frozen[str(cached)] = spec["sha256"]
    for name in EXACT_ADMITTED_MODULES:
        for role in ("source", "object"):
            spec = modules[name][role]
            cached = cache_root / "payloads" / spec["sha256"]
            exact_body(packet, RECOVERY_PREFIX + spec["path"].split("/original/", 1)[1], spec)
            need(regular(cached) and cached.stat().st_size == spec["bytes"]
                 and digest(cached) == spec["sha256"]
                 and stat.S_IMODE(cached.stat().st_mode) == 0o444,
                 "Accepted original chain cache bytes/mode differ: " + name + ":" + role)
            git_hash = hashlib.sha1(b"blob " + str(spec["bytes"]).encode() + b"\0")
            with cached.open("rb") as stream:
                for block in iter(lambda: stream.read(1048576), b""):
                    git_hash.update(block)
            need(git_hash.hexdigest() == spec["git_blob"],
                 "Accepted original chain cache Git identity differs")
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
                      accepted_eight49_count=1, accepted_original_chain_count=3,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(evidence_root / "intake.json"),
                      original_acceptance_authority=manifest["authority"],
                      original_chain_acceptance_authority=manifest["chain3_extension_authority"],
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
             "Exact two-module/two-endpoint/six-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the ordered Eight84 and Eight83 full-type targets; forty-six accepted inputs unchanged, including the three original admitted Eight16-chain objects. Completed first-target objects remain byte-exact through every later stage. No accepted source compilation or accepted object replay, canonical ledger/key or main publication."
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
