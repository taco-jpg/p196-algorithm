#!/usr/bin/env python3
"""One repaired Fourteen original17/14 consumer; all49 admitted inputs including original Twelve are restored without execution."""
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
SCHEMA = 'p196-r64-fourteen-plateau-repaired-native-v1'
TASK = 'p196-r64-fourteen-plateau-repaired-native-49-1-1'
BRANCH = 'research/f86-fourteen-plateau-repaired-native-20261225'
SCOPE = {"accepted_inputs":49,"new_modules":1,"new_endpoints":1,"native_stages":3}
LIMITS = {"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"cpus":1,"stack_bytes":67108864}
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original48/run_gate.py")
EXACT_HELPERS = {"runtime_helpers.py":"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429","restore_imports.py":"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802","consumer_runtime_hydrate.py":"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867"}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport","49aa918aa2a9d179fdb3278d8718ac25ce2671b2a164c18905b75ccb77dc0cf9","a9afaf20b088b68bc3b5fd28343c6acc64d53393559658206955b91319fdf3ac"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport.actual196_0001000_ten_eight_seventeen_fourteen_plateau"}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport":{"review_commit":"c840d53f89c33f012649545d4534907fc8390eb2","candidate_commit":"5a6db092725b1c316a3f1565768217edafe9816e","file":"source_repair/INDEPENDENT_SOURCE_REVIEW.json","bytes":25209,"sha256":"b25f6520c9d22c8a667f421a3b411fe71fd8fee54a9a6c32a5e0864eb912cffc","git_blob_sha1":"099a2b783db7482475d2d559ea001846f8645924","bindings_file":"source_repair/INDEPENDENT_BINDINGS.json","bindings_bytes":23164,"bindings_sha256":"4531d16ab8fb85d9ab430be8af29926555a780faa0ec9c490ea76d67bb3ec229","exact_source_scope":{"new_modules":1,"endpoints":1},"complete_source_type_field":"complete_source_type","complete_literal_audit_type_field":"complete_literal_audit_type","public_telescope_field":"public_telescope","original_binders_field":"original_binders","original_premises_field":"original_premises","conclusion_implications_field":"conclusion_implications","source_file":"source_repair/OuterElevenTenEightSeventeenFourteenPlateauSupport.lean","audit_file":"source_repair/AUDIT_OuterElevenTenEightSeventeenFourteenPlateauSupport.lean"}}
TWELVE_MODULE = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport'
TWELVE_ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport.actual196_0001000_ten_eight_seventeen_twelve_support'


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


def validate_reviewed_original48(packet, pins, helper, restore):
    """Reuse the exact admitted48 boundary; the later original aggregate failure is preserved."""
    prior = packet / "original48"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "5859da2a170f5c67ae58f43ab99edfe6d4682ca78626c1e08dd1f4904abbea53"
         and digest(prior / "run_gate.py") == "52caa57a4aaab493e4085ddc76fc23590f52c5680078dc147c2f80ec4cdc6f91"
         and prior_pins["schema"] == "p196-r64-eight17-twelve-fourteen-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs": 48, "new_modules": 2,
              "new_endpoints": 2, "native_stages": 6}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually launched accepted48 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 330321
         and digest(review_path) == "afb67727e49343759ff8141d3b5a04adcf8fdffbdc30ef3c83217f24c8fe5933"
         and review["schema"] == 1
         and review["status"] == "PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "2a352fa623b2a57c1755582ffb25c906f4586c77"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n: h for n, h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED48_HANDOFF.json"]
         and prior_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": digest(review_path)},
         "Genuine original48 independent control approval differs")
    preservation = read_json(packet / "BASELINE48_PRESERVATION.json")
    expected = {**prior_pins["files"], "gate_pins.json": digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "ab01d9af48dc7bd78ec6f6a08adb6edcaa15d8ee"
         and preservation["baseline_packet_tree"] == "c0c0d605429c50b70d093b73cffe4b26f7f9a7b3"
         and len(expected) == len(preservation["files"]) == 1969
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete1969-body original48 boundary differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original48/" + row["original_path"],
             "Historical original48 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path)
             and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] ==
                  pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"],
             "Exact historical accepted48 body differs: " + row["original_path"])
    baseline = load_helper(prior, "run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"] and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] ==
              {name: prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original48/" + name] == prior_pins["files"][name]
                 for name in baseline.CODE),
         "Archived original48 code or code approval differs")
    return baseline.validate_original_authority(prior, prior_pins, helper, restore)


def validate_original_authority(packet, pins, helper, restore):
    """Append only Root's admitted original Twelve prefix; never promote the failed aggregate."""
    old_handoff, old_manifest, old_modules, old_graph = validate_reviewed_original48(packet, pins, helper, restore)
    acceptance_path = packet / "ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "TWELVE_ACCEPTED_COMPONENT.json")
    manifest = read_json(packet / "accepted_imports.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    handoff = read_json(packet / "ACCEPTED49_HANDOFF.json")
    custody_root = packet / "selected_custody"
    prefix = "selected_originals/r64-eight17-twelve-fourteen-native/"
    run_path = custody_root / prefix / "evidence/run.json"
    run = read_json(run_path)
    name, endpoint = TWELVE_MODULE, TWELVE_ENDPOINT
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 21505
         and digest(acceptance_path) == "3c1870bae0b97d1065e13b2f16b43ab055c94184b563a8440775d3081a64e4e1"
         and acceptance["schema"] == 1
         and acceptance["status"] == "ACCEPTED_TWELVE_ORIGINAL_THREE_STAGE_PREFIX_FOURTEEN_FAILED_EXCLUDED"
         and acceptance["accepted_modules"] == acceptance["accepted_endpoints"] == 1
         and acceptance["accepted_inputs_before"] == 48
         and acceptance["branch_closure_count_after"] == 49
         and acceptance["global_union_count_claimed"] is False
         and acceptance["admitted_scope"] == {"accepted_inputs":48,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and acceptance["source_control_authorities"]["genuine_source_review"] == "8709d839d4e5f60eb2c11b9ce2f2fa2984d489b6"
         and acceptance["source_control_authorities"]["genuine_control_review"] == "23313ea1882d7d982a2d6f7aed632a5962162805"
         and acceptance["source_control_authorities"]["control_sha256"] == digest(packet / "original48/INDEPENDENT_CONTROL_REVIEW.json"),
         "Genuine Twelve-only original prefix admission differs")
    original, custody = acceptance["original_run"], acceptance["original_selected_custody"]
    need(original["head"] == "ab01d9af48dc7bd78ec6f6a08adb6edcaa15d8ee"
         and original["run"] == 51979350587 and original["job"] == 160711961057
         and original["attempt"] == 1 and original["workflow_id"] == 469392451
         and original["status"] == "failure"
         and original["scope"] == {"accepted_inputs":48,"new_modules":2,"new_endpoints":2,"native_stages":6}
         and original["native_processes_started"] == 4
         and original["old_source_compilations"] == original["old_replays"] ==
              original["version_probes"] == original["canonical_key_updates"] == 0
         and original["canonical_activation"] is False
         and original["log_attempts"] == 1 and original["artifact_attempts"] == 0
         and custody["commit"] == "3bde6312987314ae1910d8633e4a7fa13cd0b4dc"
         and custody["selected_members"] == 12 and custody["full_archive_custody"] is False
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None,
         "Original failed aggregate, selected custody or historical nulls differ")
    need(regular(run_path) and run_path.stat().st_size == 54181
         and digest(run_path) == "63a88337dcd5e8ad8423e5832d52a188228b8629be8a8f17091e5b14b471a8c9"
         and run["schema"] == "p196-r64-eight17-twelve-fourteen-native-v1-receipt"
         and run["status"] == "failed" and run["source_commit"] == original["head"]
         and run["pins_sha256"] == digest(packet / "original48/gate_pins.json")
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
         "Exact original failed run with successful Twelve prefix differs")
    need(len(acceptance["targets"]) == 1, "Ambiguous admitted Twelve target")
    admitted, actual = acceptance["targets"][0], run["targets"][0]
    need(admitted["module"] == name and admitted["endpoints"] == [endpoint]
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == admitted["source_sha256"] ==
              "0c3798641468e081403c4ee43014211fd14f81030c6d79fbbeff0e8a62224dad"
         and actual["audit_sha256"] == admitted["audit_sha256"] ==
              "2c309d55501abb2c4d14d5605186ce442f634aa8a019296ad45ab00fcb120bca"
         and actual["object_sha256"] == admitted["object"]["sha256"] ==
              "c47a336a3830adea8467aa8e8289b799528b65226e0f6f0389e329176115f2e8"
         and actual["trace_sha256"] is admitted["trace_sha256"] is None
         and actual["canonical_replay_key"] is admitted["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == admitted["endpoint_axioms"] == {endpoint:axioms}
         and [(s["module"],s["stage"]) for s in run["stages"][:3]] ==
              [(name,s) for s in ("compile","official_replay","imported_audit")],
         "Original admitted Twelve same-object/full-audit prefix differs")
    failed = run["stages"][3]
    need(failed["module"] == EXACT_TARGETS[0][0] and failed["stage"] == "compile"
         and failed["status"] == "failed" and failed["returncode"] == 1
         and acceptance["excluded_target"]["module"] == failed["module"]
         and acceptance["excluded_target"]["status"] == "FAILED_COMPILE_NOT_ACCEPTED"
         and acceptance["excluded_target"]["repair_not_native_accepted"] is True
         and acceptance["excluded_target"]["repair_candidate"] == "5a6db092725b1c316a3f1565768217edafe9816e",
         "The original Fourteen failure was relabeled or credited")
    for index, stage in enumerate(run["stages"]):
        original_stage = acceptance["exact_native_commands"][index]
        pc = stage["postcheck"]
        log = custody_root / prefix / "evidence" / relative(stage["log"])
        need({k:stage[k] for k in original_stage} == original_stage
             and stage["status"] == ("passed" if index < 3 else "failed")
             and stage["returncode"] == (0 if index < 3 else 1)
             and regular(log) and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed"
             and pc["accepted_import_count"] == pc["actual_link_count"] == 48
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":48}
             and pc["new_object_hashes"] ==
                  {helper.module_path(name,".olean").as_posix():admitted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] ==
                  pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original exact stage, accepted48 or runtime preservation differs")
        if index < 3:
            if stage["stage"] == "official_replay":
                need(log.read_bytes() == b"", "Original same-object replay log differs")
            else:
                need(helper.parse_axioms(log.read_text(),admitted) == {endpoint:axioms}
                     and "sorryAx" not in log.read_text(), "Original Twelve full axiom output differs")
    need(run["accepted_import_snapshot"] ==
              {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph,name:admitted["source_imports"],EXACT_TARGETS[0][0]:[name]},
         "Original exact48 object/source boundary differs")
    row = component["row"]
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED_TWELVE_PREFIX_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and component["root_acceptance_commit"] == "a2c6ef2e9834e1642b38eaff7c35e7c6f25ef772"
         and row["module"] == name and row["imports"] == admitted["source_imports"]
         and row["original_acceptance"]["commit"] == component["root_acceptance_commit"]
         and row["original_acceptance"]["sha256"] == digest(acceptance_path)
         and row["original_acceptance"]["source_control_authorities"] == acceptance["source_control_authorities"]
         and row["original_acceptance"]["original_run"] == original
         and row["original_acceptance"]["original_selected_custody"] == custody
         and row["original_acceptance"]["original_target"] == actual
         and row["original_acceptance"]["stages"] == run["stages"][:3]
         and row["original_acceptance"]["excluded_target"] == acceptance["excluded_target"]
         and row["original_acceptance"]["qualifications"] == acceptance["qualifications"]
         and row["original_acceptance"]["trace_sha256"] is None
         and row["original_acceptance"]["canonical_replay_key"] is None,
         "Exact admitted Twelve row and original failure qualifications differ")
    saved = read_json(custody_root / "ORIGINAL_PROJECTION_BINDINGS.json")
    relative_paths = {"source":"lean/"+helper.module_path(name,".lean").as_posix(),
                      "audit":"lean/Audits/"+name.split(".")[-1]+".lean",
                      "object":"objects/"+helper.module_path(name,".olean").as_posix()}
    texts = {}
    for role, rel in relative_paths.items():
        path = custody_root / prefix / rel
        raw = path.read_bytes()
        pin = saved["r64-eight17-twelve-fourteen-native/"+rel]
        need(regular(path) and len(raw) == pin["bytes"] and digest(path) == pin["sha256"]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == pin["git_blob_sha1"]
             and pin["original_zip_mode"] == 420 and pin["mode"] == "100644",
             "Retained complete original Twelve bytes/modes differ: "+role)
        if role in ("source","object"):
            need(row[role] == {"kind":"repository_file","repository":"taco-jpg/p196-algorithm",
                 "commit":custody["commit"],"path":custody["root"]+"/selected_originals/r64-eight17-twelve-fourteen-native/"+rel,
                 "bytes":pin["bytes"],"sha256":pin["sha256"],"git_blob":pin["git_blob_sha1"],"original_mode":420},
                 "Exact saved original Twelve Git provider differs")
        else:
            need(row["original_acceptance"]["audit"]["sha256"] == pin["sha256"],"Admitted audit provider differs")
        if role != "object":
            texts[role] = raw.decode("utf-8")
    marker = "theorem "+endpoint.rsplit(".",1)[1]
    need(texts["source"].count(marker) == 1 and texts["audit"].count("\nexample\n") == 1
         and texts["source"].split(marker,1)[1].split(" := by",1)[0] == admitted["full_public_type"]
         and texts["audit"].split("\nexample",1)[1].split(" :=",1)[0] == admitted["full_audit_type"]
         and row["original_acceptance"]["full_public_type"] == admitted["full_public_type"]
         and row["original_acceptance"]["full_audit_type"] == admitted["full_audit_type"]
         and helper.imports(texts["source"]) == row["imports"] and helper.imports(texts["audit"]) == [name],
         "Complete admitted Twelve original17/14/five source/audit types differ")
    changed = {"purpose","accepted_roots","imports","authority","twelve_extension_authority"}
    need(manifest["schema"] == old_manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == old_manifest["imports"]+[row]
         and manifest["providers"] == old_manifest["providers"] and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and {k:v for k,v in manifest.items() if k not in changed} == {k:v for k,v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],"historical48_authority_unchanged":True,"current_extension":"twelve_extension_authority"}
         and manifest["twelve_extension_authority"] == component["authority"],
         "Exact49 resolver manifest or original48 authority differs")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 48 and len(modules) == 49
         and graph == {**old_graph,name:row["imports"]}
         and target_graph == {EXACT_TARGETS[0][0]:[name]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["pending_admission_inputs"],
              closure["new_modules"],closure["endpoints"],closure["native_stages"]) == (49,0,0,1,1,3)
         and closure["total_nodes"] == len(full_graph) == 50
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 86
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact49-input/one-target source closure differs")
    reached, active = set(), set()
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
    need(reached == set(full_graph),"Unreachable extra input")
    need(handoff["status"] == "GENUINE_ACCEPTED49_INPUT_BINDING"
         and handoff["original48_manifest_sha256"] == digest(packet / "original48/accepted_imports.json")
         and handoff["accepted49_manifest_sha256"] == digest(packet / "accepted_imports.json")
         and handoff["root_twelve_acceptance_commit"] == component["root_acceptance_commit"]
         and handoff["original48_records_and_providers_unchanged"] is True and handoff["new_consumers_accepted"] is False
         and resolution["status"] == "EXPLICIT_TWELVE_PREFIX_ADMISSION_FOURTEEN_REPAIR_STILL_UNCOMPILED"
         and resolution["current_accepted_row"] == row
         and resolution["current_target_modules"] == [EXACT_TARGETS[0][0]]
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["native_acceptance_of_new_targets"] is None,
         "Exact49 input/dependency-resolution handoff differs")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_repaired_fourteen_boundary(packet, pins, files, targets, helper):
    bindings = read_json(packet / "SOURCE_REPAIR_BINDINGS.json")
    need(bindings["commit"] == "c840d53f89c33f012649545d4534907fc8390eb2"
         and bindings["packet_tree"] == "41f648dbefd11f9579932c0820cf3a0f2619a1cc"
         and len(bindings["files"]) == 24 and len({r["path"] for r in bindings["files"]}) == 24
         and bindings["historical_source_metadata_unchanged"] is True,
         "Complete current repair/source-review body map differs")
    source_root = packet / "source_repair"
    need({p.relative_to(source_root).as_posix() for p in source_root.rglob("*") if p.is_file()} ==
              {r["path"] for r in bindings["files"]},
         "Current reviewed source subtree contains extra or missing files")
    for spec in bindings["files"]:
        need(spec["current_path"] == "source_repair/"+spec["path"],"Current source path differs")
        path = packet / relative(spec["current_path"])
        raw = path.read_bytes()
        need(regular(path) and spec["mode"] == "100644" and len(raw) == spec["bytes"]
             and digest(path) == spec["sha256"] == files[spec["current_path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == spec["git_blob_sha1"],
             "Complete genuine source/review body differs: "+spec["path"])
    for filename, delta_file, original in (("run_gate.py","CONTROLLER_DELTA.json","original48/run_gate.py"),
                                          ("WORKFLOW.yml","WORKFLOW_DELTA.json","original48/WORKFLOW.yml")):
        delta = read_json(packet / delta_file)
        restored = (packet / filename).read_text()
        for group in reversed(delta["groups"]):
            need(restored.count(group["after"]) == group["occurrences"],"Exact inverse occurrence differs: "+filename)
            restored = restored.replace(group["after"],group["before"])
        need(restored.encode() == (packet / original).read_bytes(),"Whole original48 inverse differs: "+filename)
    target = targets[0]
    source = (packet / target["source_file"]).read_text()
    audit = (packet / target["audit_file"]).read_text()
    old_source = (source_root / "ORIGINAL_FAILED_SOURCE.lean").read_text()
    provenance = read_json(source_root / "REPAIR_PROVENANCE.json")
    source_review = read_json(source_root / "INDEPENDENT_SOURCE_REVIEW.json")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    old_endpoints = read_json(source_root / "ENDPOINTS.json")
    current_endpoints = read_json(packet / "ENDPOINTS.json")
    need(provenance["repair"]["old"] == "(hl : l ≤ 1)"
         and provenance["repair"]["new"] == "(_hl : l ≤ 1)"
         and source.count(provenance["repair"]["new"]) == 1
         and source.replace(provenance["repair"]["new"],provenance["repair"]["old"],1) == old_source
         and len(source.encode()) == len(old_source.encode())+1
         and provenance["repair"]["source"]["sha256"] == target["source_sha256"]
         and provenance["original"]["audit"]["sha256"] == target["audit_sha256"]
         and (packet / "ROOT_NATIVE_ACCEPTANCE.json").read_bytes() ==
              (source_root / "CURRENT_TWELVE_NATIVE_ADMISSION.json").read_bytes()
         and source_review["current_dependency_admission"]["commit"] ==
              "a2c6ef2e9834e1642b38eaff7c35e7c6f25ef772"
         and source_review["current_dependency_admission"]["sha256"] == files["ROOT_NATIVE_ACCEPTANCE.json"],
         "Exact one-byte private binder repair or genuine dependency resolution differs")
    need(resolution["historical_repair_provenance"] == provenance
         and resolution["historical_source_review_qualifications"] == source_review["metadata_qualifications"]
         and bindings["qualifications"] == source_review["metadata_qualifications"]
         and resolution["current_endpoint_hash_rebinding"]["before"] == old_endpoints["endpoints"][0]
         and resolution["current_endpoint_hash_rebinding"]["after"] == current_endpoints["endpoints"][0]
         and resolution["current_endpoint_hash_rebinding"]["changed_fields"] == ["source_sha256"]
         and resolution["current_endpoint_hash_rebinding"]["all_complete_types_unchanged"] is True
         and current_endpoints == {**old_endpoints,"endpoints":[{**old_endpoints["endpoints"][0],
              "source_sha256":target["source_sha256"]}]}
         and resolution["current_source_review"] == EXACT_SOURCE_AUTHORITIES[target["module"]],
         "Historical endpoint hash or original metadata was silently rewritten")
    original_graph = read_json(source_root / "ORIGINAL_EXACT_SOURCE_CLOSURE.json")["graph"]
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(original_graph == closure["graph"]
         and closure["graph"] == read_json(packet / "original48/EXACT_SOURCE_CLOSURE.json")["graph"],
         "Original50-node source/import graph changed")


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [],"Disabled or changed native scope/resources")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE_CONTRACT.json","BASELINE48_PRESERVATION.json",
        "SOURCE_REPAIR_BINDINGS.json","ORIGINAL_SELECTED_CUSTODY_BINDINGS.json","ROOT_NATIVE_ACCEPTANCE.json",
        "TWELVE_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED49_HANDOFF.json",
        "CONTROLLER_DELTA.json","WORKFLOW_DELTA.json","CONFIG_DELTA.json",
        "source_repair/INDEPENDENT_SOURCE_REVIEW.json","source_repair/INDEPENDENT_BINDINGS.json"}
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
         and review.get("status") == "PASS_FOURTEEN_REPAIRED49_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED49_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":49},"Exact operative review/closure descriptors differ")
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
         "Exact repaired Fourteen source or genuine review bindings differ")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and endpoints[0]["module"] == targets[0]["module"]
         and endpoints[0]["endpoint"] == EXACT_ENDPOINTS[targets[0]["module"]],
         "Exactly one complete original17/14 endpoint required")
    for target, endpoint in zip(targets,endpoints):
        name = target["module"]
        need(target["endpoints"] == [EXACT_ENDPOINTS[name]]
             and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_ENDPOINTS[name]}
             and target["audit_imports"] == [name] and target["source_imports"] == [TWELVE_MODULE],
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
             "Genuine current c840 source review or full-type schema differs")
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
             and len(endpoint["literal_support"]) == 12 and endpoint["retained_full_previous_conclusions"] is True
             and endpoint["native_acceptance"] is None
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source_text) == [short]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == target["endpoints"],
             "Literal source/audit expansion, full original scope or axiom-print target differs")
    validate_repaired_fourteen_boundary(packet,pins,files,targets,helper)
    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)
    need(targets[0]["module"] not in modules and set(targets[0]["source_imports"]).issubset(modules)
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and {t["module"]:t["source_imports"] for t in targets} == handoff["target_graph"],
         "Current sole target imports an unavailable object or runtime changed")
    return helper,restore,targets,handoff,manifest,modules,graph,frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 49, "Forty-nine original inputs were not restored")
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
        record["acceptance_scope"] = "Only repaired Fourteen full original17/14/five endpoint. Exactly49 admitted inputs, including the accepted original Twelve prefix object, remain unchanged. The old aggregate failure is retained. No accepted theorem/model reexecution, canonical ledger/key or main publication."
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
