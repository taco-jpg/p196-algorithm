#!/usr/bin/env python3
"""Only repaired Eight83; forty-seven admitted inputs restored without proof execution."""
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
SCHEMA = "p196-r64-eight16-eighty-three-repaired-native-v1"
TASK = "p196-r64-eight16-eighty-three-repaired-native-47-1-1"
BRANCH = "research/f86-eight16-eighty-three-repaired-native-20261225"
SCOPE = json.loads("{\"accepted_inputs\":47,\"new_modules\":1,\"new_endpoints\":1,\"native_stages\":3}")
LIMITS = json.loads("{\"memory_bytes\":8589934592,\"cpu_seconds\":1200,\"wall_seconds\":1200,\"cpus\":1,\"stack_bytes\":67108864}")
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "preseed_admitted.py")
EXACT_HELPERS = json.loads("{\"runtime_helpers.py\":\"9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429\",\"restore_imports.py\":\"0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802\",\"consumer_runtime_hydrate.py\":\"801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867\"}")
EXACT_TARGETS = json.loads("[[\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport\",\"7d57fe396b5573669994309d37134c4d38925e7bd99c668c0cc7fc1687b66b09\",\"344047e61040d4ec94164ef4231a2a35145f968c27daf05f8d27a6fe99fe7404\"]]")
EXACT_ENDPOINTS = json.loads("{\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport\":\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_three\"}")
EXACT_SOURCE_AUTHORITIES = json.loads("{\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyThreeSupport\":{\"schema\":1,\"file\":\"current_source/INDEPENDENT_SOURCE_REVIEW.json\",\"bytes\":62357,\"sha256\":\"b9b3a5098c4ddec3683d593b34944a9b35899d463cd274f57a829054575699db\",\"git_blob_sha1\":\"47fa0ee2cf6ab5fb9a89bce093cb6d09d421532b\",\"mode\":\"100644\",\"review_commit\":\"e349c72d2192719debe4c3b9a3f46ed4b138c2c8\",\"candidate_commit\":\"48f2ec321c9142a834fde2931e430a7c83e441a4\",\"packet_prefix\":\"current_source\",\"source_file\":\"current_source/draft/OuterElevenTenEightSixteenEightyThreeSupport.lean.txt\",\"audit_file\":\"current_source/draft/FullTypeAudit.lean.txt\",\"review_status\":\"PASS_UNCOMPILED\",\"classification\":\"ACTUAL_ERROR_FIVE_SITE_QUOTIENT_AND_INDEX_REPAIR\",\"original_binders\":17,\"original_premises\":14,\"conclusion_implications\":5}}")
EXACT_ADMITTED_MODULES = json.loads("[\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen\",\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh\",\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport\",\"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport\"]")
ROOT_ADMISSIONS = json.loads("{\"chain3\":{\"commit\":\"1ac2858c27029f8b59831ef59f09e1a9655972d9\",\"root\":\"research/checkpoints/f86-eight16-original-native-acceptance-20261225\",\"file\":\"original46/admission/root_acceptance/ROOT_NATIVE_ACCEPTANCE.json\",\"bytes\":74647,\"sha256\":\"19594412b91f2a24fe1d376f3a0d9de90f801a24acf1bfb71737c1ced8042def\",\"git_blob_sha1\":\"178d30d46429d02bdc3529b60e0fded39596eaeb\",\"mode\":\"100644\",\"status\":\"ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT\"},\"eight84\":{\"commit\":\"7cf853c8e64e5484bd100022f5fd4e2e7d37730c\",\"root\":\"research/checkpoints/f86-eight84-original-prefix-native-acceptance-20261225\",\"file\":\"accepted_eight84/ROOT_NATIVE_ACCEPTANCE.json\",\"bytes\":40275,\"sha256\":\"8078a6943114aec7d4e41de0b709bfbc643f24ce20673f16775d39c7346425c6\",\"git_blob_sha1\":\"58596cb163fd938507d1d3359a03d94576255ec3\",\"mode\":\"100644\",\"status\":\"ACCEPTED_ORIGINAL_PREFIX_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT\"}}")
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"
ORIGINAL46_COMMIT = "c91b2bf174768b4fe5cf09909d94503f256c9f6c"
ORIGINAL46_PINS_SHA = "fe5b995c26f6437db5a260043fd20accfb5564d4e6fe23c264bceb90e8b83bce"
ORIGINAL46_CONTROLLER_SHA = "eab473e1a08f7c13c26d5e4ed93010b85151cecd4d9d9663960358b6f80b48c8"
ORIGINAL46_REVIEW_SHA = "9e415345b0ff2bd7ec80c5d09a4f0809baa73a4be2afaafd37d0301d21431699"
EIGHT84_MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFourSupport"
ORIGINAL84_CUSTODY_ROOT = "research/checkpoints/f86-eight84-eight83-retry1-original-byte-custody-20261225"
ORIGINAL84_WORK = "r64-eight16-eightyfour-eightythree-native"
ORIGINAL84_RUN_FILE = "original84/selected_originals/r64-eight16-eightyfour-eightythree-native/evidence/run.json"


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


def saved_original_path(spec):
    if spec["commit"] == "f5d120363c63386ff6cb3a8e4213c277a262995e":
        need("/original/" in spec["path"], "Original chain path marker missing")
        return "original46/admission/original_recovery/original/" + spec["path"].split("/original/", 1)[1]
    need(spec["commit"] == "dc35b894cbbb99870949752c55fdc5855e2e2752"
         and "/selected_originals/" in spec["path"], "Unapproved saved-original provider")
    return "original84/selected_originals/" + spec["path"].split("/selected_originals/", 1)[1]


def validate_original_authority(packet, pins, helper, restore):
    baseline = packet / "original46"
    need(digest(baseline / "gate_pins.json") == ORIGINAL46_PINS_SHA
         and digest(baseline / "run_gate.py") == ORIGINAL46_CONTROLLER_SHA
         and digest(baseline / "INDEPENDENT_CONTROL_REVIEW.json") == ORIGINAL46_REVIEW_SHA,
         "Exact original46 controls or genuine root approval changed")
    old_pins = read_json(baseline / "gate_pins.json")
    old_review = read_json(baseline / "INDEPENDENT_CONTROL_REVIEW.json")
    old_code = load_helper(baseline, "run_gate")
    need(old_review["schema"] == 1
         and old_review["status"] == "PASS_EIGHT84_EIGHT83_46_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == old_pins["new_scope"] ==
             {"accepted_inputs": 46, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
         and old_review["approved_limits"] == old_pins["limits"] == LIMITS
         and old_review["approved_code_sha256"] ==
             {name: old_pins["files"][name] for name in old_code.CODE}
         and old_review["approved_immutable_input_sha256"] ==
             {name: value for name, value in old_pins["files"].items()
              if name != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_pins["control_review"] ==
             {"file": "INDEPENDENT_CONTROL_REVIEW.json", "sha256": ORIGINAL46_REVIEW_SHA},
         "Genuine historical original46 control approval differs")
    old_names = set()
    for base, dirs, names in os.walk(baseline, followlinks=False):
        for name in dirs:
            need(not (Path(base) / name).is_symlink(), "Linked original46 directory")
        for name in names:
            path = Path(base) / name
            need(regular(path), "Nonregular original46 file")
            old_names.add(path.relative_to(baseline).as_posix())
    need(len(old_names) == 1928
         and old_names == set(old_pins["files"]) | {"gate_pins.json"},
         "Original46 complete historical inventory differs")
    for name, expected in old_pins["files"].items():
        path = baseline / relative(name)
        need(digest(path) == expected and stat.S_IMODE(path.stat().st_mode) == 0o644,
             "Original46 historical body/mode differs: " + name)
    # Only the DATA authority validator is reused; no old main/preflight/native.
    old_handoff, old_manifest, old_modules, old_graph = old_code.validate_original_authority(
        baseline, old_pins, helper, restore)
    need(len(old_modules) == 46, "Original46 accepted authority did not close")

    admission_spec = ROOT_ADMISSIONS["eight84"]
    exact_body(packet, admission_spec["file"], admission_spec)
    admission = read_json(packet / admission_spec["file"])
    need(admission["schema"] == 1
         and admission["status"] == "ACCEPTED_ORIGINAL_PREFIX_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"
         and admission["accepted_modules"] == [EIGHT84_MODULE]
         and admission["excluded_modules"] == [EXACT_TARGETS[0][0]]
         and admission["subsequent_accepted_input_count"] == 47
         and admission["scope"] ==
             {"accepted_inputs": 46, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and admission["original"]["head"] == ORIGINAL46_COMMIT
         and admission["original"]["run_id"] == 51963505492
         and admission["original"]["job_id"] == 160661911836
         and admission["original"]["attempt"] == 1
         and admission["original"]["aggregate_status"] == "failure"
         and admission["original"]["actual_native_processes"] == 4
         and admission["original"]["accepted_native_processes"] == 3
         and admission["original"]["artifact_calls_spent"] == 0
         and admission["original"]["full_archive_custody"] is False
         and admission["trace_sha256"] is None and admission["canonical_replay_key"] is None,
         "Scoped original84 admission or historical failure differs")
    record = read_json(packet / "EIGHT84_INPUT_RECORD.json")
    need(record["module"] == EIGHT84_MODULE
         and record["imports"] == admission["source"]["imports"]
         and record["original_acceptance"]["root_admission"] == {
             key: admission_spec[key] for key in
             ("commit", "file", "bytes", "sha256", "git_blob_sha1", "mode")},
         "Accepted84 input record authority differs")
    custody = read_json(packet / "original84/PROJECTION_CUSTODY.json")
    need(custody["original_head"] == ORIGINAL46_COMMIT
         and custody["run"] == 51963505492 and custody["job"] == 160661911836
         and custody["attempt"] == 1
         and custody["original_endpoint_counters"] == {"job_log": 1, "artifact": 0}
         and custody["original_inner_archive_custody"] is False
         and custody["projection_checks"] == 304 and custody["failed_checks"] == 0,
         "Selected original84 byte custody differs")
    selected = {row["path"]: row for row in custody["whole_selected_bindings"]}
    for role, source_key in (("source", "selected_path"), ("object", "path")):
        spec = record[role]
        original = admission[role]
        original_path = original[source_key]
        expected = {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
                    "commit": "dc35b894cbbb99870949752c55fdc5855e2e2752",
                    "path": ORIGINAL84_CUSTODY_ROOT + "/selected_originals/" + original_path,
                    "bytes": original["bytes"], "sha256": original["sha256"],
                    "git_blob": original["git_blob_sha1"],
                    "original_mode": selected[original_path]["original_zip_mode"]}
        need(spec == expected and expected["original_mode"] == 420,
             "Original84 source/object provider or mode differs")
        exact_body(packet, saved_original_path(spec), spec)
    source = (packet / saved_original_path(record["source"])).read_text()
    audit_path = "original84/selected_originals/" + admission["audit"]["selected_path"]
    exact_body(packet, audit_path, admission["audit"])
    audit = (packet / audit_path).read_text()
    endpoint = admission["endpoint"]
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    need(helper.imports(source) == record["imports"] and helper.imports(audit) == [EIGHT84_MODULE]
         and admission["original_binders"] == 17 and admission["original_premises"] == 14
         and admission["conclusion_implications"] == 5
         and source.count(marker) == 1 and audit.count("\nexample") == 1
         and source.split(marker, 1)[1].split(" := by", 1)[0] == admission["full_type"]
         and audit.split("\nexample", 1)[1].split(" :=", 1)[0] == admission["full_literal_type"]
         and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == [endpoint],
         "Original84 complete compiled literal types or imports differ")
    run = read_json(packet / ORIGINAL84_RUN_FILE)
    need(run["source_commit"] == ORIGINAL46_COMMIT and run["status"] == "failed"
         and run["scope"] == old_pins["new_scope"] and run["native_processes_started"] == 4
         and len(run["targets"]) == 1 and len(run["stages"]) == 4
         and run["targets"][0] == record["original_acceptance"]["original_target"]
         and run["targets"][0]["module"] == EIGHT84_MODULE
         and run["targets"][0]["status"] == "passed"
         and run["targets"][0]["source_sha256"] == record["source"]["sha256"]
         and run["targets"][0]["audit_sha256"] == admission["audit"]["sha256"]
         and run["targets"][0]["object_sha256"] == record["object"]["sha256"]
         and run["targets"][0]["trace_sha256"] is None
         and run["targets"][0]["canonical_replay_key"] is None
         and run["stages"][:3] == admission["stages"] ==
             record["original_acceptance"]["original_stage_records"]
         and [row["stage"] for row in run["stages"][:3]] ==
             ["compile", "official_replay", "imported_audit"]
         and all(row["status"] == "passed" and row["returncode"] == 0
                 and row["module"] == EIGHT84_MODULE for row in run["stages"][:3])
         and run["stages"][3] == admission["rejected_continuation"]["stage"]
         and run["stages"][3]["module"] == EXACT_TARGETS[0][0]
         and run["stages"][3]["stage"] == "compile" and run["stages"][3]["returncode"] == 1,
         "Original84 three-stage success or failed83 continuation differs")
    need(run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False and run["version_probes"] == 0
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None and run["runtime"] == old_pins["runtime"],
         "Original old-proof/runtime/unknown authority differs")
    expected_objects = {helper.module_path(EIGHT84_MODULE, ".olean").as_posix():
                        record["object"]["sha256"]}
    for stage in run["stages"]:
        check = stage["postcheck"]
        need(check["status"] == "passed" and check["accepted_import_count"] == 46
             and check["actual_link_count"] == 46 and check["failures"] == []
             and check["restored_objects"] == {"status": "passed", "count": 46}
             and check["mode_failures"] == [] and check["new_object_hashes"] == expected_objects,
             "Original46 or successful84 preservation failed at a later stage")
        runtime = check["runtime"]
        need(runtime["status"] == "passed" and runtime["actual_entries"] == 5151
             and runtime["declared_records"] == 5145 and runtime["declared_regular_files"] == 4672
             and runtime["manifest_sha256"] == RUNTIME_SHA
             and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and runtime["missing"] == runtime["extra"] == runtime["changed"] == [],
             "Original complete runtime guard differs")
        log = packet / "original84/selected_originals" / ORIGINAL84_WORK / "evidence" / stage["log"]
        need(regular(log) and digest(log) == stage["log_sha256"], "Original exact stage log differs")
    need(run["targets"][0]["endpoint_axioms"] == {endpoint: admission["axioms"]}
         and set(admission["axioms"]) <= set(helper.ALLOWED_AXIOMS)
         and "sorryAx" not in admission["axioms"], "Original84 endpoint axiom acceptance differs")
    manifest = read_json(packet / "accepted_imports.json")
    expected = dict(old_manifest)
    expected["purpose"] = "Exact accepted46 plus the independently admitted original Eight84 source/object pair; restoration only for the single repaired Eight83 target. Invocation is disabled in gate_pins."
    expected["accepted_roots"] = old_manifest["accepted_roots"] + [EIGHT84_MODULE]
    expected["imports"] = old_manifest["imports"] + [record]
    expected["eight84_extension_authority"] = read_json(packet / "EIGHT84_EXTENSION_AUTHORITY.json")
    need(manifest == expected and len(manifest["imports"]) == 47
         and manifest["imports"][:46] == old_manifest["imports"]
         and manifest["old_source_compilations"] == manifest["old_replays"] == 0,
         "Exact old46 plus one admitted original84 boundary differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    need(len(modules) == 47 and graph == {**old_graph, EIGHT84_MODULE: record["imports"]},
         "Closed accepted47 graph differs")
    saved = read_json(packet / "ACCEPTED47_HANDOFF.json")
    need(saved["scope"] == SCOPE and saved["accepted_graph"] == graph
         and saved["target_graph"] == {EXACT_TARGETS[0][0]: [EIGHT84_MODULE]}
         and saved["accepted47_manifest"]["sha256"] == pins["files"]["accepted_imports.json"]
         and saved["extension_record"]["sha256"] == pins["files"]["EIGHT84_INPUT_RECORD.json"]
         and saved["root_native_admissions"] == ROOT_ADMISSIONS,
         "Exact current47 handoff differs")
    return {"original35": old_handoff["original35"], "target_graph": saved["target_graph"]}, manifest, modules, graph


def validate_current_sources(packet, pins, targets, helper, graph):
    authority = read_json(packet / "SOURCE_AUTHORITIES.json")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(authority["targets"] == pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and len(endpoints) == 1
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
                 "source_freeze_accepted_inputs": 46, "source_freeze_pending_dependencies": 1,
                 "current_separately_admitted_inputs": 47, "current_pending_dependencies": 0,
                 "new_modules": 1, "endpoints": 1, "nodes": 48,
                 "project_edges": 84, "standard_edges": 5, "current_native_acceptance": False}
             and review["classification"] == "ACTUAL_ERROR_FIVE_SITE_QUOTIENT_AND_INDEX_REPAIR"
             and review["original_native_attempts"] == 1 and review["current_native_attempts"] == 0
             and review["complete_theorem_header_count"] == 42
             and review["complete_declaration_header_count"] == 43
             and review["source_delta"]["groups"] == 5
             and review["source_delta"]["exact_forward"] is True
             and review["source_delta"]["exact_inverse"] is True
             and review["static_verification"]["check_count"] == 1111
             and review["static_verification"]["failed_count"] == 0
             and all(value == 0 for value in review["execution"].values()),
             "Exact genuine current five-site source receipt or classification differs")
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
    need(closure["accepted_inputs"] == 47 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["native_stages"] == 3
         and closure["ordered_targets"] == [t["module"] for t in targets]
         and closure["graph"] == combined and len(combined) == 48
         and closure["project_edges"] == project and len(project) == 84
         and closure["standard_edges"] == standard and len(standard) == 5,
         "Current47 plus single repaired target closure differs")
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
        "ACCEPTED47_HANDOFF.json", "EIGHT84_INPUT_RECORD.json", "EIGHT84_EXTENSION_AUTHORITY.json",
        "SOURCE_AUTHORITIES.json", "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json", "CACHE_ADMITTED_TRANSPORT.json",
        "CACHE_TRANSPORT_BINDING.json", "CACHE_PRESEED.py.txt",
        "original46/gate_pins.json", "original46/run_gate.py",
        "original46/INDEPENDENT_CONTROL_REVIEW.json",
        "accepted_eight84/ROOT_NATIVE_ACCEPTANCE.json", "original84/PROJECTION_CUSTODY.json",
        ORIGINAL84_RUN_FILE,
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
         and review.get("status") == "PASS_EIGHT83_REPAIRED47_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED47_HANDOFF.json"],
         "Complete independent current controls/input/transport approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 47},
         "Operative two-field review/closure binding differs")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 1
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1
         and claim["status"] == "active" and claim["resultEventId"] is None
         and claim["updatedAt"] == 1798298803344 and claim["expiresAt"] == 1798299703344,
         "Exact genuine native task issuance/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"])
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and digest(packet / "runtime_manifest.json") == RUNTIME_SHA,
         "Original native resource/runtime inventory differs")
    targets = pins["targets"]
    need([[t["module"], t["source_sha256"], t["audit_sha256"]] for t in targets] == EXACT_TARGETS
         and len(targets) == 1, "Exact reviewed single-target source/audit differs")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    validate_current_sources(packet, pins, targets, helper, graph)
    cache = read_json(packet / "CACHE_ADMITTED_TRANSPORT.json")
    expected_items = []
    for index, row in enumerate(manifest["imports"][43:], 43):
        for role in ("source", "object"):
            spec = row[role]
            expected_items.append({"module": row["module"], "manifest_index": index, "role": role,
                                   "provider": spec, "packet_file": saved_original_path(spec)})
    need(cache["files"] == expected_items and len(expected_items) == 8
         and cache["root_native_admissions"] == ROOT_ADMISSIONS
         and cache["required_existing_original49_payloads"] ==
             [manifest["imports"][42][role]["sha256"] for role in ("source", "object")]
         and cache["final_payload_count_before_restoration"] == 10
         and cache["target_output_mode"] == 292 and cache["source_transport_mode"] == 420
         and cache["original_endpoint_actions"] == cache["old_proof_actions"] == 0,
         "Exact eight saved-original preseed bindings differ")
    transport = read_json(packet / "CACHE_TRANSPORT_BINDING.json")
    original_script = (packet / "original46/CACHE_PRESEED.py.txt").read_text()
    adapted = original_script.replace("r64-eight16-eightyfour-eightythree-native-cache",
                                      "r64-eight16-eighty-three-repaired-native-cache")
    adapted = adapted.replace('source_relative = "original43/',
                              'source_relative = "original46/original43/')
    adapted = adapted.replace('CARRIER_RELATIVE = "original43/',
                              'CARRIER_RELATIVE = "original46/original43/')
    need(original_script.count("r64-eight16-eightyfour-eightythree-native-cache") == 2
         and original_script.count('source_relative = "original43/') == 1
         and original_script.count('CARRIER_RELATIVE = "original43/') == 1
         and (packet / "CACHE_PRESEED.py.txt").read_text() == adapted
         and transport["unchanged_restorer_sha256"] == EXACT_HELPERS["restore_imports.py"]
         and transport["new_admitted_preseed_sha256"] == files["preseed_admitted.py"]
         and transport["root_native_admissions"] == ROOT_ADMISSIONS,
         "Exact approved original49 transport adaptation differs")
    workflow = (packet / "WORKFLOW.yml").read_text()
    block = ("          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n" +
             "".join("          " + line + "\n" for line in adapted.splitlines()) +
             "          P196_EIGHT49_CACHE_PRESEED\n")
    command = ('          python3 "$P196_TEN_CONTINUATIONS_PACKET/preseed_admitted.py" '
               '"$P196_TEN_CONTINUATIONS_PACKET" '
               '"$RUNNER_TEMP/r64-eight16-eighty-three-repaired-native-cache"\n')
    need(workflow.count(block) == 1 and workflow.count(command) == 1
         and workflow.index(block) > workflow.index(" --check\n")
         and workflow.index(command) > workflow.index(block) + len(block) - 1
         and workflow.index(command) < workflow.index("      - name: Restore the exact previously exported runtime"),
         "Exact original-only DATA transport order differs")
    need(pins["runtime"] == read_json(packet / "original46/gate_pins.json")["runtime"],
         "Current runtime/provider authority changed")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 47, "Forty-seven original inputs were not restored")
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
            exact_body(packet, saved_original_path(spec), spec)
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
                      accepted_eight49_count=1, accepted_original_chain_count=3, accepted_original84_count=1,
                      source_graph={**graph, **{t["module"]: t["source_imports"] for t in targets}},
                      intake_sha256=digest(evidence_root / "intake.json"),
                      original_acceptance_authority=manifest["authority"],
                      original_chain_acceptance_authority=manifest["chain3_extension_authority"],
                      original84_acceptance_authority=manifest["eight84_extension_authority"],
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
        record["acceptance_scope"] = "Only the repaired Eight83 full-type target; forty-seven accepted inputs unchanged, including the three original Eight16-chain objects and the separately admitted original Eight84 prefix. No accepted source compilation, accepted object replay or accepted audit, canonical ledger/key or main publication."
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
