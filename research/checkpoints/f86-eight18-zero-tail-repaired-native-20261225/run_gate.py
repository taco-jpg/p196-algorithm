#!/usr/bin/env python3
"""One original17/14 Eight18 ZeroTail consumer; forty-six accepted inputs are restored without execution."""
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
SCHEMA = 'p196-r64-eight18-zero-tail-native-v1'
ORIGINAL38_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth",
     "d216a0bec7c1d85e5cc99f511846f69d7e222064c1e020f3a7d8951150274d54",
     "2c465142991d3e8098b78f0683aff7df7a9b0909eebe2a8d0df966838cc1a575"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper",
     "d00ebdacfa8b8ce1c082c71ac2c75a9fd4992bfc9b266ffc52043bf6e9c4dc77",
     "213b1bacedcb3ab8e0efcb01d1e5d595e160ccfb0114591784eb8f91bd4282db"),
)
ORIGINAL38_SCOPE = {"accepted_inputs": 38, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
EXACT_TARGETS = (("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail", "8e16e5407a3d7e2f109592178c772c3625a7d00210a15327863a213434562aba", "874eabf232df94b8b80704ac1244f3b104c4f4dd0bae2f4001a3ecd2c7301611"),)
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail.actual196_0001000_ten_eight_eighteen_qfive_nine_zero_tail"}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveNineZeroTail":{"review_commit":"d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19","file":"repaired_source/INDEPENDENT_SOURCE_REVIEW.json","bytes":27020,"sha256":"e66d750016623b3d9c1da30ef8b79630d33dbc364f68d8032b951bb29021265d","candidate_commit":"635a98cc7b08e84f38dfd44d6eb1113252e01fa0"}}

EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
TASK = 'p196-r64-eight18-zero-tail-repaired-native-46-1-1'
BRANCH = 'research/f86-eight18-zero-tail-repaired-native-20261225'
SCOPE = {'accepted_inputs': 46, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original45/run_gate.py", "original45/runtime_helpers.py", "original45/restore_imports.py", "original45/consumer_runtime_hydrate.py", "original45/original43/run_gate.py", "original45/original43/original42/run_gate.py", "original45/original43/original42/original41/run_gate.py", "original45/original43/original42/original41/prior/original40/run_gate.py", "original45/prior/accepted44/run_gate.py")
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


def validate_reviewed_original45(packet, pins, helper, restore):
    """Read the exact accepted45 boundary using its archived, independently reviewed validators."""
    prior = packet / "original45"
    prior_pins_path = prior / "gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "a9b58cac09d85220395b99dab8cc7275cc9e579d381c6d868f08401370726c10"
         and digest(prior / "run_gate.py") == "5b6b418bff2aeb66427206ca99bd3e82369c7a09c373e646e4b3d9682b6a6cf7"
         and prior_pins["schema"] == "p196-r64-eight18-qfive-six-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs": 45, "new_modules": 1,
              "new_endpoints": 1, "native_stages": 3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS,
         "Exact actually successful accepted45 baseline differs")
    review_path = prior / "INDEPENDENT_CONTROL_REVIEW.json"
    review = read_json(review_path)
    need(regular(review_path) and review_path.stat().st_size == 271408
         and digest(review_path) == "96f9b44d5802490e0b0ee6a2d999d475c508a1e1e3e8888118bd95f29a31a375"
         and review["schema"] == 1
         and review["status"] == "PASS_EIGHT18_QFIVESIX45_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review["candidate"]["commit"] == "896cec1541721adbfa6d7b9b96d9571581537588"
         and review["approved_scope"] == prior_pins["new_scope"]
         and review["approved_limits"] == LIMITS
         and review["approved_immutable_input_sha256"] ==
              {n: h for n, h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED45_HANDOFF.json"]
         and review["approved_operative_closure"] == prior_pins["closure"]
         and prior_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": digest(review_path)},
         "Genuine original45 independent control approval differs")
    preservation = read_json(packet / "BASELINE45_PRESERVATION.json")
    expected = {**prior_pins["files"], "gate_pins.json": digest(prior_pins_path)}
    actual = {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
    need(preservation["baseline_commit"] == "9ba35b63d0bcc703a9e42b3c8a7bf0f66dfb4cf7"
         and preservation["baseline_packet_tree"] == "74439ae5a0f0c42a273e31a3be7d6256558b131b"
         and preservation["baseline_review_commit"] == "f9bd536b4146ff35ffd6f1c8a3c7a8783328e083"
         and len(expected) == len(preservation["files"]) == 1775
         and actual == set(expected)
         and {r["original_path"] for r in preservation["files"]} == set(expected)
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Complete1775-body original45 boundary differs")
    for row in preservation["files"]:
        need(row["current_path"] == "original45/" + row["original_path"],
             "Historical original45 path substitution differs")
        path = packet / relative(row["current_path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path)
             and len(raw) == row["bytes"]
             and digest(path) == row["sha256"] == expected[row["original_path"]] ==
                  pins["files"][row["current_path"]]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  row["git_blob_sha1"],
             "Exact historical accepted45 body differs: " + row["original_path"])
    baseline = load_helper(prior, "run_gate")
    need(baseline.SCOPE == prior_pins["new_scope"]
         and baseline.LIMITS == LIMITS
         and review["approved_code_sha256"] ==
              {name: prior_pins["files"][name] for name in baseline.CODE}
         and all(pins["files"]["original45/" + name] == prior_pins["files"][name]
                 for name in baseline.CODE),
         "Archived original45 code or code approval differs")
    baseline.validate_reviewed_baseline45(prior, prior_pins)
    return baseline.validate_original_authority(prior, prior_pins, helper, restore)


def validate_original_authority(packet, pins, helper, restore):
    """Append only the Root-admitted original QFiveSix product to the unchanged accepted45 boundary."""
    old_handoff, old_manifest, old_modules, old_graph = (
        validate_reviewed_original45(packet, pins, helper, restore))
    admission = read_json(packet / "current_source/CURRENT_DEPENDENCY_ADMISSION.json")
    acceptance_path = packet / "current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    component = read_json(packet / "QFIVE_ACCEPTED_COMPONENT.json")
    run_path = packet / "accepted_qfive/run.json"
    run = read_json(run_path)
    manifest = read_json(packet / "accepted_imports.json")
    handoff = read_json(packet / "ACCEPTED46_HANDOFF.json")
    name = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport"
    endpoint = name + ".actual196_0001000_ten_eight_eighteen_qfive_six_support"
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(regular(acceptance_path) and acceptance_path.stat().st_size == 23013
         and digest(acceptance_path) == "77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab"
         and acceptance["schema"] == 1
         and acceptance["status"] == "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_TYPE_AUDIT"
         and acceptance["module"] == name and acceptance["endpoint"] == endpoint
         and acceptance["original"]["head"] == "9ba35b63d0bcc703a9e42b3c8a7bf0f66dfb4cf7"
         and acceptance["original"]["run"] == 51956758293
         and acceptance["original"]["job"] == 160640728057
         and acceptance["original"]["attempt"] == 1
         and acceptance["original"]["selected_original_custody"] ==
              "6a9bb577d5e68ba77121aef5419d9d53cbc382c5"
         and acceptance["original"]["log_calls_spent"] == 1
         and acceptance["original"]["artifact_calls_spent"] == 0
         and acceptance["original"]["full_original_zip_custody"] is False
         and acceptance["trace_sha256"] is None and acceptance["canonical_replay_key"] is None
         and acceptance["scope"]["accepted_inputs"] == 45
         and acceptance["scope"]["new_modules"] == acceptance["scope"]["new_endpoints"] == 1
         and acceptance["scope"]["native_stages"] == 3
         and acceptance["scope"]["original_binders"] == 17
         and acceptance["scope"]["original_premises"] == 14
         and acceptance["scope"]["conclusion_implications"] == 5,
         "Genuine original QFiveSix admission or its custody qualification differs")
    need(regular(run_path) and run_path.stat().st_size == 46628
         and digest(run_path) == "9ef5522c722c66c1d48cdaa00a0c567decccc4f569a97f6ec567304616930709"
         and run["status"] == "passed"
         and run["source_commit"] == acceptance["original"]["head"]
         and run["pins_sha256"] == digest(packet / "original45/gate_pins.json")
         and run["scope"] == {"accepted_inputs": 45, "new_modules": 1,
              "new_endpoints": 1, "native_stages": 3}
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and run["old_source_compilations"] == run["old_replays"] ==
              run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Exact accepted QFiveSix original three-stage receipt differs")
    actual = run["targets"][0]
    need(actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == acceptance["source"]["sha256"]
         and actual["audit_sha256"] == acceptance["audit"]["sha256"]
         and actual["object_sha256"] == acceptance["object"]["sha256"]
         and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == {endpoint: axioms}
         and [(s["module"], s["stage"]) for s in run["stages"]] ==
              [(name, s) for s in ("compile", "official_replay", "imported_audit")],
         "Accepted QFiveSix source/object/full audit or stage order differs")
    for index, stage in enumerate(run["stages"]):
        original = acceptance["stages"][index]
        pc = stage["postcheck"]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and stage["command"] == original["command"] and stage["cwd"] == original["cwd"]
             and stage["seconds"] == original["seconds"] and pc == original["postcheck"]
             and stage["log"] == original["log"]["path"].rsplit("/", 1)[1]
             and pc["status"] == "passed"
             and pc["accepted_import_count"] == pc["actual_link_count"] == 45
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 45}
             and pc["new_object_hashes"] ==
                  {helper.module_path(name, ".olean").as_posix(): acceptance["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["declared_records"] == 5145
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] ==
                  pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original QFiveSix complete45 or runtime preservation differs")
    need(run["accepted_import_snapshot"] ==
              {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
               for n, r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph, name:
              ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport"]},
         "Original QFiveSix exact45 object/source boundary differs")
    row = component["row"]
    need(component["schema"] == 1
         and component["status"] == "GENUINE_ACCEPTED_QFIVESIX_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and admission["status"] == "EXPLICIT_QFIVESIX_ORIGINAL_ADMISSION_NO_NEW_EXECUTION"
         and row == admission["current_accepted"]
         and row["module"] == name
         and row["original_acceptance"]["commit"] == "29f704970ef7f267155239172c9de8d8e8c19e07"
         and row["original_acceptance"]["sha256"] == digest(acceptance_path)
         and row["original_acceptance"]["original"] == acceptance["original"]
         and row["original_acceptance"]["stages"] == acceptance["stages"]
         and row["original_acceptance"]["trace_sha256"] is None
         and row["original_acceptance"]["canonical_replay_key"] is None
         and row["original_acceptance"]["qualification"] == acceptance["qualification"],
         "Exact admitted QFiveSix row or historical null qualification differs")
    for role, file in (("source", "accepted_qfive/Source.lean.txt"),
                       ("audit", "accepted_qfive/FullTypeAudit.lean.txt"),
                       ("object", "accepted_qfive/OuterElevenTenEightEighteenQFiveSixSupport.olean")):
        path = packet / file
        raw = path.read_bytes()
        need(regular(path) and len(raw) == acceptance[role]["bytes"]
             and digest(path) == acceptance[role]["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                  acceptance[role]["git_blob"]
             and acceptance[role]["original_mode"] == 420,
             "Retained QFiveSix original complete bytes differ: " + role)
        if role in ("source", "object"):
            need(row[role] == acceptance[role]
                 and row[role]["kind"] == "repository_file"
                 and row[role]["repository"] == "taco-jpg/p196-algorithm"
                 and row[role]["commit"] == "6a9bb577d5e68ba77121aef5419d9d53cbc382c5",
                 "Original admitted QFiveSix provider was rewritten")
    old_source = (packet / "accepted_qfive/Source.lean.txt").read_text()
    old_audit = (packet / "accepted_qfive/FullTypeAudit.lean.txt").read_text()
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    need(old_source.count(marker) == 1 and old_audit.count("\nexample\n") == 1
         and old_source.split(marker, 1)[1].split(" := by", 1)[0] == acceptance["full_type"]
         and old_audit.split("\nexample", 1)[1].split(" :=", 1)[0] == acceptance["full_literal_type"]
         and helper.imports(old_source) == row["imports"]
         and helper.imports(old_audit) == [name],
         "Complete accepted QFiveSix original17/14/five source/audit types differ")
    changed = {"purpose", "accepted_roots", "imports", "authority", "qfive_extension_authority"}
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
              "historical45_authority_unchanged": True, "current_extension": "qfive_extension_authority"}
         and manifest["qfive_extension_authority"] == component["authority"],
         "Exact46 resolver manifest or original45 authority differs")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 45 and len(modules) == 46
         and graph == {**old_graph, name: row["imports"]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph
         and closure["accepted_inputs"] == 46 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["native_stages"] == 3
         and closure["total_nodes"] == len(full_graph) == 47
         and closure["project_edges"] ==
              sum(helper.project(d) for ds in full_graph.values() for d in ds) == 83
         and closure["standard_edges"] ==
              sum(d == "Std" for ds in full_graph.values() for d in ds) == 5
         and target_graph == {EXACT_TARGETS[0][0]: [name]},
         "Exact46-input/47-node source closure differs")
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
    visit(EXACT_TARGETS[0][0])
    need(reached == set(full_graph), "Unreachable extra accepted input")
    need(handoff["status"] == "GENUINE_ACCEPTED46_INPUT_BINDING"
         and handoff["original45_manifest_sha256"] ==
              digest(packet / "original45/accepted_imports.json")
         and handoff["accepted46_manifest_sha256"] == digest(packet / "accepted_imports.json")
         and handoff["root_qfive_acceptance_commit"] == "29f704970ef7f267155239172c9de8d8e8c19e07"
         and handoff["source_candidate_commit"] == "635a98cc7b08e84f38dfd44d6eb1113252e01fa0"
         and handoff["source_review_commit"] == "d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19"
         and handoff["original45_records_and_providers_unchanged"] is True
         and handoff["new_consumer_accepted"] is False,
         "Exact46 source/input handoff differs")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph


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
        "ACCEPTED46_HANDOFF.json", "ACTUAL_NATIVE_CLAIM.json", "BASELINE45_PRESERVATION.json",
        "QFIVE_ACCEPTED_COMPONENT.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "ENDPOINTS.json", "EXACT_SOURCE_CLOSURE.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "WORKFLOW.yml", "accepted_imports.json", "runtime_manifest.json",
        "original45/gate_pins.json", "original45/INDEPENDENT_CONTROL_REVIEW.json",
        "accepted_qfive/run.json", "accepted_qfive/Source.lean.txt", "accepted_qfive/FullTypeAudit.lean.txt",
        "accepted_qfive/OuterElevenTenEightEighteenQFiveSixSupport.olean",
        "current_source/PUBLIC_TYPES.json", "current_source/CURRENT_DEPENDENCY_ADMISSION.json",
        "current_source/authority/QFIVESIX_ROOT_ACCEPTANCE.json",
        "current_source/INDEPENDENT_SOURCE_REVIEW.json", "current_source/INDEPENDENT_BINDINGS.json",
        "current_source/INDEPENDENT_DATA_CHECKS.json", "CURRENT_SOURCE_BODY_BINDINGS.json",
        "SOURCE_REVIEW_BINDING.json"
    }
    prior_pins_path = packet / "original45/gate_pins.json"
    need(regular(prior_pins_path)
         and digest(prior_pins_path) == "a9b58cac09d85220395b99dab8cc7275cc9e579d381c6d868f08401370726c10",
         "Exact original45 metadata pins absent")
    required.update("original45/" + name for name in read_json(prior_pins_path)["files"])
    required.update(row["file"] for row in EXACT_SOURCE_AUTHORITIES.values())
    need(required.issubset(files), "Missing frozen immutable authorities")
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
         and review.get("status") == 'PASS_EIGHT18_ZEROTAIL46_SOURCE_CONTROL_REVIEW_INACTIVE'
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED46_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 46},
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
    need([(t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS),
         "Exact one repaired source/audit pair differs")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and len({r["endpoint"] for r in endpoints}) == 1
         and [(r["module"], r["endpoint"]) for r in endpoints] == list(EXACT_ENDPOINTS.items()),
         "One complete original endpoint differs")
    for target in targets:
        need(target["endpoints"] == [EXACT_ENDPOINTS[target["module"]]]
             and target["audit_print_names"] ==
             {EXACT_ENDPOINTS[target["module"]]: EXACT_ENDPOINTS[target["module"]]},
             "Exact target endpoint mapping differs")
        for role in ("source", "audit"):
            path = packet / relative(target[role + "_file"])
            need(target[role + "_file"] in files and files[target[role + "_file"]] == target[role + "_sha256"],
                 "Selected source/audit is not in the immutable file set")
            need(helper.imports(path.read_text()) == target[role + "_imports"], "Selected original imports differ")
        need(target["audit_imports"] == [target["module"]], "Audit does not import exactly its selected module")
        audit = (packet / target["audit_file"]).read_text()
        need(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) ==
             [target["audit_print_names"][n] for n in target["endpoints"]],
             "Exact imported axiom-report targets differ")
    need(pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and pins["new_source_commit"] == "635a98cc7b08e84f38dfd44d6eb1113252e01fa0"
         and pins["new_source_review_commit"] == "d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19",
         "Genuine actual-error ZeroTail repair-review locator differs")
    for target, endpoint in zip(targets, endpoints):
        authority = EXACT_SOURCE_AUTHORITIES[target["module"]]
        review_path = packet / authority["file"]
        source_review = read_json(review_path)
        public = read_json(packet / "repaired_source/PUBLIC_TYPES.json")
        prior_review = read_json(packet / "current_source/INDEPENDENT_SOURCE_REVIEW.json")
        source_text = (packet / target["source_file"]).read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Full literal endpoint/audit is ambiguous")
        literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
        audit_literal = audit_text.split("\nexample", 1)[1].split(" :=", 1)[0]
        need(literal.startswith("\n") and not literal.startswith("\n\n")
             and audit_literal.startswith("\n") and not audit_literal.startswith("\n\n"),
             "Genuine ZeroTail types retain exactly one initial LF")
        telescope = literal.split(" :\n", 1)[0]
        need(authority["sha256"] == files[authority["file"]]
             and review_path.stat().st_size == authority["bytes"] == 27020
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == source_review["candidate_commit"] ==
                  authority["candidate_commit"] == "635a98cc7b08e84f38dfd44d6eb1113252e01fa0"
             and source_review["candidate"]["packet_tree"] == "b14d216e3e571ada8c435cc2e5ac3a1ac98caae2"
             and source_review["module"] == public["module"] == target["module"]
             and source_review["endpoint"] == public["endpoint"] == target["endpoints"][0]
             and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
             and source_review["scope"] == {"accepted_inputs": 46, "pending_inputs": 0,
                  "new_modules": 1, "endpoints": 1, "source_nodes": 47,
                  "project_edges": 83, "standard_edges": 5, "current_native_acceptance": False}
             and source_review["source"]["sha256"] == public["source"]["sha256"] == target["source_sha256"]
             and source_review["source"]["bytes"] == public["source"]["bytes"] ==
                  (packet / target["source_file"]).stat().st_size == 28061
             and source_review["audit"]["sha256"] == public["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == public["audit"]["bytes"] ==
                  (packet / target["audit_file"]).stat().st_size == 3769
             and source_review["original_binders"] == public["original_binders"] ==
                  endpoint["original_binders"] == 17
             and source_review["original_premises"] == public["original_premises"] ==
                  endpoint["original_premises"] == 14
             and source_review["conclusion_implications"] == public["conclusion_implications"] ==
                  endpoint["conclusion_implications"] == 5
             and source_review["complete_source_type"] == public["complete_source_type"] ==
                  prior_review["complete_source_type"] == endpoint["literal_type"] == literal
             and source_review["complete_literal_audit_type"] == public["complete_literal_audit_type"] ==
                  prior_review["complete_literal_audit_type"] == endpoint["audit_literal_type"] == audit_literal
             and source_review["public_telescope"] == public["public_telescope"] == telescope
             and audit_literal.split(" :\n", 1)[0] == telescope,
             "Genuine current source schema, full17/14 telescope or literal type differs")
        need(source_review["unchanged_mathematical_scope"]["retained_support"] ==
                  {"original_rows": 33, "refined_rows": 31, "tuple_exclusions": [],
                   "current_both_supports_accepted": True}
             and source_review["unchanged_mathematical_scope"]["conditional_tail"] ==
                  public["conditional_tail"] == endpoint["conditional_tail"] ==
                  {"trigger": [9, 5, 9, 0],
                   "coordinates": ["U10", "Q9", "Q10", "carry Q (L-10)"],
                   "conclusions": ["U11=0", "Q11=7", "carry U (L-12)=0",
                        "carry T (L-12)=0", "carry R (L-12)=0", "U12<=2"]}
             and public["tuple_exclusions"] == []
             and source_review["new_universal_premises"] == public["new_premises"] == 0
             and source_review["type_serialization"]["leading_line_feed_preserved"] is True
             and source_review["type_serialization"]["all_types_equal_prior_genuine_review"] is True
             and source_review["type_serialization"]["source_type"]["sha256"] ==
                  hashlib.sha256(literal.encode()).hexdigest()
             and source_review["type_serialization"]["literal_audit_type"]["sha256"] ==
                  hashlib.sha256(audit_literal.encode()).hexdigest(),
             "Retained support or exact conditional zero-tail statement differs")
        static = source_review["static_verification"]
        need(static["check_count"] == static["passed_count"] == 817
             and static["failed_count"] == 0
             and static["reproduced_author_check_count"] == 730
             and static["reproduced_author_report_exact"] is True
             and source_review["whole_body_evidence"]["current_paths"] ==
                  source_review["whole_body_evidence"]["current_whole_byte_hashes_verified"] == 96
             and len(source_review["current_findings"]) == 6
             and all(v == 0 for v in source_review["reviewer_execution_counts"].values())
             and public["dependency_status"] == {"accepted_inputs": 46,
                  "pending_inputs": 0, "new_modules": 1}
             and source_review["dependency_admission"]["commit"] ==
                  "29f704970ef7f267155239172c9de8d8e8c19e07"
             and source_review["dependency_admission"]["current_accepted_inputs"] == 46
             and source_review["dependency_admission"]["pending_inputs"] == 0,
             "Genuine current repair review or accepted QFive dependency differs")
        failure = source_review["actual_failed_original"]
        need(failure["custody_commit"] == "9aab44d163ba2efde1180a2a71176bd336cd8506"
             and failure["run_id"] == 51968043033 and failure["job_id"] == 160676290798
             and failure["attempt"] == 1 and failure["head"] ==
                  "67b4f612540276e33628c9f616bb6466c65a0046"
             and failure["compile_returncode"] == 1 and failure["accepted_new_modules"] == 0
             and failure["replay"] is False and failure["audit"] is False
             and failure["new_object"] is False and failure["error_recovery_sorryAx_accepted"] is False
             and failure["original_log_acquisitions"] == 1
             and failure["original_artifact_acquisitions"] == 0
             and failure["reviewer_reacquisition"] == 0
             and digest(packet / "repaired_source/failure/ROOT_NATIVE_FAILURE.json") ==
                  "12a693c41e0a5f8435cb817f89d7229c1d6046463861dfe39ddf95fa2d26496f",
             "Actual failed original was lost or falsely accepted")
        failed_source = (packet / "repaired_source/failure/ORIGINAL_SOURCE.lean.txt").read_text()
        before = "      exact not_compatible_fourteen_seventeen hbad"
        after = "      exact False.elim (not_compatible_fourteen_seventeen hbad)"
        need(failed_source.count(before) == 1 and source_text.count(after) == 1
             and source_text == failed_source.replace(before, after, 1)
             and audit_text ==
                  (packet / "repaired_source/failure/ORIGINAL_FULL_TYPE_AUDIT.lean.txt").read_text(),
             "Source changed beyond exact one-term False elimination or unchanged full audit")
        binding = read_json(packet / "repaired_source/INDEPENDENT_BINDINGS.json")
        checks = read_json(packet / "repaired_source/review/INDEPENDENT_DATA_CHECKS.json")
        source_bodies = read_json(packet / "CURRENT_SOURCE_BODY_BINDINGS.json")
        need(binding["schema"] == 1 and binding["candidate"] == authority["candidate_commit"]
             and len(binding["files"]) == len(binding["coverage"]) == 96
             and checks["schema"] == 1 and checks["status"] == "PASS_INDEPENDENT_DATA"
             and checks["check_count"] == checks["passed"] == len(checks["checks"]) == 817
             and checks["failed"] == [] and all(r["passed"] is True for r in checks["checks"])
             and source_bodies["repair_candidate"] == authority["candidate_commit"]
             and source_bodies["repair_review_commit"] == authority["review_commit"]
             and len(source_bodies["repaired_rows"]) == 105
             and len(source_bodies["current_rows"]) == 30
             and len(source_bodies["historical_rows"]) == 86,
             "Complete repaired and historical source/review ledgers differ")
        for prefix, rows in (("repaired_source/", source_bodies["repaired_rows"]),
                             ("current_source/", source_bodies["current_rows"]),
                             ("source_history/", source_bodies["historical_rows"])):
            need(len({r["path"] for r in rows}) == len(rows), "Duplicate source binding path")
            for row in rows:
                selected = packet / prefix / relative(row["path"])
                raw = selected.read_bytes()
                need(row["mode"] == "100644" and regular(selected) and len(raw) == row["bytes"]
                     and digest(selected) == row["sha256"] == files[prefix + row["path"]]
                     and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                          row["git_blob_sha1"],
                     "Complete ZeroTail source/history bytes differ: " + prefix + row["path"])
        repaired = {r["path"]: r for r in source_bodies["repaired_rows"]}
        need(all(r["path"] in repaired and all(r[k] == repaired[r["path"]][k]
                 for k in ("bytes", "sha256", "git_blob_sha1", "mode")) for r in binding["files"]),
             "Current genuine source review does not cover the exact 96 candidate bodies")
        need((packet / "repaired_source/draft/OuterElevenTenEightEighteenQFiveNineZeroTail.lean.txt").read_bytes() ==
                  (packet / target["source_file"]).read_bytes()
             and (packet / "repaired_source/draft/FullTypeAudit.lean.txt").read_bytes() ==
                  (packet / target["audit_file"]).read_bytes(),
             "Exact repaired ZeroTail source/audit copy differs")
        exact_binding = read_json(packet / "SOURCE_REVIEW_BINDING.json")
        need(exact_binding["candidate_commit"] == authority["candidate_commit"]
             and exact_binding["review_commit"] == authority["review_commit"]
             and exact_binding["review"] ==
                  {"file": authority["file"], "bytes": authority["bytes"], "sha256": authority["sha256"]}
             and exact_binding["source_packet_files"] == 96
             and exact_binding["current_review_files"] == 9
             and exact_binding["source_or_audit_changed"] is False
             and exact_binding["source_versus_failed_baseline_changed"] is True
             and exact_binding["audit_versus_failed_baseline_changed"] is False
             and exact_binding["native_acceptance"] is None,
             "Exact current source/review handoff differs")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 46, "Forty-six original accepted inputs were not restored")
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
    for added in (modules[EIGHT49_MODULE], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen'], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport'], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport']):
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
        record["acceptance_scope"] = "Only one full-type same-history Eight18 ZeroTail consumer; forty-six accepted inputs unchanged, no canonical ledger/key or main publication."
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
