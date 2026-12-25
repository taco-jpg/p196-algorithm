#!/usr/bin/env python3
"""One repaired FiveNine target; original35 and accepted Middle are restored as data only."""
import gzip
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
SCHEMA = "p196-r64-five-nine-scalar-repair-native-v1"
EXACT_TARGETS = (("P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture",
    "71b3948aa4f99f52d542328affd0017edc21c33ec778d95ba544258e8b701e50",
    "106d99bbcd54c85370bf9be08e6a8251ad67af9f08eb87b12ef1e3c980b5962e"),)
EXACT_ENDPOINTS = {EXACT_TARGETS[0][0]: EXACT_TARGETS[0][0] + ".actual196_0001000_eleven_five_nine_future"}
TASK = "p196-r64-five-nine-scalar-repair-native-36-1-1"
BRANCH = "research/f86-five-nine-scalar-repair-native-20261225"
SCOPE = {"accepted_inputs": 36, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original35/run_gate.py")
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
ORIGINAL35_CONTROLLER_SHA = '337d2e937b168c8872f8a1c632391b1979e90fdb2fb2224cf8ae47f701f0a2a4'
ORIGINAL_BOOTSTRAP = '4c4c4246411d2fb804dd35c4df006ddc806ef545'
ORIGINAL_EVIDENCE = '6c7a0851f5c99672600c7c8525a1755d4db90f59'
MIDDLE = 'P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport'
MIDDLE_ENDPOINT = 'P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport.actual196_0001000_eleven_middle_sixth_support'
MIDDLE_SOURCE_SHA = 'd618a9434c14472872dd9233c145e1bd703f52ac76d4a7e82b9fca5933224092'
MIDDLE_AUDIT_SHA = '6ff57ba3cb646c809761a907043698c8bfe4f8c663eea0908be442514f8ef9e0'
MIDDLE_OBJECT_SHA = '768a63ebc7cc4242c5d93887eb90ed3ae4d63961bb3a5ee3dc882910b9c93f87'
MIDDLE_OBJECT_BYTES = 13694368
MIDDLE_GZIP_SHA = '3d4d3b091a08c232b7965c1c2b6f270d9e99c3db975f8a95ef15756439444794'
MIDDLE_GZIP_BYTES = 4447494
MIDDLE_RUN_SHA = 'ffe18f02d919d91df91daa36c59e9116d2618a0f47e88c3784715f49afb876ef'
MIDDLE_OUTCOME_SHA = '26f87278a75462439f5e4b01adf48d44f34e60cc562be9dea2ee0ce9f89ddc01'
MIDDLE_EXPORT_SHA = '7e92ff365f0eee481ad1753188df4b6f3e390164df9f3b81ffa807f218620b31'
ORIGINAL_FIVE_NINE_SOURCE_SHA = '97e8d8ffe29c48a8909dcba7314316c0e64d523f00cabdd274a4af89517a21b1'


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
    spec = importlib.util.spec_from_file_location("r64_eleven_boundary_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def load_original35(packet):
    path = packet / "original35/run_gate.py"
    need(regular(path) and digest(path) == ORIGINAL35_CONTROLLER_SHA,
         "Original thirty-five-input validator differs")
    spec = importlib.util.spec_from_file_location("r64_five_nine_original35", path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    need(module.SCOPE == {"accepted_inputs": 35, "new_modules": 2,
                          "new_endpoints": 2, "native_stages": 6}
         and module.EXACT_TARGETS == (
             (MIDDLE, MIDDLE_SOURCE_SHA, MIDDLE_AUDIT_SHA),
             (EXACT_TARGETS[0][0], ORIGINAL_FIVE_NINE_SOURCE_SHA, EXACT_TARGETS[0][2]))
         and module.LIMITS == LIMITS and module.RUNTIME_SHA == RUNTIME_SHA
         and module.RUNTIME_RECORD_SHA == RUNTIME_RECORD_SHA,
         "Historical validator constants differ")
    return module


def validate_middle_component(packet, pins, helper, original_manifest, original_modules):
    root = packet / "accepted_middle"
    run = read_json(root / "run.json")
    outcome = read_json(root / "OUTCOME.json")
    export = read_json(root / "export-manifest.json")
    component = read_json(root / "COMPONENT_BINDING.json")
    old_pins = read_json(packet / "original35/gate_pins.json")
    old_scope = {"accepted_inputs": 35, "new_modules": 2,
                 "new_endpoints": 2, "native_stages": 6}
    target = {"module": MIDDLE, "status": "passed", "source_sha256": MIDDLE_SOURCE_SHA,
              "audit_sha256": MIDDLE_AUDIT_SHA, "object_sha256": MIDDLE_OBJECT_SHA,
              "trace_sha256": None, "canonical_replay_key": None,
              "endpoint_axioms": {MIDDLE_ENDPOINT: ["propext", "Classical.choice", "Quot.sound"]}}
    need(digest(root / "run.json") == MIDDLE_RUN_SHA
         and digest(root / "OUTCOME.json") == MIDDLE_OUTCOME_SHA
         and digest(root / "export-manifest.json") == MIDDLE_EXPORT_SHA
         and run["schema"] == "p196-r64-middle-repair-five-nine-native-v1-receipt"
         and run["status"] == "failed" and run["source_commit"] == ORIGINAL_BOOTSTRAP
         and run["pins_sha256"] == digest(packet / "original35/gate_pins.json")
         and run["scope"] == old_scope and run["targets"] == [target]
         and run["native_processes_started"] == run["native_launch_attempts"] == 4
         and run["old_source_compilations"] == run["old_replays"] == run["canonical_key_updates"] == 0
         and run["canonical_activation"] is False,
         "Original accepted Middle component or failed aggregate identity differs")
    expected_stages = [(MIDDLE, "compile", 0), (MIDDLE, "official_replay", 0),
                       (MIDDLE, "imported_audit", 0), (EXACT_TARGETS[0][0], "compile", 1)]
    need([(s["module"], s["stage"], s["returncode"]) for s in run["stages"]] == expected_stages
         and outcome["status"] == "ACCEPTED_MIDDLE_ONE_OF_TWO_FIVE_NINE_COMPILE_FAILED"
         and outcome["run_id"] == 51842450529 and outcome["job_id"] == 160276120175
         and outcome["attempt"] == 1 and outcome["source_commit"] == ORIGINAL_BOOTSTRAP
         and outcome["accepted_targets"] == [target]
         and outcome["failed_target"] == EXACT_TARGETS[0][0]
         and outcome["failed_target_object"] is False and outcome["whole_batch_accepted"] is False,
         "Successful three-stage component was confused with failed aggregate acceptance")
    need(run["runtime"] == old_pins["runtime"] == pins["runtime"]
         and run["accepted_import_count"] == run["original35_count"] == 35
         and run["accepted91_count"] == 0
         and run["original_acceptance_authority"] == original_manifest["authority"]
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["version_probes"] == 0,
         "Original dependency/runtime/unknown-field authority differs")
    expected_old = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                    for n, r in original_modules.items()}
    need(run["accepted_import_snapshot"] == expected_old
         and {n: r["object_sha256"] for n, r in run["accepted_import_links"].items()} == expected_old,
         "Original Middle was not built against exactly the preserved thirty-five objects")
    object_rel = helper.module_path(MIDDLE, ".olean").as_posix()
    flags = ["-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true", "-DautoImplicit=false"]
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    for index, row in enumerate(run["stages"]):
        log = root / "logs" / row["log"]
        need(regular(log) and digest(log) == row["log_sha256"]
             and row["status"] == ("passed" if index < 3 else "failed")
             and isinstance(row["seconds"], (int, float)) and 0 <= row["seconds"] <= 1201,
             "Original complete native log/status/resource receipt differs")
        pc = row["postcheck"]
        runtime = pc["runtime"]
        need(pc["status"] == "passed" and pc["accepted_import_count"] == 35
             and pc["actual_link_count"] == 35 and pc["failures"] == []
             and pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 35}
             and pc["new_object_hashes"] == {object_rel: MIDDLE_OBJECT_SHA}
             and runtime["status"] == "passed" and runtime["manifest_sha256"] == RUNTIME_SHA
             and runtime["actual_entries"] == 5151 and runtime["declared_records"] == 5145
             and runtime["declared_regular_files"] == 4672
             and runtime["expected_records_sha256"] == runtime["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and runtime["missing"] == runtime["extra"] == runtime["changed"] == [],
             "Original same-object/dependency/mode/full-runtime postcheck failed")
        name = row["module"]
        if row["stage"] == "compile":
            need(row["command"][:6] == [compiler, *flags]
                 and row["command"][6] == "-o" and len(row["command"]) == 9
                 and row["command"][7].endswith("/objects/" + helper.module_path(name, ".olean").as_posix())
                 and row["command"][8] == helper.module_path(name, ".lean").as_posix(),
                 "Original compile command differs")
        elif row["stage"] == "official_replay":
            need(row["command"] == [checker, MIDDLE], "Original same-object official replay differs")
        else:
            need(row["command"] == [compiler, *flags, "Audits/OuterElevenMiddleSixthSupport.lean"],
                 "Original imported full-type audit differs")
    need(helper.parse_axioms((root / "logs/OuterElevenMiddleSixthSupport.imported_audit.log").read_text(),
                             old_pins["targets"][0]) == target["endpoint_axioms"],
         "Actual original Middle audit axioms differ")
    expected_files = {
        "OuterElevenMiddleSixthSupport.lean": (50431, MIDDLE_SOURCE_SHA,
            "r64-middle-five-nine-native/lean/" + helper.module_path(MIDDLE, ".lean").as_posix()),
        "ImportedAudit.lean": (3285, MIDDLE_AUDIT_SHA,
            "r64-middle-five-nine-native/lean/Audits/OuterElevenMiddleSixthSupport.lean"),
    }
    for name, (size, sha, member) in expected_files.items():
        need(regular(root / name) and (root / name).stat().st_size == size
             and digest(root / name) == sha and export["members"][member] == {"bytes": size, "sha256": sha},
             "Original Middle source/audit bytes differ")
    need(export["members"]["r64-middle-five-nine-native/objects/" + object_rel] ==
         {"bytes": MIDDLE_OBJECT_BYTES, "sha256": MIDDLE_OBJECT_SHA}
         and component["status"] == "ORIGINAL_ACCEPTED_MIDDLE_COMPONENT_REPUBLISHED_BYTES_ONLY"
         and component["accepted_component"] == target
         and component["original_stages"] == run["stages"][:3]
         and component["original_batch_status"] == "failed"
         and component["raw_object_was_already_published_as_git_blob"] is False
         and component["raw_git_sha_is_computed_identity_only"] is True
         and component["original_lossless_gzip"]["sha256"] == MIDDLE_GZIP_SHA
         and component["original_lossless_gzip"]["bytes"] == MIDDLE_GZIP_BYTES
         and component["original_lossless_gzip"]["roundtrip_raw_equal"] is True,
         "Original raw/gzip identity or component qualification differs")
    source = (root / "OuterElevenMiddleSixthSupport.lean").read_text()
    need(helper.imports(source) == ["P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual"]
         and (root / "ImportedAudit.lean").read_bytes() ==
             (packet / "original35/audits/OuterElevenMiddleSixthSupport.lean.txt").read_bytes(),
         "Accepted Middle import graph or full literal audit changed")
    gz = root / "OuterElevenMiddleSixthSupport.olean.gz"
    need(regular(gz) and gz.stat().st_size == MIDDLE_GZIP_BYTES and digest(gz) == MIDDLE_GZIP_SHA,
         "Published original lossless gzip differs")
    return target


def validate_accepted36(packet, pins, helper, restore, baseline):
    original = packet / "original35"
    old_pins = read_json(original / "gate_pins.json")
    for name, sha in old_pins["files"].items():
        need(pins["files"].get("original35/" + name) == sha
             and regular(original / relative(name)) and digest(original / name) == sha,
             "Archived actual bootstrap pin differs: " + name)
    old_review = read_json(original / "INDEPENDENT_CONTROL_REVIEW.json")
    need(old_pins["enabled"] is True and old_pins["new_scope"] == baseline.SCOPE
         and old_pins["limits"] == LIMITS
         and old_review["status"] == "PASS_MIDDLE_REPAIR_FIVE_NINE35_SOURCE_CONTROL_REVIEW_INACTIVE"
         and old_review["approved_scope"] == baseline.SCOPE
         and old_review["approved_limits"] == LIMITS
         and old_review["approved_code_sha256"] == {n: old_pins["files"][n] for n in baseline.CODE}
         and old_review["approved_immutable_input_sha256"] ==
             {n: s for n, s in old_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and old_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": old_pins["files"]["INDEPENDENT_CONTROL_REVIEW.json"]},
         "Genuine original source/control approval was not preserved")
    old_handoff, old_manifest, old_modules, old_graph = baseline.validate_original_authority(
        original, old_pins, helper, restore)
    accepted = validate_middle_component(packet, pins, helper, old_manifest, old_modules)
    handoff = read_json(packet / "INPUTS36_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    expected_middle = {
        "module": MIDDLE,
        "imports": ["P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual"],
        "source": {"kind": "packet_file", "file": "accepted_middle/OuterElevenMiddleSixthSupport.lean",
                   "bytes": 50431, "sha256": MIDDLE_SOURCE_SHA, "original_mode": None},
        "object": {"kind": "packet_gzip", "file": "accepted_middle/OuterElevenMiddleSixthSupport.olean.gz",
                   "compressed_bytes": MIDDLE_GZIP_BYTES, "compressed_sha256": MIDDLE_GZIP_SHA,
                   "compressed_git_blob": "ec971c459ba67113b6f634ce7c3f431a498a98f8",
                   "bytes": MIDDLE_OBJECT_BYTES, "sha256": MIDDLE_OBJECT_SHA,
                   "raw_git_blob_identity": "62e3cba56982bac046ab18a1b5924364e5f04afa", "original_mode": None},
        "original_acceptance": {
            "cohort": "ORIGINAL_MIDDLE_COMPONENT_51842450529_1", "evidence_commit": ORIGINAL_EVIDENCE,
            "source_commit": ORIGINAL_BOOTSTRAP, "run": 51842450529, "attempt": 1,
            "run_receipt_sha256": MIDDLE_RUN_SHA, "accepted_target": accepted,
            "original_batch_status": "failed", "trace_provider": None,
            "original_provider_replay_key": None, "canonical_acceptance_key": None,
            "new_ledger_membership": False,
            "current_install_mode": 292,
            "mode_qualification": "Original mode is unknown in the export manifest;0444 is current normalization only."}}
    expected_rows = sorted(old_manifest["imports"] + [expected_middle], key=lambda r: r["module"])
    need(handoff["schema"] == "p196-r64-five-nine-accepted36-handoff-v1"
         and handoff["scope"] == SCOPE
         and handoff["original35_manifest_sha256"] == digest(original / "accepted_imports.json")
         and handoff["original35_handoff_sha256"] == digest(original / "INPUTS35_HANDOFF.json")
         and handoff["original35"] == old_handoff["original35"]
         and handoff["accepted_middle"] == expected_middle
         and handoff["middle_reexecution"] is False
         and manifest["schema"] == "p196-r64-five-nine-accepted36-manifest-v1"
         and manifest["enabled"] is True and manifest["imports"] == expected_rows
         and manifest["providers"] == old_manifest["providers"]
         and manifest["records"] == old_manifest["records"] == []
         and manifest["project_prefixes"] == old_manifest["project_prefixes"]
         and manifest["standard_imports"] == old_manifest["standard_imports"]
         and manifest["accepted_roots"] == [MIDDLE]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["old_source_compilations"] == manifest["old_replays"] == manifest["canonical_key_updates"] == 0
         and manifest["authority"] == {
             "handoff_sha256": digest(packet / "INPUTS36_HANDOFF.json"),
             "original35_manifest_sha256": digest(original / "accepted_imports.json"),
             "original35_handoff_sha256": digest(original / "INPUTS35_HANDOFF.json"),
             "middle_run_sha256": MIDDLE_RUN_SHA, "middle_outcome_sha256": MIDDLE_OUTCOME_SHA,
             "middle_component_binding_sha256": digest(packet / "accepted_middle/COMPONENT_BINDING.json"),
             "restoration": "Unchanged archived original35 restorer, then bounded exact published-gzip data copy; no old proof execution."},
         "Exact thirty-five-plus-one accepted intake boundary differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    need(len(modules) == 36 and set(modules) == set(old_modules) | {MIDDLE}
         and graph == {**old_graph, MIDDLE: expected_middle["imports"]}
         and closure["scope"] == SCOPE and closure["accepted_graph"] == graph
         and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and closure["total_nodes"] == 37 and closure["accepted_project_edges"] == 65
         and closure["total_project_edges"] == 66 and closure["standard_edges"] == 5
         and sum(helper.project(d) for ds in graph.values() for d in ds) == 65
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 66
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Exact thirty-six-plus-one source graph differs")
    seen, active = set(), set()
    def visit(name):
        if not helper.project(name):
            need(name == "Std", "Unexpected external import")
            return
        need(name in full_graph and name not in active, "Missing or cyclic project import")
        if name in seen:
            return
        active.add(name)
        for dep in full_graph[name]:
            visit(dep)
        active.remove(name)
        seen.add(name)
    visit(EXACT_TARGETS[0][0])
    need(seen == set(full_graph) and closure["all_reachable"] is True
         and closure["acyclic"] is True and closure["missing"] == [], "Unreachable input or target")
    return handoff, manifest, modules, graph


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
    required = set(CODE) | {"WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS36_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json", "source_provenance/SOURCE_REPAIR.json",
        "accepted_middle/OuterElevenMiddleSixthSupport.lean", "accepted_middle/ImportedAudit.lean",
        "accepted_middle/OuterElevenMiddleSixthSupport.olean.gz", "accepted_middle/run.json",
        "accepted_middle/OUTCOME.json", "accepted_middle/COMPONENT_BINDING.json",
        "accepted_middle/export-manifest.json", "original35/gate_pins.json"}
    need(required.issubset(files), "Missing frozen immutable authorities")
    actual = set()
    for path in packet.rglob("*"):
        need(not path.is_symlink(), "Linked packet entry")
        if path.is_file():
            actual.add(path.relative_to(packet).as_posix())
    need(actual == set(files) | {"gate_pins.json"}, "Unlisted or missing packet file")
    frozen = {str(packet / "gate_pins.json"): digest(packet / "gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(re.fullmatch("[0-9a-f]{64}", expected) is not None and regular(path)
             and digest(path) == expected, "Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name, value in EXACT_HELPERS.items())
         and files["original35/run_gate.py"] == ORIGINAL35_CONTROLLER_SHA,
         "Previously accepted validators changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name: value for name, value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1 and review.get("status") ==
         "PASS_FIVE_NINE_SCALAR_REPAIR36_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS36_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
              "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
              "sha256": files["accepted_imports.json"], "expected_import_count": 36},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen" and claim.get("fence") == 1
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and pins.get("native_task_fence") == 1, "Exact owned task/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS)
         and len(targets) == 1, "Exact one new source/audit pair differs")
    target = targets[0]
    endpoint = EXACT_ENDPOINTS[target["module"]]
    need(target["endpoints"] == [endpoint] and target["audit_print_names"] == {endpoint: endpoint}
         and target["source_imports"] == [MIDDLE] and target["audit_imports"] == [target["module"]],
         "Selected single endpoint/dependency mapping differs")
    for role in ("source", "audit"):
        path = packet / relative(target[role + "_file"])
        need(files[target[role + "_file"]] == target[role + "_sha256"]
             and helper.imports(path.read_text()) == target[role + "_imports"],
             "Selected source/audit bytes or imports differ")
    source = (packet / target["source_file"]).read_text()
    audit = (packet / target["audit_file"]).read_text()
    source_review = read_json(packet / "source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json")
    source_bindings = read_json(packet / "source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json")
    need(files["source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "1f4b37d6e9b22018910e0046504a31342a25dec3dbf930eb9f7d27609af683aa"
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == "39d6a4ea124e75b166b32242e2650053b59447e9"
         and source_review["source"]["sha256"] == target["source_sha256"]
         and source_review["audit"]["sha256"] == target["audit_sha256"]
         and source_review["endpoint"] == endpoint
         and source_review["exact_source_scope"]["new_modules"] == 1
         and source_review["exact_source_scope"]["endpoints"] == 1
         and source_review["exact_source_scope"]["prospective_accepted_inputs"] == 36
         and source_review["independent_bindings"]["sha256"] ==
             files["source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json"]
         and source_bindings["candidate"] == source_review["candidate"]["commit"]
         and source_bindings["all_pass"] is True,
         "Genuine complete current source review differs")
    short = endpoint.split(".")[-1]
    start = source.index("theorem " + short + "\n") + len("theorem " + short + "\n")
    literal = source[start:source.index(":= by", start)].rstrip()
    audit_literal = audit[audit.index("example\n") + len("example\n"):audit.index(" :=\n")].rstrip()
    endpoint_rows = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(literal == audit_literal == source_review["public_contract"]["literal_type"]
         and len(endpoint_rows) == 1 and endpoint_rows[0]["endpoint"] == endpoint
         and endpoint_rows[0]["literal_type"] == literal and endpoint_rows[0]["full_literal_audit"] == audit
         and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$", audit) == [endpoint]
         and len(re.findall(r"(?m)^theorem ", source)) == 1
         and not re.search(r"\b(sorry|admit|native_decide|axiom|unsafe)\b|#eval|run_cmd|run_tac", source),
         "Complete original public type, audit or proof-safety boundary differs")
    change = read_json(packet / "source_provenance/SOURCE_REPAIR.json")
    prior = (packet / "original35/sources/OuterElevenFiveNineFuture.lean.txt").read_text()
    forward = prior
    for row in change["exact_private_proof_replacements"]:
        need(forward.count(row["old"]) == 1, "Source forward span is not unique")
        forward = forward.replace(row["old"], row["new"], 1)
    reverse = source
    for row in reversed(change["exact_private_proof_replacements"]):
        need(reverse.count(row["new"]) == 1, "Source inverse span is not unique")
        reverse = reverse.replace(row["new"], row["old"], 1)
    need(len(change["exact_private_proof_replacements"]) == 2 and forward == source and reverse == prior,
         "The exact two private-proof repair inverse differs")
    baseline = load_original35(packet)
    handoff, manifest, modules, graph = validate_accepted36(packet, pins, helper, restore, baseline)
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and files["runtime_manifest.json"] == RUNTIME_SHA, "Exact full runtime differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def restore_and_bind36(packet, cache_root, import_root, old_import_root, evidence_root,
                       handoff, manifest, modules, helper, restore, frozen):
    baseline = load_original35(packet)
    old_packet = packet / "original35"
    old_pins = read_json(old_packet / "gate_pins.json")
    old_handoff, old_manifest, old_modules, _ = baseline.validate_original_authority(
        old_packet, old_pins, helper, restore)
    old_evidence = evidence_root / "original35"
    old_snapshot = restore.restore_accepted_imports(old_packet, cache_root, old_import_root, old_evidence)
    _, old_intake = baseline.bind_restored(old_packet, cache_root, old_import_root, old_evidence,
        old_snapshot, old_handoff, old_manifest, old_modules, helper, frozen)
    need(not import_root.exists() and not import_root.is_symlink(), "Current36 import root must be fresh")
    import_root.mkdir(parents=True, exist_ok=False)
    snapshot, plan, intake_rows = {}, {}, []
    old_by_name = {r["module"]: r for r in old_intake["modules"]}
    for name, row in old_modules.items():
        source = evidence_root / helper.module_path(name, ".lean")
        obj = import_root / helper.module_path(name, ".olean")
        restore.copy_exact(old_evidence / helper.module_path(name, ".lean"), source,
                           row["source"]["sha256"], row["source"]["bytes"])
        restore.copy_exact(old_import_root / helper.module_path(name, ".olean"), obj,
                           row["object"]["sha256"], row["object"]["bytes"])
        item = dict(old_by_name[name], source_path=str(source), object_path=str(obj))
        intake_rows.append(item)
        frozen[str(source)] = row["source"]["sha256"]
        frozen[str(old_import_root / helper.module_path(name, ".olean"))] = row["object"]["sha256"]
        key = helper.module_path(name, ".olean").as_posix()
        snapshot[key] = row["object"]["sha256"]
        plan[key] = {"target": str(obj), "object_sha256": row["object"]["sha256"]}
    row = modules[MIDDLE]
    source = evidence_root / helper.module_path(MIDDLE, ".lean")
    obj = import_root / helper.module_path(MIDDLE, ".olean")
    compressed = packet / row["object"]["file"]
    need(regular(compressed) and compressed.stat().st_size == MIDDLE_GZIP_BYTES
         and digest(compressed) == MIDDLE_GZIP_SHA, "Frozen gzip changed before bounded decode")
    restore.copy_exact(packet / row["source"]["file"], source, MIDDLE_SOURCE_SHA, 50431)
    obj.parent.mkdir(parents=True, exist_ok=True)
    need(not obj.exists() and not obj.is_symlink(), "Middle object must be a fresh data copy")
    count, sha = 0, hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(MIDDLE_OBJECT_BYTES).encode() + b"\0")
    with gzip.open(compressed, "rb") as inp, obj.open("xb") as out:
        while True:
            block = inp.read(min(1048576, MIDDLE_OBJECT_BYTES - count + 1))
            if not block:
                break
            count += len(block)
            need(count <= MIDDLE_OBJECT_BYTES, "Original gzip exceeds exact raw-byte bound")
            sha.update(block)
            git.update(block)
            out.write(block)
    need(count == MIDDLE_OBJECT_BYTES and sha.hexdigest() == MIDDLE_OBJECT_SHA
         and git.hexdigest() == "62e3cba56982bac046ab18a1b5924364e5f04afa"
         and digest(obj) == MIDDLE_OBJECT_SHA, "Original gzip/raw object identity differs")
    obj.chmod(0o444)
    need(stat.S_IMODE(obj.stat().st_mode) == stat.S_IMODE(source.stat().st_mode) == 0o444
         and helper.imports(source.read_text()) == row["imports"],
         "Current Middle readonly mode or source import differs")
    key = helper.module_path(MIDDLE, ".olean").as_posix()
    snapshot[key] = MIDDLE_OBJECT_SHA
    plan[key] = {"target": str(obj), "object_sha256": MIDDLE_OBJECT_SHA}
    frozen[str(source)] = MIDDLE_SOURCE_SHA
    intake_rows.append({"module": MIDDLE, "imports": row["imports"],
        "source_path": str(source), "source_sha256": MIDDLE_SOURCE_SHA, "source_bytes": 50431,
        "object_path": str(obj), "object_sha256": MIDDLE_OBJECT_SHA, "object_bytes": MIDDLE_OBJECT_BYTES,
        "source_provider": row["source"], "object_provider": row["object"],
        "original_acceptance": row["original_acceptance"],
        "original_source_mode": None, "original_object_mode": None, "current_normalized_mode": 292})
    need(len(snapshot) == len(plan) == len(intake_rows) == 36
         and set(snapshot) == set(helper.module_path(n, ".olean").as_posix() for n in modules),
         "Exact current36 intake inventory differs")
    restore.freeze_imports(import_root)
    need(restore.verify_unchanged(import_root, snapshot)
         and restore.verify_unchanged(old_import_root, old_snapshot),
         "Original35 or current36 objects/modes changed during data copy")
    intake = {"schema": "p196-r64-five-nine-accepted36-intake-v1", "status": "passed",
        "native_commands_run": 0, "middle_compilations": 0, "middle_replays": 0,
        "modules": sorted(intake_rows, key=lambda r: r["module"]), "object_snapshot": snapshot,
        "original35_intake_sha256": digest(old_evidence / "intake.json"),
        "original35_object_snapshot": old_snapshot,
        "manifest_sha256": digest(packet / "accepted_imports.json"),
        "middle_gzip_sha256": MIDDLE_GZIP_SHA, "middle_object_sha256": MIDDLE_OBJECT_SHA,
        "middle_raw_bytes": count, "middle_original_modes": None, "middle_current_mode": 292,
        "original_trace_key_fields_preserved": True, "canonical_key_updates": 0}
    restore.write_json(evidence_root / "intake.json", intake)
    for path in evidence_root.rglob("*"):
        if path.is_file() and not path.is_symlink():
            frozen[str(path)] = digest(path)
    return snapshot, plan, intake, old_snapshot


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
    old_import_root = import_root.with_name(import_root.name + "-original35")
    roots = (work, import_root, old_import_root, cache_root, packet, runtime_root)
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
    old_snapshot = None

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    def postcheck(partial=None):
        result = helper.check_state(object_root, plan, objects, frozen, partial)
        result["restored_objects"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed", "count": len(snapshot)}
        result["original35_objects"] = {"status": "passed" if restore.verify_unchanged(old_import_root, old_snapshot) else "failed", "count": len(old_snapshot)}
        if (result["restored_objects"]["status"] != "passed"
                or result["original35_objects"]["status"] != "passed"):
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
        snapshot, plan, intake, old_snapshot = restore_and_bind36(
            packet, cache_root, import_root, old_import_root, evidence_root,
            handoff, manifest, modules, helper, restore, frozen)
        record.update(accepted_import_snapshot=snapshot, accepted_import_links=plan,
                      accepted_import_count=len(plan), original35_count=35, accepted91_count=0, accepted_middle_count=1,
                      original35_import_root=str(old_import_root), original35_import_snapshot=old_snapshot,
                      old_middle_source_compilations=0, old_middle_replays=0,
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
        record["acceptance_scope"] = "Only the one repaired FiveNine full-type endpoint; original35 and the accepted Middle object are unchanged inputs, with no old proof execution, canonical ledger/key or main publication."
        save()
        return 0
    except Exception as exc:
        record["status"], record["failure"] = "failed", str(exc)
        if plan is not None:
            try:
                record["failure_postcheck"] = helper.check_state(object_root, plan, objects, frozen)
                record["failure_import_modes"] = {"status": "passed" if restore.verify_unchanged(import_root, snapshot) else "failed"}
                record["failure_original35_modes"] = {"status": "passed" if restore.verify_unchanged(old_import_root, old_snapshot) else "failed"}
                if runtime_context is not None:
                    record["failure_runtime_postcheck"] = helper.verify_runtime_inventory(*runtime_context)
            except Exception as extra:
                record["failure_postcheck"] = {"status": "failed", "failure": str(extra)}
        save()
        raise


if __name__ == "__main__":
    sys.exit(main())
