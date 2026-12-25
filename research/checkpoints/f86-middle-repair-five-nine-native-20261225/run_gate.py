#!/usr/bin/env python3
"""Repaired Middle then FiveNine; thirty-five original accepted imports are restored without execution."""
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
SCHEMA = "p196-r64-middle-repair-five-nine-native-v1"
EXACT_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport",
     "d618a9434c14472872dd9233c145e1bd703f52ac76d4a7e82b9fca5933224092",
     "6ff57ba3cb646c809761a907043698c8bfe4f8c663eea0908be442514f8ef9e0"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenFiveNineFuture",
     "97e8d8ffe29c48a8909dcba7314316c0e64d523f00cabdd274a4af89517a21b1",
     "106d99bbcd54c85370bf9be08e6a8251ad67af9f08eb87b12ef1e3c980b5962e"),
)
EXACT_ENDPOINTS = {
    EXACT_TARGETS[0][0]: EXACT_TARGETS[0][0] + ".actual196_0001000_eleven_middle_sixth_support",
    EXACT_TARGETS[1][0]: EXACT_TARGETS[1][0] + ".actual196_0001000_eleven_five_nine_future",
}
TASK = "p196-r64-middle-repair-five-nine-native-35-2-2"
BRANCH = "research/f86-middle-five-nine-repair-retry5-20261225"
SCOPE = {"accepted_inputs": 35, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py")
EXACT_HELPERS = {
    "runtime_helpers.py": "9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429",
    "restore_imports.py": "0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802",
    "consumer_runtime_hydrate.py": "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",
}
RUNTIME_SHA = "7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"
RUNTIME_RECORD_SHA = "8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229"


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


def expected_row(original, cohort, context_hash=None):
    def member(row):
        return {"kind": "archive_member", "archive": "original_r92_35",
                "member": row["path"], "bytes": row["bytes"],
                "sha256": row["sha256"], "original_mode": row["mode"]}
    if cohort == "R92_ORIGINAL35":
        return {"module": original["module"], "imports": original["imports"],
                "source": member(original["source_records"][0]),
                "object": member(original["object"]),
                "original_acceptance": {
                    "cohort": cohort, "original_record": original,
                    "current_context_review_sha256": context_hash,
                    "trace_provider": member(original["trace"]) if original["trace"] is not None else None,
                    "source_alias_providers": [member(r) for r in original["source_records"][1:]],
                    "original_provider_replay_key": original["original_provider_replay_key"],
                    "new_ledger_membership": False}}
    def repository_file(row):
        return {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
                "commit": original["carrier_commit"], "path": row["path"],
                "git_blob": row["git_blob"], "bytes": row["bytes"],
                "sha256": row["sha256"], "original_mode": row["original_mode"]}
    return {"module": original["module"], "imports": original["imports"],
            "source": repository_file(original["source"]), "object": repository_file(original["object"]),
            "original_acceptance": {
                "cohort": cohort, "original_record": original, "trace_provider": None,
                "original_provider_replay_key": None, "canonical_acceptance_key": None,
                "new_ledger_membership": False}}


def validate_original_authority(packet, pins, helper, restore):
    handoff = read_json(packet / "INPUTS40_HANDOFF.json")
    need(handoff["schema"] == "p196-r64-fourteen-exclusion-accepted40-input-handoff-v1"
         and handoff["status"] == "SOURCE_AND_ACCEPTED_INPUT_METADATA_HANDOFF_NOT_NEW_NATIVE_ACCEPTANCE",
         "Original forty-input handoff identity differs")
    old = handoff["original35"]["records"]
    extra = handoff["additional5"]
    need(len(old) == 35 and len(extra) == 5
         and len({r["module"] for r in old + extra}) == 40,
         "Exactly the original35 plus accepted5 are required")
    original = read_json(packet / "authority/R92_INPUTS35.json")
    need(original["imports"] == old, "Original35 records were rewritten")
    context = read_json(packet / "authority/R92_CONTEXT_RUN.json")
    review = read_json(packet / "authority/R92_CONTEXT_REVIEW.json")
    identities = read_json(packet / "authority/R92_ORIGINAL35_IDENTITIES.json")
    need(review["status"] == "PASS_R92_ORIGINAL24_CURRENT_CONTEXT_ACTUAL_REVIEW"
         and review["original"]["run"] == 51742886431
         and review["original"]["bootstrap"] == "44a93eb7e759c8791924eaf85fc6a8473dcb6c59"
         and review["original"]["run_receipt"]["sha256"] == digest(packet / "authority/R92_CONTEXT_RUN.json")
         and review["current_runtime"]["manifest_sha256"] == RUNTIME_SHA,
         "Genuine R92 current-context acceptance is not bound")
    need(context["schema"] == "p196-r64-r92-context-replay-receipt-v1"
         and context["status"] == "passed" and context["source_commit"] == review["original"]["bootstrap"]
         and context["native_processes_started"] == 24 and context["native_launch_attempts"] == 24
         and context["completed_original_context_targets"] == 24
         and context["pending_original_context_targets"] == 0
         and context["current_boundary_modules"] == 11 and len(context["stages"]) == 24,
         "Original twenty-four actual context checks were not completed")
    need(all(context[k] == 0 for k in ("old_source_compilations", "new_theorem_credit", "canonical_key_updates"))
         and context["original_compiler_binary_sha256"] is None
         and context["original_full_std_inventory"] is None
         and context["original_unknown_runtime_fields_preserved"] is True
         and context["context_compatibility"]["original_keys_relabelled"] is False,
         "Historical unknowns or original acceptance keys were strengthened")
    selected = {helper.module_path(r["module"], ".olean").as_posix(): r["object"]["sha256"] for r in old}
    sources = {r["module"]: r["source_sha256"] for r in old}
    need(context["selected_object_hashes"] == selected and context["selected_source_hashes"] == sources
         and context["context_compatibility"]["selected_objects"] == selected,
         "R92 source/object identities differ from actual accepted context")
    expected_targets = {r["module"] for r in old if not r["current212_present"]}
    need(len(expected_targets) == 24 and {r["module"] for r in context["stages"]} == expected_targets,
         "Exactly the prior pending24 context objects must have passed")
    for stage in context["stages"]:
        obj = selected[helper.module_path(stage["module"], ".olean").as_posix()]
        pc = stage["postcheck"]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and stage["object_sha256_before"] == obj == stage["object_sha256_after"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == 35
             and pc["failures"] == [] and pc["runtime"]["status"] == "passed"
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["expected_records_sha256"] == RUNTIME_RECORD_SHA,
             "Original current-context stage or runtime preservation failed")
    index = {r["module"]: r for r in identities["records"]}
    need(len(index) == 35, "Original35 independent identity set differs")
    for row in old:
        identity = index[row["module"]]
        need(identity["source"]["sha256"] == row["source_sha256"]
             and identity["object"]["sha256"] == row["object"]["sha256"]
             and identity["object"]["bytes"] == row["object"]["bytes"]
             and identity["trace"] == row["trace"]
             and identity["original_provider_replay_key"] == row["original_provider_replay_key"],
             "Independent original35 identity differs")
    selection = read_json(packet / "INPUTS35_HANDOFF.json")
    need(selection["schema"] == "p196-r64-middle-repair-five-nine-accepted35-input-handoff-v1"
         and selection["status"] == "SOURCE_AND_ACCEPTED_INPUT_METADATA_HANDOFF_NOT_NEW_NATIVE_ACCEPTANCE"
         and selection["scope"] == SCOPE
         and selection["original40_handoff_sha256"] == digest(packet / "INPUTS40_HANDOFF.json")
         and selection["original35"] == handoff["original35"]
         and selection["additional_accepted_inputs"] == [],
         "Exactly the unchanged original35 authority is required")
    selected_by_name = {r["module"]: r for r in old}
    need(len(selected_by_name) == 35
         and selection["omitted_original40_modules"] == sorted(r["module"] for r in extra),
         "Thirty-five selected identities or omitted-five boundary differs")
    manifest = read_json(packet / "accepted_imports.json")
    expected = [expected_row(r, "R92_ORIGINAL35", digest(packet / "authority/R92_CONTEXT_REVIEW.json")) for r in old]
    need(manifest["imports"] == sorted(expected, key=lambda r: r["module"])
         and manifest["records"] == [] and manifest["pending_roots"] == []
         and manifest["context_conflicts"] == [] and manifest["pending_producers"] == []
         and manifest["accepted_roots"] == selection["closure"]["direct_imports"],
         "Executable thirty-five-input projection differs from retained original authority")
    archive = handoff["original35"]["archive"]
    need(manifest["providers"] == {"original_r92_35": {
        "kind": "artifact", "repository": "taco-jpg/p196-algorithm",
        "artifact_id": archive["artifact_id"], "bytes": archive["bytes"],
        "sha256": archive["sha256"], "format": "zip", "original_run": archive["run_id"]}},
        "Original artifact provider changed")
    need(manifest["authority"] == {
        "handoff_sha256": digest(packet / "INPUTS35_HANDOFF.json"),
        "original40_handoff_sha256": digest(packet / "INPUTS40_HANDOFF.json"),
        "r92_context_review_sha256": digest(packet / "authority/R92_CONTEXT_REVIEW.json"),
        "r92_context_run_sha256": digest(packet / "authority/R92_CONTEXT_RUN.json"),
        "middle_public_api_sha256": digest(packet / "authority/MIDDLE_PUBLIC_API_TYPES.json"),
        "middle_original_source_graph_sha256": digest(packet / "authority/MIDDLE_SOURCE_CLOSURE.original.json"),
        "middle_repair_delta_sha256": digest(packet / "source_provenance/middle_repair/EXACT_SOURCE_DELTA.json"),
        "five_nine_original_source_graph_sha256": digest(packet / "authority/FIVE_NINE_SOURCE_CLOSURE.original.json"),
        "five_nine_public_type_sha256": digest(packet / "authority/FIVE_NINE_PUBLIC_TYPE.json"),
        "validation": "Controller validates all retained original35 authority bodies and exact module/source/object pairs before this unchanged restorer is called."},
        "Original and selected authority file map differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    target_graph = {row["module"]: row["source_imports"] for row in pins["targets"]}
    full_graph = {**graph, **target_graph}
    middle_api = read_json(packet / "authority/MIDDLE_PUBLIC_API_TYPES.json")
    middle_graph = read_json(packet / "authority/MIDDLE_SOURCE_CLOSURE.original.json")
    original_middle_rows = read_json(packet / "authority/MIDDLE_ORIGINAL35_INPUT_RECORDS.json")
    original_middle_sha = "64fa4f42c5226764f5f1ec10d41a8b39822528bac37ce5a67966aeebdda8c9f9"
    middle_old = [row for row in middle_graph["nodes"]
                  if row["module"] != EXACT_TARGETS[0][0]]
    middle_new = [row for row in middle_graph["nodes"]
                  if row["module"] == EXACT_TARGETS[0][0]]
    need(middle_api["public_theorem"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and middle_api["full_literal_audit"] == (packet / pins["targets"][0]["audit_file"]).read_text()
         and middle_graph["new_module"] == EXACT_TARGETS[0][0]
         and middle_graph["new_module_source_sha256"] == original_middle_sha
         and middle_graph["direct_imports"] == pins["targets"][0]["source_imports"]
         and middle_graph["accepted_import_count"] == 35
         and middle_graph["new_module_count"] == 1 and middle_graph["graph_node_count"] == 36
         and middle_graph["external_imports"] == ["Std"]
         and middle_graph["all_reachable"] is True and middle_graph["acyclic"] is True
         and middle_graph["missing"] == []
         and len(middle_old) == 35 and len(middle_new) == 1
         and {r["module"]: r["imports"] for r in middle_old} == graph
         and {r["module"]: r["source_sha256"] for r in middle_old} == sources
         and {r["module"]: r["object_sha256"] for r in middle_old} ==
             {r["module"]: r["object"]["sha256"] for r in old}
         and middle_new[0]["imports"] == pins["targets"][0]["source_imports"]
         and middle_new[0]["source_sha256"] == original_middle_sha
         and middle_new[0]["object_sha256"] is None
         and original_middle_rows["imports"] == manifest["imports"],
         "Original Middle source/API/graph/input identity differs")
    consumer_graph = read_json(packet / "authority/FIVE_NINE_SOURCE_CLOSURE.original.json")
    consumer_old = [r for r in consumer_graph["nodes"] if r["module"] in modules]
    consumer_pending = [r for r in consumer_graph["nodes"] if r["module"] == EXACT_TARGETS[0][0]]
    consumer_new = [r for r in consumer_graph["nodes"] if r["module"] == EXACT_TARGETS[1][0]]
    need(consumer_graph["new_module"] == EXACT_TARGETS[1][0]
         and consumer_graph["new_module_source_sha256"] == EXACT_TARGETS[1][1]
         and consumer_graph["direct_imports"] == [EXACT_TARGETS[0][0]]
         and consumer_graph["accepted_import_count"] == 35
         and consumer_graph["pending_import_count"] == 1 and consumer_graph["total_import_count"] == 36
         and consumer_graph["new_module_count"] == 1 and consumer_graph["graph_node_count"] == 37
         and consumer_graph["external_imports"] == ["Std"]
         and consumer_graph["all_reachable"] is True and consumer_graph["acyclic"] is True
         and consumer_graph["missing"] == [] and len(consumer_graph["nodes"]) == 37
         and len(consumer_old) == 35 and len(consumer_pending) == 1 and len(consumer_new) == 1
         and {r["module"]: r["imports"] for r in consumer_old} == graph
         and {r["module"]: r["source_sha256"] for r in consumer_old} == sources
         and {r["module"]: r["object_sha256"] for r in consumer_old} ==
             {r["module"]: r["object"]["sha256"] for r in old}
         and consumer_pending[0]["imports"] == pins["targets"][0]["source_imports"]
         and consumer_pending[0]["source_sha256"] == original_middle_sha
         and consumer_pending[0]["object_sha256"] is None and consumer_pending[0]["acceptance"] is None
         and consumer_new[0]["imports"] == [EXACT_TARGETS[0][0]]
         and consumer_new[0]["source_sha256"] == EXACT_TARGETS[1][1]
         and consumer_new[0]["object_sha256"] is None
         and all(name not in modules for name, _, _ in EXACT_TARGETS),
         "Original FiveNine graph or pending Middle identity was promoted or rewritten")
    need(len(modules) == 35 and graph == closure["accepted_graph"]
         and set(modules) == set(selection["closure"]["modules"])
         and len(selection["closure"]["modules"]) == 35
         and closure["accepted_project_edges"] == 64
         and sum(helper.project(d) for r in modules.values() for d in r["imports"]) == 64
         and closure["total_nodes"] == 37 and closure["total_project_edges"] == 66
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 66
         and closure["graph"] == full_graph and closure["target_graph"] == target_graph
         and closure["scope"] == SCOPE
         and selection["closure"]["missing"] == []
         and selection["closure"]["original35_not_needed"] == [],
         "Exact thirty-five-plus-two source graph is not closed")
    reached, active = set(), set()
    def visit(name):
        if not helper.project(name):
            need(name == "Std", "Unexpected external import")
            return
        need(name in full_graph and name not in active, "Missing or cyclic project import")
        if name in reached:
            return
        active.add(name)
        for child in full_graph[name]:
            visit(child)
        active.remove(name)
        reached.add(name)
    for name, _, _ in EXACT_TARGETS:
        visit(name)
    need(reached == set(full_graph), "Unreachable extra source or object was selected")
    direct = list(dict.fromkeys(d for ds in target_graph.values() for d in ds))
    chain = {"producer": EXACT_TARGETS[0][0], "consumer": EXACT_TARGETS[1][0],
             "producer_stage_requirement": ["compile", "official_replay", "imported_audit"],
             "same_object": True, "preaccepted_producer": False,
             "expected_producer_object_before_run": None}
    need(selection["all_target_direct_imports"] == direct
         and selection["closure"]["direct_imports"] == [d for d in direct if d in modules]
         and target_graph == {
             EXACT_TARGETS[0][0]: ["P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual"],
             EXACT_TARGETS[1][0]: [EXACT_TARGETS[0][0]]}
         and closure["sequential_new_dependency"] == chain
         and selection["sequential_new_dependency"] == chain,
         "Accepted-only roots or ordered new Middle dependency differs")
    return selection, manifest, modules, graph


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
        "WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS40_HANDOFF.json", "INPUTS35_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "source_reviews/MIDDLE_REPAIR_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_REPAIR_INDEPENDENT_STATIC_BINDINGS.json",
        "source_reviews/MIDDLE_PROGRESS_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_SCALAR_CONTEXT_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_SCALAR_CONTEXT_INDEPENDENT_REVIEW_BINDINGS.json",
        "source_reviews/MIDDLE_SIMPLIFICATION_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_SIMPLIFICATION_INDEPENDENT_BINDINGS.json",
        "source_reviews/MIDDLE_NAT_TABLE_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_NAT_TABLE_INDEPENDENT_BINDINGS.json",
        "source_provenance/middle_concrete_nat_table/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_concrete_nat_table/draft/OuterElevenMiddleSixthSupport.lean.txt",
        "source_provenance/middle_concrete_nat_table/original/OuterElevenMiddleSixthSupport.lean.txt",
        "source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_DIAGNOSTIC_RECEIPT.json",
        "source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_RUNTIME_BEFORE.json",
        "source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_RUNTIME_AFTER.json",
        "source_provenance/middle_concrete_nat_table/diagnostic/variant01/FiniteDiagnostic01.lean",
        "source_provenance/middle_concrete_nat_table/diagnostic/variant01/FiniteDiagnostic01.compile.log",
        "actual_51835349576_1/FAILURE_DIAGNOSTIC.json",
        "actual_51835349576_1/ROOT_SEMANTIC_CHECKS.json",
        "actual_51835349576_1/r64-middle-five-nine-native/evidence/run.json",
        "actual_51835349576_1/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log",
        "actual_51835349576_1/r64-middle-five-nine-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenMiddleSixthSupport.lean",
        "source_provenance/middle_finite_simp/SOURCE_DELTA.json",
        "source_provenance/middle_finite_simp/draft/OuterElevenMiddleSixthSupport.lean.txt",
        "actual_51827954168_1/OUTCOME.json",
        "actual_51827954168_1/original/r64-middle-five-nine-native/evidence/run.json",
        "actual_51827954168_1/original/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log",
        "actual_51827954168_1/original/r64-middle-five-nine-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenMiddleSixthSupport.lean",
        "source_reviews/MIDDLE_CONJUNCTION_LEAF_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_CONJUNCTION_LEAF_INDEPENDENT_BINDINGS.json",
        "source_provenance/middle_conjunction_leaf/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_conjunction_leaf/prior/OuterElevenMiddleSixthSupport.failed.lean.txt",
        "source_provenance/middle_conjunction_leaf/draft/OuterElevenMiddleSixthSupport.lean.txt",
        "actual_51821660472_1/OUTCOME.json",
        "actual_51821660472_1/original/r64-middle-five-nine-native/evidence/run.json",
        "actual_51821660472_1/original/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log",
        "source_reviews/MIDDLE_FINITE_QUANTIFIER_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/MIDDLE_FINITE_QUANTIFIER_INDEPENDENT_BINDINGS.json",
        "source_provenance/middle_finite_quantifier/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_finite_quantifier/prior/OuterElevenMiddleSixthSupport.failed.lean.txt",
        "source_provenance/middle_finite_quantifier/draft/OuterElevenMiddleSixthSupport.lean.txt",
        "actual_51816486139_1/OUTCOME.json",
        "actual_51816486139_1/r64-middle-five-nine-native/evidence/run.json",
        "actual_51816486139_1/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log",
        "source_provenance/middle_progress/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_progress/draft/OuterElevenMiddleSixthSupport.lean.txt",
        "source_provenance/middle_repair/draft/OuterElevenMiddleSixthSupport.lean.txt",
        "source_provenance/middle_scalar_context/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_scalar_context/prior/OuterElevenMiddleSixthSupport.diagnostic.lean.txt",
        "diagnostic_actual_51810626982_1/r64-middle-progress-native/evidence/OuterElevenMiddleSixthSupport.compile.log",
        "diagnostic_actual_51810626982_1/OUTCOME.json",
        "prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_SOURCE_REVIEW.json",
        "prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_BINDINGS.json",
        "source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json",
        "authority/MIDDLE_PUBLIC_API_TYPES.json", "authority/MIDDLE_SOURCE_CLOSURE.original.json",
        "authority/MIDDLE_ORIGINAL35_INPUT_RECORDS.json",
        "authority/FIVE_NINE_SOURCE_CLOSURE.original.json", "authority/FIVE_NINE_PUBLIC_TYPE.json",
        "source_provenance/middle_repair/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_repair/prior/OuterElevenMiddleSixthSupport.original.lean.txt",
        "SOURCE_DEPENDENCY_BRIDGE.json",
        "INDEPENDENT_CONTROL_REVIEW.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "authority/R92_INPUTS35.json", "authority/R92_CONTEXT_RUN.json",
        "authority/R92_CONTEXT_REVIEW.json", "authority/R92_ORIGINAL35_IDENTITIES.json"}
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
         and review.get("status") == "PASS_MIDDLE_REPAIR_FIVE_NINE35_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS35_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 35},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen" and claim.get("fence") == 3
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and pins.get("native_task_fence") == 3,
         "Exact owned task/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS),
         "Exact two new source/audit pairs differ")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 2 and len({r["endpoint"] for r in endpoints}) == 2
         and [(r["module"], r["endpoint"]) for r in endpoints] == list(EXACT_ENDPOINTS.items()),
         "Two complete original endpoints differ")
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
    original_middle_sha = "64fa4f42c5226764f5f1ec10d41a8b39822528bac37ce5a67966aeebdda8c9f9"
    middle_baseline = read_json(packet / "prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_SOURCE_REVIEW.json")
    baseline_bindings = read_json(packet / "prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_BINDINGS.json")
    middle_review = read_json(packet / "source_reviews/MIDDLE_REPAIR_INDEPENDENT_SOURCE_REVIEW.json")
    middle_bindings = read_json(packet / "source_reviews/MIDDLE_REPAIR_INDEPENDENT_STATIC_BINDINGS.json")
    middle_api = read_json(packet / "authority/MIDDLE_PUBLIC_API_TYPES.json")
    repair = read_json(packet / "source_provenance/middle_repair/EXACT_SOURCE_DELTA.json")
    original_middle = packet / "source_provenance/middle_repair/prior/OuterElevenMiddleSixthSupport.original.lean.txt"
    need(files["prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "b1e054419e6fd2f115efc60c2069a6fc0221283b0c081176e858523cd322a2ed"
         and files["prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_BINDINGS.json"] ==
         "d34f9ec476ef464f819f020981452b0b0e5e5fa45f85ce437c9310a1f8441051"
         and middle_baseline["status"] == "PASS_UNCOMPILED"
         and middle_baseline["candidate"]["commit"] == "35e920553fc3a195236d3ed9d045eef8d057bf9a"
         and middle_baseline["source"]["module"] == EXACT_TARGETS[0][0]
         and middle_baseline["source"]["sha256"] == original_middle_sha
         and middle_baseline["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and middle_baseline["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and middle_baseline["independent_bindings"]["sha256"] ==
             files["prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_BINDINGS.json"]
         and baseline_bindings["full_literal_type_checks"]["source"]["sha256"] == original_middle_sha
         and baseline_bindings["full_literal_type_checks"]["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and baseline_bindings["full_literal_type_checks"]["literal_audit_expansion_exact_modulo_layout_whitespace"] is True
         and baseline_bindings["full_literal_type_checks"]["original_history_binders_exact"] is True
         and middle_api["type"] ==
             "theorem " + EXACT_ENDPOINTS[EXACT_TARGETS[0][0]].split(".")[-1] + endpoints[0]["literal_type"]
         and middle_api["full_literal_audit"] == endpoints[0]["full_literal_audit"]
         and middle_api["full_literal_audit"] == (packet / targets[0]["audit_file"]).read_text()
         and middle_baseline["exact_source_scope"]["accepted_imports"] == 35
         and middle_baseline["exact_source_scope"]["new_modules"] == 1
         and middle_baseline["exact_source_scope"]["new_public_endpoints"] == 1
         and middle_baseline["exact_source_scope"]["prospective_native_stages"] == 3
         and middle_baseline["new_acceptance"] is False,
         "Historical Middle independent source/type review differs")
    need(files["source_reviews/MIDDLE_REPAIR_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "dd2b7e25d3366c4aa3cf44f0ab6967f37a18808dd30d6f8a06a951aa77464b08"
         and files["source_reviews/MIDDLE_REPAIR_INDEPENDENT_STATIC_BINDINGS.json"] ==
         "0cb8147dfb3a3d5d3f028bab56be5b1572bf6855f4f693c0222694364972280e"
         and middle_review["status"] == "PASS_UNCOMPILED"
         and middle_review["candidate"]["commit"] == "16aeda30c105624db2a2bdf145b2b6a6a7b6930f"
         and middle_review["module"] == EXACT_TARGETS[0][0]
         and middle_review["source"]["sha256"] == middle_review["approved_source_sha256"] ==
              "56e738c6dc211571d528973740711d46804ce59e414c7c1ae1906ca683b3e284"
         and middle_review["audit"]["sha256"] == middle_review["approved_audit_sha256"] == EXACT_TARGETS[0][2]
         and middle_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and middle_review["scope"] == {
             "accepted_imports": 35, "new_modules": 1, "public_endpoints": 1,
             "new_endpoints_from_repair": 0, "prospective_native_stages": 3,
             "native_execution_authorized": False}
         and middle_review["publication"]["static_bindings"]["sha256"] ==
             files["source_reviews/MIDDLE_REPAIR_INDEPENDENT_STATIC_BINDINGS.json"]
         and middle_review["authorship"]["original_Middle_author"] == "cap_continuation"
         and middle_review["authorship"]["current_repair_author"] == "audit_existing"
         and middle_review["authorship"]["baseline_review"]["sha256"] ==
             files["prior_lower_middle/source_reviews/MIDDLE_INDEPENDENT_SOURCE_REVIEW.json"]
         and middle_review["delta"]["sha256"] ==
             files["source_provenance/middle_repair/EXACT_SOURCE_DELTA.json"]
         and middle_review["exact_change"]["replacement_count"] == 1
         and middle_review["exact_change"]["forward_and_reverse_exact"] is True
         and middle_review["exact_change"]["all_43_headers_identical"] is True
         and middle_review["exact_change"]["audit_identical"] is True
         and middle_review["limits"]["new_Middle_acceptance"] is False
         and middle_review["limits"]["replaced_declaration_is_observed_OOM_hotspot"] is False
         and middle_bindings["source_checks"]["forward_inverse"] is True
         and middle_bindings["source_checks"]["reverse_inverse"] is True
         and middle_bindings["source_checks"]["headers_equal"] is True
         and middle_bindings["source_checks"]["public_suffix_equal"] is True
         and middle_bindings["public_literal_audit"]["sha256"] == EXACT_TARGETS[0][2]
         and middle_bindings["native_or_predicate_evaluation"] is False,
         "Genuine changed-proof review or original authorship qualification differs")
    need(repair["replacement_count"] == 1 and len(repair["replacements"]) == 1
         and repair["original_source"]["sha256"] == digest(original_middle) == original_middle_sha
         and repair["candidate_source"]["sha256"] ==
              "56e738c6dc211571d528973740711d46804ce59e414c7c1ae1906ca683b3e284"
         and repair["unchanged"]["audit"]["sha256"] == EXACT_TARGETS[0][2],
         "Exact Middle proof-only source delta differs")
    replacement = repair["replacements"][0]
    original_text = original_middle.read_text()
    current_text = (packet / "source_provenance/middle_repair/draft/OuterElevenMiddleSixthSupport.lean.txt").read_text()
    need(original_text.count(replacement["old"]) == current_text.count(replacement["new"]) == 1
         and original_text.replace(replacement["old"], replacement["new"], 1) == current_text
         and current_text.replace(replacement["new"], replacement["old"], 1) == original_text,
         "Middle source forward/inverse comparison failed")
    diagnostic_review = read_json(packet / "source_reviews/MIDDLE_PROGRESS_INDEPENDENT_SOURCE_REVIEW.json")
    diagnostic_delta = read_json(packet / "source_provenance/middle_progress/EXACT_SOURCE_DELTA.json")
    diagnostic_path = packet / "source_provenance/middle_scalar_context/prior/OuterElevenMiddleSixthSupport.diagnostic.lean.txt"
    diagnostic_text = diagnostic_path.read_text()
    need(files["source_reviews/MIDDLE_PROGRESS_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "af33c89671d884704296e49754d72db2756459b6ac16a1980d86a11ad5d93403"
         and diagnostic_review["schema"] == 1 and diagnostic_review["status"] == "PASS_UNCOMPILED"
         and diagnostic_review["candidate"]["commit"] == "80b6c93c04db88663a6dfadde1ecc7369cc9d0a7"
         and diagnostic_review["source"]["sha256"] == digest(diagnostic_path) ==
             "414f6f329762c0dbdb7916a2417823fc30962596700262565c0cafb75007e46c"
         and diagnostic_review["source"]["bytes"] == diagnostic_path.stat().st_size == 48975
         and diagnostic_review["original_source"]["sha256"] == repair["candidate_source"]["sha256"]
         and diagnostic_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and diagnostic_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and diagnostic_text == (packet / "source_provenance/middle_progress/draft/OuterElevenMiddleSixthSupport.lean.txt").read_text()
         and diagnostic_delta["source_original"]["sha256"] == repair["candidate_source"]["sha256"]
         and diagnostic_delta["source_diagnostic"]["sha256"] == digest(diagnostic_path)
         and diagnostic_delta["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and len(diagnostic_delta["insertions"]) == 126,
         "Genuine diagnostic source review or exact historical source identities differ")
    # The reviewed insertion offsets are UTF-16 code units, not Python character offsets.
    inserted = sorted(diagnostic_delta["insertions"], key=lambda row: row["diagnostic_offset"])
    need(all(type(row["diagnostic_offset"]) is int and row["diagnostic_offset"] >= 0
             and isinstance(row["insert"], str) and row["insert"] for row in inserted)
         and len({row["diagnostic_offset"] for row in inserted}) == 126,
         "Diagnostic insertion offset or payload differs")
    recovered = diagnostic_text.encode("utf-16-le")
    for row in reversed(inserted):
        start = row["diagnostic_offset"] * 2
        exact_insert = row["insert"].encode("utf-16-le")
        need(recovered[start:start + len(exact_insert)] == exact_insert,
             "Exact diagnostic insertion cannot be removed")
        recovered = recovered[:start] + recovered[start + len(exact_insert):]
    need(recovered.decode("utf-16-le") == current_text,
         "Diagnostic inverse does not recover the reviewed historical finite-port source")
    context_review = read_json(packet / "source_reviews/MIDDLE_SCALAR_CONTEXT_INDEPENDENT_SOURCE_REVIEW.json")
    context_delta = read_json(packet / "source_provenance/middle_scalar_context/EXACT_SOURCE_DELTA.json")
    context_path = packet / "source_provenance/middle_finite_quantifier/prior/OuterElevenMiddleSixthSupport.failed.lean.txt"
    need(files["source_reviews/MIDDLE_SCALAR_CONTEXT_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "c2c2d8aaccd323536647acc20cf3ce324539bb335cf1b5da01c2a41a8e3f1ac8"
         and files["source_reviews/MIDDLE_SCALAR_CONTEXT_INDEPENDENT_REVIEW_BINDINGS.json"] ==
             "e2a14582fa1ef4b37018d857c2711791f781eaaa16b676a9a653fc69ae7e327e"
         and context_review["schema"] == 1 and context_review["status"] == "PASS_UNCOMPILED"
         and context_review["candidate"]["commit"] == "e24225a137ec89305306c2a58f30a7adb721e190"
         and context_review["source"]["module"] == EXACT_TARGETS[0][0]
         and context_review["source"]["sha256"] == digest(context_path) ==
             "c6ce7fd051159a8ee5674c29b9d962589882253d993545a74bd59655cad64905"
         and context_review["source"]["bytes"] == 49405
         and context_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and context_review["audit"]["unchanged"] is True
         and context_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and context_review["independence"]["source_authored_by_reviewer"] is False
         and context_review["exact_source_scope"]["replacement_count"] == 1
         and context_review["exact_source_scope"]["forward_inverse_exact"] is True
         and context_review["exact_source_scope"]["imports_options_resource_limits_unchanged"] is True
         and context_review["public_contract"]["all37_headers_unchanged"] is True
         and context_review["public_contract"]["all6_definitions_unchanged"] is True
         and context_review["public_contract"]["all_other_proof_bodies_unchanged"] is True
         and context_review["public_contract"]["new_public_premises"] == 0
         and context_review["verification"]["all_pass"] is True
         and context_review["verification"]["companion"]["sha256"] ==
             files["source_reviews/MIDDLE_SCALAR_CONTEXT_INDEPENDENT_REVIEW_BINDINGS.json"]
         and context_review["native_execution_by_reviewer"] == 0
         and context_review["proof_acceptance"] is False,
         "Genuine current Middle scalar-context source review differs")
    need(context_delta["baseline"]["sha256"] == digest(diagnostic_path)
         and context_delta["candidate"]["sha256"] == digest(context_path)
         and context_delta["candidate"]["bytes"] == 49405
         and context_delta["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and len(context_delta["ordered_replacements"]) == 1
         and context_delta["exact_forward_and_inverse"] is True
         and context_delta["all_37_theorem_headers_exact"] is True
         and context_delta["all_six_definitions_exact"] is True
         and context_delta["all_other_proof_bodies_exact"] is True
         and context_delta["imports_options_resources_unchanged"] is True
         and context_delta["new_native_or_decide_evaluation"] is False,
         "Current one-private-proof repair contract differs")
    context_change = context_delta["ordered_replacements"][0]
    selected_text = context_path.read_text()
    need(diagnostic_text.count(context_change["before"]) == selected_text.count(context_change["after"]) == 1
         and diagnostic_text.replace(context_change["before"], context_change["after"], 1) == selected_text
         and selected_text.replace(context_change["after"], context_change["before"], 1) == diagnostic_text,
         "Current Middle source forward/inverse comparison failed")
    need(files["diagnostic_actual_51810626982_1/r64-middle-progress-native/evidence/OuterElevenMiddleSixthSupport.compile.log"] ==
         "27922e29aaa9da11d1d470202415ca9cbe160473377ce95ea2b3184c3111e764"
         and files["diagnostic_actual_51810626982_1/OUTCOME.json"] ==
             "21af597e780ff1e764faffc960b1ad5336056524dc39f44ab84a32f7e6d63cb6",
         "Authentic localized diagnostic failure evidence differs")
    finite_review = read_json(packet / "source_reviews/MIDDLE_FINITE_QUANTIFIER_INDEPENDENT_SOURCE_REVIEW.json")
    finite_delta = read_json(packet / "source_provenance/middle_finite_quantifier/EXACT_SOURCE_DELTA.json")
    need(files["source_reviews/MIDDLE_FINITE_QUANTIFIER_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "1c494192b1e26e4098d865e079b2b07c8dc09a74444a8170a588d286aaf40aa9"
         and files["source_reviews/MIDDLE_FINITE_QUANTIFIER_INDEPENDENT_BINDINGS.json"] ==
             "5e1a155ca8b776f66ea2520e805bd2bf9a95c589e937ae28d8fdd585f21f4109"
         and finite_review["schema"] == 1 and finite_review["status"] == "PASS_UNCOMPILED"
         and finite_review["candidate"]["commit"] == "3c20b4d7c56e9a4933e582029a76f390997b4484"
         and finite_review["source"]["module"] == EXACT_TARGETS[0][0]
         and finite_review["source"]["sha256"] ==
             "93e4abbe9a5d32a96aaa3171fa1e3dc18d41056f8f7938ed8b34ea8abda4dae4"
         and finite_review["source"]["bytes"] == 49569
         and finite_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and finite_review["audit"]["bytes"] == 3285
         and finite_review["audit"]["unchanged"] is True
         and finite_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and finite_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and finite_review["reviewer"]["authored_current_source"] is False
         and finite_review["reviewer"]["authored_current_repair"] is False
         and finite_review["repair_scope"]["changed_proof_spans"] == 1
         and finite_review["repair_scope"]["old_source_sha256"] == digest(context_path)
         and finite_review["repair_scope"]["new_global_declarations"] == 0
         and finite_review["repair_scope"]["new_imports"] == 0
         and finite_review["repair_scope"]["new_public_hypotheses"] == 0
         and finite_review["repair_scope"]["exact_full_forward_and_inverse"] is True
         and finite_review["preserved_contract"]["all43_headers_unchanged"] is True
         and finite_review["preserved_contract"]["all_other36_theorem_regions_unchanged"] is True
         and finite_review["preserved_contract"]["progress_markers"] == 128
         and finite_review["preserved_contract"]["marker_sequence_unchanged"] is True
         and finite_review["preserved_contract"]["full_expanded_audit_literal_matches_definition"] is True
         and finite_review["preserved_contract"]["all_same_row_witnesses_and_future_history_unchanged"] is True
         and finite_review["preserved_contract"]["imports_options_limits_unchanged"] is True
         and finite_review["preserved_contract"]["unchanged_FiveNine"]["source_sha256"] == EXACT_TARGETS[1][1]
         and finite_review["preserved_contract"]["unchanged_FiveNine"]["audit_sha256"] == EXACT_TARGETS[1][2]
         and finite_review["verification"]["all_pass"] is True
         and finite_review["verification"]["companion"]["sha256"] ==
             files["source_reviews/MIDDLE_FINITE_QUANTIFIER_INDEPENDENT_BINDINGS.json"]
         and finite_review["reviewer_execution"]["native_processes"] == 0
         and finite_review["reviewer_execution"]["finite_table_evaluations"] == 0
         and finite_review["proof_acceptance"] is False,
         "Genuine current finite-quantifier source/type review differs")
    need(finite_delta["original"]["sha256"] == digest(context_path)
         and finite_delta["original"]["bytes"] == context_path.stat().st_size == 49405
         and finite_delta["repaired"]["sha256"] ==
             "93e4abbe9a5d32a96aaa3171fa1e3dc18d41056f8f7938ed8b34ea8abda4dae4"
         and finite_delta["repaired"]["bytes"] == 49569
         and len(finite_delta["ordered_replacements"]) == 1
         and finite_delta["forward_unique"] is True and finite_delta["inverse_unique"] is True
         and finite_delta["all_original_bytes_recover"] is True
         and finite_delta["new_global_declarations"] == 0
         and finite_delta["new_endpoint_premises"] == 0
         and finite_delta["unchanged"]["full_type_audit"]["sha256"] == EXACT_TARGETS[0][2]
         and finite_delta["unchanged"]["global_theorem_headers"] == 37
         and finite_delta["unchanged"]["complete_definitions"] == 6
         and finite_delta["unchanged"]["progress_markers"] == 128
         and finite_delta["failed_native_or_old_native_reexecuted"] is False,
         "Current finite-quantifier exact delta or original type preservation differs")
    finite_change = finite_delta["ordered_replacements"][0]
    current_selected_text = (packet / "source_provenance/middle_conjunction_leaf/prior/OuterElevenMiddleSixthSupport.failed.lean.txt").read_text()
    need(selected_text.count(finite_change["old"]) == current_selected_text.count(finite_change["new"]) == 1
         and selected_text.replace(finite_change["old"], finite_change["new"], 1) == current_selected_text
         and current_selected_text.replace(finite_change["new"], finite_change["old"], 1) == selected_text
         and current_selected_text ==
             (packet / "source_provenance/middle_finite_quantifier/draft/OuterElevenMiddleSixthSupport.lean.txt").read_text(),
         "Current finite-quantifier source forward/inverse comparison failed")
    need(files["actual_51816486139_1/OUTCOME.json"] ==
         "d5e78c956971beb732a45fd8609983f73a7cd37d5f5f0a4503fa344981073831"
         and files["actual_51816486139_1/r64-middle-five-nine-native/evidence/run.json"] ==
             "3c679a97dc90d071984a6362f8760a217b103d3d7199dabdef9f9a703f3ebeec"
         and files["actual_51816486139_1/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log"] ==
             "897639c686586e56473b15d1f2082e2e8d389642f18cba93122f58619e5037f9"
         and finite_review["actual_original_failure"]["evidence_commit"] ==
             "0ce62e3feef8c24308af1fdf8b8d7962a0ff6b57"
         and finite_review["actual_original_failure"]["run"] == 51816486139
         and finite_review["actual_original_failure"]["new_object_accepted"] is False
         and finite_review["actual_original_failure"]["current_failure_is_memory_panic"] is False,
         "Authentic finite-decidability failure or no-acceptance qualification differs")
    leaf_review = read_json(packet / "source_reviews/MIDDLE_CONJUNCTION_LEAF_INDEPENDENT_SOURCE_REVIEW.json")
    leaf_delta = read_json(packet / "source_provenance/middle_conjunction_leaf/EXACT_SOURCE_DELTA.json")
    leaf_path = packet / "source_provenance/middle_conjunction_leaf/draft/OuterElevenMiddleSixthSupport.lean.txt"
    leaf_text = leaf_path.read_text()
    need(files["source_reviews/MIDDLE_CONJUNCTION_LEAF_INDEPENDENT_SOURCE_REVIEW.json"] == "28fe7ad71298cd3453735d7d695d49bbd6b3889cb517f3a57c95815734dccbee"
         and files["source_reviews/MIDDLE_CONJUNCTION_LEAF_INDEPENDENT_BINDINGS.json"] == "f576bed6287716f7d6f7933c5ec45468e0a302353355832895771f5815fbdf3c"
         and leaf_review["schema"] == 1
         and leaf_review["status"] == "PASS_UNCOMPILED"
         and leaf_review["candidate"]["commit"] == "196ff72a848cfcdf46c7a3a80c7caf528e272dde"
         and leaf_review["candidate"]["sole_parent"] == "2c042a4ed69c36f2855e6e44373b4fc80f3e3642"
         and leaf_review["source"]["sha256"] == digest(leaf_path) == "e53da135f855bc5e19b85e78836669c71292a48e4ee166ea235adcd6b2e02821"
         and leaf_review["source"]["bytes"] == leaf_path.stat().st_size == 49616
         and leaf_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and leaf_review["audit"]["bytes"] == 3285
         and leaf_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and leaf_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and leaf_review["change_scope"]["new_premises"] == 0
         and leaf_review["change_scope"]["new_imports"] == 0
         and leaf_review["change_scope"]["modified_private_proof_spans"] == 1
         and leaf_review["authorship_and_independence"]["reviewer_authored_current_54_to101_replacement"] is False
         and leaf_review["exact_repair"]["complete_forward_inverse"] is True
         and leaf_review["exact_repair"]["all_other_source_bytes_exact"] is True
         and leaf_review["exact_repair"]["delta_pin"]["sha256"] == files["source_provenance/middle_conjunction_leaf/EXACT_SOURCE_DELTA.json"]
         and leaf_review["contract_preservation"]["exact_theorem_headers"] == 37
         and leaf_review["contract_preservation"]["exact_predicate_bodies"] == 6
         and leaf_review["contract_preservation"]["exact_progress_marker_lines"] == 128
         and leaf_review["contract_preservation"]["public_suffix"]["bytes"] == 7128
         and leaf_review["contract_preservation"]["complete_public_type_unchanged"] is True
         and leaf_review["contract_preservation"]["literal_expanded_audit_unchanged"] is True
         and leaf_review["contract_preservation"]["complete_audit_expansion_matches_public_type"] is True
         and leaf_review["contract_preservation"]["imports_unchanged"] is True
         and leaf_review["contract_preservation"]["options_unchanged"] is True
         and leaf_review["contract_preservation"]["proof_limits_lowered_or_raised"] is False
         and leaf_review["contract_preservation"]["FiveNine_source"]["sha256"] == EXACT_TARGETS[1][1]
         and leaf_review["contract_preservation"]["FiveNine_audit"]["sha256"] == EXACT_TARGETS[1][2]
         and leaf_review["integrity"]["complete_bindings"]["sha256"] == files["source_reviews/MIDDLE_CONJUNCTION_LEAF_INDEPENDENT_BINDINGS.json"]
         and leaf_review["integrity"]["checks_failed"] == 0
         and leaf_review["findings"]["blocking_defects"] == []
         and leaf_review["findings"]["actual_source_execution"] is False
         and leaf_review["actions"]["native_execution"] == 0
         and leaf_review["actions"]["finite_table_evaluations"] == 0,
         "Genuine current conjunction-leaf source/type review differs")
    need(leaf_delta["status"] == "SOURCE_ONLY_UNCOMPILED"
         and leaf_delta["kind"] == "ONE_PRIVATE_PROOF_SPAN"
         and leaf_delta["original_source"]["sha256"] == "93e4abbe9a5d32a96aaa3171fa1e3dc18d41056f8f7938ed8b34ea8abda4dae4"
         and leaf_delta["original_source"]["bytes"] == 49569
         and leaf_delta["new_source"]["sha256"] == "e53da135f855bc5e19b85e78836669c71292a48e4ee166ea235adcd6b2e02821"
         and leaf_delta["new_source"]["bytes"] == 49616
         and len(leaf_delta["replacements"]) == 1
         and leaf_delta["forward_match"] is True
         and leaf_delta["inverse_match"] is True,
         "Current conjunction-leaf exact source delta differs")
    leaf_change = leaf_delta["replacements"][0]
    need(current_selected_text.count(leaf_change["old"]) == leaf_text.count(leaf_change["new"]) == 1
         and current_selected_text.replace(leaf_change["old"], leaf_change["new"], 1) == leaf_text
         and leaf_text.replace(leaf_change["new"], leaf_change["old"], 1) == current_selected_text
         and leaf_change["old_bytes"] == 54
         and leaf_change["new_bytes"] == 101
         and leaf_text == (packet / "source_provenance/middle_conjunction_leaf/draft/OuterElevenMiddleSixthSupport.lean.txt").read_text(),
         "Current conjunction-leaf source forward/inverse comparison failed")
    need(files["actual_51821660472_1/OUTCOME.json"] == "4444e95b0dbdb34fabd182bbc372db5837ed05eeeecb3e5182bc34e6fd52440a"
         and files["actual_51821660472_1/original/r64-middle-five-nine-native/evidence/run.json"] == "7286cf23571eea1e2bfd080427eed3a40e9e07c46b58e2faf432c5c8c043ab42"
         and files["actual_51821660472_1/original/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log"] == "f2fc0b49bea21928d61155aee5a3b97422ebce3b8d95edf4d14e5bb0d8b7b569"
         and leaf_review["exact_original_failure"]["evidence_commit"] == "2c042a4ed69c36f2855e6e44373b4fc80f3e3642"
         and leaf_review["exact_original_failure"]["run_id"] == 51821660472
         and leaf_review["exact_original_failure"]["no_object_replay_or_imported_audit"] is True
         and leaf_review["exact_original_failure"]["FiveNine_not_started"] is True
         and leaf_review["exact_original_failure"]["log"]["sha256"] == files["actual_51821660472_1/original/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log"],
         "Authentic expanded-conjunction failure or no-acceptance qualification differs")
    simp_review = read_json(packet / "source_reviews/MIDDLE_SIMPLIFICATION_INDEPENDENT_SOURCE_REVIEW.json")
    simp_delta = read_json(packet / "source_provenance/middle_finite_simp/SOURCE_DELTA.json")
    simp_path = packet / "source_provenance/middle_finite_simp/draft/OuterElevenMiddleSixthSupport.lean.txt"
    simp_text = simp_path.read_text()
    need(files["source_reviews/MIDDLE_SIMPLIFICATION_INDEPENDENT_SOURCE_REVIEW.json"] == "fd3924fb53b790d40effd9da20d118a6cb60566c24172e0beaa741ec2c29884c"
         and files["source_reviews/MIDDLE_SIMPLIFICATION_INDEPENDENT_BINDINGS.json"] == "436e9b3ea9e9a120a9df02102c88627ee8d269105f725e3e2c9409592caa7dbe"
         and simp_review["schema"] == 1 and simp_review["status"] == "PASS_UNCOMPILED"
         and simp_review["candidate"]["commit"] == "207c2d76d37ca12e28495bff8c66f84040b2db62"
         and simp_review["candidate"]["sole_parent"] == "b49af3430f3558ee9dc9b1a8f4a0613a4e485772"
         and simp_review["source"]["sha256"] == digest(simp_path) == "3948bf2b630b8f12898d27879a202361fa77623ec8417abacef85e69b241cb2f"
         and simp_review["source"]["bytes"] == simp_path.stat().st_size == 49614
         and simp_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and simp_review["audit"]["bytes"] == 3285
         and simp_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and simp_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and simp_review["integrity"]["bindings"]["sha256"] == files["source_reviews/MIDDLE_SIMPLIFICATION_INDEPENDENT_BINDINGS.json"]
         and simp_review["integrity"]["checks_failed"] == 0
         and simp_review["findings"]["blocking_defects"] == []
         and simp_review["findings"]["source_execution"] is False,
         "Genuine finite-simp source/type review differs")
    need(simp_delta["schema"] == 1 and simp_delta["status"] == "SOURCE_ONLY_UNCOMPILED"
         and simp_delta["original_source"]["sha256"] == digest(leaf_path)
         and simp_delta["original_source"]["bytes"] == leaf_path.stat().st_size == 49616
         and simp_delta["current_source"]["sha256"] == "3948bf2b630b8f12898d27879a202361fa77623ec8417abacef85e69b241cb2f"
         and simp_delta["current_source"]["bytes"] == 49614
         and simp_delta["current_audit"]["sha256"] == EXACT_TARGETS[0][2]
         and simp_delta["replacement"] == {"before": "    all_goals decide\n", "after": "    all_goals simp\n", "occurrences": 1, "reverse_exact": True},
         "Current one-line finite-simp source delta differs")
    simp_change = simp_delta["replacement"]
    need(leaf_text.count(simp_change["before"]) == simp_text.count(simp_change["after"]) == 1
         and leaf_text.replace(simp_change["before"], simp_change["after"], 1) == simp_text
         and simp_text.replace(simp_change["after"], simp_change["before"], 1) == leaf_text
         and simp_text == (packet / "source_provenance/middle_finite_simp/draft/OuterElevenMiddleSixthSupport.lean.txt").read_text()
         and leaf_text == (packet / "actual_51827954168_1/original/r64-middle-five-nine-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenMiddleSixthSupport.lean").read_text(),
         "Finite-simp forward/inverse does not preserve the authentic failed source")
    simp_failure = read_json(packet / "actual_51827954168_1/OUTCOME.json")
    simp_run = read_json(packet / "actual_51827954168_1/original/r64-middle-five-nine-native/evidence/run.json")
    need(files["actual_51827954168_1/OUTCOME.json"] == "6e9aed9a50c057093e411eec9bab21ce203c468924104819832adc9cc49edfdb"
         and files["actual_51827954168_1/original/r64-middle-five-nine-native/evidence/run.json"] == "744e12c09975939331a5c084e1713e8cfe41c912556ee8f733ad02117cfbb116"
         and files["actual_51827954168_1/original/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log"] == "51b8be44b2210d29dd0e5d9460c8ed2eeb124ae8050f5db93ffc0479d3c34338"
         and simp_failure["status"] == "FAILED_NOT_ACCEPTED" and simp_failure["run_id"] == 51827954168
         and simp_failure["failure"]["accepted"] is False and simp_failure["failure"]["no_object"] is True
         and simp_failure["failure"]["no_replay_or_audit_or_FiveNine"] is True
         and simp_run["native_processes_started"] == 1 and simp_run["targets"] == []
         and len(simp_run["stages"]) == 1 and simp_run["stages"][0]["stage"] == "compile"
         and simp_run["stages"][0]["returncode"] == 1
         and simp_review["actual_failure"]["evidence_commit"] == "b49af3430f3558ee9dc9b1a8f4a0613a4e485772"
         and simp_review["actual_failure"]["run_id"] == 51827954168
         and simp_review["actual_failure"]["no_object_replay_audit_or_FiveNine"] is True,
         "Authentic finite-leaf failure or no-acceptance qualification differs")
    nat_review = read_json(packet / "source_reviews/MIDDLE_NAT_TABLE_INDEPENDENT_SOURCE_REVIEW.json")
    nat_delta = read_json(packet / "source_provenance/middle_concrete_nat_table/EXACT_SOURCE_DELTA.json")
    nat_path = packet / targets[0]["source_file"]
    nat_text = nat_path.read_text()
    need(files["source_reviews/MIDDLE_NAT_TABLE_INDEPENDENT_SOURCE_REVIEW.json"] == "25992bbdc475ed1fdf8d55a34a2151be2fa88ab46b681a956682ce4c5088313c"
         and files["source_reviews/MIDDLE_NAT_TABLE_INDEPENDENT_BINDINGS.json"] == "455542bad4ba1bb6d1302461cdac1dedc9fab6fdbc46b8c9772ce6985ad88ab8"
         and nat_review["schema"] == 1 and nat_review["status"] == "PASS_UNCOMPILED"
         and nat_review["candidate"]["commit"] == "963b79e9f216f41ec1ca8f19ca50385f5d3335e5"
         and nat_review["source"]["sha256"] == digest(nat_path) == EXACT_TARGETS[0][1]
         and nat_review["source"]["bytes"] == nat_path.stat().st_size == 50431
         and nat_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and nat_review["audit"]["bytes"] == 3285
         and nat_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and nat_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1},
         "Genuine concrete-Nat finite-table source/type review differs")
    need(nat_delta["schema"] == 1
         and nat_delta["status"] == "EXACT_ONE_PROOF_SPAN_REPLACEMENT"
         and nat_delta["original_source"]["sha256"] == digest(simp_path)
         and nat_delta["original_source"]["bytes"] == simp_path.stat().st_size == 49614
         and nat_delta["candidate_source"]["sha256"] == EXACT_TARGETS[0][1]
         and nat_delta["candidate_source"]["bytes"] == 50431
         and nat_delta["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and len(nat_delta["replacements"]) == 1
         and nat_delta["finite_domain"] ==
             {"z": "Fin 19", "u": "Fin 2", "v": "Fin 2", "w": "Fin 2", "k": "Fin 2", "assignments": 304}
         and nat_delta["all_other_source_bytes_identical"] is True,
         "Exact concrete-Nat proof replacement differs")
    nat_change = nat_delta["replacements"][0]
    need(len(nat_change["old"].encode()) == nat_change["old_bytes"] == 220
         and len(nat_change["new"].encode()) == nat_change["new_bytes"] == 1037
         and simp_text.count(nat_change["old"]) == nat_text.count(nat_change["new"]) == 1
         and simp_text.replace(nat_change["old"], nat_change["new"], 1) == nat_text
         and nat_text.replace(nat_change["new"], nat_change["old"], 1) == simp_text
         and nat_text == (packet / "source_provenance/middle_concrete_nat_table/draft/OuterElevenMiddleSixthSupport.lean.txt").read_text()
         and simp_text == (packet / "source_provenance/middle_concrete_nat_table/original/OuterElevenMiddleSixthSupport.lean.txt").read_text()
         and simp_text == (packet / "actual_51835349576_1/r64-middle-five-nine-native/lean/P196/Actual196NongrowthAdjacency/OuterElevenMiddleSixthSupport.lean").read_text(),
         "Concrete-Nat forward/inverse does not preserve the authentic failed source")
    nat_failure = read_json(packet / "actual_51835349576_1/FAILURE_DIAGNOSTIC.json")
    nat_run = read_json(packet / "actual_51835349576_1/r64-middle-five-nine-native/evidence/run.json")
    need(files["actual_51835349576_1/r64-middle-five-nine-native/evidence/run.json"] ==
             "690b6f3609226bbe61493af01c0e13c023c19a027b9d8af0a8274d15aa5d82e1"
         and files["actual_51835349576_1/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log"] ==
             "37913a886dfdaeac3c975a231f666298cf89f349a7d0e96b181bbb4720a0d344"
         and nat_failure["status"] == "FAILED_NO_ACCEPTANCE"
         and nat_failure["no_olean"] is True and nat_failure["no_replay"] is True
         and nat_failure["no_imported_audit"] is True and nat_failure["five_nine_not_executed"] is True
         and nat_run["native_processes_started"] == 1 and nat_run["targets"] == []
         and len(nat_run["stages"]) == 1 and nat_run["stages"][0]["stage"] == "compile"
         and nat_run["stages"][0]["returncode"] == 1
         and nat_run["stages"][0]["log_sha256"] ==
             files["actual_51835349576_1/r64-middle-five-nine-native/evidence/OuterElevenMiddleSixthSupport.compile.log"],
         "Authentic retry4 unsolved-goal failure or no-acceptance qualification differs")
    finite_diag = read_json(packet / "source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_DIAGNOSTIC_RECEIPT.json")
    finite_post = read_json(packet / "source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_RUNTIME_AFTER.json")
    need(files["source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_DIAGNOSTIC_RECEIPT.json"] ==
             "c21f483081883bc2e5dbd0bf2473fd816b036105dbd0d6804ac3de45d637c6f7"
         and finite_diag["status"] == "PASS_STANDALONE_FINITE_LEMMA_COMPILE_ONLY"
         and finite_diag["returncode"] == 0 and finite_diag["timeout"] is False
         and finite_diag["limits"] == LIMITS and finite_diag["lean_processes_started"] == 1
         and finite_diag["checker_processes"] == finite_diag["official_replays"] ==
             finite_diag["project_imports"] == finite_diag["accepted_project_objects"] ==
             finite_diag["canonical_key_updates"] == 0
         and finite_diag["full_actual196_module_compiled"] is False
         and finite_diag["inherited_runtime_admission"] is False
         and finite_diag["runtime_records_unchanged"] is True
         and finite_diag["source_records_unchanged"] is True
         and finite_diag["source"]["sha256"] ==
             files["source_provenance/middle_concrete_nat_table/diagnostic/variant01/FiniteDiagnostic01.lean"]
         and finite_diag["log"]["sha256"] ==
             files["source_provenance/middle_concrete_nat_table/diagnostic/variant01/FiniteDiagnostic01.compile.log"]
         and finite_diag["runtime_before_file"]["sha256"] ==
             files["source_provenance/middle_concrete_nat_table/diagnostic/variant01/LOCAL_RUNTIME_BEFORE.json"]
         and finite_post["status"] == "PASS_COMPLETE_LOCAL_TOOLCHAIN_POSTCHECK"
         and finite_post["all_records_equal"] is True
         and finite_post["added"] == finite_post["removed"] == finite_post["changed"] == []
         and finite_post["full_original_runtime_admission_inferred"] is False,
         "Separate local finite-only diagnostic was changed or promoted to project acceptance")
    five_review = read_json(packet / "source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json")
    five_bindings = read_json(packet / "source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json")
    five_type = read_json(packet / "authority/FIVE_NINE_PUBLIC_TYPE.json")
    need(files["source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "bbb0a3ff97a353e871ae8d6d1131142b08c496402b5fbd7b43d284ea8ae2b32c"
         and files["source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json"] ==
         "1e1c1c70c8460d40d09baf45b748ea5e578fefe7bc85254a8b080246652cb91e"
         and five_review["status"] == "PASS_UNCOMPILED"
         and five_review["candidate"]["commit"] == "750463cd582d46dc2dc941449a287b0e955561af"
         and five_review["source"]["module"] == EXACT_TARGETS[1][0]
         and five_review["source"]["sha256"] == EXACT_TARGETS[1][1]
         and five_review["audit"]["sha256"] == EXACT_TARGETS[1][2]
         and five_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[1][0]]
         and five_review["independent_bindings"]["sha256"] ==
             files["source_reviews/FIVE_NINE_INDEPENDENT_BINDINGS.json"]
         and five_bindings["full_type_checks"]["source"]["sha256"] == EXACT_TARGETS[1][1]
         and five_bindings["full_type_checks"]["audit"]["sha256"] == EXACT_TARGETS[1][2]
         and five_bindings["full_type_checks"]["full_audit_equality_modulo_layout"] is True
         and five_bindings["full_type_checks"]["original_full_history_binders_exact"] is True
         and five_review["public_contract"]["literal_type_pin"]["sha256"] ==
             hashlib.sha256(("\n" + endpoints[1]["literal_type"]).encode("utf-8")).hexdigest()
         and five_type["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[1][0]]
         and five_type["literal_type"] == endpoints[1]["literal_type"]
         and five_type["audit_sha256"] == EXACT_TARGETS[1][2]
         and endpoints[1]["full_literal_audit"] == (packet / targets[1]["audit_file"]).read_text()
         and five_review["exact_source_scope"]["accepted_imports"] == 35
         and five_review["exact_source_scope"]["pending_imports"] == 1
         and five_review["exact_source_scope"]["new_modules"] == 1
         and five_review["exact_source_scope"]["new_public_endpoints"] == 1
         and five_review["exact_source_scope"]["prospective_target_native_stages"] == 3
         and five_review["input_custody"]["pending_middle"]["source"]["sha256"] == original_middle_sha
         and five_review["input_custody"]["pending_middle"]["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and five_review["input_custody"]["pending_middle"]["object"] is None
         and five_review["input_custody"]["pending_middle"]["acceptance"] is None
         and five_review["new_acceptance"] is None and five_review["gate_approval"] is False,
         "Original FiveNine source/type review or pending-import qualification differs")
    bridge = read_json(packet / "SOURCE_DEPENDENCY_BRIDGE.json")
    need(bridge["status"] == "SOURCE_IDENTITY_BRIDGE_NOT_OBJECT_ACCEPTANCE"
         and bridge["original_pending_middle_source"] == original_middle_sha
         and bridge["selected_middle_source"] == EXACT_TARGETS[0][1]
         and bridge["source_repair_candidate"] == nat_review["candidate"]["commit"]
         and bridge["source_repair_review"]["sha256"] ==
             files["source_reviews/MIDDLE_NAT_TABLE_INDEPENDENT_SOURCE_REVIEW.json"]
         and bridge["genuine_five_nine_review"]["sha256"] ==
             files["source_reviews/FIVE_NINE_INDEPENDENT_SOURCE_REVIEW.json"]
         and bridge["exact_delta"]["sha256"] ==
             files["source_provenance/middle_concrete_nat_table/EXACT_SOURCE_DELTA.json"]
         and bridge["same_middle_public_type_audit_definitions_imports_and_mathematical_public_body"] is True
         and bridge["diagnostic_markers_in_public_body"] is True
         and bridge["old_acceptance_promoted"] is False
         and bridge["current_selected_middle_object"] is None
         and bridge["original_failure_log_localization"]["run_id"] == 51810626982
         and bridge["original_failure_log_localization"]["log"]["sha256"] ==
             files["diagnostic_actual_51810626982_1/r64-middle-progress-native/evidence/OuterElevenMiddleSixthSupport.compile.log"]
         and bridge["native_order"] == [
             {"module": name, "stage": phase} for name, _, _ in EXACT_TARGETS
             for phase in ("compile", "official_replay", "imported_audit")]
         and bridge["native_loop_changes"] is False
         and bridge["original_five_nine_graph_preserved"] is True,
         "Middle source substitution or sequential same-object contract differs")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 35, "Thirty-five original inputs were not restored")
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
                      accepted_import_count=len(plan), original35_count=35, accepted91_count=0,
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
             "Exact two-module/two-endpoint/six-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the two new original full-type modules; thirty-five prior imports unchanged, no canonical ledger/key or main publication."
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
