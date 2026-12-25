#!/usr/bin/env python3
"""One compile-only Middle progress diagnostic; all emitted objects remain unaccepted."""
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
SCHEMA = "p196-r64-middle-progress-diagnostic-native-v1"
EXACT_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenMiddleSixthSupport",
     "414f6f329762c0dbdb7916a2417823fc30962596700262565c0cafb75007e46c",
     "6ff57ba3cb646c809761a907043698c8bfe4f8c663eea0908be442514f8ef9e0"),
)
EXACT_ENDPOINTS = {
    EXACT_TARGETS[0][0]: EXACT_TARGETS[0][0] + ".actual196_0001000_eleven_middle_sixth_support",
}
TASK = "p196-r64-middle-progress-diagnostic-native-35-1-1"
BRANCH = "research/f86-middle-progress-diagnostic-native-20261225"
SCOPE = {"accepted_inputs": 35, "new_modules": 1, "new_endpoints": 1, "native_stages": 1}
DIAGNOSTIC_POLICY = {"compile_only": True, "compile_processes": 1,
                     "official_replays": 0, "imported_audits": 0,
                     "accepted_new_modules": 0, "canonical_key_updates": 0,
                     "emitted_objects_status": "UNACCEPTED_DIAGNOSTIC_BYTES"}
FAILED_SOURCE_SHA = "56e738c6dc211571d528973740711d46804ce59e414c7c1ae1906ca683b3e284"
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
    need(selection["schema"] == "p196-r64-middle-progress-diagnostic-accepted35-input-handoff-v1"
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
        "middle_diagnostic_delta_sha256": digest(packet / "source_provenance/middle_progress/EXACT_SOURCE_DELTA.json"),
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
    need(EXACT_TARGETS[0][0] not in modules, "Diagnostic target must not be an accepted input")
    need(len(modules) == 35 and graph == closure["accepted_graph"]
         and set(modules) == set(selection["closure"]["modules"])
         and len(selection["closure"]["modules"]) == 35
         and closure["accepted_project_edges"] == 64
         and sum(helper.project(d) for r in modules.values() for d in r["imports"]) == 64
         and closure["total_nodes"] == 36 and closure["total_project_edges"] == 65
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 65
         and closure["graph"] == full_graph and closure["target_graph"] == target_graph
         and closure["scope"] == SCOPE
         and selection["closure"]["missing"] == []
         and selection["closure"]["original35_not_needed"] == [],
         "Exact thirty-five-plus-one diagnostic source graph is not closed")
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
    need(selection["all_target_direct_imports"] == direct
         and selection["closure"]["direct_imports"] == [d for d in direct if d in modules]
         and target_graph == {
             EXACT_TARGETS[0][0]: ["P196.Actual196NongrowthAdjacency.OuterElevenActual196Residual"]}
         and closure["sequential_new_dependency"] is None
         and selection["sequential_new_dependency"] is None
         and selection["diagnostic_policy"] == DIAGNOSTIC_POLICY,
         "Single failed-target diagnostic dependency or nonacceptance policy differs")
    return selection, manifest, modules, graph


def preflight(packet, pins):
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("diagnostic_policy") == DIAGNOSTIC_POLICY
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
        "source_reviews/MIDDLE_PROGRESS_INDEPENDENT_SOURCE_REVIEW.json",
        "source_provenance/middle_progress/EXACT_SOURCE_DELTA.json",
        "source_provenance/middle_progress/original/OuterElevenMiddleSixthSupport.lean.txt",
        "source_provenance/middle_progress/original/OUTCOME.json",
        "source_provenance/middle_progress/original/OuterElevenMiddleSixthSupport.compile.log",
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
         and review.get("status") == "PASS_MIDDLE_PROGRESS35_COMPILE_ONLY_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE
         and review.get("approved_diagnostic_policy") == DIAGNOSTIC_POLICY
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
         and claim.get("owner") == "bowen" and claim.get("fence") == 1
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and pins.get("native_task_fence") == 1,
         "Exact owned task/fence snapshot differs")
    helper, restore = load_helper(packet, "runtime_helpers"), load_helper(packet, "restore_imports")
    need((helper.MEMORY_BYTES, helper.WALL_SECONDS, helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"], LIMITS["wall_seconds"], LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"], t["source_sha256"], t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS),
         "Exact diagnostic source and retained audit differ")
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
         and middle_review["source"]["sha256"] == middle_review["approved_source_sha256"] == FAILED_SOURCE_SHA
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
         and repair["candidate_source"]["sha256"] == FAILED_SOURCE_SHA
         and repair["unchanged"]["audit"]["sha256"] == EXACT_TARGETS[0][2],
         "Exact Middle proof-only source delta differs")
    replacement = repair["replacements"][0]
    original_text = original_middle.read_text()
    current_text = (packet / "source_provenance/middle_progress/original/OuterElevenMiddleSixthSupport.lean.txt").read_text()
    need(hashlib.sha256(current_text.encode("utf-8")).hexdigest() == FAILED_SOURCE_SHA,
         "Actual failed Middle source differs")
    need(original_text.count(replacement["old"]) == current_text.count(replacement["new"]) == 1
         and original_text.replace(replacement["old"], replacement["new"], 1) == current_text
         and current_text.replace(replacement["new"], replacement["old"], 1) == original_text,
         "Middle source forward/inverse comparison failed")
    diagnostic_review = read_json(packet / "source_reviews/MIDDLE_PROGRESS_INDEPENDENT_SOURCE_REVIEW.json")
    diagnostic_delta = read_json(packet / "source_provenance/middle_progress/EXACT_SOURCE_DELTA.json")
    diagnostic_source = (packet / targets[0]["source_file"]).read_text()
    need(diagnostic_review.get("status") == "PASS_UNCOMPILED"
         and diagnostic_review["candidate"]["commit"] == "80b6c93c04db88663a6dfadde1ecc7369cc9d0a7"
         and diagnostic_review["source"]["sha256"] == EXACT_TARGETS[0][1]
         and diagnostic_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and diagnostic_delta["source_original"]["sha256"] == FAILED_SOURCE_SHA
         and diagnostic_delta["source_original"]["bytes"] == 40360
         and diagnostic_delta["source_diagnostic"]["sha256"] == EXACT_TARGETS[0][1]
         and diagnostic_delta["source_diagnostic"]["bytes"] == 48975
         and diagnostic_delta["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and diagnostic_delta["inverse_exact_original_sha256"] == FAILED_SOURCE_SHA,
         "Genuine diagnostic-only source review or exact inverse authority differs")
    insertions = diagnostic_delta["insertions"]
    need(len(insertions) == 126
         and sum(row["label"] is not None for row in insertions) == 125
         and diagnostic_source.count('dbg_trace "P196_MIDDLE_STAGE: ') == 125
         and diagnostic_source.count("set_option stderrAsMessages false") == 1,
         "Exact diagnostic option or marker inventory differs")
    encoded = diagnostic_source.encode("utf-16-le")
    previous = len(encoded) + 1
    for row in reversed(insertions):
        offset = row["diagnostic_offset"]
        need(type(offset) is int and 0 <= offset and offset * 2 < previous
             and type(row["insert"]) is str, "Invalid diagnostic inverse coordinate")
        at, added = offset * 2, row["insert"].encode("utf-16-le")
        need(encoded[at:at + len(added)] == added, "Diagnostic inverse span differs")
        encoded = encoded[:at] + encoded[at + len(added):]
        previous = at
    need(encoded == current_text.encode("utf-16-le")
         and diagnostic_delta["offset_units"].startswith("JavaScript UTF-16 code units"),
         "Removing markers does not recover all actual failed source bytes")
    failure = read_json(packet / "source_provenance/middle_progress/original/OUTCOME.json")
    need(failure["status"] == "ACTUAL_MIDDLE_REPAIR_COMPILE_OOM_NO_NEW_ACCEPTANCE"
         and failure["run_id"] == 51801441880 and failure["job_id"] == 160145363384
         and failure["source_commit"] == "dcab9d4d84a3ff62452b38c94c75cfdc36ca5abd"
         and failure["actual_stage"]["module"] == EXACT_TARGETS[0][0]
         and failure["actual_stage"]["stage"] == "compile"
         and failure["actual_stage"]["returncode"] == 1
         and failure["new_acceptance"] == {
             "objects": [], "targets": [], "official_replays": 0,
             "imported_audits": 0, "FiveNine_executed": False}
         and failure["log"]["sha256"] ==
             digest(packet / "source_provenance/middle_progress/original/OuterElevenMiddleSixthSupport.compile.log")
         and failure["log"]["bytes"] == 30
         and failure["actual_stage"]["postcheck"]["status"] == "passed"
         and failure["actual_stage"]["postcheck"]["accepted_import_count"] == 35,
         "Actual failed-target authority differs")
    bridge = read_json(packet / "SOURCE_DEPENDENCY_BRIDGE.json")
    need(bridge["status"] == "DIAGNOSTIC_ONLY_NOT_OBJECT_ACCEPTANCE"
         and bridge["failed_source_sha256"] == FAILED_SOURCE_SHA
         and bridge["diagnostic_source_sha256"] == EXACT_TARGETS[0][1]
         and bridge["diagnostic_delta_sha256"] ==
             files["source_provenance/middle_progress/EXACT_SOURCE_DELTA.json"]
         and bridge["diagnostic_review_sha256"] ==
             files["source_reviews/MIDDLE_PROGRESS_INDEPENDENT_SOURCE_REVIEW.json"]
         and bridge["native_order"] == [{"module": EXACT_TARGETS[0][0], "stage": "compile"}]
         and bridge["diagnostic_policy"] == DIAGNOSTIC_POLICY
         and bridge["old_acceptance_promoted"] is False
         and bridge["current_selected_middle_object"] is None,
         "Compile-only source authority bridge differs")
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
              "canonical_activation": False, "scope": SCOPE,
              "diagnostic_policy": DIAGNOSTIC_POLICY, "diagnostic_outputs": [],
              "native_acceptance": False, "official_replays": 0, "imported_audits": 0}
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
            record["diagnostic_outputs"].append({
                "module": name, "status": "UNACCEPTED_DIAGNOSTIC_BYTES",
                "source_sha256": target["source_sha256"], "audit_sha256": target["audit_sha256"],
                "object_sha256": same_hash, "trace_sha256": None,
                "canonical_replay_key": None, "official_replay_completed": False,
                "imported_audit_completed": False, "accepted": False})
            postcheck()
        need(record["targets"] == [] and len(record["stages"]) == 1
             and record["native_processes_started"] == 1 and record["native_launch_attempts"] == 1
             and len(objects) == 1 and len(record["diagnostic_outputs"]) == 1
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(EXACT_TARGETS[0][0], "compile")]
             and record["official_replays"] == 0 and record["imported_audits"] == 0
             and record["native_acceptance"] is False,
             "Exact single-compile diagnostic scope differs")
        record["status"] = "diagnostic_compile_completed"
        record["acceptance_scope"] = "NONE: emitted object is unaccepted; no replay or imported audit ran."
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
