#!/usr/bin/env python3
"""One SAME-history zero-two consumer; 248 accepted imports are restored without execution."""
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
SCHEMA = "p196-r64-k3-zero-two-fourteen-native-v1"
EXACT_TARGETS = (
    ("P196.Direct196Nongrowth.K3NotNineZeroTwoFourteenExclusion",
     "219c2a74ca11a368b67f4aba24382fef803e3139f878a87d5065394c37f3dfb4",
     "f3ef970cd4f18ec59981526faddbb446afaa7ec39c91bfaf57f7ee80b5be0331"),
)
EXACT_ENDPOINTS = {
    EXACT_TARGETS[0][0]:
    "Direct196Nongrowth.K3NotNineZeroTwoFourteenExclusion.full_leaf_zero_two_joined_history_not_fourteen",
}
TASK = "p196-r64-k3-zero-two-fourteen-native-248-1-1"
BRANCH = "research/f86-k3-zero-two-fourteen-native-20261225"
SCOPE = {"accepted_inputs": 248, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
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
    spec = importlib.util.spec_from_file_location("r64_ten_ninth_upper_repair_" + name, packet / (name + ".py"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


def repository_provider(spec, commit=None, path=None, original_mode=None):
    result = {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
              "commit": commit or spec["commit"], "path": path or spec["path"],
              "bytes": spec["bytes"], "sha256": spec["sha256"]}
    if "git_blob" in spec:
        result["git_blob"] = spec["git_blob"]
    result["original_mode"] = original_mode
    return result


def expected_original_rows(packet):
    old = read_json(packet / "authority/ORIGINAL207_MANIFEST.json")
    additional = read_json(packet / "authority/ADDITIONAL5_INPUTS.json")
    scalar = read_json(packet / "authority/SCALAR_INPUT.json")
    future = read_json(packet / "source_packet/authority/FUTURE242_INPUT_BINDINGS.json")
    fourteen = read_json(packet / "source_packet/authority/FOURTEEN_ORIGINAL_INTAKE.json")
    outcome = read_json(packet / "source_packet/authority/FUTURE242_OUTCOME.json")
    identities = read_json(packet / "source_packet/ACCEPTED_INPUT_IDENTITIES.json")["records"]
    materialization = read_json(packet / "authority/PREREQUISITE_MATERIALIZATION.json")
    old_by = {r["module"]: r for r in old["imports"]}
    future_by = {r["module"]: r for r in future["inputs"]}
    fourteen_by = {r["module"]: r for r in fourteen["modules"]}
    selected = []
    cohorts = {}
    future_root = ("research/checkpoints/f86-k3-high-second-exclusion-native-20261225/"
                   "actual_51818080759_1")
    for identity in identities:
        name = identity["module"]
        if name in old_by:
            row, cohort = old_by[name], "ORIGINAL207"
        elif name in future_by:
            original = future_by[name]
            authority = {"cohort": original["origin"], "original_record": original,
                         "actual_accepted_context": {
                             "file": "source_packet/authority/FUTURE242_OUTCOME.json",
                             "run": 51818080759},
                         "new_ledger_membership": False}
            origin = original["origin"]
            if origin == "GENUINE_ORIGINAL_212_REUSE":
                row0 = next(r for r in additional["imports"] if r["module"] == name)
                source, obj = row0["source"], row0["object"]
                authority["original_additional_record"] = row0
                cohort = "ADDITIONAL5"
            elif origin == "GENUINE_R92_CURRENT_CONTEXT_REUSE":
                row0 = fourteen_by[name]
                source, obj = row0["source_provider"], row0["object_provider"]
                authority["original_r92_acceptance"] = row0["original_acceptance"]
                cohort = "R92_CURRENT24"
            elif origin == "GENUINE_LINKED_SCALAR_ACCEPTANCE":
                source, obj = scalar["records"]["audit_source"], scalar["records"]["audit_object"]
                authority.update(scalar_authority_file="authority/SCALAR_INPUT.json",
                                 trace=None, replay_key=None)
                cohort = "SCALAR1"
            elif origin == "GENUINE_ACTUAL_PREREQUISITE_REUSE":
                old_source = next(r for r in materialization["packet_copies"]
                                  if r["file"] == original["source"]["file"])
                old_object = next(r for r in materialization["original_git_objects"]
                                  if r["file"] == original["object"]["file"])
                source = repository_provider(
                    original["source"], "5514008b87bd4c26ff215b685be8e317ddc98580",
                    "research/checkpoints/f86-k3-high-second-exclusion-native-20261225/"
                    + old_source["packet_file"], 0o644)
                obj = repository_provider(
                    old_object, original_mode=old_object["original_filesystem_mode"])
                cohort = "ACTUAL_PREREQUISITES3"
            elif origin == "EXISTING_ORIGINAL_NATIVE_ACCEPTANCE":
                mode = original["object"]["original_filesystem_mode"]
                source = repository_provider(original["source"], original_mode=mode)
                obj = repository_provider(original["object"], original_mode=mode)
                cohort = "ORIGINAL_INCOMING2"
            else:
                raise RuntimeError("Unbound original input origin: " + origin)
            row = {"module": name, "imports": identity["imports"], "source": source,
                   "object": obj, "original_acceptance": authority}
        elif name in fourteen_by:
            original = fourteen_by[name]
            row = {"module": name, "imports": identity["imports"],
                   "source": original["source_provider"], "object": original["object_provider"],
                   "original_acceptance": original["original_acceptance"]}
            cohort = "FOURTEEN_ADDITIONAL3"
        elif any(r["module"] == name for r in outcome["accepted_targets"]):
            original = next(r for r in outcome["accepted_targets"] if r["module"] == name)
            def product(role):
                spec = original[role]
                return repository_provider(
                    spec, "432e817c136d2db4a3f22a978f3a6448427a58bd",
                    future_root + "/original/" + spec["path"], 0o644)
            cohort = "ACTUAL_FUTURE_TARGETS2"
            row = {"module": name, "imports": identity["imports"],
                   "source": product("source"), "object": product("object"),
                   "original_acceptance": {"cohort": cohort, "original_target_record": original,
                       "run_file": "authority/FUTURE242_RUN.json",
                       "outcome_file": "source_packet/authority/FUTURE242_OUTCOME.json",
                       "trace": None, "canonical_replay_key": None, "new_ledger_membership": False}}
        elif name == "P196.Actual196NongrowthAdjacency.OuterElevenFourteenFutureExclusion":
            cohort = "ACTUAL_FOURTEEN1"
            original_run = read_json(packet / "source_packet/authority/FOURTEEN_ORIGINAL_RUN.json")
            row = {"module": name, "imports": identity["imports"],
                   "source": repository_provider(identity["source"], original_mode=0o644),
                   "object": repository_provider(identity["object"], original_mode=0o644),
                   "original_acceptance": {"cohort": cohort, "original_identity_record": identity,
                       "original_target_record": original_run["targets"][0], "trace": None,
                       "canonical_replay_key": None, "new_ledger_membership": False}}
        else:
            raise RuntimeError("Unbound original input: " + name)
        for role in ("source", "object"):
            need(all(row[role][key] == identity[role][key] for key in ("bytes", "sha256")),
                 "Original identity differs: " + name + " " + role)
        selected.append(row)
        cohorts[cohort] = cohorts.get(cohort, 0) + 1
    need(cohorts == {"ORIGINAL207": 207, "ADDITIONAL5": 5, "R92_CURRENT24": 24,
                    "SCALAR1": 1, "ACTUAL_PREREQUISITES3": 3, "ORIGINAL_INCOMING2": 2,
                    "ACTUAL_FUTURE_TARGETS2": 2, "FOURTEEN_ADDITIONAL3": 3,
                    "ACTUAL_FOURTEEN1": 1}, "Original cohort partition differs")
    original35 = [r["original_acceptance"]["original_record"] for r in fourteen["modules"]
                  if r["original_acceptance"]["cohort"] == "R92_ORIGINAL35"]
    original_archive = next(r["provider"] for r in fourteen["downloads"]
                            if r["provider"]["kind"] == "artifact")
    providers = {**old["providers"], **additional["providers"], **scalar["providers"],
                 "original_r92_35": original_archive}
    need(len(original35) == 35 and len(providers) == 28, "Original provider partition differs")
    return selected, providers, old, additional, scalar, fourteen, original35, cohorts


def validate_prior_native(packet, helper, run, targets, scope, log_prefix, sources, record_scope=None):
    expected_scope_record = scope if record_scope is None else record_scope
    need(run["status"] == "passed" and run["scope"] == expected_scope_record
         and run["native_processes_started"] == run["native_launch_attempts"] == scope["native_stages"]
         and run["canonical_activation"] is False
         and len(run["targets"]) == scope["new_modules"]
         and run["latest_postcheck"]["status"] == "passed",
         "Original successful native scope differs")
    need([(r["module"], r["stage"]) for r in run["stages"]] ==
         [(t["module"], stage) for t in targets
          for stage in ("compile", "official_replay", "imported_audit")],
         "Original native stage order differs")
    for stage in run["stages"]:
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and stage["postcheck"]["status"] == "passed"
             and stage["postcheck"]["runtime"]["status"] == "passed"
             and stage["postcheck"]["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and stage["postcheck"]["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA,
             "Original native success/input/runtime postcheck differs")
        log = packet / (log_prefix + stage["log"])
        need(regular(log) and digest(log) == stage["log_sha256"], "Original actual log differs")
    for target in targets:
        actual = next(t for t in run["targets"] if t["module"] == target["module"])
        need(actual["status"] == "passed"
             and actual["source_sha256"] == target["source"]["sha256"]
             and actual["audit_sha256"] == target["audit"]["sha256"]
             and actual["object_sha256"] == target["object"]["sha256"],
             "Original source/audit/object target differs")
        source_file, audit_file = sources[target["module"]]
        for role, filename in (("source", source_file), ("audit", audit_file)):
            path = packet / filename
            need(regular(path) and digest(path) == target[role]["sha256"]
                 and path.stat().st_size == target[role]["bytes"],
                 "Original source/audit complete bytes differ")
        endpoint_names = list(actual["endpoint_axioms"])
        contract = {"endpoints": endpoint_names,
                    "audit_print_names": {name: name for name in endpoint_names}}
        log = packet / (log_prefix + target["module"].split(".")[-1] + ".imported_audit.log")
        need(helper.parse_axioms(log.read_text(), contract) == actual["endpoint_axioms"],
             "Original imported type/axiom log differs")


def validate_original_authority(packet, pins, helper, restore):
    manifest = read_json(packet / "accepted_imports.json")
    expected, providers, old, additional, scalar, fourteen, original35, cohorts = expected_original_rows(packet)
    need(manifest["schema"] == restore.GLOBAL_SCHEMA and manifest["enabled"] is True
         and manifest["imports"] == expected and len(expected) == 248
         and manifest["providers"] == providers and manifest["records"] == old["records"]
         and manifest["original_additional_receipts"] == additional["evidence"]
         and manifest["original_scalar_receipts"] == scalar["records"]
         and manifest["original_r92_receipts"] ==
             [r["original_acceptance"] for r in fourteen["modules"]
              if r["original_acceptance"]["cohort"] == "R92_ORIGINAL35"]
         and manifest["runtime"] == old["runtime"] and manifest["toolchain"] == old["toolchain"]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == [],
         "Exact original input/provider/authority fields differ")
    identities = read_json(packet / "source_packet/ACCEPTED_INPUT_IDENTITIES.json")["records"]
    need(len(identities) == 248 and len({r["module"] for r in identities}) == 248,
         "Exact accepted identity inventory differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    closure = read_json(packet / "source_packet/EXACT_SOURCE_CLOSURE.json")
    target_graph = {EXACT_TARGETS[0][0]: pins["targets"][0]["source_imports"]}
    combined = {**graph, **target_graph}
    need(closure["graph"] == combined and closure["accepted_inputs"] == 248
         and closure["new_modules"] == closure["new_endpoints"] == 1
         and closure["graph_nodes"] == 249 and closure["project_edges"] == 434
         and closure["cycles"] == closure["unresolved_imports"] == []
         and closure["external_imports"] == ["Std"]
         and manifest["accepted_roots"] == closure["direct_imports"] == target_graph[EXACT_TARGETS[0][0]],
         "Exact new 249-node source closure differs")
    seen, active = set(), set()
    def visit(name):
        if name == "Std":
            return
        need(name in combined and name not in active, "Missing/cyclic selected graph")
        if name in seen:
            return
        active.add(name)
        for child in combined[name]:
            visit(child)
        active.remove(name)
        seen.add(name)
    visit(EXACT_TARGETS[0][0])
    need(seen == set(combined), "Unreachable extra accepted input")
    plan = read_json(packet / "INPUT_REUSE_PLAN.json")
    need(plan["accepted_input_count"] == 248 and plan["cohort_counts"] == cohorts
         and len(plan["rows"]) == 248, "Transport derivation inventory differs")
    for original, projected in zip(expected, plan["rows"]):
        need(all(projected[key] == original[key] for key in ("module", "source", "object")),
             "Transport projection differs")
    authority = manifest["authority"]
    for role in ("original207_manifest", "future242_input_bindings", "future242_outcome",
                 "future242_original_run", "fourteen_intake", "fourteen_original_run"):
        need(digest(packet / authority[role + "_file"]) == authority[role + "_sha256"],
             "Original authority complete-body binding differs")
    need(authority["no_ledger_merge"] is True and authority["no_new_keys"] is True
         and authority["old_native_processes_permitted"] == 0
         and authority["original_record_bodies_unchanged"] is True,
         "Original authorities were promoted or merged")
    outcome = read_json(packet / "source_packet/authority/FUTURE242_OUTCOME.json")
    run = read_json(packet / "authority/FUTURE242_RUN.json")
    future_inputs = read_json(packet / "source_packet/authority/FUTURE242_INPUT_BINDINGS.json")["inputs"]
    original242 = {r["module"]: r for r in future_inputs}
    need(len(original242) == 242 and outcome["status"] ==
         "ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AND_AXIOM_AUDIT"
         and outcome["original"]["run_id"] == 51818080759
         and outcome["original"]["attempt"] == 1
         and outcome["scope"] == {"accepted_inputs": 242, "new_modules": 2, "new_endpoints": 5, "native_stages": 6}
         and outcome["source_commit"] == run["source_commit"] ==
             "5514008b87bd4c26ff215b685be8e317ddc98580"
         and outcome["pins_sha256"] == run["pins_sha256"] ==
             digest(packet / "authority/FUTURE242_GATE_PINS.json")
         and outcome["postcheck"] == run["latest_postcheck"]
         and outcome["old_native_reexecutions"] == outcome["canonical_ledger_writes"] ==
             outcome["main_mutations"] == 0,
         "Genuine original Future242 acceptance differs")
    snapshots = {}
    for key, count in (("accepted_import_snapshot", 207), ("additional_import_snapshot", 5),
                       ("scalar_import_snapshot", 1), ("future_import_snapshot", 27),
                       ("incoming2_import_snapshot", 2)):
        snap = run[key]
        need(len(snap) == count and not set(snap).intersection(snapshots),
             "Original accepted object cohorts overlap")
        snapshots.update(snap)
    need(snapshots == {helper.module_path(name, ".olean").as_posix(): row["object"]["sha256"]
                       for name, row in original242.items()},
         "Original 242 object snapshots differ")
    for name, row in original242.items():
        need(modules[name]["source"]["sha256"] == row["source"]["sha256"]
             and modules[name]["source"]["bytes"] == row["source"]["bytes"]
             and modules[name]["object"]["sha256"] == row["object"]["sha256"]
             and modules[name]["object"]["bytes"] == row["object"]["bytes"]
             and graph[name] == row["imports"]
             and run["source_graph"][name] == [i for i in row["imports"] if i != "Std"],
             "Original accepted source/object/import identity differs: " + name)
    future_sources = {
        "P196.Direct196Nongrowth.K3NotNineHighSecondAncestry": (
            "source_packet/original/K3NotNineHighSecondAncestry.lean.txt",
            "source_packet/original/audits/K3NotNineHighSecondAncestry.lean.txt"),
        "P196.Direct196Nongrowth.K3NotNineHighSecondExclusion": (
            "source_packet/original/K3NotNineHighSecondExclusion.lean.txt",
            "source_packet/original/audits/K3NotNineHighSecondExclusion.lean.txt")}
    validate_prior_native(packet, helper, run, outcome["accepted_targets"],
                          {"accepted_inputs": 242, "new_modules": 2, "new_endpoints": 5, "native_stages": 6},
                          "authority/future_logs/", future_sources,
                          "Exactly two new K3 modules and their two original imported public-type/axiom audits; "
                          "accepted imports reused unchanged without old proof compilation/replay. "
                          "Canonical repository integration remains separate.")
    future_members = read_json(packet / "authority/FUTURE242_MEMBERS.json")["members"]
    member_by = {r["path"]: r for r in future_members}
    for target in outcome["accepted_targets"]:
        for role in ("source", "object", "audit"):
            spec = target[role]
            need(all(member_by[spec["path"]][key] == spec[key] for key in ("bytes", "sha256", "git_blob"))
                 and member_by[spec["path"]]["archive_mode"] == 0o100644,
                 "Original Future target member identity/mode differs")
    context = read_json(packet / "authority/R92_CONTEXT_RUN.json")
    context_review = read_json(packet / "authority/R92_CONTEXT_REVIEW.json")
    need(context["status"] == "passed" and context_review["status"] ==
             "PASS_R92_ORIGINAL24_CURRENT_CONTEXT_ACTUAL_REVIEW"
         and context["native_processes_started"] == context["native_launch_attempts"] ==
             context["completed_original_context_targets"] == 24
         and context["current_boundary_modules"] == 11
         and context["pending_original_context_targets"] == context["old_source_compilations"] ==
             context["new_theorem_credit"] == context["canonical_key_updates"] == 0
         and context["original_compiler_binary_sha256"] is None
         and context["original_full_std_inventory"] is None
         and context["original_unknown_runtime_fields_preserved"] is True,
         "Genuine original R92 compatibility authority differs")
    old_fourteen_run = read_json(packet / "source_packet/authority/FOURTEEN_ORIGINAL_RUN.json")
    report = read_json(packet / "source_packet/authority/FOURTEEN_DATA_AUDIT_REPORT.json")
    fourteen_name = "P196.Actual196NongrowthAdjacency.OuterElevenFourteenFutureExclusion"
    identity = next(r for r in identities if r["module"] == fourteen_name)
    fourteen_target = {"module": fourteen_name, **{key: identity[key] for key in ("source", "audit", "object")}}
    fourteen_sources = {fourteen_name: (
        "source_packet/original/OuterElevenFourteenFutureExclusion.lean.txt",
        "source_packet/original/audits/OuterElevenFourteenFutureExclusion.lean.txt")}
    validate_prior_native(packet, helper, old_fourteen_run, [fourteen_target],
                          {"accepted_inputs": 40, "new_modules": 1, "new_endpoints": 3, "native_stages": 3},
                          "authority/fourteen_logs/", fourteen_sources)
    need(report["status"] == "PASS_DATA_ONLY_ORIGINAL_FOURTEEN_ACCEPTANCE_BYTES"
         and report["original_run_id"] == 51778780165 and report["original_attempt"] == 1
         and report["selected_object"]["sha256"] == identity["object"]["sha256"]
         and report["selected_object"]["bytes"] == identity["object"]["bytes"]
         and report["selected_object"]["archive_mode"] == 0o100644
         and old_fourteen_run["intake_sha256"] ==
             digest(packet / "source_packet/authority/FOURTEEN_ORIGINAL_INTAKE.json")
         and old_fourteen_run["old_source_compilations"] == old_fourteen_run["old_replays"] ==
             old_fourteen_run["canonical_key_updates"] == 0
         and old_fourteen_run["original_compiler_binary_sha256"] is None
         and old_fourteen_run["original_full_std_inventory"] is None,
         "Original Fourteen byte/type/object/runtime authority differs")
    need(len(fourteen["modules"]) == 40 and fourteen["status"] == "passed"
         and fourteen["native_commands_run"] == 0, "Original Fourteen input intake differs")
    for row in fourteen["modules"]:
        selected = modules[row["module"]]
        need(selected["imports"] == row["imports"]
             and selected["source"]["sha256"] == row["source_sha256"]
             and selected["source"]["bytes"] == row["source_bytes"]
             and selected["object"]["sha256"] == row["object_sha256"]
             and selected["object"]["bytes"] == row["object_bytes"],
             "Original shared or additional Fourteen identity differs")
    need(pins["runtime"] == outcome["runtime"] == old_fourteen_run["runtime"],
         "Exact accepted current runtime changed")
    handoff = {"original35": {"archive": providers["original_r92_35"], "records": original35},
               "target_graph": target_graph, "cohort_counts": cohorts}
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
    required = set(CODE) | {
        "WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "accepted_imports.json",
        "runtime_manifest.json", "INPUT_REUSE_PLAN.json", "ENDPOINTS.json",
        "CONTROL_REVIEW_REQUIREMENTS.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "source_reviews/INDEPENDENT_SOURCE_REVIEW.json",
        "source_packet/EXACT_SOURCE_CLOSURE.json", "source_packet/ACCEPTED_INPUT_IDENTITIES.json",
        "source_packet/PUBLIC_TYPE_BINDINGS.json", "source_packet/ENDPOINTS.json",
        "source_packet/authority/FUTURE242_INPUT_BINDINGS.json",
        "source_packet/authority/FUTURE242_OUTCOME.json",
        "source_packet/authority/FOURTEEN_ORIGINAL_RUN.json",
        "source_packet/authority/FOURTEEN_ORIGINAL_INTAKE.json",
        "source_packet/authority/FOURTEEN_DATA_AUDIT_REPORT.json",
        "authority/ORIGINAL207_MANIFEST.json", "authority/ADDITIONAL5_INPUTS.json",
        "authority/SCALAR_INPUT.json", "authority/PREREQUISITE_MATERIALIZATION.json",
        "authority/FUTURE242_RUN.json", "authority/FUTURE242_GATE_PINS.json",
        "authority/FUTURE242_MEMBERS.json", "authority/R92_CONTEXT_RUN.json",
        "authority/R92_CONTEXT_REVIEW.json",
    }
    required.update(t[k] for t in pins["targets"] for k in ("source_file", "audit_file"))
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
         and review.get("status") == "PASS_K3_ZERO_TWO_FOURTEEN248_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_manifest_sha256") == files["accepted_imports.json"]
         and review.get("approved_input_derivation_sha256") == files["INPUT_REUSE_PLAN.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 248},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] > 0
         and claim["fence"] == pins.get("native_task_fence")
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
         "Exact one new source/audit pair differs")
    endpoint_record = read_json(packet / "ENDPOINTS.json")
    need(endpoint_record == read_json(packet / "source_packet/ENDPOINTS.json")
         and endpoint_record["module"] == EXACT_TARGETS[0][0]
         and len(endpoint_record["endpoints"]) == 1,
         "Original source endpoint record differs")
    endpoint = endpoint_record["endpoints"][0]
    need(endpoint["name"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]], "Exact full endpoint differs")
    for target in targets:
        name = EXACT_ENDPOINTS[target["module"]]
        need(target["endpoints"] == [name] and target["audit_print_names"] == {name: name},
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
             "Exact imported axiom-report target differs")
    source_review = read_json(packet / "source_reviews/INDEPENDENT_SOURCE_REVIEW.json")
    source_authority = pins["source_authority"]
    need(source_authority["file"] == "source_reviews/INDEPENDENT_SOURCE_REVIEW.json"
         and source_authority["sha256"] == files[source_authority["file"]]
         and source_authority["candidate_commit"] == "1b13804f87e10fc2215445bf5800ceea552cf11e"
         and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
         and source_review["candidate"]["commit"] == source_authority["candidate_commit"]
         and source_review["source"]["sha256"] == EXACT_TARGETS[0][1]
         and source_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and source_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]]
         and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1},
         "Genuine exact consumer source/type review missing")
    target = targets[0]
    source_text = (packet / target["source_file"]).read_text()
    audit_text = (packet / target["audit_file"]).read_text()
    marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
    need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
         "New full literal endpoint/audit is ambiguous")
    literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
    audit_literal = audit_text.split("\nexample", 1)[1].split(" :=\n", 1)[0]
    need(literal == "\n" + endpoint["full_type"]
         and audit_literal == "\n" + endpoint["expanded_imported_audit_type"],
         "Complete source or expanded audit type differs")
    types = read_json(packet / "source_packet/PUBLIC_TYPE_BINDINGS.json")
    need(types["original_parameter_count"] == 17
         and types["original_leaf_hypothesis_count"] == 11
         and literal.startswith(types["complete_original_binders"] + " :")
         and audit_literal.startswith(types["complete_original_binders"] + " :"),
         "Original seventeen binders or eleven premises differ")
    expanded = literal
    for delta in types["expansions"]:
        need(expanded.count(delta["before"]) == 1, "Ambiguous full-type predicate expansion")
        expanded = expanded.replace(delta["before"], delta["after"], 1)
    need(expanded == audit_literal, "Expanded imported audit is not the exact full type")
    for delta in reversed(types["expansions"]):
        need(expanded.count(delta["after"]) == 1, "Ambiguous full-type inverse")
        expanded = expanded.replace(delta["after"], delta["before"], 1)
    need(expanded == literal, "Expanded imported audit inverse differs")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 248, "Exactly 248 original inputs were not restored")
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
                      accepted_import_count=len(plan), original242_count=242,
                      accepted_future_targets=2, additional_fourteen_inputs=3,
                      accepted_fourteen_target=1, original35_overlap_count=35,
                      original_r92_unknown_runtime_scope="Original35 only; current runtime remains fully pinned",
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
        record["acceptance_scope"] = "Only the new complete zero-two Fourteen consumer; 248 original imports unchanged, no canonical ledger/key or main publication."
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
