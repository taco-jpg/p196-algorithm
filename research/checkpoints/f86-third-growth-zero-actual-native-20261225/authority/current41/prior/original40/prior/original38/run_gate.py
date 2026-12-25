#!/usr/bin/env python3
"""Two new conditional-bound modules; thirty-eight accepted imports are restored without execution."""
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
SCHEMA = "p196-r64-ten-ninth-upper-repair-native-v1"
EXACT_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth",
     "d216a0bec7c1d85e5cc99f511846f69d7e222064c1e020f3a7d8951150274d54",
     "2c465142991d3e8098b78f0683aff7df7a9b0909eebe2a8d0df966838cc1a575"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper",
     "d00ebdacfa8b8ce1c082c71ac2c75a9fd4992bfc9b266ffc52043bf6e9c4dc77",
     "213b1bacedcb3ab8e0efcb01d1e5d595e160ccfb0114591784eb8f91bd4282db"),
)
EXACT_ENDPOINTS = {
    EXACT_TARGETS[0][0]: EXACT_TARGETS[0][0] + ".actual196_0001000_ten_ninth_sixth",
    EXACT_TARGETS[1][0]: EXACT_TARGETS[1][0] + ".actual196_0001000_ten_fifth_upper",
}
EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
TASK = "p196-r64-ten-ninth-upper-repair-native-38-2-2"
BRANCH = "research/f86-ten-ninth-upper-repair-retry3-20261225"
SCOPE = {"accepted_inputs": 38, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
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


def validate_ten_fifth_authority(packet, selected37, original38, helper):
    row = read_json(packet / "INPUTS38_HANDOFF.json")["additional1"]
    result = read_json(packet / "authority/TEN_FIFTH_RESULT.json")
    publication = read_json(packet / "authority/TEN_FIFTH_PUBLICATION.json")
    reuse = read_json(packet / "authority/TEN_FIFTH_DEPENDENCY_REUSE.json")
    runtime = read_json(packet / "authority/TEN_FIFTH_RUNTIME.json")
    git_members = read_json(packet / "authority/TEN_FIFTH_GIT_MEMBERS.json")
    name = EXACT_TEN_HISTORY
    source = "b57d64ce2e34626fe66f8ded4dc1c6a261376a05f2847fac05fe7a30794a3ccd"
    obj = "4fd396a7fcbba0265a0f8a4efcdf45811a6a73294ab76058d351732c396ade64"
    audit = "c6096e203cf39c176b4e304c8c402b0cd84f50a3f585df1610c0bc6d2fe3db52"
    carrier = "91f19d45abcf1c929bcab3b32700d2e0be66611f"
    root = "reports/research/Serotine91TenFifthSamePredecessors/51748224964_1/"
    prior = next(r for r in original38["inputs"] if r["module"] == name)
    expected_endpoints = [name + "." + n for n in
                          ("numeric_after_five", "numeric_after_five_exists", "actual196_history")]
    need(row["module"] == name and row["carrier_commit"] == carrier
         and row["imports"] == prior["imports"] ==
         ["P196.Direct196Nongrowth.Prefix1715SamePredecessor",
          "P196.Direct196Nongrowth.Prefix10690Ancestry"]
         and row["original_acceptance"] == prior["original_acceptance"]
         and prior["physical_file_mode"] == "UNKNOWN"
         and row["trace"] is None and prior["trace"] is None
         and row["original_provider_replay_key"] is None
         and row["canonical_acceptance_key"] is None and prior["official_replay_key"] is None
         and row["new_ledger_membership"] is False
         and row["dependency_compilations"] == row["dependency_replays"] == 0,
         "Original accepted TenFifth identity/null/process fields differ")
    need(result["status"] == "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
         and result["module"] == name and result["source_sha256"] == source
         and result["object_sha256"] == obj and result["object_bytes"] == 1997080
         and result["audit_sha256"] == audit and result["workflow_run"] == "51748224964"
         and result["native_processes"] == 3 and result["full_type_examples"] == 3
         and result["dependency_compilations"] == result["dependency_replays"] == 0
         and result["endpoints"] == expected_endpoints,
         "Genuine original TenFifth three-stage acceptance differs")
    need(publication["status"] == publication["gate_status"] == "ONE_MODULE_THREE_ENDPOINTS_PASS"
         and publication["workflow_run"] == 51748224964 and publication["workflow_attempt"] == 1
         and publication["source_commit"] == result["source_commit"]
         and publication["validation_errors"] == []
         and publication["accepted_endpoints"] == expected_endpoints
         and len(publication["accepted_modules"]) == 1,
         "Original TenFifth publication authority differs")
    accepted = publication["accepted_modules"][0]
    need(accepted == prior["original_acceptance"]["original_record"]
         and accepted["module"] == name and accepted["source_sha256"] == source
         and accepted["object_sha256"] == obj
         and accepted["result_sha256"] == digest(packet / "authority/TEN_FIFTH_RESULT.json"),
         "Original accepted TenFifth module record differs")
    need([r["stage"] for r in result["records"]] == ["compile", "replay", "audit"],
         "Exactly the original three successful TenFifth stages are required")
    for stage in result["records"]:
        need(stage["status"] == "PASS" and stage["exit_code"] == 0
             and stage["source_sha256"] == source and stage["audit_source_sha256"] == audit
             and stage["object_sha256"] == obj and stage["object_bytes"] == 1997080
             and stage["LEAN_NUM_THREADS"] == "1"
             and stage["limits"] == {"memory_bytes": 8589934592,
                                     "cpu_seconds": 1200, "wall_seconds": 1200}
             and stage["dependency_reuse_sha256"] ==
             digest(packet / "authority/TEN_FIFTH_DEPENDENCY_REUSE.json"),
             "Original TenFifth actual stage/object/resource record differs")
        if stage["stage"] != "compile":
            need(stage["input_object_sha256"] == obj, "TenFifth replay/audit used another object")
    need(set(result["axioms"]) == set(expected_endpoints)
         and all(set(xs).issubset({"propext", "Classical.choice", "Quot.sound"})
                 for xs in result["axioms"].values())
         and accepted["explicit_type_examples"] == result["explicit_type_examples"]
         and len(result["explicit_type_examples"]) == 3,
         "Original TenFifth full-type/axiom authority differs")
    need(runtime["manifest_sha256"] == RUNTIME_SHA
         and runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
         and runtime["native_processes_launched"] == runtime["runtime_builds"] ==
             runtime["p196_compilations"] == runtime["p196_replays"] == 0
         and reuse["dependency_compilations"] == reuse["dependency_replays"] == 0
         and reuse["accepted_prior_targets"] == [],
         "Original TenFifth runtime/import authority differs")
    dependencies = reuse["original_dependencies"]
    need(len(dependencies) == 11 and set(dependencies).issubset(selected37),
         "Exactly eleven already selected dependencies must match")
    for module, contract in dependencies.items():
        selected = selected37[module]
        prior_source = selected["source_records"][0] if "source_records" in selected else selected["source"]
        need(contract["source_sha256"] == prior_source["sha256"]
             and contract["object_sha256"] == selected["object"]["sha256"],
             "TenFifth shared source/object differs: " + module)
        if "trace_sha256" in contract or "accepted_key" in contract:
            need(selected["trace"] is not None
                 and contract["trace_sha256"] == selected["trace"]["sha256"]
                 and contract["accepted_key"] == selected["original_provider_replay_key"],
                 "TenFifth original shared trace/key differs: " + module)
    need(git_members["carrier_commit"] == carrier and len(git_members["members"]) == 2,
         "Original Git member identity metadata differs")
    members = {r["role"]: r for r in git_members["members"]}
    for role, suffix, sha, size in (("source", ".lean", source, 22079),
                                   ("object", ".olean", obj, 1997080)):
        spec = row[role]
        member = members[role]
        path = root + "actual-files/" + name.replace(".", "/") + suffix
        need(prior[role]["commit"] == carrier
             and spec["path"] == path == prior[role]["path"] == member["path"]
             and spec["sha256"] == sha == prior[role]["sha256"]
             and spec["bytes"] == size == prior[role]["bytes"] == member["bytes"]
             and spec["git_blob"] == member["git_blob"]
             and spec["original_mode"] is None and spec["installed_mode"] == "0444"
             and member["type"] == "file"
             and publication["files"][path[len(root):]] == {"bytes": size, "sha256": sha},
             "Original TenFifth Git/source/object descriptor differs")
    source_file = packet / "authority/TEN_FIFTH_SOURCE.lean.txt"
    need(digest(source_file) == source and source_file.stat().st_size == 22079
         and helper.imports(source_file.read_text()) == row["imports"],
         "Original TenFifth source/import body differs")
    return row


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
    intake = read_json(packet / "authority/FIFTH_BOUNDS_INTAKE.json")
    publication = read_json(packet / "authority/FIFTH_BOUNDS_PUBLICATION.json")
    reuse = read_json(packet / "authority/FIFTH_BOUNDS_DEPENDENCY_REUSE.json")
    runtime = read_json(packet / "authority/FIFTH_BOUNDS_RUNTIME.json")
    need(intake["status"] == "PASS_ORIGINAL_FULL16_SOURCE_OBJECT_TYPES_CONTEXT_AND_THREE_STAGES"
         and intake["actual_acceptance"]["carrier"] == "6aa278e56bad860752d91bfb4e11c93a46f020d7"
         and intake["actual_acceptance"]["run"] == 51766048990
         and intake["actual_acceptance"]["status"] == "ONE_MODULE_TWO_ENDPOINTS_PASS"
         and publication["status"] == publication["gate_status"] == "ONE_MODULE_TWO_ENDPOINTS_PASS"
         and publication["workflow_run"] == 51766048990 and publication["workflow_attempt"] == 1,
         "Genuine five-module carrier acceptance differs")
    need(reuse["dependency_compilations"] == reuse["dependency_replays"] == 0
         and runtime["manifest_sha256"] == RUNTIME_SHA
         and runtime["native_processes_launched"] == runtime["runtime_builds"] == 0,
         "Original fifth-bounds import/runtime authority differs")
    prior = intake["accepted_import"]["original_dependencies"]
    accepted_last = {r["module"]: r for r in publication["accepted_modules"]}
    base_root = handoff["original91_publication"]["root"] + "/"
    for row in extra:
        name = row["module"]
        need(row["trace"] is None and row["original_provider_replay_key"] is None
             and row["canonical_acceptance_key"] is None and row["new_ledger_membership"] is False
             and row["dependency_compilations"] == row["dependency_replays"] == 0,
             "Accepted91 trace/key nulls or original process credit were rewritten")
        for role in ("source", "object"):
            spec = row[role]
            need(spec["path"].startswith(base_root)
                 and publication["files"][spec["path"][len(base_root):]] ==
                 {"bytes": spec["bytes"], "sha256": spec["sha256"]},
                 "Published source/object pair differs")
        if name in prior:
            need(row["original_acceptance"] == prior[name], "Original accepted91 ancestor descriptor differs")
        else:
            need(name == "P196.Direct196Nongrowth.Prefix10695FifthBounds"
                 and name in accepted_last
                 and accepted_last[name]["source_sha256"] == row["source"]["sha256"]
                 and accepted_last[name]["object_sha256"] == row["object"]["sha256"],
                 "Unbound new acceptance was added to original inputs")
    base_selection = read_json(packet / "INPUTS37_HANDOFF.json")
    need(base_selection["schema"] == "p196-r64-ten-eleven-accepted37-input-handoff-v1"
         and base_selection["status"] == "SOURCE_AND_ACCEPTED_INPUT_METADATA_HANDOFF_NOT_NEW_NATIVE_ACCEPTANCE"
         and base_selection["scope"] == {"accepted_inputs": 37, "new_modules": 2,
                                          "new_endpoints": 2, "native_stages": 6}
         and base_selection["original40_handoff_sha256"] == digest(packet / "INPUTS40_HANDOFF.json")
         and base_selection["original35"] == handoff["original35"]
         and base_selection["additional2"] == [r for r in extra if r["module"] in EXACT_ADDITIONAL2]
         and {r["module"] for r in base_selection["additional2"]} == set(EXACT_ADDITIONAL2),
         "Exact original35 plus selected original2 authority differs")
    selected_rows = old + base_selection["additional2"]
    selected_by_name = {r["module"]: r for r in selected_rows}
    need(len(selected_by_name) == 37
         and base_selection["omitted_original40_modules"] ==
         sorted(r["module"] for r in extra if r["module"] not in EXACT_ADDITIONAL2),
         "Thirty-seven selected identities or omitted-three boundary differs")
    ten = read_json(packet / "authority/TEN_ORIGINAL_IMPORT_IDENTITIES.json")
    ten_graph = read_json(packet / "authority/TEN_EXACT_SOURCE_CLOSURE.json")
    need(ten["required_old_inputs"] == 37 and len(ten["inputs"]) == 37
         and len({r["module"] for r in ten["inputs"]}) == 37
         and {r["module"] for r in ten["inputs"]} == set(selected_by_name),
         "Original Ten thirty-seven input set differs")
    for row in ten["inputs"]:
        selected = selected_by_name[row["module"]]
        source = selected["source_records"][0] if "source_records" in selected else selected["source"]
        need(row["imports"] == selected["imports"]
             and row["source"]["sha256"] == source["sha256"]
             and row["source"]["bytes"] == source["bytes"]
             and row["object"]["sha256"] == selected["object"]["sha256"]
             and row["object"]["bytes"] == selected["object"]["bytes"],
             "Ten original source/object/import identity differs: " + row["module"])
        trace = row.get("trace") or {}
        original_trace = trace.get("sha256", row.get("original_acceptance", {}).get("trace_sha256"))
        original_key = row["replay_key"] if "replay_key" in row else row.get("original_acceptance", {}).get("replay_key")
        selected_trace = selected["trace"]["sha256"] if selected["trace"] is not None else None
        need(original_trace == selected_trace
             and original_key == selected["original_provider_replay_key"],
             "Ten original trace/key null or identity differs: " + row["module"])
    original37_graph = {r["module"]: r["imports"] for r in selected_rows}
    need(original37_graph ==
         {n: ds for n, ds in ten_graph["graph"].items()
          if n != "P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper"}
         and ten_graph["source_sha256"] ==
         "474d251822d1e7878686db6346b4745510768ecb960de4b51bc2836a97e6d13c"
         and ten_graph["audit_sha256"] ==
         "213b1bacedcb3ab8e0efcb01d1e5d595e160ccfb0114591784eb8f91bd4282db",
         "Retained original37 graph/source authority differs")
    selection = read_json(packet / "INPUTS38_HANDOFF.json")
    original38 = read_json(packet / "authority/TEN_NINTH_INPUTS38.json")
    current_graph = read_json(packet / "authority/TEN_NINTH_EXACT_SOURCE_CLOSURE.json")
    need(selection["schema"] == "p196-r64-ten-ninth-upper-repair-accepted38-input-handoff-v1"
         and selection["status"] == "SOURCE_AND_ACCEPTED_INPUT_METADATA_HANDOFF_NOT_NEW_NATIVE_ACCEPTANCE"
         and selection["scope"] == SCOPE
         and selection["original37_handoff_sha256"] == digest(packet / "INPUTS37_HANDOFF.json")
         and selection["original40_handoff_sha256"] == digest(packet / "INPUTS40_HANDOFF.json")
         and selection["original35"] == handoff["original35"]
         and selection["additional2"] == base_selection["additional2"]
         and selection["omitted_original40_modules"] == base_selection["omitted_original40_modules"]
         and original38["required_old_inputs"] == 38 and len(original38["inputs"]) == 38
         and len({r["module"] for r in original38["inputs"]}) == 38
         and [r for r in original38["inputs"] if r["module"] != EXACT_TEN_HISTORY] == ten["inputs"],
         "Original37 plus exactly one accepted TenFifth authority differs")
    history = validate_ten_fifth_authority(packet, selected_by_name, original38, helper)
    selected_rows = selected_rows + [history]
    selected_by_name = {r["module"]: r for r in selected_rows}
    need(len(selected_by_name) == 38
         and set(selected_by_name) == {r["module"] for r in original38["inputs"]},
         "Exact thirty-eight source/object set differs")
    manifest = read_json(packet / "accepted_imports.json")
    expected = [expected_row(r, "R92_ORIGINAL35", digest(packet / "authority/R92_CONTEXT_REVIEW.json")) for r in old]
    expected += [expected_row(r, "GENUINE_ACCEPTED91_ADDITIONAL5") for r in selection["additional2"]]
    expected.append(expected_row(history, "GENUINE_ACCEPTED91_TEN_FIFTH"))
    need(manifest["imports"] == sorted(expected, key=lambda r: r["module"])
         and manifest["records"] == [] and manifest["pending_roots"] == []
         and manifest["context_conflicts"] == [] and manifest["pending_producers"] == []
         and manifest["accepted_roots"] == selection["closure"]["direct_imports"],
         "Executable thirty-eight-input projection differs from retained original authority")
    archive = handoff["original35"]["archive"]
    need(manifest["providers"] == {"original_r92_35": {
        "kind": "artifact", "repository": "taco-jpg/p196-algorithm",
        "artifact_id": archive["artifact_id"], "bytes": archive["bytes"],
        "sha256": archive["sha256"], "format": "zip", "original_run": archive["run_id"]}},
        "Original artifact provider changed")
    need(manifest["authority"] == {
        "handoff_sha256": digest(packet / "INPUTS38_HANDOFF.json"),
        "original37_handoff_sha256": digest(packet / "INPUTS37_HANDOFF.json"),
        "ten_ninth_inputs_sha256": digest(packet / "authority/TEN_NINTH_INPUTS38.json"),
        "ten_ninth_graph_sha256": digest(packet / "authority/TEN_NINTH_EXACT_SOURCE_CLOSURE.json"),
        "ten_fifth_result_sha256": digest(packet / "authority/TEN_FIFTH_RESULT.json"),
        "ten_fifth_publication_sha256": digest(packet / "authority/TEN_FIFTH_PUBLICATION.json"),
        "ten_fifth_runtime_sha256": digest(packet / "authority/TEN_FIFTH_RUNTIME.json"),
        "ten_fifth_reuse_sha256": digest(packet / "authority/TEN_FIFTH_DEPENDENCY_REUSE.json"),
        "ten_fifth_git_members_sha256": digest(packet / "authority/TEN_FIFTH_GIT_MEMBERS.json"),
        "original40_handoff_sha256": digest(packet / "INPUTS40_HANDOFF.json"),
        "ten_original_identities_sha256": digest(packet / "authority/TEN_ORIGINAL_IMPORT_IDENTITIES.json"),
        "ten_original_graph_sha256": digest(packet / "authority/TEN_EXACT_SOURCE_CLOSURE.json"),
        "r92_context_review_sha256": digest(packet / "authority/R92_CONTEXT_REVIEW.json"),
        "r92_context_run_sha256": digest(packet / "authority/R92_CONTEXT_RUN.json"),
        "fifth_intake_sha256": digest(packet / "authority/FIFTH_BOUNDS_INTAKE.json"),
        "fifth_publication_sha256": digest(packet / "authority/FIFTH_BOUNDS_PUBLICATION.json"),
        "validation": "Controller validates all retained authority bodies and exact module/source/object pairs before this unchanged restorer is called."},
        "Original and selected authority file map differs")
    modules = restore.validate_graph(manifest)
    graph = {name: row["imports"] for name, row in modules.items()}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    target_graph = {row["module"]: row["source_imports"] for row in pins["targets"]}
    full_graph = {**graph, **target_graph}
    need(len(modules) == 38 and graph == closure["accepted_graph"]
         and graph == {n: ds for n, ds in current_graph["graph"].items() if n != EXACT_TARGETS[0][0]}
         and set(modules) == set(selection["closure"]["modules"])
         and len(selection["closure"]["modules"]) == 38
         and closure["accepted_project_edges"] == 69
         and sum(helper.project(d) for r in modules.values() for d in r["imports"]) == 69
         and closure["total_nodes"] == 40 and closure["total_project_edges"] == 73
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 73
         and closure["graph"] == full_graph and closure["target_graph"] == target_graph
         and closure["scope"] == SCOPE
         and selection["closure"]["missing"] == []
         and selection["closure"]["original35_not_needed"] == []
         and current_graph["source_sha256"] ==
         "b78e72398e089b603998261e12b0214a7fa3acdc37894dba48037c76e26df938"
         and current_graph["audit_sha256"] == EXACT_TARGETS[0][2],
         "Exact thirty-eight-plus-two source graph is not closed")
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
    need(selection["closure"]["direct_imports"] ==
         list(dict.fromkeys(d for ds in target_graph.values() for d in ds)),
         "Selected direct-import union differs")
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
        "WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "INPUTS40_HANDOFF.json", "INPUTS37_HANDOFF.json",
        "accepted_imports.json", "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json",
        "source_reviews/TEN_INDEPENDENT_SOURCE_REVIEW.json",
        "source_reviews/UPPER_INDEPENDENT_SOURCE_REVIEW.json",
        "authority/TEN_ORIGINAL_IMPORT_IDENTITIES.json", "authority/TEN_EXACT_SOURCE_CLOSURE.json",
        "INDEPENDENT_CONTROL_REVIEW.json",
        "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "authority/R92_INPUTS35.json", "authority/R92_CONTEXT_RUN.json",
        "authority/R92_CONTEXT_REVIEW.json", "authority/R92_ORIGINAL35_IDENTITIES.json",
        "authority/FIFTH_BOUNDS_INTAKE.json", "authority/FIFTH_BOUNDS_PUBLICATION.json",
        "authority/FIFTH_BOUNDS_DEPENDENCY_REUSE.json", "authority/FIFTH_BOUNDS_RUNTIME.json",
        "INPUTS38_HANDOFF.json", "authority/TEN_NINTH_INPUTS38.json",
        "authority/TEN_NINTH_EXACT_SOURCE_CLOSURE.json", "authority/TEN_FIFTH_RESULT.json",
        "authority/TEN_FIFTH_PUBLICATION.json", "authority/TEN_FIFTH_RUNTIME.json",
        "authority/TEN_FIFTH_DEPENDENCY_REUSE.json", "authority/TEN_FIFTH_GIT_MEMBERS.json",
        "authority/TEN_FIFTH_SOURCE.lean.txt"}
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
         and review.get("status") == "PASS_TEN_NINTH_UPPER_REPAIR38_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["INPUTS38_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 38},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen" and claim.get("fence") == 2
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and pins.get("native_task_fence") == 2,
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
    ten_review = read_json(packet / "source_reviews/TEN_INDEPENDENT_SOURCE_REVIEW.json")
    upper_review = read_json(packet / "source_reviews/UPPER_INDEPENDENT_SOURCE_REVIEW.json")
    need(files["source_reviews/TEN_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "e8571e9bd8f2d2b5acee3fbce418c57ea3eb24a02b231a83bc3a771b4d0b3115"
         and ten_review["status"] == "PASS_UNCOMPILED"
         and ten_review["candidate"]["commit"] == "2e33166e79f9e8a9e47ffeb0b90abd8c27b3994f"
         and ten_review["source"]["sha256"] == EXACT_TARGETS[0][1]
         and ten_review["audit"]["sha256"] == EXACT_TARGETS[0][2]
         and ten_review["endpoint"] == EXACT_ENDPOINTS[EXACT_TARGETS[0][0]],
         "Exact conditional TenNinth independent source/type review differs")
    need(files["source_reviews/UPPER_INDEPENDENT_SOURCE_REVIEW.json"] ==
         "69292b625c9608293c9223201993f965016457a29d9bff9ef6c9802556899653"
         and upper_review["status"] == "PASS_SOURCE_REVIEW_UNCOMPILED"
         and upper_review["candidate"]["commit"] == "047b6d364ced830818d5bb4ab42905e06217fa58"
         and upper_review["candidate"]["source"]["sha256"] == EXACT_TARGETS[1][1]
         and upper_review["candidate"]["audit"]["sha256"] == EXACT_TARGETS[1][2]
         and upper_review["candidate"]["source"]["path"] == "draft/OuterElevenTenFifthUpper.lean.txt"
         and upper_review["candidate"]["audit"]["path"] == "draft/ImportedAudit.lean.txt"
         and upper_review["exact_delta"]["literal_full_public_audit_type_exact"] is True
         and upper_review["exact_delta"]["no_admissions"] is True,
         "Exact repaired TenUpper independent source/type review differs")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 38, "Thirty-eight original inputs were not restored")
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
                      accepted_import_count=len(plan), original35_count=35, accepted91_count=3,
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
        record["acceptance_scope"] = "Only the two new original full-type modules; thirty-eight prior imports unchanged, no canonical ledger/key or main publication."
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
