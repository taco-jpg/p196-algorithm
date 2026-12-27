#!/usr/bin/env python3
"""One original17/14 Eleventh correlated consumer; forty-three accepted inputs are restored without execution."""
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
SCHEMA = 'p196-r64-eight17-eleventh-native-v1'
ORIGINAL38_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth",
     "d216a0bec7c1d85e5cc99f511846f69d7e222064c1e020f3a7d8951150274d54",
     "2c465142991d3e8098b78f0683aff7df7a9b0909eebe2a8d0df966838cc1a575"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper",
     "d00ebdacfa8b8ce1c082c71ac2c75a9fd4992bfc9b266ffc52043bf6e9c4dc77",
     "213b1bacedcb3ab8e0efcb01d1e5d595e160ccfb0114591784eb8f91bd4282db"),
)
ORIGINAL38_SCOPE = {"accepted_inputs": 38, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
EXACT_TARGETS = (
    ('P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport',
     '47864e415e128a6c41086f6c5785e248bb50a9e131e0046924e5174f3fa93c53',
     '44a82a759a9b1129a4cf940100816c4f5a61fbc7fde45c21fef08df776dafe71'),
)
EXACT_ENDPOINTS = {'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport': 'P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport.actual196_0001000_ten_eight_seventeen_eleventh_support'}
ORIGINAL_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport":{"file":"source_reviews/OuterElevenTenEightSeventeenEleventhSupport.json","bytes":22964,"sha256":"5a63fa0fc67efe20fb1def4f4e02208229282939a1d24eb1b6b1b21e6ffc42ab","review_commit":"2eb9a310800da7bc6005d960860c2dbeb66c34ca","candidate_commit":"419ad0ddf84413b6c7adf128b5d80e12634d06a0"}}
R1_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport":{"file":"source_repair_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":16979,"sha256":"bd4e053e1661a1b939a66c408d6fbeba9462377a2f9342bfa3af391ed70c4677","review_commit":"b430ad508efc9bfc1238cffa102896e6627ae174","candidate_commit":"5032d93e5b2956c1c82f368275e9b17e04700293"}}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport":{"file":"source_repair2_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":22262,"sha256":"2401b6807256355be5374de71fe9268d6be482a7bcbbe6705554ea43ac97df86","review_commit":"31ffa79e9a72cb7c3a29f11f4bf2984ea5299129","candidate_commit":"0b816d22ee340d058893ebca53d414bed324bb87"}}

EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
TASK = 'p196-r64-eight17-eleventh-native-43-1-1'
BRANCH = 'research/f86-eight17-eleventh-correlated-retry2-native-20261225'
SCOPE = {'accepted_inputs': 43, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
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


def validate_original38_authority(packet, pins, helper, restore):
    SCOPE = ORIGINAL38_SCOPE
    EXACT_TARGETS = ORIGINAL38_TARGETS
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


def validate_accepted_pair(packet, old_manifest, helper):
    outcome = read_json(packet / "authority/TEN_PAIR_OUTCOME.json")
    receipt = read_json(packet / "authority/TEN_PAIR_RUN.json")
    handoff = read_json(packet / "ACCEPTED40_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    need(digest(packet / "authority/TEN_PAIR_OUTCOME.json") ==
         "8a0341898283ec52ad3d39282ae347e97ee77d00078bd8f3af679704f0503f22"
         and digest(packet / "authority/TEN_PAIR_RUN.json") ==
         "ee75e3e0186e96a1b4585256208127399b7c7fc32cd0a410ce9be85249b91e44"
         and digest(packet / "ACCEPTED40_HANDOFF.json") ==
         "9a61f3e22ccff1de2c742ed07af0d9286edf6f2c190997f9a734bca711ed0896"
         and digest(packet / "accepted_imports.json") ==
         "eeb0b57e7a8f0009a916fe103217212262e92a003529943c595690ab7e3fa667",
         "Exact prior accepted-pair evidence or accepted40 manifest differs")
    names = [r[0] for r in ORIGINAL38_TARGETS]
    need(outcome["status"] == "ACCEPTED_TWO_ORIGINAL_FULL_TYPE_MODULES"
         and outcome["original_run"]["bootstrap_commit"] ==
         "1c909d68b7a95d6c2c50335ae82a471b9f7b529e"
         and outcome["original_run"]["run_id"] == 51808444667
         and outcome["original_run"]["job_id"] == 160167630994
         and outcome["original_run"]["run_attempt"] == 1
         and outcome["original_run"]["conclusion"] == "success"
         and outcome["acceptance"]["full_type_not_merely_name_checks"] is True
         and outcome["acceptance"]["canonical_ledger_or_key_update"] is False
         and outcome["acceptance"]["main_publication"] is False
         and outcome["acceptance"]["global_resolution_claim"] is False,
         "Actual original accepted-pair scope differs")
    need(receipt["schema"] == "p196-r64-ten-ninth-upper-repair-native-v1-receipt"
         and receipt["status"] == "passed"
         and receipt["source_commit"] == outcome["original_run"]["bootstrap_commit"]
         and receipt["pins_sha256"] == outcome["original_run"]["pins_sha256"]
         and receipt["scope"] == ORIGINAL38_SCOPE
         and receipt["accepted_import_count"] == 38
         and receipt["native_processes_started"] == receipt["native_launch_attempts"] == 6
         and len(receipt["targets"]) == 2 and len(receipt["stages"]) == 6
         and receipt["old_source_compilations"] == receipt["old_replays"] ==
             receipt["canonical_key_updates"] == receipt["version_probes"] == 0
         and receipt["canonical_activation"] is False
         and receipt["original_compiler_binary_sha256"] is None
         and receipt["original_full_std_inventory"] is None
         and receipt["original_unknown_runtime_fields_preserved"] is True,
         "Original successful stages or historical unknowns differ")
    old_by_name = {r["module"]: r for r in old_manifest["imports"]}
    all_by_name = {r["module"]: r for r in manifest["imports"]}
    need(len(old_by_name) == 38 and len(all_by_name) == len(manifest["imports"]) == 40
         and all(all_by_name.get(n) == row for n, row in old_by_name.items())
         and set(all_by_name) - set(old_by_name) == set(names),
         "Original38 identity/provider records changed or wrong new pair selected")
    changes = {"purpose", "accepted_roots", "imports", "ten38_extension_authority"}
    need({k: v for k, v in manifest.items() if k not in changes} ==
         {k: v for k, v in old_manifest.items() if k not in changes}
         and manifest["accepted_roots"] == old_manifest["accepted_roots"] + names
         and manifest["ten38_extension_authority"]["newly_reused_modules"] == names
         and manifest["ten38_extension_authority"]["accepted_evidence_commit"] ==
             "d2f1d6b235277fc3bdf6d27afa746cfb8b2213c3"
         and manifest["ten38_extension_authority"]["original_provider_reacquisition"] is False
         and manifest["ten38_extension_authority"]["original38_rows_and_authority_unchanged"] is True
         and handoff["accepted_inputs"] == 40 and handoff["old38_unchanged"] is True
         and handoff["parent_acceptance_commit"] == "d2f1d6b235277fc3bdf6d27afa746cfb8b2213c3"
         and handoff["new_manifest_sha256"] == digest(packet / "accepted_imports.json"),
         "Accepted40 metadata extension is not the exact retained projection")
    expected_snapshot = {helper.module_path(n, ".olean").as_posix(): row["object"]["sha256"]
                         for n, row in old_by_name.items()}
    need(receipt["accepted_import_snapshot"] == expected_snapshot,
         "Original accepted-pair run used different old38 objects")
    accepted = outcome["acceptance"]["accepted_targets"]
    need([r["module"] for r in accepted] == names
         and [r["module"] for r in receipt["targets"]] == names
         and [(r["module"], r["stage"]) for r in receipt["stages"]] ==
         [(n, stage) for n in names for stage in ("compile", "official_replay", "imported_audit")],
         "Original two-target stage order differs")
    for actual, recorded in zip(receipt["targets"], accepted):
        name = actual["module"]
        row = all_by_name[name]
        authority = row["original_acceptance"]
        endpoint = recorded["endpoint"]
        need(actual["status"] == "passed"
             and actual["source_sha256"] == recorded["source"]["sha256"] == row["source"]["sha256"]
             and actual["audit_sha256"] == recorded["audit"]["sha256"]
             and actual["object_sha256"] == recorded["object"]["sha256"] == row["object"]["sha256"]
             and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None
             and authority["trace"] is None and authority["canonical_replay_key"] is None
             and authority["new_acceptance"] is False and authority["new_ledger_membership"] is False
             and authority["original_run_id"] == 51808444667
             and authority["original_job_id"] == 160167630994
             and authority["original_run_attempt"] == 1
             and authority["original_bootstrap_commit"] == receipt["source_commit"]
             and authority["accepted_input_reuse_only"] is True
             and authority["original38_postchecks_passed"] is True
             and authority["original_runtime_inventory_sha256"] == RUNTIME_SHA,
             "Original accepted-pair source/object/null/authority identity differs: " + name)
        for role in ("source", "object"):
            spec, origin = row[role], recorded[role]
            need(spec["kind"] == "repository_file"
                 and spec["repository"] == "taco-jpg/p196-algorithm"
                 and spec["commit"] == "d2f1d6b235277fc3bdf6d27afa746cfb8b2213c3"
                 and spec["path"] ==
                     "research/checkpoints/f86-ten-ninth-upper-repair-native-20261225/actual_51808444667_1/" + origin["path"]
                 and spec["bytes"] == origin["bytes"] and spec["sha256"] == origin["sha256"]
                 and spec["git_blob"] == origin["git_blob"] and spec["original_mode"] == 0o644,
                 "Original accepted-pair immutable Git provider differs: " + name)
        source_file = packet / "accepted_pair" / (name.split(".")[-1] + ".lean.txt")
        audit_file = packet / "accepted_pair" / (name.split(".")[-1] + ".audit.lean.txt")
        need(source_file.stat().st_size == recorded["source"]["bytes"]
             and audit_file.stat().st_size == recorded["audit"]["bytes"]
             and digest(source_file) == recorded["source"]["sha256"]
             and digest(audit_file) == recorded["audit"]["sha256"]
             and helper.imports(source_file.read_text()) == row["imports"]
             and helper.imports(audit_file.read_text()) == [name],
             "Original accepted-pair source/audit/import bytes differ")
        source_text, audit_text = source_file.read_text(), audit_file.read_text()
        declaration = "theorem " + endpoint.rsplit(".", 1)[1]
        need(source_text.count(declaration) == 1 and audit_text.count("\nexample\n") == 1,
             "Original full-type source/audit declaration is ambiguous")
        literal = source_text.split(declaration, 1)[1].split(" := by", 1)[0]
        audit_literal = audit_text.split("\nexample", 1)[1].split(" :=\n", 1)[0]
        need(literal == audit_literal == recorded["literal_type"] == authority["literal_type"]
             and hashlib.sha256(literal.encode()).hexdigest() == recorded["literal_type_sha256"] ==
                 authority["literal_type_sha256"],
             "Original full literal accepted type differs")
        expected_axioms = recorded["axioms"]
        need(expected_axioms == authority["endpoint_axioms"]
             and set(expected_axioms).issubset({"propext", "Classical.choice", "Quot.sound"})
             and actual["endpoint_axioms"] == {endpoint: expected_axioms},
             "Original accepted endpoint axiom identity differs")
        for stage in (r for r in receipt["stages"] if r["module"] == name):
            log = packet / "accepted_pair" / "logs" / stage["log"]
            need(stage["status"] == "passed" and stage["returncode"] == 0
                 and digest(log) == stage["log_sha256"],
                 "Original accepted native-stage log differs")
            printed = next(r for r in outcome["stages"]
                           if r["module"] == name and r["stage"] == stage["stage"])
            need(printed["command"] == stage["command"] and printed["cwd"] == stage["cwd"]
                 and printed["returncode"] == stage["returncode"] == 0
                 and printed["log_sha256"] == stage["log_sha256"]
                 and printed["postcheck_status"] == "passed",
                 "Original accepted outcome/stage receipt differs")
            pc = stage["postcheck"]
            need(pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 38
                 and pc["failures"] == [] and pc["mode_failures"] == []
                 and pc["restored_objects"] == {"status": "passed", "count": 38}
                 and pc["new_object_hashes"][helper.module_path(name, ".olean").as_posix()] ==
                     row["object"]["sha256"]
                 and pc["runtime"]["status"] == "passed"
                 and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
                 and pc["runtime"]["expected_records_sha256"] ==
                     pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
                 and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
                 "Original accepted stage changed old38, same object or complete runtime")
            if stage["stage"] == "imported_audit":
                target = {"module": name, "endpoints": [endpoint],
                          "audit_print_names": {endpoint: endpoint}}
                need(helper.parse_axioms(log.read_text(), target) == {endpoint: expected_axioms},
                     "Original imported-audit log differs from retained axiom authority")
    need(receipt["runtime"] == read_json(packet / "prior/original38/gate_pins.json")["runtime"]
         and receipt["runtime_inventory_before_native"]["status"] == "passed"
         and receipt["runtime_inventory_before_native"]["manifest_sha256"] == RUNTIME_SHA
         and handoff["old_native_processes"] == handoff["provider_original_reacquisitions"] == 0,
         "Original runtime or reuse-only custody boundary differs")
    return manifest


def validate_original_authority(packet, pins, helper, restore):
    """Reuse the exact accepted42 validator and admit only the original checked Eight17 object."""
    prior = packet / "original42"
    prior_pins = read_json(prior / "gate_pins.json")
    need(digest(prior / "run_gate.py") ==
             "b736ff61b9e44eae627414e653ead49c1a1a0993c72fb6b354fc76ecb960c505"
         and digest(prior / "gate_pins.json") ==
             "1e3721ecab2f00c0c082acc52ec38e05305a6dfc201fbfa80e8218f0e8d1bfe8"
         and prior_pins["schema"] == "p196-r64-eight17-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] ==
             {"accepted_inputs":42,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS
         and all(pins["files"].get("original42/" + n) == v for n, v in prior_pins["files"].items()),
         "Exact accepted42 original validator, enabled pins, runtime or retained files differ")
    original = load_helper(prior, "run_gate")
    old_handoff, old_manifest, old_modules, old_graph = (
        original.validate_original_authority(prior, prior_pins, helper, restore))
    # Only immutable metadata validators are called; the old main and proof stages are never called.
    name = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSeventeen"
    endpoint = name + ".actual196_0001000_ten_eight_four_nine_seventeen"
    evidence_commit = "29add9be4bbd1f3e779af2afae3cc2795922e2da"
    evidence_root = "research/checkpoints/f86-eight17-explicit-carry-custody-20261225"
    custody = packet / "eight17_custody"
    origin = custody / "original/r64-eight17-native"
    root_acceptance = read_json(packet / "eight17_acceptance/ROOT_ACCEPTANCE.json")
    outcome = read_json(custody / "OUTCOME.json")
    verification = read_json(custody / "VERIFICATION.json")
    projection = read_json(custody / "CONSOLE_ARCHIVE_EQUALITY.json")
    run = read_json(origin / "evidence/run.json")
    exported = read_json(custody / "original/r64-eight17-native-export-manifest.json")
    readback = read_json(packet / "eight17_custody_readback/SOURCE_READBACK.json")
    handoff = read_json(packet / "ACCEPTED43_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    resolution = read_json(packet / "ADMISSION_RESOLUTION.json")
    need(digest(packet / "eight17_acceptance/ROOT_ACCEPTANCE.json") ==
             "bedb5e3e22f5bf9c00489e782bc7485fb19846a8935765f13d55e0a449bb1638"
         and digest(custody / "OUTCOME.json") ==
             "8a1fd73bcca7fadd3c622415e5ba27f9e10e3073c46f382a5594720bc7c926c8"
         and digest(custody / "VERIFICATION.json") ==
             "3e6c9da8a77fe06096f11a43f58ed2b8039a0d612cb7fe3a7c29a204ad9ba9c2"
         and digest(origin / "evidence/run.json") ==
             "39e77846358963cc51a9e4231166386d49a00f5c5091517efd76465594e8d86c"
         and digest(custody / "original/r64-eight17-native-export-manifest.json") ==
             "e47cec2a1e7c32207246e38da5eabf6c5c7c3334f25439858c254829408bf458"
         and digest(packet / "eight17_custody_readback/SOURCE_READBACK.json") ==
             "49ab2bec331782617317dd25d4972bdf3ec4e2b8f4a7783a61d97d1c6ea19caf"
         and digest(packet / "accepted_imports.json") == "d0d9099352b95367715245643f167fc7896b79f7c7eb7a2820038c2245dd445e",
         "Genuine Eight17 acceptance/custody/run/export/readback or current43 identity differs")
    old_by_name = {r["module"]:r for r in old_manifest["imports"]}
    all_by_name = {r["module"]:r for r in manifest["imports"]}
    need(len(old_by_name) == 42 and len(all_by_name) == len(manifest["imports"]) == 43
         and all(all_by_name.get(n) == r for n, r in old_by_name.items())
         and set(all_by_name) - set(old_by_name) == {name}
         and manifest["imports"][:42] == old_manifest["imports"],
         "Original42 rows or exact sole Eight17 extension differ")
    changes = {"purpose","accepted_roots","imports","eight17_extension_authority"}
    need({k:v for k,v in manifest.items() if k not in changes} ==
             {k:v for k,v in old_manifest.items() if k not in changes}
         and manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and manifest["eight17_extension_authority"] == handoff["admission_authority"]
         and handoff["schema"] == 1 and handoff["status"] == "GENUINE_ACCEPTED_INPUT_SOURCE_PROJECTION_ONLY"
         and (handoff["old_inputs"],handoff["newly_reused_inputs"],handoff["total_accepted_inputs"]) == (42,1,43)
         and handoff["all42_original_records_unchanged"] is True
         and handoff["all_old_provider_maps_unchanged"] is True
         and handoff["original42_manifest"]["sha256"] == digest(prior / "accepted_imports.json")
         and handoff["current43_manifest"]["sha256"] == digest(packet / "accepted_imports.json")
         and handoff["new_input_module"] == name
         and handoff["old_native_reexecutions"] == handoff["new_native_processes"] ==
             handoff["original_archive_acquisitions_by_current_author"] == 0
         and handoff["all43_physical_restoration_performed"] is False,
         "Current43 input handoff or historical original authority differs")
    row = all_by_name[name]
    authority = row["original_acceptance"]
    need(row == read_json(packet / "EIGHT17_REUSE_RECORD.json")
         and authority["root_acceptance"] == handoff["admission_authority"]["root_acceptance"]
         and authority["original_evidence_commit"] == evidence_commit
         and authority["original_evidence_root"] == evidence_root
         and root_acceptance["schema"] == "p196-root64-eight17-original-acceptance-v1"
         and root_acceptance["status"] == "ACCEPTED_ORIGINAL_NATIVE_THEOREM"
         and root_acceptance["root_actor"] == 64 and root_acceptance["P196_status"] == "UNDECIDED"
         and (root_acceptance["original_run"],root_acceptance["original_job"],root_acceptance["attempt"]) ==
             (51889756992,160428173026,1)
         and root_acceptance["head"] == "4b9d9916e70f2fb30631dff2c3be52fe20f84852"
         and root_acceptance["scope"] == prior_pins["new_scope"]
         and root_acceptance["limits"] == LIMITS
         and root_acceptance["root_validation"]["checks"] == 28
         and root_acceptance["root_validation"]["failed"] == 0
         and root_acceptance["custody"]["commit"] == evidence_commit
         and root_acceptance["custody_readback_commit"] == "80eb9df22693b73638dff1bfccb9418b6e118e45"
         and root_acceptance["original_launch"]["fence"] == 4
         and root_acceptance["current_task"]["fence"] == 5
         and root_acceptance["original_source_review"] == "99c3ab709f3f18bc4f643c3596e825ab94647845"
         and root_acceptance["original_control_review"] == "f31bd285dd8237847547fda7a4855d58980683ea",
         "Genuine root original Eight17 acceptance or original/current fence history differs")
    need(outcome["status"] == "PASS_COMPLETE_ORIGINAL_NATIVE_CUSTODY"
         and outcome["verification"] == {"checks":16702,"passed":16702,"failed":[]}
         and verification["status"] == "PASS_COMPLETE_ORIGINAL_CUSTODY"
         and verification["check_count"] == verification["passed"] == len(verification["checks"]) == 16702
         and verification["failed"] == [] and all(r["passed"] is True for r in verification["checks"])
         and readback["status"] == "PASS_COMPLETE_ORIGINAL_CUSTODY_PUBLICATION_READBACK"
         and readback["candidate"]["commit"] == evidence_commit
         and readback["totals"]["files"] == len(readback["complete_full_body_readbacks"]) == 36
         and readback["totals"]["failed_checks"] == 0
         and readback["raw_object"]["hosted"] is True
         and readback["raw_object"]["full_remote_binary_readback"] is True
         and outcome["archive"] == root_acceptance["archive"]
         and outcome["archive"]["members"] == 1112
         and outcome["archive"]["manifest_payload_members"] == 1111
         and outcome["archive"]["bootstrap_files"] == 1021 and outcome["archive"]["omissions"] == 0
         and outcome["projection"] == root_acceptance["projection"] ==
             {"files":9,"chunks":118,"bytes":2736667,"exact_same_archive":True}
         and outcome["collection"]["original_artifact_id"] == 17889182571
         and outcome["collection"]["original_log_requests_reported"] ==
             outcome["collection"]["original_artifact_requests_reported"] == 1,
         "Complete original custody, original once-acquired artifact or exact projection differs")
    need(run["schema"] == "p196-r64-eight17-native-v1-receipt" and run["status"] == "passed"
         and run["source_commit"] == root_acceptance["head"]
         and run["pins_sha256"] == digest(prior / "gate_pins.json")
         and run["scope"] == root_acceptance["scope"] == outcome["scope"]
         and run["accepted_import_count"] == 42
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and all(run[k] == 0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"))
         and run["canonical_activation"] is False
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["runtime"] == prior_pins["runtime"] == pins["runtime"]
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and run["targets"] == root_acceptance["targets"] == outcome["targets"]
         and run["stages"] == root_acceptance["native_stages"] == outcome["native_stages"]
         and [(r["module"],r["stage"]) for r in run["stages"]] ==
             [(name,s) for s in ("compile","official_replay","imported_audit")],
         "Original Eight17 full three-stage receipt differs")
    expected_snapshot = {helper.module_path(n,".olean").as_posix():r["object"]["sha256"]
                         for n,r in old_by_name.items()}
    need(run["accepted_import_snapshot"] == expected_snapshot
         and run["source_graph"] == {**old_graph,name:row["imports"]}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Original Eight17 used another accepted42 boundary or object state")
    actual = run["targets"][0]
    expected_axioms = ["propext","Classical.choice","Quot.sound"]
    need(actual == authority["original_target"] == handoff["original_target_record"]
         and actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == row["source"]["sha256"] == root_acceptance["source"]["sha256"]
         and actual["audit_sha256"] == root_acceptance["audit"]["sha256"]
         and actual["object_sha256"] == row["object"]["sha256"] == root_acceptance["object"]["sha256"]
         and actual["endpoint_axioms"] == {endpoint:expected_axioms}
         and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None
         and root_acceptance["original_trace"] is None and root_acceptance["canonical_replay_key"] is None
         and authority["trace_provider"] is None and authority["original_provider_replay_key"] is None
         and authority["original_trace_sha256"] is None and authority["original_canonical_replay_key"] is None
         and authority["original_source_mode"] == authority["original_object_mode"] == 0o644
         and authority["new_ledger_membership"] is False and authority["current_reuse_only"] is True,
         "Original Eight17 source/object/axiom/null/mode identities differ")
    projected = {r["path"]:r for r in projection["rows"]}
    completion = projection["complete"]
    need(len(projected) == 9 and projection["chunk_count"] == 118
         and projection["same_original_archive"] is True
         and completion["transport_complete"] is True and completion["all_expected_members_present"] is True
         and completion["missing_files"] == [] and completion["recorded_job_status"] == "success"
         and exported["job_status"] == "success"
         and exported["old_import_roots_exported"] is False
         and exported["provider_cache_exported"] is False
         and exported["runtime_binary_archive_exported"] is False,
         "Original Eight17 sealed export or nine-file projection differs")
    for role,directory,suffix in (("source","lean",".lean"),("object","objects",".olean")):
        spec = row[role]
        member = "r64-eight17-native/" + directory + "/" + helper.module_path(name,suffix).as_posix()
        local = custody / "original" / member
        expected = root_acceptance[role]
        need(spec["kind"] == "repository_file" and spec["repository"] == "taco-jpg/p196-algorithm"
             and spec["commit"] == evidence_commit and spec["path"] == evidence_root + "/original/" + member
             and spec["bytes"] == expected["bytes"] == local.stat().st_size
             and spec["sha256"] == expected["sha256"] == digest(local)
             and spec["git_blob"] == expected["git_blob_sha1"]
             and spec["original_mode"] == 0o644
             and projected[member]["bytes"] == spec["bytes"]
             and projected[member]["sha256"] == spec["sha256"]
             and projected[member]["git_blob_sha1"] == spec["git_blob"]
             and projected[member]["original_zip_mode"] == 0o644
             and exported["members"][member] == {"bytes":spec["bytes"],"sha256":spec["sha256"]},
             "Exact original Eight17 repository provider differs: " + role)
        raw = local.read_bytes()
        need(hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == spec["git_blob"],
             "Original Eight17 hosted Git object differs: " + role)
    provider = root_acceptance["accepted_input_object_provider"]
    need(provider["kind"] == "immutable_git_blob"
         and all(provider[k] == row["object"][k] for k in ("repository","commit","path","bytes","sha256","original_mode"))
         and provider["git_blob_sha1"] == row["object"]["git_blob"] and provider["git_mode"] == "100644"
         and exported["allowed_new_objects"] == ["r64-eight17-native/objects/" + helper.module_path(name,".olean").as_posix()],
         "Root-admitted object provider or sole original object differs")
    source_file = origin / "lean" / helper.module_path(name,".lean")
    audit_file = origin / "lean/Audits/OuterElevenTenEightFourNineSeventeen.lean"
    source_text,audit_text = source_file.read_text(),audit_file.read_text()
    marker = "theorem " + endpoint.rsplit(".",1)[1]
    need(helper.imports(source_text) == row["imports"] == prior_pins["targets"][0]["source_imports"]
         and helper.imports(audit_text) == [name] and source_text.count(marker) == 1
         and audit_text.count("\nexample\n") == 1
         and digest(audit_file) == root_acceptance["audit"]["sha256"]
         and audit_file.stat().st_size == root_acceptance["audit"]["bytes"],
         "Original Eight17 full source/audit/imports differ")
    literal = source_text.split(marker,1)[1].split(" := by",1)[0]
    audit_literal = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
    need(literal == audit_literal == root_acceptance["literal_full_type"] ==
             outcome["literal_full_type"] == authority["literal_full_type"]
         and (root_acceptance["original_binders"],root_acceptance["original_premises"]) == (17,14)
         and authority["original_run_record"]["sha256"] == digest(origin / "evidence/run.json"),
         "Original Eight17 literal17/14 contract differs")
    for stage in run["stages"]:
        pc = stage["postcheck"]
        log = origin / "evidence" / stage["log"]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and digest(log) == stage["log_sha256"]
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 42
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status":"passed","count":42}
             and pc["new_object_hashes"] == {helper.module_path(name,".olean").as_posix():row["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original Eight17 stage, same object, modes or full runtime differs")
        if stage["stage"] in ("compile","imported_audit"):
            need(helper.parse_axioms(log.read_text(),prior_pins["targets"][0]) == {endpoint:expected_axioms},
                 "Original Eight17 printed axioms differ")
    old_pending = read_json(packet / "eleventh_review/INDEPENDENT_SOURCE_REVIEW.json")["pending_input_admission"]
    need(old_pending["module"] == name and old_pending["object_provider"] is None
         and old_pending["new_acceptance"] is None and old_pending["full_zip_custody"] is None
         and old_pending["source"]["sha256"] == row["source"]["sha256"]
         and old_pending["observed_object_sha256"] == row["object"]["sha256"]
         and resolution["status"] == "RESOLVED_BY_GENUINE_ORIGINAL_CUSTODY_AND_ROOT_ACCEPTANCE"
         and resolution["historical_pending_descriptor"] == old_pending
         and resolution["current_reuse_record"] == row
         and resolution["root_acceptance"] == handoff["admission_authority"]["root_acceptance"],
         "Historical pending-source boundary or current genuine admission differs")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph,**target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    source_closure = read_json(packet / "eleventh_source/EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 42 and len(modules) == 43
         and graph == {**old_graph,name:row["imports"]} == closure["accepted_graph"]
         and closure["accepted_inputs"] == 43 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["total_nodes"] == 44
         and closure["project_edges"] == 80 and closure["standard_edges"] == 5
         and sum(helper.project(d) for ds in graph.values() for d in ds) == 79
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 80
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5
         and closure["graph"] == source_closure["graph"] == full_graph
         and closure["target_graph"] == target_graph == {EXACT_TARGETS[0][0]:[name]}
         and closure["direct_imports"] == [name] and closure["pending_dependency_modules"] == [],
         "Exact43+1 source graph or historical-to-current input closure differs")
    reached,active = set(),set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std","Unexpected external import")
            return
        need(n in full_graph and n not in active,"Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    for n,_,_ in EXACT_TARGETS:
        visit(n)
    need(reached == set(full_graph),"Unreachable extra source or accepted object selected")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph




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
        "runtime_manifest.json", "EXACT_SOURCE_CLOSURE.json", "ACCEPTED43_HANDOFF.json",
        "BASELINE_CONTRACT.json", "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json", "EIGHT17_REUSE_RECORD.json", "ADMISSION_RESOLUTION.json",
        "original42/gate_pins.json", "original42/run_gate.py",
        "eight17_acceptance/ROOT_ACCEPTANCE.json", "eight17_custody/OUTCOME.json",
        "eight17_custody/VERIFICATION.json", "eight17_custody/CONSOLE_ARCHIVE_EQUALITY.json",
        "eight17_custody_readback/SOURCE_READBACK.json", "eleventh_review/INDEPENDENT_BINDINGS.json",
        "eleventh_source/EXACT_SOURCE_CLOSURE.json",
    }
    prior_pins_path = packet / "original42/gate_pins.json"
    need(regular(prior_pins_path) and digest(prior_pins_path) ==
         "1e3721ecab2f00c0c082acc52ec38e05305a6dfc201fbfa80e8218f0e8d1bfe8",
         "Exact original forty-two-input pins absent")
    required.update("original42/" + name for name in read_json(prior_pins_path)["files"])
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
         and review.get("status") == 'PASS_EIGHT17_ELEVENTH43_SOURCE_CONTROL_REVIEW_INACTIVE'
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED43_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 43},
         "Operative review/closure bindings differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 1
         and claim["fence"] == pins.get("native_task_fence")
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1,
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
    need(pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Genuine Eleventh source review locator differs")
    for target,endpoint in zip(targets,endpoints):
        authority = ORIGINAL_SOURCE_AUTHORITIES[target["module"]]
        review_path = packet / authority["file"]
        source_review = read_json(review_path)
        need(authority["sha256"] == files[authority["file"]]
             and review_path.stat().st_size == authority["bytes"]
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["source"]["sha256"] == "de6153151b7dc43df89686e74c8f591cbf2b1c4de42c80868720299c829b1ab9"
             and source_review["source"]["bytes"] == 31905
             and source_review["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == target["audit_bytes"]
             and source_review["module"] == target["module"] and source_review["endpoint"] == target["endpoints"][0]
             and source_review["original_binders"] == 17 and source_review["original_premises"] == 14
             and source_review["new_premises"] == 0
             and source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and source_review["dependency_scope"]["accepted_inputs"] == 42
             and source_review["dependency_scope"]["pending_inputs"] == 1
             and source_review["dependency_scope"]["required_inputs"] == 43
             and source_review["dependency_scope"]["total_nodes"] == 44
             and source_review["dependency_scope"]["project_edges"] == 80
             and source_review["dependency_scope"]["standard_edges"] == 5
             and source_review["dependency_scope"]["pending_dependency_module"] == target["source_imports"][0]
             and source_review["static_verification"]["check_count"] ==
                 source_review["static_verification"]["passed"] == 2020
             and source_review["static_verification"]["failed"] == []
             and source_review["static_verification"]["complete_current_body_reads"] ==
                 source_review["static_verification"]["actual_blob_rows"] == 77
             and source_review["native_acceptance"] is None and source_review["new_object"] is None
             and source_review["observed_current_axioms"] is None
             and source_review["source_proof_status"] == "SOURCE_ONLY_UNCOMPILED"
             and source_review["blocking_findings"] == [],
             "Genuine exact2020-check Eleventh source/type review missing")
        companion = read_json(packet / "eleventh_review/INDEPENDENT_BINDINGS.json")
        need(digest(packet / "eleventh_review/INDEPENDENT_BINDINGS.json") ==
                 "1139560d5b238201342f45911d09af058e05df6c7b868871868b68f244984d63"
             and (packet / "eleventh_review/INDEPENDENT_BINDINGS.json").stat().st_size == 419710
             and companion["candidate"] == {k:source_review["candidate"][k]
                 for k in ("commit","tree","root","packet_tree")}
             and companion["verification"]["checks"] == companion["verification"]["passed"] == 2020
             and companion["verification"]["failed"] == []
             and len(companion["current_files"]) == 77
             and companion["accepted_input_manifest"]["sha256"] ==
                 digest(packet / "original42/accepted_imports.json")
             and companion["exact_import_graph"] ==
                 read_json(packet / "eleventh_source/EXACT_SOURCE_CLOSURE.json")["graph"]
             and companion["actual_type"]["type"] == source_review["full_type"]
             and companion["actual_type"]["auditType"] == source_review["full_literal_type"],
             "Genuine Eleventh companion or historical42 input boundary differs")
        for row in companion["current_files"]:
            path = packet / "eleventh_source" / relative(row["path"])
            need(digest(path) == row["sha256"] and path.stat().st_size == row["bytes"],
                 "Exact reviewed source-packet body differs: " + row["path"])
        source_text = (packet / target["source_file"]).read_text()
        r1_source_text = (packet / "source_repair/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt").read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        marker = "theorem " + target["endpoints"][0].rsplit(".",1)[1]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Full literal Eleventh endpoint/audit is ambiguous")
        literal = source_text.split(marker,1)[1].split(" := by",1)[0]
        full_declaration = marker + literal
        audit_literal = audit_text.split("\nexample\n",1)[1].split(" :=",1)[0]
        need(source_text.encode() == (packet / "source_repair2/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt").read_bytes()
             and audit_text.encode() == (packet / "eleventh_source/draft/FullTypeAudit.lean.txt").read_bytes()
             and review_path.read_bytes() == (packet / "eleventh_review/INDEPENDENT_SOURCE_REVIEW.json").read_bytes()
             and source_review["full_audit_text"] == audit_text
             and endpoint["literal_type"] == literal
             and endpoint["literal_type_sha256"] == hashlib.sha256(literal.encode()).hexdigest()
             and endpoint["full_declaration"] == full_declaration == source_review["full_type"]
             and endpoint["audit_literal_type"] == audit_literal == source_review["full_literal_type"]
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_literal.encode()).hexdigest()
             and endpoint["public_telescope"] == source_review["public_telescope"]
             and endpoint["original_binders"] == 17 and endpoint["original_premises"] == 14
             and endpoint["literal_support"] == source_review["literal_support"] ==
                 companion["actual_type"]["rows"]
             and len(endpoint["literal_support"]) == 33
             and endpoint["tuple_coordinates"] ==
                 ["U10","Q9","Q10","carry Q(L-10)"],
             "Exact reviewed full17/14 named source or expanded33-tuple audit differs")

        current_authority = R1_SOURCE_AUTHORITIES[target["module"]]
        current_review_path = packet / current_authority["file"]
        current_review = read_json(current_review_path)
        need(current_authority["sha256"] == files[current_authority["file"]]
             and digest(current_review_path) == current_authority["sha256"]
             and current_review_path.stat().st_size == current_authority["bytes"]
             and current_review["schema"] == 1
             and current_review["status"] ==
                 "PASS_ELEVENTH43_PROJECTION_NORMALIZATION_SOURCE_REVIEW_UNCOMPILED"
             and current_review["candidate"]["commit"] == current_review["candidate_commit"] ==
                 current_authority["candidate_commit"]
             and current_review["candidate"]["sole_parent"] ==
                 "5b5c9fdc598b41f54396b1462fdd04f1845d8283"
             and current_review["source"]["sha256"] ==
                 "d5fc96004c8c242e1d2358c24edfa62ecf94c0844f6bbc27606137a46f57c88a"
             and hashlib.sha256(r1_source_text.encode()).hexdigest() == current_review["source"]["sha256"]
             and current_review["source"]["bytes"] == len(r1_source_text.encode()) == 32087
             and current_review["audit"]["sha256"] == target["audit_sha256"]
             and current_review["audit"]["bytes"] == target["audit_bytes"] == 2476
             and current_review["module"] == target["module"]
             and current_review["endpoint"] == target["endpoints"][0]
             and current_review["scope"] == {"accepted_inputs":43,"new_modules":1,"endpoints":1}
             and current_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and current_review["original_binders"] == 17
             and current_review["original_premises"] == 14 and current_review["new_premises"] == 0
             and current_review["complete_source_type"] == current_review["full_type"] ==
                 source_review["full_type"] == full_declaration
             and current_review["complete_literal_audit_type"] == current_review["full_literal_type"] ==
                 source_review["full_literal_type"] == audit_literal
             and current_review["public_telescope"] == source_review["public_telescope"]
             and current_review["literal_support"] == endpoint["literal_support"]
             and current_review["full_audit_text"] == audit_text
             and current_review["independent_data_checks"]["count"] == 273
             and current_review["independent_data_checks"]["all_passed"] is True
             and current_review["independent_data_checks"]["whole_bodies"] == 23
             and current_review["independent_data_checks"]["whole_bytes"] == 463220
             and current_review["independent_data_checks"]["actual_recursive_tree_entries"] == 28
             and current_review["independent_data_checks"]["actual_tree_nontruncated"] is True
             and current_review["approval_limits"]["source_review_only"] is True
             and current_review["approval_limits"]["control_review"] is False
             and current_review["approval_limits"]["native_activation"] is False,
             "Genuine root source-repair review or unchanged complete17/14/33 contract differs")
        need(current_review["preservation"]["spans"] == 4
             and current_review["preservation"]["added_bytes"] == 182
             and current_review["preservation"]["all_edits_inside_one_private_proof"] is True
             and current_review["preservation"]["complete_forward_and_inverse"] is True
             and current_review["preservation"]["all48_headers_including2structures_identical"] is True
             and current_review["preservation"]["full_type_and_audit_unchanged"] is True
             and current_review["preservation"]["finite_model_and_certificate_text_unchanged"] is True
             and current_review["preservation"]["imports_options_resources_unchanged"] is True
             and current_review["preservation"]["accepted43_manifest_sha256"] ==
                 digest(packet / "accepted_imports.json")
             and current_review["native_evidence"]["original_run"] == 51902583816
             and current_review["native_evidence"]["original_job"] == 160469256939
             and current_review["native_evidence"]["original_compile_exit"] == 1
             and current_review["native_evidence"]["repaired_source_compiled"] is False
             and current_review["native_evidence"]["repaired_source_officially_replayed"] is False
             and current_review["native_evidence"]["full_literal_audit_executed"] is False
             and current_review["native_evidence"]["failed_recovery_sorryAx_rejected"] is True
             and current_review["native_evidence"]["original_zip_whole_custody_pending_offline"] is True,
             "Exact repair boundary or original failed-execution qualification differs")
        repair_rows = read_json(packet / "source_repair_review/INDEPENDENT_BODY_BINDINGS.json")
        repair_checks = read_json(packet / "source_repair_review/INDEPENDENT_DATA_CHECKS.json")
        need(digest(packet / "source_repair_review/INDEPENDENT_BODY_BINDINGS.json") ==
                 "49578a6403f6693f80d595c318e9b590f090442567b576966fd0246c48e5a045"
             and digest(packet / "source_repair_review/INDEPENDENT_DATA_CHECKS.json") ==
                 "db394038729f4919843bfeeaa85acc3740acd01f07218ed6b1dca198d7d197ce"
             and len(repair_rows) == 23
             and len(repair_checks) == 273 and all(r["passed"] is True for r in repair_checks),
             "Complete genuine repair review bindings/checks differ")
        for row in repair_rows:
            path = packet / "source_repair" / relative(row["path"])
            need(row["mode"] == "100644" and regular(path)
                 and path.stat().st_size == row["bytes"] and digest(path) == row["sha256"]
                 and files["source_repair/" + row["path"]] == row["sha256"],
                 "Complete reviewed repair body differs: " + row["path"])
        delta = read_json(packet / "source_repair/EXACT_SOURCE_DELTA.json")
        original_text = (packet / "eleventh_source/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt").read_text()
        need(delta["original"]["sha256"] == source_review["source"]["sha256"]
             and delta["repaired"]["sha256"] == current_review["source"]["sha256"]
             and delta["byte_increase"] == 182 and len(delta["spans"]) == 4
             and original_text.encode() ==
                 (packet / "source_repair/original/OuterElevenTenEightSeventeenEleventhSupport.lean.txt").read_bytes()
             and audit_text.encode() == (packet / "source_repair/draft/FullTypeAudit.lean.txt").read_bytes(),
             "Repair inverse baseline, audit or four-span boundary differs")
        forward, inverse = original_text, r1_source_text
        for span in delta["spans"]:
            need(forward.count(span["old"]) == 1, "Ambiguous source-repair forward span")
            forward = forward.replace(span["old"], span["new"], 1)
        for span in reversed(delta["spans"]):
            need(inverse.count(span["new"]) == 1, "Ambiguous source-repair inverse span")
            inverse = inverse.replace(span["new"], span["old"], 1)
        need(forward == r1_source_text and inverse == original_text,
             "Whole four-span source forward/inverse differs")
        failed = read_json(packet / "source_repair/original_failure/run.json")
        need(failed["status"] == "failed" and failed["targets"] == []
             and len(failed["stages"]) == 1 and failed["stages"][0]["stage"] == "compile"
             and failed["stages"][0]["returncode"] == 1
             and digest(packet / "source_repair/original_failure/compile.log") ==
                 current_review["native_evidence"]["original_log_identity"]["sha256"],
             "Original failed compile is not preserved exactly")

        # The original R1 guards above remain operative on the exact historical R1
        # source. The following independently reviewed three-span delta binds the
        # only source selected for this new compile/replay/audit sequence.
        repair2_authority = EXACT_SOURCE_AUTHORITIES[target["module"]]
        repair2_review_path = packet / relative(repair2_authority["file"])
        repair2_review = read_json(repair2_review_path)
        need(repair2_authority["sha256"] == files[repair2_authority["file"]]
             and digest(repair2_review_path) == repair2_authority["sha256"]
             and repair2_review_path.stat().st_size == repair2_authority["bytes"] == 22262
             and repair2_review["schema"] == 1 and repair2_review["status"] == "PASS_UNCOMPILED"
             and repair2_review["review_kind"] ==
                 "INDEPENDENT_ELEVENTH43_EXPLICIT_UNFOLD_REPAIR2_SOURCE_REVIEW"
             and repair2_review["candidate"]["commit"] == repair2_review["candidate_commit"] ==
                 repair2_authority["candidate_commit"]
             and repair2_review["candidate"]["tree"] ==
                 "511a4f83397c795ebc8e187f56b8fc8f0aacef2e"
             and repair2_review["candidate"]["sole_parent"] ==
                 "5b3c2f7424cdb89b29cdf75cf77c613dcaf244b2"
             and repair2_review["candidate"]["packet_tree"] ==
                 "6fa501196f8cba489a32e051d30ac6ed31e1f832"
             and repair2_review["source"]["sha256"] == target["source_sha256"]
             and repair2_review["source"]["bytes"] == target["source_bytes"] == 32024
             and repair2_review["audit"]["sha256"] == target["audit_sha256"]
             and repair2_review["audit"]["bytes"] == target["audit_bytes"] == 2476
             and repair2_review["module"] == target["module"]
             and repair2_review["endpoint"] == target["endpoints"][0]
             and repair2_review["scope"] == {"accepted_inputs":43,"new_modules":1,"endpoints":1}
             and repair2_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and repair2_review["original_binders"] == 17
             and repair2_review["original_premises"] == 14
             and repair2_review["new_premises"] == 0
             and repair2_review["conclusion_implications"] == 5
             and repair2_review["literal_quadruples"] == 33
             and repair2_review["complete_source_type"] == repair2_review["full_type"] ==
                 current_review["full_type"] == source_review["full_type"] == full_declaration
             and repair2_review["complete_literal_audit_type"] == repair2_review["full_literal_type"] ==
                 current_review["full_literal_type"] == source_review["full_literal_type"] == audit_literal
             and repair2_review["public_telescope"] == source_review["public_telescope"]
             and repair2_review["literal_support"] == endpoint["literal_support"]
             and repair2_review["full_audit_text"] == audit_text
             and repair2_review["reviewer"]["current_source_author"] is False
             and repair2_review["reviewer"]["current_candidate_editor"] is False
             and repair2_review["blocking_findings"] == []
             and repair2_review["approval_limits"]["source_review_only"] is True
             and repair2_review["approval_limits"]["control_review"] is False
             and repair2_review["approval_limits"]["native_activation"] is False,
             "Genuine repair2 source-only review or complete17/14/33 contract differs")
        need(repair2_review["independent_data_checks"]["count"] == 492
             and repair2_review["independent_data_checks"]["all_passed"] is True
             and repair2_review["independent_data_checks"]["whole_bodies"] == 15
             and repair2_review["independent_data_checks"]["whole_bytes"] == 563459
             and repair2_review["independent_data_checks"]["actual_recursive_tree_entries"] == 20
             and repair2_review["independent_data_checks"]["actual_tree_nontruncated"] is True
             and repair2_review["preservation"]["exact_three_spans"] is True
             and repair2_review["preservation"]["forward_and_inverse"] is True
             and repair2_review["preservation"]["byte_difference"] == -63
             and repair2_review["preservation"]["all_edits_inside_one_private_proof"] == "physical_eleventh"
             and repair2_review["preservation"]["complete_headers"] == 48
             and repair2_review["preservation"]["structure_headers_included"] == 2
             and repair2_review["preservation"]["all_statements_exact"] is True
             and repair2_review["preservation"]["full_type_and_audit_exact"] is True
             and repair2_review["preservation"]["original_33_quadruples_exact"] is True
             and repair2_review["preservation"]["finite_model_and_eight_row_certificates_exact"] is True
             and repair2_review["preservation"]["model_or_certificate_reevaluation"] is False
             and repair2_review["preservation"]["imports_and_options_exact"] is True
             and repair2_review["preservation"]["accepted43_manifest"]["sha256"] ==
                 digest(packet / "accepted_imports.json")
             and repair2_review["native_evidence"]["original_run"] == 51908317653
             and repair2_review["native_evidence"]["original_job"] == 160487508690
             and repair2_review["native_evidence"]["original_compile_exit"] == 1
             and repair2_review["native_evidence"]["repaired_source_compiled"] is False
             and repair2_review["native_evidence"]["repaired_source_officially_replayed"] is False
             and repair2_review["native_evidence"]["repaired_literal_audit_executed"] is False
             and repair2_review["native_evidence"]["repaired_axioms"] is None
             and repair2_review["native_evidence"]["failed_recovery_sorryAx_rejected"] is True,
             "Exact three-span repair2 scope, preservation or failed-source qualification differs")
        repair2_bindings = read_json(packet / "source_repair2_review/INDEPENDENT_BINDINGS.json")
        repair2_checks = read_json(packet / "source_repair2_review/INDEPENDENT_DATA_CHECKS.json")
        need(digest(packet / "source_repair2_review/INDEPENDENT_BINDINGS.json") ==
                 "470cd522b17097d5310d0c347e3fe08fe9fcdb2cd15288f3b5e94f2313f56c4f"
             and digest(packet / "source_repair2_review/INDEPENDENT_DATA_CHECKS.json") ==
                 "35093b804ee75d491592894396dabfdfeec1756e149e102e9b299c4649e8874c"
             and repair2_bindings["candidate"] == repair2_review["candidate"]
             and len(repair2_bindings["all_current_files"]) == 15
             and repair2_checks["status"] == "PASS"
             and repair2_checks["count"] == repair2_checks["passed"] == 492
             and repair2_checks["failed"] == []
             and len(repair2_checks["all_checks"]) == 492
             and all(row["passed"] is True for row in repair2_checks["all_checks"]),
             "Complete genuine repair2 bindings/checks differ")
        for row in repair2_bindings["all_current_files"]:
            name = "source_repair2/" + relative(row["path"]).as_posix()
            path = packet / name
            need(row["mode"] == row["actual_mode"] == "100644"
                 and regular(path) and path.stat().st_size == row["bytes"]
                 and digest(path) == row["sha256"] == files[name],
                 "Complete genuine repair2 body differs: " + name)
        repair2_delta = read_json(packet / "source_repair2/EXACT_SOURCE_DELTA.json")
        need(repair2_delta["original"]["sha256"] == current_review["source"]["sha256"]
             and repair2_delta["original"]["bytes"] == 32087
             and repair2_delta["repaired"]["sha256"] == target["source_sha256"]
             and repair2_delta["repaired"]["bytes"] == 32024
             and repair2_delta["byte_difference"] == -63
             and len(repair2_delta["spans"]) == 3
             and r1_source_text.encode() == (packet / "source_repair2/original/FailedR1.lean.txt").read_bytes()
             and source_text.encode() == (packet / "source_repair2/draft/OuterElevenTenEightSeventeenEleventhSupport.lean.txt").read_bytes()
             and audit_text.encode() == (packet / "source_repair2/draft/FullTypeAudit.lean.txt").read_bytes(),
             "Repair2 original/current source or unchanged audit differs")
        forward2 = r1_source_text
        for span in repair2_delta["spans"]:
            offset = span["character_offset"]
            need(type(offset) is int and 0 <= offset <= len(forward2)
                 and forward2.count(span["old"]) == 1
                 and forward2[offset:offset + len(span["old"])] == span["old"],
                 "Repair2 ordered forward offset differs")
            forward2 = forward2[:offset] + span["new"] + forward2[offset + len(span["old"]):]
        inverse2 = source_text
        for span in reversed(repair2_delta["spans"]):
            offset = span["character_offset"]
            need(type(offset) is int and 0 <= offset <= len(inverse2)
                 and inverse2[offset:offset + len(span["new"])] == span["new"],
                 "Repair2 reverse offset differs")
            inverse2 = inverse2[:offset] + span["old"] + inverse2[offset + len(span["new"]):]
        need(forward2 == source_text and inverse2 == r1_source_text,
             "Whole three-span repair2 forward/inverse differs")
        r1_failed = read_json(packet / "original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/run.json")
        r1_capture = read_json(packet / "original_r1_failure/ORIGINAL_FAILURE_CAPTURE.json")
        need(r1_capture["run_id"] == 51908317653 and r1_capture["job_id"] == 160487508690
             and r1_capture["head"] == r1_failed["source_commit"] ==
                 "d45d080445969b24ee98dd98093ce29f8d23133b"
             and r1_failed["status"] == "failed" and r1_failed["targets"] == []
             and len(r1_failed["stages"]) == 1
             and r1_failed["stages"][0]["stage"] == "compile"
             and r1_failed["stages"][0]["returncode"] == 1
             and r1_failed["stages"][0]["postcheck"]["status"] == "passed"
             and r1_failed["stages"][0]["postcheck"]["accepted_import_count"] == 43
             and r1_failed["stages"][0]["postcheck"]["runtime"]["actual_entries"] == 5151
             and digest(packet / "original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/OuterElevenTenEightSeventeenEleventhSupport.compile.log") ==
                 repair2_review["native_evidence"]["original_compile_log"]["sha256"]
             and (packet / "source_repair2/original_failure/run.json").read_bytes() ==
                 (packet / "original_r1_failure/original_projected/r64-eight17-eleventh-native/evidence/run.json").read_bytes()
             and (packet / "source_repair2/original_failure/ORIGINAL_FAILURE_CAPTURE.json").read_bytes() ==
                 (packet / "original_r1_failure/ORIGINAL_FAILURE_CAPTURE.json").read_bytes(),
             "Actual failed R1 source/run/log/capture is not preserved exactly")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 43, "Forty-three original inputs were not restored")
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
                      accepted_eight17_count=1,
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
        record["acceptance_scope"] = "Only the full17/14 Eleventh consumer: exact33 joint (U10,Q9,Q10,carryQ(L-10)) alternatives, U10!=15 and the exact conditional reflected-cut statement on the existing SAME U9=17 branch. All43 accepted inputs including the original Eight17 object remain unchanged. No old proof, original model, canonical ledger or key operation."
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
