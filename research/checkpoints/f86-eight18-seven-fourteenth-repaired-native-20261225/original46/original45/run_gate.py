#!/usr/bin/env python3
"""One original17/14 Eight18 QFiveSix symbolic consumer; forty-five accepted inputs are restored without execution."""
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
SCHEMA = 'p196-r64-eight18-qfive-six-native-v1'
ORIGINAL38_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenNinthSixth",
     "d216a0bec7c1d85e5cc99f511846f69d7e222064c1e020f3a7d8951150274d54",
     "2c465142991d3e8098b78f0683aff7df7a9b0909eebe2a8d0df966838cc1a575"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenFifthUpper",
     "d00ebdacfa8b8ce1c082c71ac2c75a9fd4992bfc9b266ffc52043bf6e9c4dc77",
     "213b1bacedcb3ab8e0efcb01d1e5d595e160ccfb0114591784eb8f91bd4282db"),
)
ORIGINAL38_SCOPE = {"accepted_inputs": 38, "new_modules": 2, "new_endpoints": 2, "native_stages": 6}
EXACT_TARGETS = (("P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport", "3ce0089c5a26ef584ab3cc7aedfe1391ec74836a69309289e69b1a9fc00d249c", "045c7bc0de8b578828be66cf441cf8782f2107bd1c7b28c8d34b456033509dae"),)
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport.actual196_0001000_ten_eight_eighteen_qfive_six_support"}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenQFiveSixSupport":{"review_commit":"e6a9f33056a42e7f078ab87d2756d18a5822a787","file":"qfive_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":22013,"sha256":"03df84f6cd0aea43acc66ee88344872ce1bafce3281fbda655b5f2712f430001","candidate_commit":"dd42853afb65d9a117fe4703cc37cbabe97d3c5f"}}

EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
TASK = 'p196-r64-eight18-qfive-six-native-45-1-1'
BRANCH = 'research/f86-eight18-qfive-six-native-20261225'
SCOPE = {'accepted_inputs': 45, 'new_modules': 1, 'new_endpoints': 1, 'native_stages': 3}
LIMITS = {"memory_bytes": 8589934592, "cpu_seconds": 1200,
          "wall_seconds": 1200, "cpus": 1, "stack_bytes": 67108864}
CODE = ('run_gate.py', 'runtime_helpers.py', 'restore_imports.py', 'consumer_runtime_hydrate.py', 'original43/run_gate.py', 'original43/original42/run_gate.py', 'original43/original42/original41/run_gate.py', 'original43/original42/original41/prior/original40/run_gate.py', 'prior/accepted44/run_gate.py')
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


def validate_original44_authority(packet, pins, helper, restore):
    """Authenticate the exact accepted43 boundary, then admit the original Eight18 product as input44."""
    pins = read_json(packet / "prior/accepted44/gate_pins.json")
    EXACT_TARGETS = tuple((t["module"], t["source_sha256"], t["audit_sha256"]) for t in pins["targets"])
    prior = packet / "original43"
    prior_pins = read_json(prior / "gate_pins.json")
    need(digest(prior / "run_gate.py") == ORIGINAL43_CONTROLLER_SHA
         and digest(prior / "gate_pins.json") == ORIGINAL43_PINS_SHA
         and prior_pins["schema"] == "p196-r64-eight18-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] ==
             {"accepted_inputs": 43, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS
         and all(pins["files"].get("original43/" + n) == v for n, v in prior_pins["files"].items()),
         "Exact accepted43 controller, original pins or runtime boundary differs")
    prior_control = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    original = load_helper(prior, "run_gate")
    need(prior_control["schema"] == 1
         and prior_control["status"] == "PASS_EIGHT18_43_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_control["approved_scope"] == prior_pins["new_scope"]
         and prior_control["approved_limits"] == LIMITS
         and prior_control["approved_code_sha256"] == {n: prior_pins["files"][n] for n in original.CODE}
         and prior_control["approved_immutable_input_sha256"] ==
             {n: v for n, v in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
             "sha256": digest(prior / "INDEPENDENT_CONTROL_REVIEW.json")},
         "Genuine original43 independent control approval differs")
    old_handoff, old_manifest, old_modules, old_graph = (
        original.validate_original_authority(prior, prior_pins, helper, restore))
    # The prior validator is called only for immutable metadata. No old main or proof stage is called.
    origin = packet / "eight18_original"
    acceptance = read_json(packet / "eight18_admission/ROOT_ACCEPTANCE.json")
    custody = read_json(packet / "eight18_admission/OUTCOME.json")
    readback = read_json(packet / "eight18_admission/SOURCE_READBACK.json")
    run = read_json(origin / "r64-eight18-native/evidence/run.json")
    exported = read_json(origin / "r64-eight18-native-export-manifest.json")
    handoff = read_json(packet / "ACCEPTED44_HANDOFF.json")
    component = read_json(packet / "EIGHT18_ACCEPTED_COMPONENT.json")
    manifest = read_json(packet / "prior/accepted44/accepted_imports.json")
    historical = read_json(packet / "current_source/authority/ACCEPTED_INPUTS43.json")
    name = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"
    endpoint = name + ".actual196_0001000_ten_eight_four_nine_eighteen"
    evidence_commit = "b3d7057aaddc200b66a3c6e5ee5824640ff9df38"
    evidence_root = "research/checkpoints/f86-eight18-explicit-carry-native-20261225/actual_51891982051_1"
    accepted = acceptance["accepted_endpoint"]
    need(digest(packet / "eight18_admission/ROOT_ACCEPTANCE.json") ==
             "30067df0455ad3284d5df0771c4d9c184ce9cc991adea5f3af5b81c84e247954"
         and acceptance["schema"] == 1 and acceptance["status"] == "ACCEPTED_ORIGINAL_NATIVE_THEOREM"
         and acceptance["original"]["run_id"] == 51891982051
         and acceptance["original"]["job_id"] == 160435301881
         and acceptance["original"]["attempt"] == 1
         and acceptance["original"]["bootstrap"] == "21598f8ea77ab253b94ebc6cbda191037057faeb"
         and acceptance["original"]["artifact_id"] == 17889253978
         and acceptance["original"]["scope"] == prior_pins["new_scope"]
         and acceptance["root_checks"]["check_count"] == 33
         and acceptance["root_checks"]["failed"] == []
         and all(r["pass"] is True for r in acceptance["root_checks"]["checks"])
         and acceptance["independent_custody"]["commit"] == evidence_commit
         and acceptance["independent_custody"]["root"] == evidence_root
         and acceptance["source_review"]["commit"] == "20b6a053285988b555e927b4fc8ea5e30f9eeea4"
         and acceptance["control_review"]["commit"] == "29320c9d30d4d3b1d78fef6fbab0e1a1a9c225e3"
         and acceptance["control_review"]["sha256"] == digest(prior / "INDEPENDENT_CONTROL_REVIEW.json"),
         "Genuine accepted18 root approval or exact original identity differs")
    need(custody["schema"] == 1 and custody["status"] == "PASS_EIGHT18_COMPLETE_ORIGINAL_CUSTODY"
         and digest(packet / "eight18_admission/OUTCOME.json") ==
             acceptance["independent_custody"]["outcome"]["sha256"]
         and custody["verification"]["checks"] == 10120 and custody["verification"]["all_pass"] is True
         and custody["verification"]["archive_members"] == 1235
         and custody["verification"]["export_payloads"] == 1234
         and custody["verification"]["bootstrap_complete_bodies"] == 1143
         and custody["verification"]["current_git_body_bindings"] == 1143
         and custody["custody"]["root_original_log_acquisitions"] ==
             custody["custody"]["root_original_artifact_acquisitions"] == 1
         and custody["custody"]["reviewer_original_provider_requests"] == 0
         and digest(packet / "eight18_admission/SOURCE_READBACK.json") ==
             acceptance["independent_custody"]["readback"]["sha256"]
         and readback["candidate"]["commit"] == evidence_commit
         and readback["publication"]["complete_files"] == 121
         and all(r["pass"] is True and r["complete_body_read"] is True
                 for r in readback["publication"]["all_complete_remote_body_reads"]),
         "Complete original Eight18 custody or publication binding differs")
    need(accepted["module"] == name and accepted["name"] == endpoint
         and (accepted["original_binders"], accepted["original_premises"]) == (17, 14)
         and accepted["trace_sha256"] is None and accepted["canonical_replay_key"] is None
         and acceptance["original_unknowns_preserved"] is True
         and acceptance["authority_preservation"]["all43_original_records_sources_objects_providers_acceptance_exact"] is True
         and acceptance["authority_preservation"]["unknown_original_compiler_binary_sha256"] is None
         and acceptance["authority_preservation"]["unknown_original_full_std_inventory"] is None
         and acceptance["authority_preservation"]["Eight49_original_source_mode"] is None
         and acceptance["authority_preservation"]["physical_import_roots_and_runtime_rehashed_now"] is False,
         "Accepted full17/14 scope or original unknown/null/mode qualifications differ")
    need(run["schema"] == "p196-r64-eight18-native-v1-receipt" and run["status"] == "passed"
         and run["source_commit"] == acceptance["original"]["bootstrap"]
         and run["pins_sha256"] == digest(prior / "gate_pins.json")
         and run["scope"] == prior_pins["new_scope"] and run["accepted_import_count"] == 43
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and run["old_source_compilations"] == run["old_replays"] ==
             run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["runtime"] == pins["runtime"] == prior_pins["runtime"]
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["stages"] == acceptance["original"]["native_stages"]
         and run["targets"] == acceptance["original"]["targets"]
         and len(run["stages"]) == 3 and len(run["targets"]) == 1,
         "Original successful three-stage receipt differs")
    old_by_name = {r["module"]: r for r in old_manifest["imports"]}
    need(run["accepted_import_snapshot"] ==
             {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"] for n, r in old_by_name.items()}
         and run["source_graph"] == {**old_graph, name: [EIGHT49_MODULE]}
         and run["original_acceptance_authority"] == old_manifest["authority"]
         and run["intake_sha256"] == digest(origin / "r64-eight18-native/evidence/imports/intake.json"),
         "Original complete accepted43 boundary or intake differs")
    before = run["runtime_inventory_before_native"]
    need(before["status"] == "passed" and before["manifest_sha256"] == RUNTIME_SHA
         and before["actual_entries"] == 5151
         and before["expected_records_sha256"] == before["actual_records_sha256"] == RUNTIME_RECORD_SHA
         and before["missing"] == before["extra"] == before["changed"] == [],
         "Original exact runtime identity differs")
    actual = run["targets"][0]
    axioms = [ "propext", "Classical.choice", "Quot.sound" ]
    need(actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == accepted["source"]["sha256"]
         and actual["audit_sha256"] == accepted["audit"]["sha256"]
         and actual["object_sha256"] == accepted["object"]["sha256"]
         and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == accepted["endpoint_axioms"] == {endpoint: axioms}
         and accepted["object"]["git_blob_sha1"] == "64535552f784bcaa02bab727b9fbb90aeb344a53"
         and accepted["object"]["original_zip_mode"] == 420
         and accepted["object"]["publication_git_mode"] == "100644",
         "Original same-object identity, null trace/key or axiom scope differs")
    need(exported["schema"] == "p196-r64-eight18-evidence-export-v1"
         and exported["job_status"] == "success" and len(exported["members"]) == 1234
         and exported["old_import_roots_exported"] is False
         and exported["provider_cache_exported"] is False and exported["runtime_binary_archive_exported"] is False,
         "Original archive/export boundary differs")
    prefix = "r64-eight18-native"
    source_path = origin / prefix / "lean" / helper.module_path(name, ".lean")
    audit_path = origin / prefix / "lean/Audits/OuterElevenTenEightFourNineEighteen.lean"
    object_path = origin / prefix / "objects" / helper.module_path(name, ".olean")
    for role, path in (("source", source_path), ("audit", audit_path), ("object", object_path)):
        raw = path.read_bytes()
        need(regular(path) and len(raw) == accepted[role]["bytes"]
             and digest(path) == accepted[role]["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                 accepted[role]["git_blob_sha1"]
             and exported["members"][path.relative_to(origin).as_posix()] ==
                 {"bytes": len(raw), "sha256": digest(path)},
             "Original accepted18 complete bytes/Git/export identity differs: " + role)
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    source_text, audit_text = source_path.read_text(), audit_path.read_text()
    need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1
         and source_text.split(marker, 1)[1].split(" := by", 1)[0] == accepted["source_type"]
         and audit_text.split("\nexample", 1)[1].split(" :=", 1)[0] == accepted["full_literal_type"]
         and helper.imports(source_text) == [EIGHT49_MODULE] and helper.imports(audit_text) == [name],
         "Original full literal accepted18 type or imports differ")
    for stage, stage_name in zip(run["stages"], ("compile", "official_replay", "imported_audit")):
        log = origin / prefix / "evidence" / stage["log"]
        need(stage["module"] == name and stage["stage"] == stage_name
             and stage["status"] == "passed" and stage["returncode"] == 0
             and digest(log) == stage["log_sha256"]
             and exported["members"][prefix + "/evidence/" + stage["log"]] ==
                 {"bytes": log.stat().st_size, "sha256": digest(log)},
             "Original accepted18 native stage/log/export differs")
        pc = stage["postcheck"]
        need(pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 43
             and pc["restored_objects"] == {"status": "passed", "count": 43}
             and pc["failures"] == pc["mode_failures"] == []
             and pc["new_object_hashes"] == {helper.module_path(name, ".olean").as_posix(): accepted["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original accepted18 inputs/object/runtime postcheck differs")
        if stage_name == "imported_audit":
            target = {"module": name, "endpoints": [endpoint], "audit_print_names": {endpoint: endpoint}}
            need(helper.parse_axioms(log.read_text(), target) == {endpoint: axioms}, "Original imported audit axioms differ")
    need(run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Original final preservation result differs")
    row = component["row"]
    need(component["schema"] == 1 and component["status"] == "GENUINE_ACCEPTED18_ORIGINAL_REUSE_ONLY"
         and component["acceptance_commit"] == "6227c257f5ffbfbd92660e735a7a4580e35deb9e"
         and component["custody_commit"] == evidence_commit
         and row["module"] == name and row["imports"] == [EIGHT49_MODULE]
         and row["trace"] is None and row["canonical_replay_key"] is None
         and row["original_acceptance"]["root_acceptance"] == acceptance
         and row["original_acceptance"]["original_run_record_sha256"] ==
             digest(origin / prefix / "evidence/run.json"),
         "Current accepted18 reuse row or explicit genuine authority differs")
    for role, directory, suffix in (("source", "lean", ".lean"), ("object", "objects", ".olean")):
        need(row[role] == {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
             "commit": evidence_commit, "path": evidence_root + "/original/" + prefix + "/" + directory + "/" +
             helper.module_path(name, suffix).as_posix(), "bytes": accepted[role]["bytes"],
             "sha256": accepted[role]["sha256"], "git_blob": accepted[role]["git_blob_sha1"],
             "original_mode": 420},
             "Exact already-hosted accepted18 source/object provider differs: " + role)
    need(historical["imports"] == old_manifest["imports"] and historical["providers"] == old_manifest["providers"]
         and historical["enabled"] is False and old_manifest["enabled"] is True
         and {k: v for k, v in historical.items() if k not in ("enabled", "purpose")} ==
             {k: v for k, v in old_manifest.items() if k not in ("enabled", "purpose")}
         and manifest["imports"] == old_manifest["imports"] + [row]
         and manifest["providers"] == old_manifest["providers"] and manifest["enabled"] is True
         and manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == [],
         "All original43 rows/providers or current accepted44 resolver schema differs")
    changed = {"purpose", "accepted_roots", "imports", "authority", "eight18_extension_authority"}
    need({k: v for k, v in manifest.items() if k not in changed} ==
             {k: v for k, v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],
             "historical43_authority_unchanged": True, "current_extension": "eight18_extension_authority"}
         and manifest["eight18_extension_authority"] == component["authority"],
         "Historical authority fields or precise current admission delta differ")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "prior/accepted44/EXACT_SOURCE_CLOSURE.json")
    source_closure = read_json(packet / "current_source/EXACT_SOURCE_CLOSURE.json")
    source_graph = {n["module"]: n["imports"] for n in source_closure["nodes"]}
    need(len(old_modules) == 43 and len(modules) == 44
         and graph == {**old_graph, name: [EIGHT49_MODULE]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == source_graph == full_graph
         and closure["accepted_inputs"] == 44 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["native_stages"] == 3
         and closure["total_nodes"] == len(full_graph) == 45
         and closure["project_edges"] == sum(helper.project(d) for ds in full_graph.values() for d in ds) == 81
         and closure["standard_edges"] == sum(d == "Std" for ds in full_graph.values() for d in ds) == 5
         and target_graph == {EXACT_TARGETS[0][0]: [name]},
         "Exact44-input/45-node/81-edge closure differs")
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
    need(reached == set(full_graph), "Unreachable extra accepted input or new source")
    need(handoff["schema"] == 1 and handoff["status"] == "GENUINE_ACCEPTED44_INPUT_BINDING"
         and handoff["original43_manifest_sha256"] == digest(prior / "accepted_imports.json")
         and handoff["accepted44_manifest_sha256"] == digest(packet / "prior/accepted44/accepted_imports.json")
         and handoff["source_candidate_commit"] == "ca99c1896aedfe1ea893bbfc80fab73f24048517"
         and handoff["source_review_commit"] == "f380347a21b9aac379ae881c4a04e29c5d327c2e"
         and handoff["original43_records_and_providers_unchanged"] is True
         and handoff["historical_pending_source_status_unchanged"] is True
         and handoff["new_consumer_accepted"] is False,
         "Current accepted44 handoff or historical source qualification differs")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph


def validate_reviewed_baseline45(packet, pins):
    """Authenticate the inactive reviewed ThreeRow baseline as historical DATA only."""
    prior_pins_path = packet / "prior/three_row_current/gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(digest(prior_pins_path) == "bcbba651f376e5d592e04ac43134610913f1b3f73018955bd9a9abbdd3ddd46f"
         and digest(packet / "prior/three_row_current/run_gate.py") ==
             "1be6f9c42755031d310b5ab2c482f013c40f923be0d6291ffbbe6d63dfaac870"
         and prior_pins["schema"] == "p196-r64-eight18-threerow-native-v1"
         and prior_pins["enabled"] is False
         and prior_pins["new_scope"] == SCOPE
         and prior_pins["runtime"] == pins["runtime"]
         and prior_pins["limits"] == LIMITS,
         "Exact inactive reviewed45 baseline differs")
    prior_review_path = packet / "prior/three_row_current/GENUINE_CONTROL_REVIEW.json"
    prior_review = read_json(prior_review_path)
    need(digest(prior_review_path) ==
             "e0a0ab7481c78f3310ca88667f0c9a366ce9f71baba24aa37928cc913c91eca2"
         and prior_review_path.stat().st_size == 254179
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHT18_THREEROW45_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["candidate"]["commit"] == "6960cc6eff81d93e0a6be0ba287fdd373e63d45d"
         and prior_review["candidate"]["packet_tree"] == "882076fcddda04888af3d648ce1eef6f0a9e2068"
         and prior_review["approved_scope"] == SCOPE
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_code_sha256"] ==
             {name: prior_pins["files"][name] for name in CODE}
         and prior_review["approved_immutable_input_sha256"] ==
             {name: value for name, value in prior_pins["files"].items()
              if name != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and prior_review["approved_input_handoff_sha256"] ==
             prior_pins["files"]["ACCEPTED45_HANDOFF.json"],
         "Genuine ThreeRow control approval differs")
    preservation = read_json(packet / "BASELINE45_PRESERVATION.json")
    expected_old = {**prior_pins["files"], "gate_pins.json": digest(prior_pins_path)}
    need(preservation["baseline_commit"] == "6960cc6eff81d93e0a6be0ba287fdd373e63d45d"
         and preservation["baseline_review_commit"] == "d3ec329af9f461cf6155b655b38359edd98be119"
         and len(preservation["files"]) == len(expected_old) == 1631
         and {r["original_path"] for r in preservation["files"]} == set(expected_old),
         "Complete reviewed1631-body preservation map differs")
    for row in preservation["files"]:
        preserved = packet / relative(row["current_path"])
        raw = preserved.read_bytes()
        need(row["mode"] == "100644" and regular(preserved)
             and row["sha256"] == expected_old[row["original_path"]] ==
                 pins["files"][row["current_path"]] == digest(preserved)
             and len(raw) == row["bytes"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                 row["git_blob_sha1"],
             "Exact inactive ThreeRow historical body differs: " + row["original_path"])
    need(digest(packet / "accepted_imports.json") ==
             prior_pins["files"]["accepted_imports.json"]
         and pins["closure"] == prior_pins["closure"],
         "Complete accepted45 resolver manifest or authority changed")


def validate_original_authority(packet, pins, helper, restore):
    """Preserve the exact original44 boundary and append only Root-accepted Tenth."""
    prior_pins_path = packet / "prior/accepted44/gate_pins.json"
    prior_pins = read_json(prior_pins_path)
    need(digest(prior_pins_path) == "a250da1120895f2dd3eaf549c4b5260f134c135ac0514acaf4817066813d716e"
         and digest(packet / "prior/accepted44/run_gate.py") ==
             "f88135af06a96f8b920f6f22261f45895f67dcfec108a2154d3c0296da712706"
         and prior_pins["schema"] == "p196-r64-eight18-tenth-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] ==
             {"accepted_inputs": 44, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and prior_pins["runtime"] == pins["runtime"]
         and prior_pins["limits"] == LIMITS,
         "Exact original accepted44 baseline differs")
    prior_review = read_json(packet / "prior/accepted44/INDEPENDENT_CONTROL_REVIEW.json")
    need(prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_code_sha256"] ==
             {name: prior_pins["files"][name] for name in CODE[:-1]}
         and prior_review["approved_immutable_input_sha256"] ==
             {name: value for name, value in prior_pins["files"].items()
              if name != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
             "sha256": digest(packet / "prior/accepted44/INDEPENDENT_CONTROL_REVIEW.json")},
         "Genuine prior44 control approval differs")
    preservation = read_json(packet / "BASELINE44_PRESERVATION.json")
    expected_old = {**prior_pins["files"], "gate_pins.json": digest(prior_pins_path)}
    need(preservation["baseline_commit"] == "c6de548c2a708b6396e4b6ad13a557afb29feaf6"
         and len(preservation["files"]) == len(expected_old) == 1507
         and {r["original_path"] for r in preservation["files"]} == set(expected_old),
         "Complete original1507-body preservation map differs")
    for row in preservation["files"]:
        preserved = packet / relative(row["current_path"])
        raw = preserved.read_bytes()
        need(row["mode"] == "100644" and regular(preserved)
             and row["sha256"] == expected_old[row["original_path"]] ==
                 pins["files"][row["current_path"]] == digest(preserved)
             and len(raw) == row["bytes"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                 row["git_blob_sha1"],
             "Exact original44 historical body differs: " + row["original_path"])
    old_handoff, old_manifest, old_modules, old_graph = (
        validate_original44_authority(packet, pins, helper, restore))
    source_root = packet / "qfive_source"
    acceptance = read_json(source_root / "authority/TENTH_ROOT_ACCEPTANCE.json")
    run = read_json(source_root / "authority/TENTH_ORIGINAL_RUN.json")
    component = read_json(packet / "TENTH_ACCEPTED_COMPONENT.json")
    handoff = read_json(packet / "ACCEPTED45_HANDOFF.json")
    manifest = read_json(packet / "accepted_imports.json")
    name = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport"
    endpoint = name + ".actual196_0001000_ten_eight_eighteen_tenth_support"
    axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(digest(source_root / "authority/TENTH_ROOT_ACCEPTANCE.json") ==
             "17ac3659b81739055280690901b08ead6ce3e6c217536dab45492cc6e3303399"
         and acceptance["schema"] == 1
         and acceptance["status"] == "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"
         and acceptance["accepted_modules"] == [name]
         and acceptance["accepted_endpoints"] == [endpoint]
         and acceptance["original_run"]["run_id"] == 51925860684
         and acceptance["original_run"]["job_id"] == 160543566460
         and acceptance["original_run"]["attempt"] == 1
         and acceptance["original_run"]["head"] == "c6de548c2a708b6396e4b6ad13a557afb29feaf6"
         and acceptance["original_run"]["native_scope"] == prior_pins["new_scope"]
         and acceptance["runtime"] == pins["runtime"]
         and acceptance["resource_limits"] == LIMITS
         and acceptance["trace_sha256"] is None and acceptance["canonical_replay_key"] is None,
         "Genuine original Tenth admission or exact runtime scope differs")
    need(run["status"] == "passed" and run["source_commit"] == acceptance["original_run"]["head"]
         and run["pins_sha256"] == digest(prior_pins_path)
         and run["scope"] == prior_pins["new_scope"]
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and run["old_source_compilations"] == run["old_replays"] ==
             run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["runtime"] == pins["runtime"]
         and run["original_compiler_binary_sha256"] is None
         and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True,
         "Exact accepted Tenth original three-stage receipt differs")
    actual = run["targets"][0]
    need(actual["module"] == name and actual["status"] == "passed"
         and actual["source_sha256"] == acceptance["source"]["sha256"]
         and actual["audit_sha256"] == acceptance["audit"]["sha256"]
         and actual["object_sha256"] == acceptance["object"]["sha256"]
         and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None
         and actual["endpoint_axioms"] == {endpoint: axioms}
         and [(r["module"], r["stage"]) for r in run["stages"]] ==
             [(name, s) for s in ("compile", "official_replay", "imported_audit")],
         "Accepted Tenth source/object/full-audit or stage order differs")
    for stage in run["stages"]:
        pc = stage["postcheck"]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 44
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 44}
             and pc["new_object_hashes"] ==
                 {helper.module_path(name, ".olean").as_posix(): acceptance["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["expected_records_sha256"] ==
                 pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original Tenth complete44 or runtime preservation differs")
    need(run["accepted_import_snapshot"] ==
             {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
              for n, r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"]
         and run["source_graph"] == {**old_graph, name:
             ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"]},
         "Original Tenth actual44 source/object boundary differs")
    row = component["row"]
    need(component["schema"] == 1
         and component["status"] == "GENUINE_ACCEPTED_TENTH_ORIGINAL_REUSE_ONLY"
         and component["root_acceptance"] == acceptance
         and row == read_json(source_root / "INPUT_SPEC45.json")["supplemental_accepted_tenth"]
         and row["module"] == name
         and row["trace"] is None and row["canonical_replay_key"] is None
         and row["original_acceptance"]["root_acceptance"]["commit"] ==
             "90254ffa0ea44648ca77b440c752143ca6adaf62"
         and row["original_acceptance"]["qualifications"] == acceptance["qualifications"],
         "Exact accepted Tenth supplemental record or qualifications differ")
    source_file = source_root / "reference/accepted_sources" / helper.module_path(name, ".lean")
    audit_file = source_root / "reference/accepted_tenth/FullTypeAudit.lean.txt"
    object_file = packet / "accepted_tenth/OuterElevenTenEightEighteenTenthSupport.olean"
    for role, path in (("source", source_file), ("audit", audit_file), ("object", object_file)):
        raw = path.read_bytes()
        need(regular(path) and len(raw) == acceptance[role]["bytes"]
             and digest(path) == acceptance[role]["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                 acceptance[role]["git_blob_sha1"],
             "Retained original Tenth full bytes differ: " + role)
    need(source_file.read_text().count(acceptance["full_declaration"]) == 1
         and audit_file.read_text().split("\nexample", 1)[1].split(" :=", 1)[0] ==
             "\n" + acceptance["full_literal_audit_type"]
         and helper.imports(source_file.read_text()) == row["imports"]
         and helper.imports(audit_file.read_text()) == [name],
         "Retained accepted Tenth full statement/audit/import differs")
    for role, folder, suffix in (("source", "lean", ".lean"), ("object", "objects", ".olean")):
        spec = row[role]
        need(spec == {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
             "commit": "3e62a79bcfba8634d7dfc21a6a52de6b3aa7ba90",
             "path": "research/checkpoints/f86-tenth44-retry3-original-archive-custody-20261225/actual_51925860684_1/selected_originals/r64-eight18-tenth-native/" +
                 folder + "/" + helper.module_path(name, suffix).as_posix(),
             "bytes": acceptance[role]["bytes"], "sha256": acceptance[role]["sha256"],
             "git_blob": acceptance[role]["git_blob_sha1"], "original_mode": 420},
             "Accepted Tenth immutable original provider differs: " + role)
    need(manifest["schema"] == old_manifest["schema"] ==
             "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True
         and manifest["imports"] == old_manifest["imports"] + [row]
         and manifest["providers"] == old_manifest["providers"]
         and manifest["accepted_roots"] == [name]
         and manifest["pending_roots"] == manifest["pending_producers"] ==
             manifest["context_conflicts"] == [],
         "Exact45 operative resolver manifest differs")
    changed = {"purpose", "accepted_roots", "imports", "authority", "tenth_extension_authority"}
    need({k: v for k, v in manifest.items() if k not in changed} ==
             {k: v for k, v in old_manifest.items() if k not in changed}
         and manifest["authority"] == {**old_manifest["authority"],
             "historical44_authority_unchanged": True, "current_extension": "tenth_extension_authority"}
         and manifest["tenth_extension_authority"] == component["authority"],
         "Old44 authority fields or current explicit Tenth admission differ")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    target_graph = {t["module"]: t["source_imports"] for t in pins["targets"]}
    full_graph = {**graph, **target_graph}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    reviewed_closure = read_json(source_root / "EXACT_SOURCE_CLOSURE.json")
    need(len(old_modules) == 44 and len(modules) == 45
         and graph == {**old_graph, name: row["imports"]}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph == reviewed_closure["graph"]
         and closure["accepted_inputs"] == 45 and closure["pending_inputs"] == 0
         and closure["new_modules"] == closure["endpoints"] == 1 and closure["native_stages"] == 3
         and closure["total_nodes"] == len(full_graph) == reviewed_closure["nodes"] == 46
         and closure["project_edges"] == reviewed_closure["project_edges"] ==
             sum(helper.project(d) for ds in full_graph.values() for d in ds) == 82
         and closure["standard_edges"] == reviewed_closure["standard_edges"] ==
             sum(d == "Std" for ds in full_graph.values() for d in ds) == 5
         and target_graph == {EXACT_TARGETS[0][0]: [name]},
         "Exact45-input/46-node source closure differs")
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
    need(handoff["status"] == "GENUINE_ACCEPTED45_INPUT_BINDING"
         and handoff["original44_manifest_sha256"] ==
             digest(packet / "prior/accepted44/accepted_imports.json")
         and handoff["accepted45_manifest_sha256"] == digest(packet / "accepted_imports.json")
         and handoff["root_tenth_acceptance_commit"] == "90254ffa0ea44648ca77b440c752143ca6adaf62"
         and handoff["source_candidate_commit"] == "dd42853afb65d9a117fe4703cc37cbabe97d3c5f"
         and handoff["source_review_commit"] == "e6a9f33056a42e7f078ab87d2756d18a5822a787"
         and handoff["original44_records_and_providers_unchanged"] is True
         and handoff["new_consumer_accepted"] is False,
         "Exact45 source/input handoff differs")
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
        "ACCEPTED44_HANDOFF.json", "ACCEPTED45_HANDOFF.json", "ACTUAL_NATIVE_CLAIM.json",
        "BASELINE44_PRESERVATION.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "EIGHT18_ACCEPTED_COMPONENT.json", "TENTH_ACCEPTED_COMPONENT.json",
        "ENDPOINTS.json", "EXACT_SOURCE_CLOSURE.json", "INDEPENDENT_CONTROL_REVIEW.json",
        "WORKFLOW.yml", "accepted_imports.json", "runtime_manifest.json",
        "prior/accepted44/gate_pins.json", "prior/accepted44/accepted_imports.json",
        "prior/accepted44/EXACT_SOURCE_CLOSURE.json", "prior/accepted44/INDEPENDENT_CONTROL_REVIEW.json",
        "accepted_tenth/OuterElevenTenEightEighteenTenthSupport.olean",
        "qfive_source/SOURCE_MANIFEST.json", "qfive_source/BODY_BINDINGS.json",
        "qfive_source/PUBLIC_TYPES.json", "qfive_source/INPUT_SPEC45.json",
        "qfive_source/EXACT_SOURCE_CLOSURE.json", "qfive_source/FINAL_STATUS.json",
        "qfive_review/INDEPENDENT_SOURCE_REVIEW.json", "qfive_review/INDEPENDENT_BINDINGS.json",
        "QFIVESIX_SOURCE_REVIEW_BINDING.json", "QFIVESIX_SOURCE_BODY_BINDINGS.json",
        "BASELINE45_PRESERVATION.json", "prior/three_row_current/gate_pins.json",
        "prior/three_row_current/run_gate.py", "prior/three_row_current/GENUINE_CONTROL_REVIEW.json"
    }
    prior_pins_path = packet / "original43/gate_pins.json"
    need(regular(prior_pins_path) and digest(prior_pins_path) == ORIGINAL43_PINS_SHA,
         "Exact original43 metadata pins absent")
    required.update("original43/" + name for name in read_json(prior_pins_path)["files"])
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
         and review.get("status") == 'PASS_EIGHT18_QFIVESIX45_SOURCE_CONTROL_REVIEW_INACTIVE'
         and review.get("approved_scope") == SCOPE
         and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name: files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED45_HANDOFF.json"],
         "Complete independent source/control/input approval missing")
    need(pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256": files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file": "accepted_imports.json",
                                "sha256": files["accepted_imports.json"], "expected_import_count": 45},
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
         and pins["new_source_commit"] == "dd42853afb65d9a117fe4703cc37cbabe97d3c5f"
         and pins["new_source_review_commit"] == "e6a9f33056a42e7f078ab87d2756d18a5822a787",
         "Genuine current QFiveSix source-review locator differs")
    for target, endpoint in zip(targets, endpoints):
        authority = EXACT_SOURCE_AUTHORITIES[target["module"]]
        review_path = packet / authority["file"]
        source_review = read_json(review_path)
        public = read_json(packet / "qfive_source/PUBLIC_TYPES.json")
        status = read_json(packet / "qfive_source/FINAL_STATUS.json")
        source_text = (packet / target["source_file"]).read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Full literal endpoint/audit is ambiguous")
        literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
        audit_literal = audit_text.split("\nexample", 1)[1].split(" :=", 1)[0]
        need(literal.startswith("\n") and not literal.startswith("\n\n")
             and audit_literal.startswith("\n") and not audit_literal.startswith("\n\n"),
             "Genuine QFiveSix types retain exactly one initial LF")
        telescope = literal.split(" :\n", 1)[0]
        need(authority["sha256"] == files[authority["file"]]
             and review_path.stat().st_size == authority["bytes"] == 22013
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == source_review["candidate_commit"] ==
                 authority["candidate_commit"] == "dd42853afb65d9a117fe4703cc37cbabe97d3c5f"
             and source_review["candidate"]["packet_tree"] == "03709b33ec671c70bd9d068cde2c8e523cc0349a"
             and source_review["module"] == public["module"] == target["module"]
             and source_review["endpoint"] == public["endpoint"] == target["endpoints"][0]
             and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
             and source_review["scope"] == {"accepted_inputs": 45, "pending_inputs": 0,
                 "new_modules": 1, "new_endpoints": 1, "prospective_native_stages": 3,
                 "original_binders": 17, "original_premises": 14, "conclusion_implications": 5,
                 "retained_original_support": 33, "new_support": 31, "new_public_premises": 0}
             and source_review["source"]["sha256"] == public["source"]["sha256"] == target["source_sha256"]
             and source_review["source"]["bytes"] == public["source"]["bytes"] ==
                 (packet / target["source_file"]).stat().st_size == 14855
             and source_review["audit"]["sha256"] == public["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == public["audit"]["bytes"] ==
                 (packet / target["audit_file"]).stat().st_size == 3354
             and source_review["original_binders"] == public["original_binders"] ==
                 endpoint["original_binders"] == 17
             and source_review["original_premises"] == public["original_premises"] ==
                 endpoint["original_premises"] == 14
             and source_review["conclusion_implications"] == public["conclusion_implications"] ==
                 endpoint["conclusion_implications"] == 5
             and source_review["complete_source_type"] == public["complete_source_type"] ==
                 endpoint["literal_type"] == literal
             and source_review["complete_literal_audit_type"] == public["complete_literal_audit_type"] ==
                 endpoint["audit_literal_type"] == audit_literal
             and source_review["public_telescope"] == public["public_telescope"] == telescope
             and audit_literal.split(" :\n", 1)[0] == telescope,
             "Genuine current source schema, full17/14 telescope or literal type differs")
        support = source_review["public_support"]
        need(support["coordinates"] == ["U10", "Q9", "Q10", "carry Q (L - 10)"]
             and support["retained_accepted_rows"] == public["retained_accepted_rows"] == 33
             and support["current_rows"] == public["current_support_rows"] == 31
             and support["removed_exactly"] == public["deleted_rows"] == [[9, 9, 5, 0], [9, 9, 6, 0]]
             and support["additional_conclusions"] ==
                 ["U10 = 9 implies U11 <= 9", "Q9 != 9", "Q9 = 5 or Q9 = 6"]
             and support["all_old_conjuncts_retained"] is True
             and support["no_survivor_reachability_claim"] is True
             and "OuterElevenTenEightEighteenTenthSupport.EighteenTenthSupport" in literal
             and "ThirtyOneSupport (columnSum d L 10)" in literal
             and len(re.findall(r"\((\d+),\s*(\d+),\s*(\d+),\s*(\d+)\)", audit_literal)) == 64,
             "Retained original33, incoming bound or exact31-row support differs")
        need(source_review["static_verification"]["status"] == "PASS_INDEPENDENT_DATA"
             and source_review["static_verification"]["check_count"] == 1962
             and source_review["static_verification"]["failed"] == []
             and source_review["static_verification"]["author_checker_executed"] is False
             and source_review["static_verification"]["source_or_proof_evaluation"] is False
             and source_review["whole_body_evidence"]["current_paths"] == 85
             and source_review["whole_body_evidence"]["current_UTF8_bytes"] == 3002880
             and source_review["current_findings"]["blocking"] == []
             and source_review["current_findings"]["source_edits_requested"] is False
             and source_review["current_findings"]["approved_only_as_source_uncompiled"] is True
             and source_review["input_and_closure"]["accepted_inputs"] == 45
             and source_review["input_and_closure"]["pending_dependency_count"] == 0
             and source_review["input_and_closure"]["ThreeRow_imported"] is False
             and source_review["input_and_closure"]["new_object_available"] is False
             and all(source_review["reviewer_execution_counts"][k] == 0 for k in
                 ("Lean", "official_replay", "finite_model", "accepted_proof", "controller",
                  "native_helper", "provider_original", "ref_mutation"))
             and status["status"] == "SOURCE_ONLY_UNCOMPILED"
             and status["accepted_inputs"] == 45 and status["pending_inputs"] == 0
             and status["new_modules"] == status["endpoints"] == 1
             and status["native_processes"] == status["finite_model_runs"] == status["old_proof_reruns"] == 0
             and status["new_object"] is None and status["new_native_receipt"] is None,
             "Genuine complete current source review or uncompiled qualification differs")
        binding = read_json(packet / "qfive_review/INDEPENDENT_BINDINGS.json")
        checks = read_json(packet / "qfive_review/INDEPENDENT_DATA_CHECKS.json")
        source_bodies = read_json(packet / "QFIVESIX_SOURCE_BODY_BINDINGS.json")
        need(binding["schema"] == 1 and binding["candidate"] == source_review["candidate"]
             and len(binding["all_current_files"]) == 85
             and len({r["path"] for r in binding["all_current_files"]}) == 85
             and sum(r["bytes"] for r in binding["all_current_files"]) == 3002880
             and checks["status"] == "PASS_INDEPENDENT_DATA"
             and checks["check_count"] == len(checks["checks"]) == 1962
             and checks["failed"] == [] and all(r["passed"] is True for r in checks["checks"])
             and source_bodies["candidate_commit"] == authority["candidate_commit"]
             and source_bodies["packet_tree"] == source_review["candidate"]["packet_tree"]
             and len(source_bodies["files"]) == 85,
             "Genuine complete source binding/check ledger differs")
        exact_source_rows = {r["path"]: r for r in source_bodies["files"]}
        need(len(exact_source_rows) == 85
             and set(exact_source_rows) == {r["path"] for r in binding["all_current_files"]},
             "Complete source path set differs")
        for row in binding["all_current_files"]:
            selected = packet / "qfive_source" / relative(row["path"])
            raw = selected.read_bytes()
            expected = exact_source_rows[row["path"]]
            need(all(row[k] == expected[k] for k in ("bytes", "sha256", "git_blob_sha1", "mode"))
                 and row["mode"] == "100644" and regular(selected) and len(raw) == row["bytes"]
                 and digest(selected) == row["sha256"] == files["qfive_source/" + row["path"]]
                 and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                     row["git_blob_sha1"],
                 "Complete current QFiveSix source packet differs: " + row["path"])
        need((packet / "qfive_source/draft/OuterElevenTenEightEighteenQFiveSixSupport.lean.txt").read_bytes() ==
                 (packet / target["source_file"]).read_bytes()
             and (packet / "qfive_source/draft/FullTypeAudit.lean.txt").read_bytes() ==
                 (packet / target["audit_file"]).read_bytes()
             and (packet / "qfive_source/authority/ORIGINAL_ACCEPTED_INPUTS44.json").read_bytes() ==
                 (packet / "prior/accepted44/accepted_imports.json").read_bytes(),
             "Exact current source/audit or original44 authority copy differs")
        exact_binding = read_json(packet / "QFIVESIX_SOURCE_REVIEW_BINDING.json")
        need(exact_binding["candidate_commit"] == authority["candidate_commit"]
             and exact_binding["review_commit"] == authority["review_commit"]
             and exact_binding["review"] ==
                 {"file": authority["file"], "bytes": authority["bytes"], "sha256": authority["sha256"]}
             and exact_binding["source_packet_files"] == 85
             and exact_binding["current_review_files"] == 8
             and exact_binding["source_or_audit_changed"] is False
             and exact_binding["native_acceptance"] is None,
             "Exact current source/review handoff differs")
    validate_reviewed_baseline45(packet, pins)
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    return helper, restore, targets, handoff, manifest, modules, graph, frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 45, "Forty-five original accepted inputs were not restored")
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
    for added in (modules[EIGHT49_MODULE], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen'], modules['P196.Actual196NongrowthAdjacency.OuterElevenTenEightEighteenTenthSupport']):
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
                      accepted_eight49_count=1, accepted_eight18_count=1, accepted_tenth_count=1,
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
        record["acceptance_scope"] = "Only one full-type same-history Eight18 QFiveSix symbolic consumer; forty-five accepted inputs unchanged, no canonical ledger/key or main publication."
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
