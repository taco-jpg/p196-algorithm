#!/usr/bin/env python3
"""Ordered Twelve/Fourteen original17/14 consumers; forty-eight accepted inputs are restored without execution."""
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
SCHEMA = 'p196-r64-eight17-twelve-fourteen-native-v1'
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
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport", "0c3798641468e081403c4ee43014211fd14f81030c6d79fbbeff0e8a62224dad", "2c309d55501abb2c4d14d5605186ce442f634aa8a019296ad45ab00fcb120bca"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport", "9d1f4096e19c3becc482f2dc002f88d04072768d4b98e3b16f5b68c7dd4a1bd0", "a9afaf20b088b68bc3b5fd28343c6acc64d53393559658206955b91319fdf3ac"),
)
ACCEPTED46_TARGETS = (
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQFourTwelfthSupport", "9740a5aaa95be8cfa774a18c915f08df642ed81ae21d514c9ea56b64215aa852", "52751b18122bd244f29a8b5f8f1ea1cbd9eb70a05b94ffb848385ee039b54432"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenQOneTwoSupport", "6e1533617fdde45ab063b27a0307284f8fa0032adf0ddfa12b7e892c10d37e64", "cf0ac2f032bc4585388d393ab605ad6af615267611aeacb9c63493859b8bc202"),
)
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport.actual196_0001000_ten_eight_seventeen_twelve_support","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport.actual196_0001000_ten_eight_seventeen_fourteen_plateau"}
EXACT_TUPLE_COORDINATES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport":["U10","Q9","Q10","carry Q(L-10)"],"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport":["U10","Q9","Q10","carry Q(L-10)"]}
ORIGINAL_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport":{"file":"source_reviews/OuterElevenTenEightSeventeenEleventhSupport.json","bytes":22964,"sha256":"5a63fa0fc67efe20fb1def4f4e02208229282939a1d24eb1b6b1b21e6ffc42ab","review_commit":"2eb9a310800da7bc6005d960860c2dbeb66c34ca","candidate_commit":"419ad0ddf84413b6c7adf128b5d80e12634d06a0"}}
R1_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenEleventhSupport":{"file":"source_repair_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":16979,"sha256":"bd4e053e1661a1b939a66c408d6fbeba9462377a2f9342bfa3af391ed70c4677","review_commit":"b430ad508efc9bfc1238cffa102896e6627ae174","candidate_commit":"5032d93e5b2956c1c82f368275e9b17e04700293"}}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenTwelveSupport":{"file":"source_reviews/Twelve/INDEPENDENT_SOURCE_REVIEW.json","bytes":23279,"sha256":"c7935e3531e1b1ecd28d21b442345e6d009bdedc521d57ea256c6000b22c7fd1","git_blob_sha1":"9e9527c27219564afec83ec2a5322b614f4d1193","review_commit":"8709d839d4e5f60eb2c11b9ce2f2fa2984d489b6","candidate_commit":"b227cd2b02edba9d871d09b57165581784a667f9","bindings_file":"source_reviews/Twelve/INDEPENDENT_BINDINGS.json","bindings_bytes":430288,"bindings_sha256":"255e4d6c459c57564cc5570c504a87f7e3bd0adf1c26f9c95604965e3e0e8541","bindings_git_blob_sha1":"e8026d5bc4ec413d25d4e8bd08eac38d25f105e3","source_packet":"current_sources/Twelve","source_manifest_schema":"path-record-list","actual_schema_fields":{"source_type":["complete_source_type"],"literal_audit_type":["complete_literal_audit_type"],"public_telescope":["public_telescope"],"original_binders":["original_binders"],"original_premises":["original_premises"],"conclusion_implications":["conclusion_implications"]}},"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenPlateauSupport":{"file":"source_reviews/Fourteen/INDEPENDENT_SOURCE_REVIEW.json","bytes":47571,"sha256":"b9f6e1d46930b066a6f5f1ae782d0ca2153fbffca7f43040d7fd764feb182fda","git_blob_sha1":"9b2887806f324522612ad3b7ddfaf0bd2f48603d","review_commit":"625fef560acca8ffc57036b4f31fbfbdcdbbbfcf","candidate_commit":"df932d52f9d86294a3c99b9fdb3d91bb987a2a1a","bindings_file":"source_reviews/Fourteen/INDEPENDENT_BINDINGS.json","bindings_bytes":137037,"bindings_sha256":"87e08b13ac9a88583e0309bdb9e7235575e7651d2dee1471b9526ff706392b78","bindings_git_blob_sha1":"5b7d83eb640ce9a7d63af8e0e70370bf778dea3a","source_packet":"current_sources/Fourteen","source_manifest_schema":"path-record-list","actual_schema_fields":{"source_type":["complete_source_type"],"literal_audit_type":["complete_literal_audit_type"],"public_telescope":["public_telescope"],"original_binders":["original_binders"],"original_premises":["original_premises"],"conclusion_implications":["conclusion_implications"]}}}

EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
TASK = 'p196-r64-eight17-twelve-fourteen-native-48-2-2'
BRANCH = 'research/f86-eight17-twelve-fourteen-native-20261225'
SCOPE = {"accepted_inputs":48,"new_modules":2,"new_endpoints":2,"native_stages":6}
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


def validate_accepted46_authority(packet, pins, helper, restore):
    """Restore genuine accepted44 plus the two admitted original20/19 objects."""
    prior = packet / "original44"
    prior_pins = read_json(prior / "gate_pins.json")
    prior_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    need(digest(prior / "run_gate.py") ==
             "3e7d8920d1ab8776294cbc95ad4270f1ef283728c0e54e14a6f56db02ceada90"
         and digest(prior / "gate_pins.json") ==
             "ffacd95b54d918bcf645cc40c792fe7225173dd00aee224f119e00bfba609430"
         and digest(prior / "INDEPENDENT_CONTROL_REVIEW.json") ==
             "8a589e135fa7a9780a37a1ef16e81914af9a6a78a8583be1ac5160c29946c871"
         and prior_pins["enabled"] is True
         and prior_pins["schema"] == "p196-r64-eight17-twenty-nineteen-native-v1"
         and prior_pins["new_scope"] ==
             {"accepted_inputs":44,"new_modules":2,"new_endpoints":2,"native_stages":6}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHT17_TWENTY_NINETEEN44_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_code_sha256"] ==
             {n:prior_pins["files"][n] for n in CODE}
         and all(pins["files"].get("original44/" + n) == h
                 for n,h in prior_pins["files"].items()),
         "Exact accepted44 original validator, controls, pins or runtime changed")
    original = load_helper(prior, "run_gate")
    old_handoff, old_manifest, old_modules, old_graph = (
        original.validate_original_authority(prior, prior_pins, helper, restore))
    # Only the unchanged metadata authority validator is called. Never old main,
    # preflight, controller stages, Lean, checker or model execution.
    acceptance_path = packet / "admission20_19/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    run_path = packet / "admitted20_19/run.json"
    run = read_json(run_path)
    records = read_json(packet / "TWENTY_NINETEEN_REUSE_RECORDS.json")
    rows = records["records"]
    handoff = read_json(packet / "ACCEPTED46_HANDOFF.json")
    manifest = read_json(packet / "prior/accepted46_qfour_qonetwo/accepted_imports.json")
    need(digest(acceptance_path) ==
             "05b8d3b553e69ad632ef5778f69c2eb3fbefdd0a1e71a41ba5b9c06dbdeb8895"
         and acceptance_path.stat().st_size == 35214
         and digest(run_path) ==
             "3524177b4b555e74454ecd99e279fd8a6395ec0cc14cbea5a3d607e17293491f"
         and run_path.stat().st_size == 56990,
         "Genuine20/19 admission or complete original run bytes changed")
    need(acceptance["schema"] == 1
         and acceptance["status"] == "ACCEPTED_ORIGINAL_COMPILE_REPLAY_AND_FULL_LITERAL_AUDIT"
         and acceptance["accepted_by"] == "root64"
         and acceptance["accepted_modules"] == [r["module"] for r in rows]
         and acceptance["accepted_endpoints"] == [t["endpoint"] for t in acceptance["targets"]]
         and len(acceptance["targets"]) == len(rows) == 2
         and acceptance["original_run"]["run_id"] == 51935118968
         and acceptance["original_run"]["job_id"] == 160572790273
         and acceptance["original_run"]["attempt"] == 1
         and acceptance["original_run"]["head"] == "2313fcbe9a689b58ee7580116a5dfa9b03e7fe97"
         and acceptance["original_run"]["artifact_id"] == 17906872728
         and acceptance["original_run"]["status"] == "success"
         and acceptance["original_run"]["native_scope"] == prior_pins["new_scope"]
         and acceptance["original_run"]["native_processes_started"] == 6
         and acceptance["original_run"]["spent_original_native_joblogs"] ==
             acceptance["original_run"]["spent_original_artifacts"] == 1
         and acceptance["custody"]["commit"] == "62c49116b2f76c4120491452e11aa569da8417c6"
         and acceptance["custody"]["sole_parent"] == acceptance["original_run"]["head"]
         and acceptance["custody"]["files"] == acceptance["custody"]["collector_complete_blob_readbacks"] == 49
         and acceptance["custody"]["root_whole_non_raw_files"] == 39
         and acceptance["custody"]["root_whole_original_objects"] == 2
         and acceptance["independent_root_evidence"]["actual_custody_checks"] == 3138
         and acceptance["independent_root_evidence"]["failed"] == 0
         and acceptance["subsequent_accepted_input_count"] == 46
         and acceptance["resource_limits"] == LIMITS and acceptance["runtime"] == pins["runtime"]
         and acceptance["original_compiler_binary_sha256"] is None
         and acceptance["original_full_std_inventory"] is None
         and acceptance["trace_sha256"] is None and acceptance["canonical_replay_key"] is None
         and acceptance["original_unknown_runtime_fields_preserved"] is True
         and acceptance["new_native_executions_by_acceptance"] == acceptance["new_model_evaluations"] == 0
         and acceptance["canonical_registration"]["updated"] is False
         and acceptance["P196_status"] == "UNDECIDED",
         "Genuine original20/19 scope, custody, modes, runtime or unknown authority changed")
    need(acceptance["original_native_controls"] == {
             "review_commit":"ccc8be9f65bc14d01258e34ef2565218b27255b6",
             "control_review_sha256":digest(prior / "INDEPENDENT_CONTROL_REVIEW.json"),
             "active_head":"2313fcbe9a689b58ee7580116a5dfa9b03e7fe97",
             "approved_scope":prior_pins["new_scope"],"approved_limits":LIMITS,
             "active_pins_sha256":digest(prior / "gate_pins.json")}
         and acceptance["preservation"]["accepted_inputs"] == 44
         and acceptance["preservation"]["source_graph_nodes"] == 46
         and acceptance["preservation"]["cumulative_same_object_counts"] == [1,1,1,2,2,2]
         and acceptance["preservation"]["all_source_and_object_receipt_identities_unchanged"] is True
         and acceptance["preservation"]["all44_original_link_receipts_exact"] is True
         and acceptance["preservation"]["runtime_actual_entries"] == 5151
         and acceptance["preservation"]["absent_symlink_modes"] == 12
         and acceptance["preservation"]["runtime_expected_records_sha256"] == RUNTIME_RECORD_SHA
         and acceptance["complete_original_archives"]["members"] == 1549
         and acceptance["complete_original_archives"]["actual_bootstrap"] == 1448
         and acceptance["complete_original_archives"]["exported_bootstrap"] == 1447,
         "Original approved controls or complete44/runtime preservation changed")
    changes = {"purpose","accepted_roots","imports","twenty_nineteen_extension_authority"}
    need({k:v for k,v in manifest.items() if k not in changes} ==
             {k:v for k,v in old_manifest.items() if k not in changes}
         and manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and len(old_modules) == len(old_manifest["imports"]) == 44
         and manifest["imports"] == old_manifest["imports"] + rows
         and len(manifest["imports"]) == 46
         and manifest["accepted_roots"] == [rows[1]["module"]]
         and [r["module"] for r in rows] == [t["module"] for t in prior_pins["targets"]]
         and rows[0]["imports"] == prior_pins["targets"][0]["source_imports"]
         and rows[1]["imports"] == [rows[0]["module"]]
         and all(r["module"] not in old_modules for r in rows),
         "Original44 records/providers or exact two-input extension changed")
    need(handoff["schema"] == 1 and handoff["status"] == "GENUINE_ACCEPTED_INPUT_SOURCE_PROJECTION_ONLY"
         and (handoff["old_inputs"],handoff["newly_reused_inputs"],handoff["total_accepted_inputs"]) == (44,2,46)
         and handoff["all44_original_records_unchanged"] is True
         and handoff["all_old_provider_maps_unchanged"] is True
         and handoff["original44"]["commit"] == "2313fcbe9a689b58ee7580116a5dfa9b03e7fe97"
         and handoff["original44"]["packet_tree"] == "9e6a8b8c78f0ea5375a0b5dedea347c0cbe22dcc"
         and handoff["original44"]["manifest"]["sha256"] == digest(prior / "accepted_imports.json")
         and handoff["current46_manifest"]["sha256"] == digest(packet / "prior/accepted46_qfour_qonetwo/accepted_imports.json")
         and handoff["new_input_modules"] == [r["module"] for r in rows]
         and handoff["admission_authority"] == manifest["twenty_nineteen_extension_authority"]
         and handoff["old_native_reexecutions"] == handoff["new_native_processes"] ==
             handoff["original_archive_acquisitions_by_current_author"] == 0
         and handoff["all46_physical_restoration_performed"] is False,
         "Exact46 accepted-input handoff differs")
    need(run["schema"] == "p196-r64-eight17-twenty-nineteen-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == acceptance["original_run"]["head"]
         and run["pins_sha256"] == digest(prior / "gate_pins.json")
         and run["scope"] == prior_pins["new_scope"] and run["accepted_import_count"] == 44
         and run["native_processes_started"] == run["native_launch_attempts"] == 6
         and len(run["targets"]) == 2 and len(run["stages"]) == 6
         and all(run[k] == 0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"))
         and run["canonical_activation"] is False
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["runtime"] == pins["runtime"]
         and run["source_graph"] == {**old_graph,**{r["module"]:r["imports"] for r in rows}}
         and run["accepted_import_snapshot"] ==
             {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Original successful20/19 run or complete44 boundary changed")
    expected_objects = {}
    for index,(row,target,original_target) in enumerate(zip(rows,acceptance["targets"],prior_pins["targets"])):
        name = row["module"]
        short = name.rsplit(".",1)[1]
        endpoint = target["endpoint"]
        authority = row["original_acceptance"]
        need(target["module"] == original_target["module"] == name
             and target["source"]["sha256"] == original_target["source_sha256"]
             and target["audit"]["sha256"] == original_target["audit_sha256"]
             and target["source_imports"] == row["imports"]
             and authority["root_acceptance"] == records["root_acceptance"]
             and authority["root_acceptance"]["commit"] == "0385ccfc0d7de8c101306c54748412cab1cf71bc"
             and authority["root_acceptance"]["sha256"] == digest(acceptance_path)
             and authority["root_acceptance"]["bytes"] == 35214
             and authority["original_evidence_commit"] == acceptance["custody"]["commit"]
             and authority["original_evidence_root"] == acceptance["custody"]["root"]
             and authority["original_run_record"]["sha256"] == digest(run_path)
             and authority["original_run_record"]["bytes"] == 56990
             and authority["original_target"] == run["targets"][index]
             and authority["original_native_stages"] == [s for s in run["stages"] if s["module"] == name]
             and authority["trace_provider"] is None and authority["original_provider_replay_key"] is None
             and authority["original_trace_sha256"] is None and authority["original_canonical_replay_key"] is None
             and authority["original_compiler_binary_sha256"] is None and authority["original_full_std_inventory"] is None
             and authority["original_unknown_runtime_fields_preserved"] is True
             and authority["original_source_mode"] == authority["original_object_mode"] == 0o644
             and authority["new_ledger_membership"] is False and authority["current_reuse_only"] is True,
             "Exact admitted20/19 authority, unknowns or historical modes changed")
        for role in ("source","object","audit"):
            spec = authority["audit"] if role == "audit" else row[role]
            accepted = target[role]
            need(spec == {"kind":"repository_file","repository":"taco-jpg/p196-algorithm",
                     "commit":acceptance["custody"]["commit"],
                     "path":acceptance["custody"]["root"] + "/" + accepted["custody_path"],
                     "git_blob":accepted["git_blob_sha1"],"bytes":accepted["bytes"],
                     "sha256":accepted["sha256"],"original_mode":0o644},
                 "Exact original accepted provider differs: " + name + " " + role)
        need(target["object"]["original_zip_mode"] == 0o644
             and target["trace_sha256"] is None and target["canonical_replay_key"] is None,
             "Original object mode or null trace/key changed")
        source_text = (packet / "admitted20_19" / (short+".lean.txt")).read_text()
        audit_text = (packet / "admitted20_19" / (short+".FullTypeAudit.lean.txt")).read_text()
        marker = "theorem " + endpoint.rsplit(".",1)[1]
        source_type = source_text.split(marker,1)[1].split(" := by",1)[0]
        audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1
             and digest(packet / "admitted20_19" / (short+".lean.txt")) == row["source"]["sha256"]
             and digest(packet / "admitted20_19" / (short+".FullTypeAudit.lean.txt")) == target["audit"]["sha256"]
             and helper.imports(source_text) == row["imports"] and helper.imports(audit_text) == [name]
             and marker + source_type == target["full_declaration"] == authority["full_declaration"]
             and audit_type == target["full_literal_audit_type"] == authority["literal_full_type"]
             and source_type.startswith(target["public_telescope"])
             and audit_type.startswith(target["public_telescope"])
             and (target["original_binders"],target["original_premises"],target["conclusion_implications"]) == (17,14,5)
             and len(target["literal_support"]) == (20 if index == 0 else 19),
             "Original20/19 complete17/14/five declarations or expanded literal audit changed")
        expected_axioms = {endpoint:["propext","Classical.choice","Quot.sound"]}
        need(run["targets"][index] == {"module":name,"status":"passed",
                 "source_sha256":row["source"]["sha256"],"audit_sha256":target["audit"]["sha256"],
                 "object_sha256":row["object"]["sha256"],"trace_sha256":None,"canonical_replay_key":None,
                 "endpoint_axioms":expected_axioms}
             and target["endpoint_axioms"] == expected_axioms,
             "Original accepted target or standard full endpoint axioms changed")
        stages = [s for s in run["stages"] if s["module"] == name]
        need([s["stage"] for s in stages] == ["compile","official_replay","imported_audit"],
             "Original accepted stage order changed")
        expected_objects[helper.module_path(name,".olean").as_posix()] = row["object"]["sha256"]
        for stage in stages:
            pc = stage["postcheck"]
            log = packet / "admitted20_19" / relative(stage["log"])
            need(stage["status"] == "passed" and stage["returncode"] == 0
                 and digest(log) == stage["log_sha256"]
                 and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 44
                 and pc["restored_objects"] == {"status":"passed","count":44}
                 and pc["failures"] == pc["mode_failures"] == []
                 and pc["new_object_hashes"] == expected_objects
                 and pc["runtime"]["status"] == "passed" and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
                 and pc["runtime"]["actual_entries"] == 5151
                 and pc["runtime"]["actual_records_sha256"] == pc["runtime"]["expected_records_sha256"] == RUNTIME_RECORD_SHA
                 and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
                 "Original stage or cumulative same-object/44-input/runtime boundary changed")
            summary = acceptance["original_stage_commands"][index*3 + ["compile","official_replay","imported_audit"].index(stage["stage"])]
            need({k:stage[k] for k in ("module","stage","status","returncode","seconds","command","cwd","log_sha256")} ==
                     {k:summary[k] for k in ("module","stage","status","returncode","seconds","command","cwd","log_sha256")}
                 and summary["postcheck"] == "passed" and summary["new_object_hashes"] == expected_objects
                 and summary["accepted_inputs"] == 44 and summary["runtime_entries"] == 5151,
                 "Original stage commands or root-admission projection changed")
            if stage["stage"] == "official_replay":
                need(log.read_bytes() == b"", "Original official replay log is not exactly empty")
            else:
                need(helper.parse_axioms(log.read_text(),original_target) == expected_axioms,
                     "Original complete axiom reports changed")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    closure = read_json(packet / "prior/accepted46_qfour_qonetwo/EXACT_SOURCE_CLOSURE.json")
    full_graph = {**graph,**target_graph}
    qfour_inputs = read_json(packet / "source_qone/prior/qfour/INPUT_BINDINGS.json")
    qone_inputs = read_json(packet / "source_qone/INPUT_BINDINGS.json")
    need(len(modules) == 46 and graph == {**old_graph,**{r["module"]:r["imports"] for r in rows}}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph
         and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["new_modules"],
              closure["endpoints"],closure["total_nodes"],closure["project_edges"],closure["standard_edges"]) ==
             (46,0,2,2,48,84,5)
         and target_graph == {ACCEPTED46_TARGETS[0][0]:[rows[1]["module"]],ACCEPTED46_TARGETS[1][0]:[ACCEPTED46_TARGETS[0][0]]}
         and handoff["target_graph"] == target_graph
         and qfour_inputs["inputs"] == qone_inputs["inputs"] == old_manifest["imports"]
         and qfour_inputs["accepted_input_count"] == qone_inputs["accepted_input_count"] == 44
         and read_json(packet / "source_qone/EXACT_SOURCE_CLOSURE.json")["graph"] == full_graph,
         "Exact accepted46 plus ordered new QFour/QOneTwo graph or historical44 source inputs changed")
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
    for n,_,_ in ACCEPTED46_TARGETS:
        visit(n)
    need(reached == set(full_graph)
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 84
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Extra/unreachable target or incorrect project/Std edge census")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def validate_original_authority(packet, pins, helper, restore):
    """Extend the exact admitted46 boundary by original QFour/QOneTwo objects."""
    prior = packet / "prior/accepted46_qfour_qonetwo"
    prior_pins = read_json(prior / "gate_pins.json")
    prior_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    need(digest(prior / "gate_pins.json") ==
             "eb36a46fa9860b6230820495b53aa7400ca1ca69871a44e9a6549c3c668cc0b6"
         and digest(prior / "run_gate.py") ==
             "5f6caf5603c3c4a06c355f8055639dd0747789ed268f96b3a4b66c435f65d909"
         and digest(prior / "INDEPENDENT_CONTROL_REVIEW.json") ==
             "58713a9dcd035f6853feb42758773339941fd15023a5f7b2ec48bbe97784d3e6"
         and prior_pins["enabled"] is True
         and prior_pins["schema"] == "p196-r64-eight17-qfour-qonetwo-native-v1"
         and prior_pins["new_scope"] == {"accepted_inputs":46,"new_modules":2,"new_endpoints":2,"native_stages":6}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHT17_QFOUR_QONETWO_RETRY1_46_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in CODE}
         and prior_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"},
         "Exact accepted46 successful controller, genuine review or runtime differs")
    old_handoff, old_manifest, old_modules, old_graph = validate_accepted46_authority(
        packet, prior_pins, helper, restore)
    # The preserved accepted46 metadata validator is reused. No historical
    # preflight, main, Lean, checker or model is invoked.
    acceptance_path = packet / "admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json"
    acceptance = read_json(acceptance_path)
    run_path = packet / "admitted_qfour_qonetwo/run.json"
    run = read_json(run_path)
    records = read_json(packet / "QFOUR_QONETWO_REUSE_RECORDS.json")
    rows = records["records"]
    manifest = read_json(packet / "accepted_imports.json")
    handoff = read_json(packet / "ACCEPTED48_HANDOFF.json")
    need(digest(acceptance_path) == "9ea7236d27549287f5873e2d74edbf87b597c5370341135314fc2815a0eb3d16"
         and acceptance_path.stat().st_size == 36290
         and digest(run_path) == "545090f2b28fd17d9a20ae1133b9a490bc7b093b22911e2968673496493ecd4a"
         and run_path.stat().st_size == 58436
         and acceptance["schema"] == 1
         and acceptance["status"] == "ACCEPTED_ORIGINAL_QFOUR_QONETWO_FULL_ENDPOINTS"
         and acceptance["owner"] == 64 and acceptance["P196_status"] == "UNDECIDED"
         and acceptance["original"]["run"] == 51960905267
         and acceptance["original"]["job"] == 160653707097
         and acceptance["original"]["attempt"] == 1
         and acceptance["original"]["head"] == "beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"
         and acceptance["original"]["artifact"]["id"] == 17916748435
         and acceptance["original"]["artifact"]["requests"] ==
             acceptance["original"]["artifact"]["completed_transfers"] == 1
         and acceptance["original"]["original_joblog"]["requests"] == 1
         and acceptance["original"]["original_joblog"]["received"] is False
         and acceptance["original"]["original_joblog"]["retry"] == 0
         and acceptance["custody"]["commit"] == "54cbfc42b6bf03cc7edccc9c7d8e14a1856db431"
         and acceptance["custody"]["subtree"] == "eeefd0a5479433549dc10c3e2afb6fd4519ae0b4"
         and acceptance["custody"]["collector_complete_readbacks"] == 56
         and acceptance["native_scope"] == prior_pins["new_scope"]
         and acceptance["accepted_inputs_unchanged"] == 46
         and acceptance["genuine_native_controls"] == "2668a7b9c6dc92b491b19c75b635c896722d2341"
         and acceptance["old_source_compilations"] == acceptance["old_replays"] == acceptance["reruns"] == 0
         and acceptance["canonical_key_updates"] == 0 and acceptance["canonical_activation"] is False
         and acceptance["independent_review"]["checks"] == 7572
         and acceptance["independent_review"]["failed"] == 0
         and acceptance["runtime"]["manifest_sha256"] == RUNTIME_SHA
         and acceptance["runtime"]["original_guard_actual_entries"] == 5151,
         "Genuine original QFour/QOneTwo admission or explicit missing-log boundary differs")
    changes = {"purpose","accepted_roots","imports","qfour_qonetwo_extension_authority"}
    need({k:v for k,v in manifest.items() if k not in changes} ==
             {k:v for k,v in old_manifest.items() if k not in changes}
         and manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == []
         and len(old_modules) == len(old_manifest["imports"]) == 46
         and manifest["imports"] == old_manifest["imports"] + rows
         and len(manifest["imports"]) == 48
         and manifest["accepted_roots"] == [rows[1]["module"]]
         and [r["module"] for r in rows] == [t["module"] for t in prior_pins["targets"]]
         and rows[0]["imports"] == prior_pins["targets"][0]["source_imports"]
         and rows[1]["imports"] == [rows[0]["module"]]
         and all(r["module"] not in old_modules for r in rows),
         "Original46 records/providers or exact two accepted objects changed")
    need(handoff["schema"] == 1 and handoff["status"] == "GENUINE_ACCEPTED_INPUT_SOURCE_PROJECTION_ONLY"
         and (handoff["old_inputs"],handoff["newly_reused_inputs"],handoff["total_accepted_inputs"]) == (46,2,48)
         and handoff["all46_original_records_unchanged"] is True
         and handoff["all_old_provider_maps_unchanged"] is True
         and handoff["original46"]["commit"] == acceptance["original"]["head"]
         and handoff["original46"]["packet_tree"] == "410031f40a2641d55a3e081165bce356b1b6f53d"
         and handoff["original46"]["manifest"]["sha256"] == digest(prior / "accepted_imports.json")
         and handoff["current48_manifest"]["sha256"] == digest(packet / "accepted_imports.json")
         and handoff["new_input_modules"] == [r["module"] for r in rows]
         and handoff["admission_authority"] == manifest["qfour_qonetwo_extension_authority"]
         and handoff["old_native_reexecutions"] == handoff["new_native_processes"] ==
             handoff["original_archive_acquisitions_by_current_author"] == 0
         and handoff["all48_physical_restoration_performed"] is False,
         "Exact48 accepted-input preparation handoff differs")
    need(run["schema"] == "p196-r64-eight17-qfour-qonetwo-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == acceptance["original"]["head"]
         and run["pins_sha256"] == digest(prior / "gate_pins.json")
         and run["scope"] == prior_pins["new_scope"] and run["accepted_import_count"] == 46
         and run["native_processes_started"] == run["native_launch_attempts"] == 6
         and len(run["targets"]) == len(rows) == len(acceptance["new_modules"]) == 2
         and len(run["stages"]) == 6
         and all(run[k] == 0 for k in ("old_source_compilations","old_replays","canonical_key_updates","version_probes"))
         and run["canonical_activation"] is False
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["runtime"] == pins["runtime"]
         and run["source_graph"] == {**old_graph,**{r["module"]:r["imports"] for r in rows}}
         and run["accepted_import_snapshot"] ==
             {helper.module_path(n,".olean").as_posix():r["object"]["sha256"] for n,r in old_modules.items()}
         and run["latest_postcheck"] == run["stages"][-1]["postcheck"],
         "Original successful six-stage record or complete46 boundary changed")
    intake_path = packet / "admitted_qfour_qonetwo/intake.json"
    intake = read_json(intake_path)
    need(digest(intake_path) == run["intake_sha256"] and intake["status"] == "passed"
         and intake["native_commands_run"] == 0 and len(intake["modules"]) == 46
         and intake["manifest_sha256"] == digest(prior / "accepted_imports.json")
         and intake["object_snapshot"] == run["accepted_import_snapshot"],
         "Original complete46 intake receipt changed")
    intake_by_name = {x["module"]:x for x in intake["modules"]}
    need(set(intake_by_name) == set(old_modules),"Original intake names differ")
    for name,row in old_modules.items():
        actual = intake_by_name[name]
        need(actual["imports"] == row["imports"] and actual["original_acceptance"] == row["original_acceptance"]
             and actual["source_provider"] == row["source"] and actual["object_provider"] == row["object"]
             and actual["source_sha256"] == row["source"]["sha256"] and actual["source_bytes"] == row["source"]["bytes"]
             and actual["object_sha256"] == row["object"]["sha256"] and actual["object_bytes"] == row["object"]["bytes"],
             "Original accepted input identity or provider changed: " + name)
    exported = read_json(packet / "admitted_qfour_qonetwo/export-manifest.json")
    need(digest(packet / "admitted_qfour_qonetwo/export-manifest.json") ==
             "eaccc594b6ed8c81e235902b1892bc499762a134eca80f56222d7ccde174c50d"
         and exported["job_status"] == "success"
         and exported["old_import_roots_exported"] is False
         and exported["provider_cache_exported"] is False
         and exported["runtime_binary_archive_exported"] is False,
         "Original sealed export boundary changed")
    expected_objects = {}
    for index,(row,accepted,original_target) in enumerate(zip(rows,acceptance["new_modules"],prior_pins["targets"])):
        name,short = row["module"],row["module"].rsplit(".",1)[1]
        endpoint,authority = accepted["endpoint"],row["original_acceptance"]
        need(accepted["module"] == original_target["module"] == name
             and accepted["source_sha256"] == original_target["source_sha256"] == row["source"]["sha256"]
             and accepted["audit_sha256"] == original_target["audit_sha256"] == authority["audit"]["sha256"]
             and authority["root_acceptance"] == records["root_acceptance"]
             and records["root_acceptance"]["commit"] == "d7d5eedaa42e183407a4db1be943cc044454e8b7"
             and records["root_acceptance"]["sha256"] == digest(acceptance_path)
             and records["root_acceptance"]["bytes"] == 36290
             and authority["original_evidence_commit"] == acceptance["custody"]["commit"]
             and authority["original_evidence_root"] == acceptance["custody"]["root"]
             and authority["original_run"] == acceptance["original"]
             and authority["original_run_record"]["sha256"] == digest(run_path)
             and authority["original_target"] == run["targets"][index]
             and authority["original_native_stages"] == run["stages"][index*3:index*3+3]
             and authority["trace_provider"] is None and authority["original_provider_replay_key"] is None
             and authority["original_trace_sha256"] is None and authority["original_canonical_replay_key"] is None
             and authority["original_compiler_binary_sha256"] is None and authority["original_full_std_inventory"] is None
             and authority["original_unknown_runtime_fields_preserved"] is True
             and authority["original_source_mode"] == authority["original_object_mode"] == 0o644
             and authority["new_ledger_membership"] is False and authority["current_reuse_only"] is True
             and authority["independently_admitted_original_same_object"] is True,
             "Admitted QFour/QOneTwo authority, mode or null trace/key differs")
        base = "selected_originals/r64-eight17-qfour-qonetwo-native/"
        for role in ("source","audit","object"):
            spec = authority["audit"] if role == "audit" else row[role]
            suffix = ("lean/" + helper.module_path(name,".lean").as_posix() if role == "source" else
                      "lean/Audits/" + short + ".lean" if role == "audit" else
                      "objects/" + helper.module_path(name,".olean").as_posix())
            need(spec["kind"] == "repository_file" and spec["repository"] == "taco-jpg/p196-algorithm"
                 and spec["commit"] == acceptance["custody"]["commit"]
                 and spec["path"] == acceptance["custody"]["root"] + "/" + base + suffix
                 and spec["original_mode"] == 0o644
                 and set(spec) == {"kind","repository","commit","path","git_blob","bytes","sha256","original_mode"}
                 and exported["members"][(base+suffix).removeprefix("selected_originals/")] ==
                     {"bytes":spec["bytes"],"sha256":spec["sha256"]},
                 "Exact accepted provider locator or sealed export differs: " + name + " " + role)
        need(accepted["object"]["path"] == base + "objects/" + helper.module_path(name,".olean").as_posix()
             and accepted["object"]["bytes"] == row["object"]["bytes"]
             and accepted["object"]["sha256"] == row["object"]["sha256"]
             and accepted["object"]["git_blob_sha1"] == row["object"]["git_blob"]
             and accepted["object"]["mode"] == "100644" and accepted["object"]["full_saved_binary_read"] is True,
             "Exact admitted original object bytes or hosted mode differs")
        source_path = packet / "admitted_qfour_qonetwo" / (short+".lean.txt")
        audit_path = packet / "admitted_qfour_qonetwo" / (short+".FullTypeAudit.lean.txt")
        source_text,audit_text = source_path.read_text(),audit_path.read_text()
        marker = "theorem " + endpoint.rsplit(".",1)[1]
        source_type = source_text.split(marker,1)[1].split(" := by",1)[0]
        audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1
             and digest(source_path) == row["source"]["sha256"] and source_path.stat().st_size == row["source"]["bytes"]
             and digest(audit_path) == authority["audit"]["sha256"] and audit_path.stat().st_size == authority["audit"]["bytes"]
             and hashlib.sha1(b"blob "+str(source_path.stat().st_size).encode()+b"\0"+source_path.read_bytes()).hexdigest() == row["source"]["git_blob"]
             and hashlib.sha1(b"blob "+str(audit_path.stat().st_size).encode()+b"\0"+audit_path.read_bytes()).hexdigest() == authority["audit"]["git_blob"]
             and helper.imports(source_text) == row["imports"] and helper.imports(audit_text) == [name]
             and marker+source_type == authority["full_declaration"]
             and source_type == authority["literal_source_type"] and audit_type == authority["literal_full_type"]
             and source_type.startswith(authority["public_telescope"]) and audit_type.startswith(authority["public_telescope"])
             and (authority["original_binders"],authority["original_premises"],authority["branch_implications"]) == (17,14,5)
             and accepted["complete_literal_audit"] == audit_text,
             "Complete admitted original17/14/five source or literal audit differs")
        expected_axioms = {endpoint:["propext","Classical.choice","Quot.sound"]}
        need(run["targets"][index] == {"module":name,"status":"passed",
                 "source_sha256":row["source"]["sha256"],"audit_sha256":authority["audit"]["sha256"],
                 "object_sha256":row["object"]["sha256"],"trace_sha256":None,"canonical_replay_key":None,
                 "endpoint_axioms":expected_axioms}
             and accepted["endpoint_axioms"] == expected_axioms,
             "Original full target or standard axioms differ")
        stages = run["stages"][index*3:index*3+3]
        need([s["stage"] for s in stages] == ["compile","official_replay","imported_audit"],"Original stage order differs")
        expected_objects[helper.module_path(name,".olean").as_posix()] = row["object"]["sha256"]
        for j,stage in enumerate(stages):
            pc = stage["postcheck"]
            log = packet / "admitted_qfour_qonetwo" / relative(stage["log"])
            summary = accepted["stages"][j]
            need(stage["module"] == name and stage["status"] == "passed" and stage["returncode"] == 0
                 and {k:stage[k] for k in ("stage","command","cwd","returncode","seconds","log","log_sha256","postcheck")} == summary
                 and digest(log) == stage["log_sha256"]
                 and pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 46
                 and pc["restored_objects"] == {"status":"passed","count":46}
                 and pc["failures"] == pc["mode_failures"] == []
                 and pc["new_object_hashes"] == expected_objects
                 and pc["runtime"]["status"] == "passed" and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
                 and pc["runtime"]["actual_entries"] == 5151
                 and pc["runtime"]["actual_records_sha256"] == pc["runtime"]["expected_records_sha256"] == RUNTIME_RECORD_SHA
                 and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
                 "Original stage or cumulative same-object/46/runtime guard differs")
            if stage["stage"] == "official_replay":
                need(log.read_bytes() == b"","Original official replay log differs")
            else:
                need(helper.parse_axioms(log.read_text(),original_target) == expected_axioms,"Original full axiom report differs")
    modules = restore.validate_graph(manifest)
    graph = {n:r["imports"] for n,r in modules.items()}
    target_graph = {t["module"]:t["source_imports"] for t in pins["targets"]}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    full_graph = {**graph,**target_graph}
    need(len(modules) == 48 and graph == {**old_graph,**{r["module"]:r["imports"] for r in rows}}
         and closure["accepted_graph"] == graph and closure["target_graph"] == target_graph and closure["graph"] == full_graph
         and (closure["accepted_inputs"],closure["pending_inputs"],closure["new_modules"],
              closure["endpoints"],closure["total_nodes"],closure["project_edges"],closure["standard_edges"]) == (48,0,2,2,50,86,5)
         and target_graph == {EXACT_TARGETS[0][0]:[rows[1]["module"]],EXACT_TARGETS[1][0]:[EXACT_TARGETS[0][0]]}
         and handoff["target_graph"] == target_graph,
         "Exact accepted48 plus ordered Twelve/Fourteen graph differs")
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
    need(reached == set(full_graph)
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 86
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5,
         "Extra/unreachable target or incorrect project/Std edge census")
    return {"original35":old_handoff["original35"],"target_graph":target_graph},manifest,modules,graph


def source_review_field(value, path):
    need(isinstance(path, list) and path and all(isinstance(k,str) and k for k in path),
         "Invalid exact source-review field path")
    for key in path:
        need(isinstance(value,dict) and key in value,"Missing actual source-review field: " + key)
        value = value[key]
    return value


def validate_twelve_fourteen_boundary(packet, pins, files, targets):
    contract = read_json(packet / "BASELINE48_CONTRACT.json")
    preservation = read_json(packet / "BASELINE48_PRESERVATION.json")
    need(contract["schema"] == 1 and contract["baseline_commit"] == "beaf48ce6dd3a6a18bd5ada80135e8153851e3b1"
         and contract["baseline_packet_tree"] == "410031f40a2641d55a3e081165bce356b1b6f53d"
         and contract["baseline_file_count"] == 1774
         and preservation["baseline"] == contract["baseline_commit"]
         and preservation["baseline_packet_tree"] == contract["baseline_packet_tree"]
         and len(preservation["rows"]) == 1774
         and len({r["path"] for r in preservation["rows"]}) == 1774,
         "Complete accepted46 baseline preservation map differs")
    old_pins = read_json(packet / "prior/accepted46_qfour_qonetwo/gate_pins.json")
    for row in preservation["rows"]:
        path = packet / relative(row["preserved_path"])
        need(row["mode"] == "100644" and regular(path)
             and path.stat().st_size == row["bytes"] and digest(path) == row["sha256"]
             and files[row["preserved_path"]] == row["sha256"]
             and (row["path"] == "gate_pins.json" or old_pins["files"][row["path"]] == row["sha256"]),
             "Complete original46 body not preserved: " + row["path"])
    delta = read_json(packet / "CONTROLLER_DELTA.json")
    restored = (packet / "run_gate.py").read_text()
    for group in reversed(delta["groups"]):
        need(restored.count(group["after"]) == group["occurrences"],"Controller inverse occurrence differs")
        restored = restored.replace(group["after"],group["before"])
    need(restored.encode() == (packet / "prior/accepted46_qfour_qonetwo/run_gate.py").read_bytes(),
         "Exact accepted46 whole-controller inverse differs")
    workflow_delta = read_json(packet / "WORKFLOW_DELTA.json")
    old_workflow = (packet / "WORKFLOW.yml").read_text()
    for group in reversed(workflow_delta["groups"]):
        need(old_workflow.count(group["after"]) == group["occurrences"],"Workflow inverse occurrence differs")
        old_workflow = old_workflow.replace(group["after"],group["before"])
    need(old_workflow.encode() == (packet / "prior/accepted46_qfour_qonetwo/WORKFLOW.yml").read_bytes(),
         "Exact successful baseline workflow inverse differs")
    twelve = read_json(packet / "current_sources/Twelve/INPUT_BINDINGS.json")
    fourteen = read_json(packet / "current_sources/Fourteen/INPUT_BINDINGS.json")
    old_manifest = read_json(packet / "prior/accepted46_qfour_qonetwo/accepted_imports.json")
    resolution = read_json(packet / "CURRENT48_DEPENDENCY_RESOLUTION.json")
    rows = read_json(packet / "QFOUR_QONETWO_REUSE_RECORDS.json")["records"]
    tp,fp = twelve["pending_dependencies"],fourteen["pending_dependencies"]
    need(twelve["inputs"] == fourteen["inputs"] == old_manifest["imports"]
         and twelve["providers"] == fourteen["providers"] == old_manifest["providers"]
         and twelve["accepted_input_count"] == fourteen["accepted_input_count"] == 46
         and len(tp) == 2 and len(fp) == 3 and fp[:2] == tp
         and all(r["native_acceptance"] is None and r["object"] is None and r["trace"] is None
                 and r["canonical_replay_key"] is None for r in fp)
         and resolution["twelve_historical_pending_dependencies"] == tp
         and resolution["fourteen_historical_pending_dependencies"] == fp
         and [x["module"] for x in tp] == [x["module"] for x in rows]
         and len(resolution["accepted_resolution"]) == 2
         and all(x["historical_descriptor"] == tp[i] and x["current_record"] == rows[i]
                 and x["admission"]["sha256"] == "9ea7236d27549287f5873e2d74edbf87b597c5370341135314fc2815a0eb3d16"
                 and tp[i]["source"]["sha256"] == rows[i]["source"]["sha256"]
                 and tp[i]["audit"]["sha256"] == rows[i]["original_acceptance"]["audit"]["sha256"]
                 for i,x in enumerate(resolution["accepted_resolution"]))
         and resolution["selected_new_dependency"]["historical_descriptor"] == fp[2]
         and fp[2]["module"] == targets[0]["module"]
         and fp[2]["source"]["sha256"] == targets[0]["source_sha256"]
         and fp[2]["audit"]["sha256"] == targets[0]["audit_sha256"]
         and resolution["selected_new_dependency"]["current_source_review"] == EXACT_SOURCE_AUTHORITIES[targets[0]["module"]]
         and resolution["selected_new_dependency"]["native_acceptance"] is None
         and resolution["selected_new_dependency"]["object"] is None
         and resolution["selected_order"] == [t["module"] for t in targets]
         and (resolution["accepted_input_count"],resolution["new_modules"],resolution["new_endpoints"],
              resolution["native_stages"]) == (48,2,2,6)
         and resolution["old_native_processes"] == 0 and resolution["current_native_acceptance"] is None
         and resolution["historical_source_metadata_mutated"] is False
         and resolution["no_projection_only_admission"] is True,
         "Historical pending statuses, original46 rows or genuine current dependency resolution differ")
    current_graph = read_json(packet / "EXACT_SOURCE_CLOSURE.json")["graph"]
    need(read_json(packet / "current_sources/Fourteen/EXACT_SOURCE_CLOSURE.json")["graph"] == current_graph
         and read_json(packet / "current_sources/Twelve/EXACT_SOURCE_CLOSURE.json")["graph"] ==
             {n:ds for n,ds in current_graph.items() if n != targets[1]["module"]},
         "Frozen source closure and operative accepted48 target graph differ")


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
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json",
        "runtime_manifest.json","EXACT_SOURCE_CLOSURE.json","ACCEPTED46_HANDOFF.json",
        "BASELINE_CONTRACT.json","BASELINE_PRESERVATION.json","ENDPOINTS.json",
        "CONTROL_REVIEW_REQUIREMENTS.json","INDEPENDENT_CONTROL_REVIEW.json",
        "TWENTY_NINETEEN_REUSE_RECORDS.json","TARGET_DEPENDENCY_RESOLUTION.json","ADMISSION_RESOLUTION.json",
        "RETRY1_BASELINE_CONTRACT.json","RETRY1_BASELINE_PRESERVATION.json","CURRENT_REPAIR_RESOLUTION.json",
        "prior/failed_original46/gate_pins.json","prior/failed_original46/INDEPENDENT_CONTROL_REVIEW.json",
        "failed_original46/ORIGINAL_FAILURE_RECEIPT.json","failed_original46/ORIGINAL_JOB_LOG.txt",
        "original44/gate_pins.json","original44/run_gate.py","original44/INDEPENDENT_CONTROL_REVIEW.json",
        "admission20_19/ROOT_NATIVE_ACCEPTANCE.json","admitted20_19/run.json",
        "source_qone/prior/qfour/INPUT_BINDINGS.json","source_qone/prior/qfour/EXACT_SOURCE_CLOSURE.json",
        "source_qone/INPUT_BINDINGS.json","source_qone/EXACT_SOURCE_CLOSURE.json"}
    required.update({"ACCEPTED48_HANDOFF.json","BASELINE48_CONTRACT.json","BASELINE48_PRESERVATION.json",
        "QFOUR_QONETWO_REUSE_RECORDS.json","CURRENT48_DEPENDENCY_RESOLUTION.json",
        "admission_qfour_qonetwo/ROOT_NATIVE_ACCEPTANCE.json","admitted_qfour_qonetwo/run.json",
        "admitted_qfour_qonetwo/intake.json","admitted_qfour_qonetwo/export-manifest.json",
        "prior/accepted46_qfour_qonetwo/gate_pins.json","prior/accepted46_qfour_qonetwo/run_gate.py",
        "prior/accepted46_qfour_qonetwo/INDEPENDENT_CONTROL_REVIEW.json",
        "CONTROLLER_DELTA.json","WORKFLOW_DELTA.json"})
    original_pins_path = packet / "original44/gate_pins.json"
    need(regular(original_pins_path) and digest(original_pins_path) ==
             "ffacd95b54d918bcf645cc40c792fe7225173dd00aee224f119e00bfba609430",
         "Exact original44 pins absent")
    required.update("original44/" + name for name in read_json(original_pins_path)["files"])
    for authority in EXACT_SOURCE_AUTHORITIES.values():
        required.update((authority["file"],authority["bindings_file"],authority["source_packet"]+"/SOURCE_MANIFEST.json"))
    need(required.issubset(files),"Missing complete frozen authority")
    frozen = {str(packet / "gate_pins.json"):digest(packet / "gate_pins.json")}
    for name,expected in files.items():
        path = packet / relative(name)
        need(isinstance(expected,str) and re.fullmatch("[0-9a-f]{64}",expected) is not None
             and regular(path) and digest(path) == expected,"Frozen payload differs: " + name)
        frozen[str(path)] = expected
    need(Path(__file__).resolve() == packet / "run_gate.py"
         and all(files[name] == value for name,value in EXACT_HELPERS.items()),
         "Original immutable runtime/restoration validators changed")
    review = read_json(packet / "INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {name:value for name,value in files.items() if name != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_EIGHT17_TWELVE_FOURTEEN48_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {name:files[name] for name in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED48_HANDOFF.json"],
         "Complete current independent control/input approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
                                   "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
                                "expected_import_count":48},
         "Exact operative review/closure descriptors differ")
    claim = read_json(packet / "ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64
         and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == 1
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == 1
         and claim["fence"] == pins["native_task_fence"]
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"] - claim["updatedAt"] == 900000,
         "Exact owned current task/fence issuance differs")
    helper,restore = load_helper(packet,"runtime_helpers"),load_helper(packet,"restore_imports")
    need((helper.MEMORY_BYTES,helper.WALL_SECONDS,helper.STACK_BYTES) ==
         (LIMITS["memory_bytes"],LIMITS["wall_seconds"],LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"],t["source_sha256"],t["audit_sha256"]) for t in targets] == list(EXACT_TARGETS)
         and len(targets) == 2 and pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Exact ordered Twelve/Fourteen target or genuine review bindings differ")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 2 and len({r["endpoint"] for r in endpoints}) == 2
         and [(r["module"],r["endpoint"]) for r in endpoints] == list(EXACT_ENDPOINTS.items()),
         "Two complete original17/14 endpoints required")
    for target,endpoint in zip(targets,endpoints):
        name = target["module"]
        need(target["endpoints"] == [EXACT_ENDPOINTS[name]]
             and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_ENDPOINTS[name]}
             and target["audit_imports"] == [name],
             "Exact one-endpoint target mapping changed")
        for role in ("source","audit"):
            path = packet / relative(target[role+"_file"])
            need(target[role+"_file"] in files and files[target[role+"_file"]] == target[role+"_sha256"]
                 and path.stat().st_size == target[role+"_bytes"]
                 and helper.imports(path.read_text()) == target[role+"_imports"],
                 "Current source/audit/import identity differs: " + name)
        source_text = (packet / target["source_file"]).read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        short = target["endpoints"][0].rsplit(".",1)[1]
        marker = "theorem " + short
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Ambiguous complete source theorem or literal imported audit")
        source_type = source_text.split(marker,1)[1].split(" := by",1)[0]
        audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
        full_declaration = marker + source_type
        need(re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source_text) == [short]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == target["endpoints"],
             "Exact source/imported axiom-print target differs")
        authority = EXACT_SOURCE_AUTHORITIES[name]
        review_path = packet / relative(authority["file"])
        source_review = read_json(review_path)
        need(files[authority["file"]] == authority["sha256"]
             and review_path.stat().st_size == authority["bytes"]
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["source"]["sha256"] == target["source_sha256"]
             and source_review["source"]["bytes"] == target["source_bytes"]
             and source_review["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == target["audit_bytes"]
             and source_review["module"] == name and source_review["endpoint"] == target["endpoints"][0]
             and source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and files[authority["bindings_file"]] == authority["bindings_sha256"]
             and (packet / authority["bindings_file"]).stat().st_size == authority["bindings_bytes"],
             "Genuine exact source review or complete companion missing")
        fields = authority["actual_schema_fields"]
        reviewed_declaration = ("theorem " + source_review["endpoint"].rsplit(".",1)[1]
                                + source_review_field(source_review,fields["source_type"]))
        need(source_review_field(source_review,fields["source_type"]) == source_type
             and source_review_field(source_review,fields["literal_audit_type"]) == audit_type
             and reviewed_declaration == full_declaration
             and source_review_field(source_review,fields["public_telescope"]) == endpoint["public_telescope"]
             and source_review_field(source_review,fields["original_binders"]) == 17
             and source_review_field(source_review,fields["original_premises"]) == 14
             and source_review_field(source_review,fields["conclusion_implications"]) == 5,
             "Actual genuine review schema or exact original17/14/five type differs")
        need(endpoint["literal_type"] == source_type
             and endpoint["literal_type_sha256"] == hashlib.sha256(source_type.encode()).hexdigest()
             and endpoint["full_declaration"] == full_declaration
             and endpoint["audit_literal_type"] == audit_type
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_type.encode()).hexdigest()
             and source_type.startswith(endpoint["public_telescope"])
             and audit_type.startswith(endpoint["public_telescope"])
             and len(re.findall(r"\([A-Za-z][A-Za-z0-9_]* :",endpoint["public_telescope"])) == 17
             and len(re.findall(r"\(h[A-Za-z0-9_]* :",endpoint["public_telescope"])) == 14
             and (endpoint["original_binders"],endpoint["original_premises"],endpoint["conclusion_implications"]) ==
                 (17,14,5)
             and endpoint["tuple_coordinates"] == EXACT_TUPLE_COORDINATES[name],
             "Literal source/audit expansion or original binder/premise scope differs")
        source_packet = relative(authority["source_packet"])
        source_manifest = read_json(packet / source_packet / "SOURCE_MANIFEST.json")
        if authority["source_manifest_schema"] == "path-record-list":
            need(isinstance(source_manifest["files"],list),"Expected original QFour path-record list")
            source_specs = source_manifest["files"]
        elif authority["source_manifest_schema"] == "path-keyed-map":
            need(isinstance(source_manifest["files"],dict),"Expected original QOneTwo path-keyed map")
            source_specs = []
            for source_name,source_spec in source_manifest["files"].items():
                need(isinstance(source_spec,dict) and "path" not in source_spec,
                     "Unexpected source-manifest alias")
                source_specs.append({**source_spec,"path":source_name})
        else:
            raise RuntimeError("Unexpected source-manifest schema")
        for spec in source_specs:
            rel = source_packet / relative(spec["path"])
            path = packet / rel
            need(spec["mode"] == "100644" and regular(path)
                 and digest(path) == spec["sha256"] == files[rel.as_posix()]
                 and path.stat().st_size == spec["bytes"],
                 "Complete reviewed source body differs: " + rel.as_posix())
        need((packet / target["source_file"]).read_bytes() ==
                 (packet / source_packet / "draft" / (name.rsplit(".",1)[1]+".lean.txt")).read_bytes()
             and (packet / target["audit_file"]).read_bytes() ==
                 (packet / source_packet / "draft/FullTypeAudit.lean.txt").read_bytes()
             and read_json(packet / source_packet / "PUBLIC_TYPES.json")["literal_type"] == source_type
             and read_json(packet / source_packet / "PUBLIC_TYPES.json")["full_literal_type"] == audit_type,
             "Selected exact reviewed source/audit bodies changed")
    twelve_public = read_json(packet / "current_sources/Twelve/PUBLIC_TYPES.json")
    fourteen_public = read_json(packet / "current_sources/Fourteen/PUBLIC_TYPES.json")
    need(endpoints[0]["public_telescope"] == endpoints[1]["public_telescope"]
         and endpoints[0]["literal_support"] == endpoints[1]["literal_support"] == twelve_public["literal_rows"]
         and len(endpoints[0]["literal_support"]) == 12
         and twelve_public["retained_full_QOneTwo_and_prior_conclusions"] is True
         and twelve_public["new_bounds"] == ["U10 <= U11 + 9","U11 <= U10 + 1"]
         and fourteen_public["retained_Twelve_conclusion_exact"] is True
         and fourteen_public["retained_support_count"] == 12 and fourteen_public["tuple_deletions"] == 0
         and fourteen_public["new_conditional_antecedent"] == "columnSum d L 10 = 14"
         and fourteen_public["new_public_width_or_witness_premises"] == twelve_public["new_public_width_or_witness_premises"] == 0,
         "Original full17/14/five Twelve result or conditional SAME plateau changed")
    validate_twelve_fourteen_boundary(packet,pins,files,targets)
    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)
    available = set(modules)
    for target in targets:
        need(target["module"] not in available and set(target["source_imports"]).issubset(available),
             "A target imports an unavailable or later uncompiled module")
        available.add(target["module"])
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and {t["module"]:t["source_imports"] for t in targets} == handoff["target_graph"],
         "Current runtime or exact ordered source dependency graph differs")
    return helper,restore,targets,handoff,manifest,modules,graph,frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 48, "Forty-eight original inputs were not restored")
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
                      accepted_qfour_count=1, accepted_qonetwo_count=1,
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
        record["acceptance_scope"] = "Only the ordered Twelve and Fourteen full original17/14 targets with five existing branch implications. Exactly48 accepted inputs, including the original admitted QFour/QOneTwo objects, remain unchanged. Completed earlier new-target objects and all stage receipts remain preserved on a later failure. No old proof/model reexecution, canonical ledger/key or main publication."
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
