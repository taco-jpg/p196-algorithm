#!/usr/bin/env python3
"""Eight16 statement-preserving memory repair, then two unchanged consumers; forty-three accepted inputs restored without execution."""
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
SCHEMA = "p196-r64-eight16-symbolic-chain-native-v1"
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
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen", "32988c637715427f4678246664e9926d2f79e071182f40d17c7a0486efe6316c", "f45a20d91219c17b5bbae18bd86ba79c83658bae42d7ae0683a960156a9819aa"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh", "65ea30615befcd68b925d7066a4c5a23183e6ba1b7a5ab949e52bd278d83f78d", "b7b4baf2e6026cf0e827464c6060f4fe5d267770c9682490824eb3e3b91cbd19"),
    ("P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport", "bf8a975d336b579b299c1100c094e31b192bfd3cdd6b5652d67a07e57354956a", "d4ea0a101ead78f979624f6525674d25376540115c8ecae8b503aaf132727db4"),
)
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen.actual196_0001000_ten_eight_four_nine_sixteen","P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh.actual196_0001000_ten_eight_four_nine_sixteen_eleventh","P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport.actual196_0001000_ten_eight_four_nine_sixteen_eighty_five"}
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteen":{"file":"source_reviews/OuterElevenTenEightFourNineSixteen.json","bytes":37627,"sha256":"3494ec4d4a3b0508527cb21973c21f131ce7283f6ef20d9c27824589dcb81e45","review_commit":"6ccb26a20b552a1a83f6b612d95543e7625fffe9","candidate_commit":"54a57cea712ce712974982d01094af3a2ae992a7"},"P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineSixteenEleventh":{"file":"source_reviews/OuterElevenTenEightFourNineSixteenEleventh.json","bytes":47513,"sha256":"4d45592c8d148239a28b83576a9d0638f8854714819cc1424204a755cef9b261","review_commit":"564ce47c60fb6ebe53197ae2fc37748e72d59fea","candidate_commit":"aaa4b38b2f935675e8066b9e76fb43430039e86f"},"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSixteenEightyFiveSupport":{"file":"source_reviews/OuterElevenTenEightSixteenEightyFiveSupport.json","bytes":26807,"sha256":"4d67022103bb3411deca6ea6fb0c5ce2d88ba49739b299d4066e59f880ef24a4","review_commit":"6453e8cff7362247225f979fd1f959e94e892ab4","candidate_commit":"a1ff53e139ce1f2d531b0a01b7987a4c89d3e651"}}

EXACT_TEN_HISTORY = "P196.Direct196Nongrowth.TenFifthSamePredecessors"
EXACT_ADDITIONAL2 = (
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
)
EXACT_MEMORY_REPAIR_AUTHORITY = json.loads("{\"schema\":1,\"candidate_commit\":\"ab721a7cc984336f20aeae8df1e19a50792a5a15\",\"candidate_tree\":\"1cb8dab99361e86ae6cfddb83692398b2878d758\",\"packet_tree\":\"ffc279e28186a89c3f41975f1e42665c06f5d0f7\",\"review_commit\":\"c1869e2321e010612e61bec9e3ce910e5701ec86\",\"review_file\":\"repair_review/INDEPENDENT_SOURCE_REVIEW.json\",\"review_bytes\":20089,\"review_sha256\":\"1e8be21d943455702cd28afb8ecad4d2a91c190a7a38a8181bed6bcc488c4b42\",\"review_git_blob_sha1\":\"96f6106ad8fbd33bc407aff667cdf3997d27a9a8\",\"bindings_file\":\"repair_review/INDEPENDENT_BINDINGS.json\",\"bindings_sha256\":\"6de5a66bf3b9e0600889202ce2f5707afc616dad3160d927fb05caf5aa41133e\",\"checker_file\":\"repair_review/INDEPENDENT_DATA_CHECKER.js\",\"checker_sha256\":\"b346a9f3734c9f5b8a32e7a7431ee6e51ede90e4522b701337eb05071825fee0\",\"source\":{\"path\":\"research/checkpoints/f86-eight16-memory-repair2-source-20261225/draft/OuterElevenTenEightFourNineSixteen.lean.txt\",\"file\":\"draft/OuterElevenTenEightFourNineSixteen.lean.txt\",\"bytes\":41909,\"sha256\":\"32988c637715427f4678246664e9926d2f79e071182f40d17c7a0486efe6316c\",\"git_blob_sha1\":\"2dcbd408cf45080037260567dc23b6335e3ba73d\",\"mode\":\"100644\"},\"audit\":{\"path\":\"research/checkpoints/f86-eight16-memory-repair2-source-20261225/draft/FullTypeAudit.lean.txt\",\"file\":\"draft/FullTypeAudit.lean.txt\",\"bytes\":3341,\"sha256\":\"f45a20d91219c17b5bbae18bd86ba79c83658bae42d7ae0683a960156a9819aa\",\"git_blob_sha1\":\"2f31e95dd716d7a81f80532b6952539e9f16fb9b\",\"mode\":\"100644\"},\"original_source_candidate\":\"54a57cea712ce712974982d01094af3a2ae992a7\",\"original_source_review\":\"6ccb26a20b552a1a83f6b612d95543e7625fffe9\",\"previous_reviewed_repair\":\"a6462e4176becbb2eacccaf0103ff173dc3feccf\",\"previous_genuine_review\":\"fb58ec2d1ded892b35933f60f930ba16a4393271\",\"current_source_status\":\"PASS_UNCOMPILED\",\"no_prior_native_acceptance\":true}")
TASK = "p196-r64-eight16-symbolic-chain-native-43-3-3"
BRANCH = "research/f86-eight16-symbolic-chain-retry1-native-20261225"
SCOPE = {'accepted_inputs': 43, 'new_modules': 3, 'new_endpoints': 3, 'native_stages': 9}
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
    """Reuse the accepted42 metadata validator and authenticate the original accepted Eight49 product."""
    prior = packet / "original42"
    prior_pins = read_json(prior / "gate_pins.json")
    need(digest(prior / "run_gate.py") ==
         "d1f02e8abc26d3a45454728e4aef2ae9cfa835f434bc6b292ff1a30ae78b9a00"
         and digest(prior / "gate_pins.json") ==
         "5b149babed2ee60d0b87aff82aece6c0a7490d4930f42626f08aa0c6e4d89493"
         and prior_pins["schema"] == "p196-r64-eight-ninth-compatibility-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] ==
             {"accepted_inputs": 42, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
         and prior_pins["runtime"] == pins["runtime"] and prior_pins["limits"] == LIMITS
         and all(pins["files"].get("original42/" + name) == value
                 for name, value in prior_pins["files"].items()),
         "Exact accepted42 validator, original pins or runtime boundary differs")
    original = load_helper(prior, "run_gate")
    old_handoff, old_manifest, old_modules, old_graph = (
        original.validate_original_authority(prior, prior_pins, helper, restore))
    # Only immutable metadata functions are called: no main, provider resolver or native stage.
    # Current extension is the genuine accepted Eight49 product, not the historical Eight42 product.
    origin = packet / "accepted_eight49"
    outcome = read_json(origin / "OUTCOME.json")
    run = read_json(origin / "run.json")
    exported = read_json(origin / "export_manifest.json")
    original_pins = read_json(origin / "gate_pins.json")
    control = read_json(origin / "INDEPENDENT_CONTROL_REVIEW.json")
    custody = read_json(origin / "INDEPENDENT_ACTUAL_REVIEW.json")
    handoff = read_json(packet / "ACCEPTED43_HANDOFF.json")
    resolution = read_json(packet / "SOURCE_ADMISSION_RESOLUTION.json")
    manifest = read_json(packet / "accepted_imports.json")
    source_manifest = read_json(packet / "eight18_source/ACCEPTED_INPUTS43.json")
    source_admission = read_json(packet / "eight18_source/ADMISSION_BINDING.json")
    expected_authorities = {'FullTypeAudit.lean': 'f956eb5278430cd5e40943ce81867596d200cda689c0bce9311ca3cc453113d6', 'INDEPENDENT_ACTUAL_REVIEW.json': '3a80a6e41efaabf5eb6d9800b1debeae9599902088fe9d153a3a4065ec283a19', 'INDEPENDENT_CONTROL_REVIEW.json': '5e2b39dc251e53ee6469d56b060745150b91ad3d03a25c9e0e7f9d87dc42dab2', 'OUTCOME.json': 'f9b4a2b70f2cbfb57c22a6ef669b13a4cce111ba8fb2ff46ad917455425240a2', 'OuterElevenTenEightFourNineNext.compile.log': '63013dba9450a755841019ee500c281040fffee5eb875897cf7e6d65618859b5', 'OuterElevenTenEightFourNineNext.imported_audit.log': '03b4304295b3c41bf25b8c5861159c92f54de4cc78331b01b0229d9e52d7dc89', 'OuterElevenTenEightFourNineNext.lean': '3958670674a0c3f9eaa7baebaed5c886ff5e1d3f4843d21acdee75f3c739021c', 'OuterElevenTenEightFourNineNext.official_replay.log': 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855', 'export_manifest.json': '21aa832acd685ae22f9097d6bb491b4a62055cb648d3bfe9ce87cf64495326c6', 'gate_pins.json': '592a5189d6125dc90641268dd5c753651a7b9b4497a2744560afc7a4f9145386', 'intake.json': '0eb7963a492b0e04c47c44e71ca7ec5a2fadfb3f93b10425622f96a9fcdaefd2', 'run.json': '9ea64204a2af912fb83cf20cfc397a24399eb1558f29d9a23b1a33a89538a98c'}
    need(all(digest(origin / name) == value for name, value in expected_authorities.items()),
         "Genuine accepted49 original authority body differs")
    name = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"
    endpoint = name + ".actual196_0001000_ten_eight_four_nine_next"
    evidence_commit = "d7493b9d9a69416f562034db819e02e266ce8e36"
    evidence_root = "research/checkpoints/f86-eight-four-nine-next-native-20261225/actual_51867739175_1"
    prefix = "r64-eight-four-nine-next-native"
    old_by_name = {r["module"]: r for r in old_manifest["imports"]}
    all_by_name = {r["module"]: r for r in manifest["imports"]}
    need(len(old_by_name) == 42 and len(all_by_name) == len(manifest["imports"]) == 43
         and manifest["imports"][:-1] == old_manifest["imports"]
         and set(all_by_name) - set(old_by_name) == {name},
         "Original42 ordered identities changed or wrong accepted addition selected")
    need(digest(packet / "eight18_source/ACCEPTED_INPUTS43.json") ==
             "ae17b59b597f33fd3b6c8612dad93eceafd4cd0746c62a0aa5f39b0f8df00df1"
         and source_manifest["enabled"] is False
         and {k: v for k, v in manifest.items() if k not in ("enabled", "purpose")} ==
             {k: v for k, v in source_manifest.items() if k not in ("enabled", "purpose")}
         and manifest["schema"] == "p196-r71-global-accepted-provider-manifest-v1"
         and manifest["enabled"] is True and manifest["accepted_roots"] == [name]
         and manifest["providers"] == old_manifest["providers"]
         and manifest["pending_roots"] == manifest["pending_producers"] == manifest["context_conflicts"] == [],
         "Accepted43 source projection, resolver schema or original providers differ")
    changes = {"enabled", "purpose", "accepted_roots", "imports", "authority", "eight49_extension_authority"}
    need({k: v for k, v in manifest.items() if k not in changes} ==
         {k: v for k, v in old_manifest.items() if k not in changes}
         and manifest["authority"] == {**old_manifest["authority"],
             "historical42_authority_unchanged": True, "current_extension": "eight49_extension_authority",
             "source_only_no_controller_claim": True}
         and manifest["eight49_extension_authority"]["commit"] == evidence_commit
         and manifest["eight49_extension_authority"]["original42_manifest"]["sha256"] ==
             digest(prior / "accepted_imports.json"),
         "Original42 authority or historical source-only qualification changed")
    row = all_by_name[name]
    authority = row["original_acceptance"]
    need(row == read_json(origin / "NEW_REUSE_RECORD.json") == source_admission["row"]
         and source_admission["schema"] == 1
         and source_admission["status"] == "READ_ONLY_ORIGINAL_ACCEPTED49_BINDING"
         and source_admission["new_component_execution"] == 0
         and source_admission["root_checked_original"] == evidence_commit,
         "Exact source-reviewed accepted49 row differs")
    need(handoff["schema"] == 1 and handoff["status"] == "GENUINE_ACCEPTED_INPUT_SOURCE_PROJECTION_ONLY"
         and handoff["accepted_parent"] == evidence_commit
         and (handoff["old_inputs"], handoff["newly_reused_inputs"], handoff["total_accepted_inputs"]) == (42, 1, 43)
         and handoff["all42_original_records_unchanged"] is True
         and handoff["all_old_provider_entries_unchanged"] is True
         and handoff["new_input_module"] == name
         and handoff["original42_manifest"]["sha256"] == digest(prior / "accepted_imports.json")
         and handoff["current43_manifest"]["sha256"] == digest(packet / "accepted_imports.json")
         and handoff["original_archive_acquisitions_by_current_author"] ==
             handoff["new_native_processes"] == handoff["old_native_reexecutions"] == 0
         and handoff["all43_physical_restoration_performed"] is False
         and handoff["new_source_acceptance"] is None,
         "Actual accepted-input handoff or no-execution boundary differs")
    original_run = outcome["original"]
    need(outcome["schema"] == 1 and outcome["status"] == "ACCEPTED_EXACT_ONE_ENDPOINT"
         and original_run["run_id"] == 51867739175 and original_run["job_id"] == 160357323025
         and original_run["run_attempt"] == 1 and original_run["artifact_id"] == 17879633651
         and original_run["workflow_id"] == 468581359 and original_run["event"] == "push"
         and original_run["head_sha"] == "9fbf5f04d5240de544b3b0cfd13bf0cfc69050bd"
         and original_run["head_branch"] == "research/f86-eight-four-nine-next-retry1-native-20261225"
         and original_run["root_original_artifact_acquisitions"] == original_run["root_original_log_acquisitions"] == 1
         and original_run["verifier_original_acquisitions"] == 0
         and outcome["scope"] == prior_pins["new_scope"] and outcome["endpoint"] == endpoint
         and outcome["native_reexecutions_by_verifier"] == outcome["old_native_reexecutions_by_verifier"] ==
             outcome["canonical_key_updates"] == outcome["main_or_ref_mutations"] == 0
         and authority["cohort"] == "ROOT64_ORIGINAL_EIGHT49"
         and authority["original_evidence_commit"] == evidence_commit
         and authority["original_evidence_root"] == evidence_root and authority["original"] == original_run,
         "Original accepted49 outcome, scope or custody qualification differs")
    need(custody["schema"] == 1 and custody["status"] == "PASS_INDEPENDENT_ORIGINAL_EIGHT49_CUSTODY"
         and custody["scope"] == outcome["scope"] and custody["original_run"] == original_run
         and custody["check_count"] == 19822 and custody["all_checks_passed"] is True
         and custody["blocking_findings"] == []
         and original_pins["schema"] == "p196-r64-eight-four-nine-next-native-v1"
         and original_pins["enabled"] is True and original_pins["new_scope"] == outcome["scope"]
         and original_pins["runtime"] == pins["runtime"] and original_pins["limits"] == LIMITS
         and original_pins["closure"] == {"file": "accepted_imports.json",
             "sha256": digest(prior / "accepted_imports.json"), "expected_import_count": 42}
         and control["schema"] == 1
         and control["status"] == "PASS_EIGHT_FOUR_NINE_NEXT42_SOURCE_CONTROL_REVIEW_INACTIVE"
         and control["approved_scope"] == outcome["scope"] and control["approved_limits"] == LIMITS
         and control["approved_code_sha256"] == {n: original_pins["files"][n] for n in CODE}
         and control["approved_immutable_input_sha256"] ==
             {n: v for n, v in original_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and original_pins["control_review"] == {"file": "INDEPENDENT_CONTROL_REVIEW.json",
             "sha256": digest(origin / "INDEPENDENT_CONTROL_REVIEW.json")},
         "Genuine accepted49 independent custody/control authority differs")
    need(run["schema"] == "p196-r64-eight-four-nine-next-native-v1-receipt"
         and run["status"] == "passed" and run["source_commit"] == original_run["head_sha"]
         and run["pins_sha256"] == digest(origin / "gate_pins.json")
         and run["scope"] == outcome["scope"] and run["accepted_import_count"] == 42
         and run["native_processes_started"] == run["native_launch_attempts"] == 3
         and run["old_source_compilations"] == run["old_replays"] ==
             run["canonical_key_updates"] == run["version_probes"] == 0
         and run["canonical_activation"] is False
         and run["original_compiler_binary_sha256"] is None and run["original_full_std_inventory"] is None
         and run["original_unknown_runtime_fields_preserved"] is True
         and run["runtime"] == original_pins["runtime"] == pins["runtime"]
         and run["runtime_inventory_before_native"]["status"] == "passed"
         and run["runtime_inventory_before_native"]["manifest_sha256"] == RUNTIME_SHA
         and len(run["targets"]) == 1 and len(run["stages"]) == 3
         and [(r["module"], r["stage"]) for r in run["stages"]] ==
             [(name, stage) for stage in ("compile", "official_replay", "imported_audit")],
         "Original complete three-stage receipt differs")
    expected_snapshot = {helper.module_path(n, ".olean").as_posix(): r["object"]["sha256"]
                         for n, r in old_by_name.items()}
    need(run["accepted_import_snapshot"] == expected_snapshot
         and run["source_graph"] == {**old_graph, name: row["imports"]}
         and run["original_acceptance_authority"] == old_manifest["authority"]
         and run["intake_sha256"] == digest(origin / "intake.json"),
         "Original accepted42 boundary, source graph or intake receipt differs")
    actual = run["targets"][0]
    need(actual == authority["original_target"] == handoff["original_target_record"]
         and actual["status"] == "passed" and actual["module"] == name
         and actual["source_sha256"] == row["source"]["sha256"] == outcome["source"]["sha256"]
         and actual["audit_sha256"] == outcome["audit"]["sha256"]
         and actual["object_sha256"] == row["object"]["sha256"] == outcome["object"]["sha256"]
         and actual["trace_sha256"] is None and actual["canonical_replay_key"] is None
         and authority["trace_provider"] is None and authority["original_provider_replay_key"] is None
         and authority["original_canonical_replay_key"] is None and authority["original_trace_sha256"] is None
         and authority["new_ledger_membership"] is False
         and authority["original_source_mode"] is None and authority["original_object_mode"] == 420
         and outcome["original_trace_sha256"] is None and outcome["original_canonical_replay_key"] is None,
         "Original same-object identity, unknown source mode, null trace/key or ledger boundary differs")
    need(exported["schema"] == "p196-r64-eight-four-nine-next-evidence-export-v1"
         and exported["job_status"] == "success" and len(exported["members"]) == 840
         and exported["old_import_roots_exported"] is False and exported["provider_cache_exported"] is False
         and exported["runtime_binary_archive_exported"] is False
         and outcome["archive_members"] == 841 and outcome["manifest_payloads"] == 840
         and outcome["object"]["hosted_git_blob"] == outcome["object"]["git_blob_sha1"] ==
             "6edffc249ee3dcc08c22ceae32cd0acc81fff5e7"
         and outcome["object"]["raw_full_readback_status"] == "PASSED_COMPLETE_ORIGINAL_BYTES"
         and outcome["object"]["verifier_rehosting"] == 0,
         "Original archive/export or already-hosted raw-object authority differs")
    for role, directory, suffix in (("source", "lean", ".lean"), ("object", "objects", ".olean")):
        spec = row[role]
        meta = outcome[role]
        member = prefix + "/" + directory + "/" + helper.module_path(name, suffix).as_posix()
        need(spec == handoff["original_" + role]
             and spec == {"kind": "repository_file", "repository": "taco-jpg/p196-algorithm",
                          "commit": evidence_commit, "path": evidence_root + "/original/" + member,
                          "bytes": meta["bytes"], "sha256": meta["sha256"],
                          "git_blob": meta["git_blob_sha1"], "original_mode": None if role == "source" else 420}
             and exported["members"][member] == {"bytes": spec["bytes"], "sha256": spec["sha256"]},
             "Exact original repository-file source/object provider differs: " + role)
        if role == "object":
            need(exported["allowed_new_objects"] == [member] and outcome["object"]["path"] == spec["path"],
                 "Original raw-object publication or export selection differs")
    source_file = origin / "OuterElevenTenEightFourNineNext.lean"
    audit_file = origin / "FullTypeAudit.lean"
    need(digest(source_file) == outcome["source"]["sha256"]
         and source_file.stat().st_size == outcome["source"]["bytes"]
         and digest(audit_file) == outcome["audit"]["sha256"]
         and audit_file.stat().st_size == outcome["audit"]["bytes"]
         and helper.imports(source_file.read_text()) == row["imports"] == original_pins["targets"][0]["source_imports"]
         and helper.imports(audit_file.read_text()) == [name], "Original accepted49 source/audit identity differs")
    source_text, audit_text = source_file.read_text(), audit_file.read_text()
    marker = "theorem " + endpoint.rsplit(".", 1)[1]
    need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
         "Original accepted49 literal source/audit is ambiguous")
    literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
    audit_literal = audit_text.split("\nexample", 1)[1].split(" :=", 1)[0]
    need(literal == "\n" + audit_literal
         and literal == authority["literal_type"] == outcome["full_public_type"]
         and audit_literal == authority["audit_literal_type"] == outcome["full_literal_audit_type"]
         and (outcome["original_binders"], outcome["original_premises"]) == (17, 14),
         "Original full literal17/14 source/audit type or exact leading LF differs")
    expected_axioms = ["propext", "Classical.choice", "Quot.sound"]
    need(actual["endpoint_axioms"] == outcome["axioms"] == {endpoint: expected_axioms}
         and authority["original_stage_records"] == run["stages"] and len(outcome["stages"]) == 3,
         "Original accepted49 axioms or stage records differ")
    target = {"module": name, "endpoints": [endpoint], "audit_print_names": {endpoint: endpoint}}
    for stage, summary in zip(run["stages"], outcome["stages"]):
        log = origin / stage["log"]
        need(stage["status"] == "passed" and stage["returncode"] == 0
             and digest(log) == stage["log_sha256"]
             and exported["members"][prefix + "/evidence/" + stage["log"]] ==
                 {"bytes": log.stat().st_size, "sha256": digest(log)},
             "Original successful stage/log export binding differs")
        log_bytes = log.read_bytes()
        log_git = hashlib.sha1(b"blob " + str(len(log_bytes)).encode() + b"\0" + log_bytes).hexdigest()
        need(summary == {"stage": stage["stage"], "command": stage["command"],
             "returncode": stage["returncode"], "seconds": stage["seconds"],
             "log": {"member": prefix + "/evidence/" + stage["log"], "bytes": len(log_bytes),
                     "sha256": stage["log_sha256"], "git_blob_sha1": log_git},
             "whole42_and5151_postcheck": "passed"},
             "Actual outcome stage projection differs from the complete original stage")
        pc = stage["postcheck"]
        need(pc["status"] == "passed" and pc["accepted_import_count"] == pc["actual_link_count"] == 42
             and pc["failures"] == pc["mode_failures"] == []
             and pc["restored_objects"] == {"status": "passed", "count": 42}
             and pc["new_object_hashes"] == {helper.module_path(name, ".olean").as_posix(): row["object"]["sha256"]}
             and pc["runtime"]["status"] == "passed" and pc["runtime"]["manifest_sha256"] == RUNTIME_SHA
             and pc["runtime"]["actual_entries"] == 5151
             and pc["runtime"]["expected_records_sha256"] == pc["runtime"]["actual_records_sha256"] == RUNTIME_RECORD_SHA
             and pc["runtime"]["missing"] == pc["runtime"]["extra"] == pc["runtime"]["changed"] == [],
             "Original accepted49 stage changed old inputs, object or complete runtime")
        if stage["stage"] == "imported_audit":
            need(helper.parse_axioms(log.read_text(), target) == {endpoint: expected_axioms},
                 "Original full imported-audit output differs")
    need(run["latest_postcheck"] == run["stages"][-1]["postcheck"], "Original final postcheck differs")
    need(resolution["schema"] == 1 and resolution["status"] == "GENUINE_EIGHT49_ACCEPTED_INPUT_BOUND"
         and resolution["source_candidate_commit"] == "54a57cea712ce712974982d01094af3a2ae992a7"
         and resolution["source_review_commit"] == "6ccb26a20b552a1a83f6b612d95543e7625fffe9"
         and resolution["accepted_evidence_commit"] == evidence_commit
         and resolution["module"] == name and resolution["original_run"] == original_run
         and resolution["original_target"] == actual
         and resolution["historical_source_manifest_bytes_unchanged"] is True
         and resolution["current_accepted_inputs"] == 43 and resolution["pending_inputs"] == []
         and resolution["new_consumer_native_acceptance"] is None,
         "Genuine source/input admission resolution differs")
    modules = restore.validate_graph(manifest)
    graph = {n: r["imports"] for n, r in modules.items()}
    closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
    target_graph = {r["module"]: r["source_imports"] for r in pins["targets"]}
    full_graph = {**graph, **target_graph}
    expected_target_graph = {
        EXACT_TARGETS[0][0]: [name],
        EXACT_TARGETS[1][0]: [EXACT_TARGETS[0][0]],
        EXACT_TARGETS[2][0]: [EXACT_TARGETS[1][0]],
    }
    need(len(old_modules) == 42 and len(modules) == 43
         and graph == {**old_graph, name: row["imports"]} == closure["accepted_graph"]
         and closure["accepted_inputs"] == 43 and closure["new_modules"] == closure["endpoints"] == 3
         and closure["total_nodes"] == 46 and closure["project_edges"] == 82 and closure["standard_edges"] == 5
         and sum(helper.project(d) for ds in graph.values() for d in ds) == 79
         and sum(helper.project(d) for ds in full_graph.values() for d in ds) == 82
         and sum(d == "Std" for ds in full_graph.values() for d in ds) == 5
         and closure["graph"] == full_graph and closure["target_graph"] == target_graph
         and target_graph == expected_target_graph
         and closure["direct_imports"] == [name, EXACT_TARGETS[0][0], EXACT_TARGETS[1][0]]
         and closure["pending_dependency_modules"] == [EXACT_TARGETS[0][0], EXACT_TARGETS[1][0]]
         and closure["new_target_order"] == [t[0] for t in EXACT_TARGETS]
         and closure["accepted_input_promotions"] == [],
         "Exact43+3 dependency-ordered source closure differs")
    available = set(modules) | {"Std"}
    for target in pins["targets"]:
        need(target["module"] not in available and set(target["source_imports"]) <= available,
             "New target precedes an unverified dependency or repeats an accepted input")
        available.add(target["module"])
    reached, active = set(), set()
    def visit(n):
        if not helper.project(n):
            need(n == "Std", "Unexpected external import")
            return
        need(n in full_graph and n not in active, "Missing or cyclic project import")
        if n in reached:
            return
        active.add(n)
        for child in full_graph[n]:
            visit(child)
        active.remove(n)
        reached.add(n)
    for n, _, _ in EXACT_TARGETS:
        visit(n)
    need(reached == set(full_graph), "Unreachable extra source or accepted object selected")
    return {"original35": old_handoff["original35"], "target_graph": target_graph}, manifest, modules, graph



def validate_current_memory_repair(packet, pins, files, targets, endpoints):
    authority = read_json(packet / "CURRENT_REPAIR_SOURCE_AUTHORITY.json")
    need(authority == EXACT_MEMORY_REPAIR_AUTHORITY,
         "Current genuine memory-repair authority differs")
    target = targets[0]
    endpoint = endpoints[0]
    review_path = packet / authority["review_file"]
    review = read_json(review_path)
    need(digest(review_path) == authority["review_sha256"]
         and review_path.stat().st_size == authority["review_bytes"]
         and review["schema"] == 1 and review["status"] == "PASS_UNCOMPILED"
         and review["candidate"]["commit"] == authority["candidate_commit"]
         and review["source"]["sha256"] == target["source_sha256"]
         and review["source"]["bytes"] == target["source_bytes"] == 41909
         and review["audit"]["sha256"] == target["audit_sha256"]
         and review["audit"]["bytes"] == target["audit_bytes"] == 3341
         and review["module"] == target["module"]
         and review["endpoint"] == target["endpoints"][0]
         and review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
         and review["original_binders"] == 17 and review["original_premises"] == 14,
         "Current genuine repair source/audit/module/endpoint contract differs")
    binding = read_json(packet / "REPAIR_BODY_BINDINGS.json")
    rows = binding["files"]
    need(binding["schema"] == 1 and binding["candidate_commit"] == authority["candidate_commit"]
         and binding["candidate_tree"] == authority["candidate_tree"]
         and len(rows) == len({row["path"] for row in rows}) == 61
         and sum(row["bytes"] for row in rows) == 1482357
         and binding["whole_body_count"] == 61 and binding["whole_body_bytes"] == 1482357,
         "Current whole repair source packet census differs")
    for row in rows:
        name = "repair_source/" + relative(row["path"]).as_posix()
        path = packet / name
        raw = path.read_bytes()
        need(name in files and files[name] == row["sha256"] and row["mode"] == "100644"
             and len(raw) == row["bytes"] and digest(path) == row["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                 row["git_blob_sha1"], "Current complete repair packet body differs: " + name)
    current = (packet / target["source_file"]).read_text()
    original = (packet / "current_source/draft/OuterElevenTenEightFourNineSixteen.lean.txt").read_text()
    saved_original = (packet / "repair_source/prior/OriginalFailedSource.lean.txt").read_text()
    audit = (packet / target["audit_file"]).read_text()
    delta = read_json(packet / "repair_source/SOURCE_DELTA.json")
    contract = read_json(packet / "repair_source/EXACT_ENDPOINT_CONTRACT.json")
    need(current == (packet / "repair_source/draft/OuterElevenTenEightFourNineSixteen.lean.txt").read_text()
         and original == saved_original
         and audit == (packet / "repair_source/draft/FullTypeAudit.lean.txt").read_text()
         and audit == (packet / "current_source/draft/FullTypeAudit.lean.txt").read_text(),
         "Current repair source or unchanged literal audit differs")
    check_names = re.findall(r"(?m)^#check ([A-Za-z0-9_]+)$", current)
    need(check_names == delta["diagnostic_only_checks"] and len(check_names) == 43,
         "Declaration-only diagnostics differ")
    stripped = re.sub(r"(?m)^#check [A-Za-z0-9_]+\n\n", "", current)
    range_before = "      w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 := by omega\n"
    range_after = "      w = 14 ∨ w = 15 ∨ w = 16 ∨ w = 17 ∨ w = 18 := by\n    clear hu hs hr ha hv hb hx hc hq hallowed hnot\n    omega\n"
    need(delta["range_context_change"]["before"] == range_before
         and delta["range_context_change"]["after"] == range_after
         and stripped.count(range_after) == 1,
         "The exact local range-context change differs")
    stripped = stripped.replace(range_after, range_before)
    before = "  all_goals unfold SixteenTenthSupport\n  all_goals omega\n"
    after = ("  all_goals unfold SixteenTenthSupport\n"
             "  all_goals revert hallowed hnot\n  all_goals decide\n")
    need(stripped.count(after) == 1
         and delta["proof_change"]["before"] == before and delta["proof_change"]["after"] == after
         and stripped.replace(after, before) == original,
         "Repair changes more than the exact closed-case proof and declaration diagnostics")
    marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
    need(current.count(marker) == original.count(marker) == 1
         and audit.count("\nexample\n") == 1,
         "Current original endpoint or literal audit is ambiguous")
    current_type = current.split(marker, 1)[1].split(" := by", 1)[0]
    original_type = original.split(marker, 1)[1].split(" := by", 1)[0]
    audit_type = audit.split("\nexample", 1)[1].split(" :=", 1)[0]
    need(current_type == original_type == endpoint["literal_type"] ==
             contract["complete_source_type"]
         and audit_type == endpoint["audit_literal_type"] == contract["complete_literal_audit_type"]
         and hashlib.sha256(current_type.encode()).hexdigest() == endpoint["literal_type_sha256"]
         and hashlib.sha256(audit_type.encode()).hexdigest() == endpoint["audit_literal_type_sha256"]
         and contract["original_binders"] == 17 and contract["original_premises"] == 14
         and contract["branch_conditions_as_implications"] == 5
         and contract["prior_genuine_source_review"] ==
             "6ccb26a20b552a1a83f6b612d95543e7625fffe9",
         "Current statement-preserving17/14/five compatibility differs")
    old_closure = read_json(packet / "current_source/EXACT_SOURCE_CLOSURE.json")
    new_closure = read_json(packet / "repair_source/EXACT_SOURCE_CLOSURE.json")
    old_target = [row for row in old_closure["nodes"] if row["module"] == target["module"]]
    need(len(old_target) == 1, "Original closure target ambiguous")
    old_target[0]["source"] = delta["new_source_identity"]
    need(new_closure == old_closure
         and new_closure["accepted_inputs"] == 43 and new_closure["pending_inputs"] == 0
         and new_closure["source_nodes"] == 44 and new_closure["project_edges"] == 80
         and new_closure["standard_edges"] == 5,
         "Repair modifies original accepted source/object/authority closure")
    for row in new_closure["nodes"]:
        if row["module"] != target["module"]:
            path = relative(row["source_file"])
            need((packet / "repair_source" / path).read_bytes() ==
                 (packet / "current_source" / path).read_bytes(),
                 "An accepted source changed in the repair packet")
    need((packet / "repair_source/authority/ACCEPTED_INPUTS43.json").read_bytes() ==
         (packet / "current_source/authority/ACCEPTED_INPUTS43.json").read_bytes(),
         "Repair modifies the accepted43 provider descriptors")
    failure = read_json(packet / "prior/retry0_failure/ACTUAL_FAILURE.json")
    old_run = read_json(packet / "prior/retry0_failure/projected_original/r64-eight16-symbolic-chain-native/evidence/run.json")
    old_compile = (packet / "prior/retry0_failure/projected_original/r64-eight16-symbolic-chain-native/evidence/OuterElevenTenEightFourNineSixteen.compile.log").read_text()
    need(failure["original_run"] == 51926026278 and failure["original_job"] == 160544092268
         and failure["attempt"] == 1 and failure["new_objects"] == 0
         and failure["completed_new_targets"] == 0
         and old_run["source_commit"] == "bf15706b7c18f8eff0d598e93a9d576b4f10e718"
         and old_run["status"] == "failed" and old_run["targets"] == []
         and old_run["native_processes_started"] == 1 and len(old_run["stages"]) == 1
         and old_run["stages"][0]["module"] == target["module"]
         and old_run["stages"][0]["stage"] == "compile"
         and old_run["stages"][0]["returncode"] == 1
         and old_compile == "INTERNAL PANIC: out of memory\n",
         "Original sole failed first-stage evidence or absence of prior acceptance differs")
    need(pins["current_repair_source_authority"] == authority,
         "Operative current repair authority differs")
    return authority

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
        "WORKFLOW.yml", "ACTUAL_NATIVE_CLAIM.json", "accepted_imports.json", "runtime_manifest.json",
        "EXACT_SOURCE_CLOSURE.json", "ACCEPTED43_HANDOFF.json", "SOURCE_ADMISSION_RESOLUTION.json",
        "BASELINE_CONTRACT.json", "ENDPOINTS.json", "CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json", "original42/gate_pins.json", "original42/run_gate.py",
        'accepted_eight49/FullTypeAudit.lean',
        'accepted_eight49/INDEPENDENT_ACTUAL_REVIEW.json',
        'accepted_eight49/INDEPENDENT_CONTROL_REVIEW.json',
        'accepted_eight49/OUTCOME.json',
        'accepted_eight49/OuterElevenTenEightFourNineNext.compile.log',
        'accepted_eight49/OuterElevenTenEightFourNineNext.imported_audit.log',
        'accepted_eight49/OuterElevenTenEightFourNineNext.lean',
        'accepted_eight49/OuterElevenTenEightFourNineNext.official_replay.log',
        'accepted_eight49/export_manifest.json',
        'accepted_eight49/gate_pins.json',
        'accepted_eight49/intake.json',
        'accepted_eight49/run.json',
        'accepted_eight49/NEW_REUSE_RECORD.json',
        'accepted_eight49/accepted42.json',
        'eight18_source/ACCEPTED_INPUTS43.json',
        'eight18_source/ADMISSION_BINDING.json',
        'eight18_source/PUBLIC_TYPES.json',
        'eight18_source/EXACT_SOURCE_CLOSURE.json',
        'eight18_source_review/INDEPENDENT_SOURCE_REVIEW.json',
        'explicit_carry_source/ACCEPTED_INPUTS43.json',
        'explicit_carry_source/PROOF_DELTA.json',
        'explicit_carry_source/SOURCE_MANIFEST.json',
        'explicit_carry_source/draft/OuterElevenTenEightFourNineEighteen.lean.txt',
        'explicit_carry_source/draft/ImportedAudit.lean.txt',
        'explicit_carry_review/INDEPENDENT_SOURCE_REVIEW.json',
        'explicit_carry_review/INDEPENDENT_BINDINGS.json',
        'actual_51884678468_1/OUTCOME.json',
        'actual_51884678468_1/original/r64-eight18-native/evidence/OuterElevenTenEightFourNineEighteen.compile.log',
    }
    required.update(["current_source/SOURCE_MANIFEST.json","current_source/ENDPOINTS.json","current_source/PUBLIC_TYPES.json","current_source/EXACT_SOURCE_CLOSURE.json","current_source/authority/ACCEPTED_INPUTS43.json","current_source_review/INDEPENDENT_SOURCE_REVIEW.json","current_source_review/INDEPENDENT_BINDINGS.json","transport/proposal/CACHE_SOURCE_TRANSPORT_CONTRACT.json","transport/proposal/PROPOSED_PRESEED.py.txt","transport/review/INDEPENDENT_SOURCE_CACHE_REVIEW.json","transport/CACHE_PRESEED.py.txt","transport/CACHE_PRESEED_ADAPTATION.json"])
    required.update({
        "CHAIN_SOURCE_BINDINGS.json", "CHAIN_SOURCE_AUTHORITIES.json", "CHAIN_EXECUTION_CONTRACT.json",
        "chain_source/SOURCE_MANIFEST.json", "chain_source/PUBLIC_TYPES.json",
        "chain_source/EXACT_SOURCE_CLOSURE.json", "chain_source/authority/ACCEPTED_INPUTS43.json",
        "chain_source/prior87/PUBLIC_TYPES.json", "chain_source/prior87_review/INDEPENDENT_SOURCE_REVIEW.json",
        "chain_review85/INDEPENDENT_SOURCE_REVIEW.json",
        "object_cache_transport/PROPOSED_OBJECT_PRESEED.py.txt",
        "object_cache_transport/PROPOSED_SOURCE_THEN_OBJECT.py.txt",
        "object_cache_transport/CACHE_OBJECT_TRANSPORT_CONTRACT.json",
        "object_cache_transport_review/INDEPENDENT_OBJECT_CACHE_REVIEW.json",
        "object_cache_carrier/MANIFEST.json",
    })
    required.update({"CURRENT_REPAIR_SOURCE_AUTHORITY.json", "REPAIR_BODY_BINDINGS.json",
                     "repair_review/INDEPENDENT_SOURCE_REVIEW.json",
                     "repair_review/INDEPENDENT_BINDINGS.json",
                     "repair_review/INDEPENDENT_DATA_CHECKER.js",
                     "repair_source/SOURCE_DELTA.json", "repair_source/EXACT_ENDPOINT_CONTRACT.json"})
    required.update("object_cache_carrier/parts/object.part%03d.base64" % i for i in range(22))
    prior_pins_path = packet / "original42/gate_pins.json"
    need(regular(prior_pins_path) and digest(prior_pins_path) ==
         "5b149babed2ee60d0b87aff82aece6c0a7490d4930f42626f08aa0c6e4d89493",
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
         and review.get("status") == "PASS_EIGHT16_SYMBOLIC_CHAIN_RETRY1_43_SOURCE_CONTROL_REVIEW_INACTIVE"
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
         "Exact three reviewed source/audit pairs differ")
    endpoints = read_json(packet / "ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 3 and len({r["endpoint"] for r in endpoints}) == 3
         and [(r["module"], r["endpoint"]) for r in endpoints] == list(EXACT_ENDPOINTS.items()),
         "Three complete original endpoints differ")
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
         "Preserved original source review locators differ")
    # The original review is historical and is checked against its unchanged source.
    # The current repaired source is separately bound by validate_current_memory_repair below.
    for current_target, endpoint in zip(targets[:1], endpoints[:1]):
        target = dict(current_target)
        target["source_file"] = "current_source/draft/OuterElevenTenEightFourNineSixteen.lean.txt"
        target["source_sha256"] = "7e958092e5a53bf91066f0d70b22ebb2bc071ce8d5d9254b4549da758147889f"
        target["source_bytes"] = 40779
        authority = EXACT_SOURCE_AUTHORITIES[target["module"]]
        review_path = packet / authority["file"]
        source_review = read_json(review_path)
        current_review = packet / "current_source_review/INDEPENDENT_SOURCE_REVIEW.json"
        current_bindings = packet / "current_source_review/INDEPENDENT_BINDINGS.json"
        need(authority["sha256"] == files[authority["file"]]
             and review_path.stat().st_size == authority["bytes"]
             and current_review.read_bytes() == review_path.read_bytes()
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["source"]["sha256"] == target["source_sha256"]
             and source_review["source"]["bytes"] == (packet / target["source_file"]).stat().st_size
             and source_review["audit"]["sha256"] == target["audit_sha256"]
             and source_review["audit"]["bytes"] == (packet / target["audit_file"]).stat().st_size
             and source_review["module"] == target["module"]
             and source_review["endpoint"] == target["endpoints"][0]
             and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
             and source_review["original_binders"] == 17 and source_review["original_premises"] == 14
             and source_review["complete_source_scope"] ==
                 {"accepted_inputs": 43, "pending_inputs": 0, "new_modules": 1, "endpoints": 1,
                  "prospective_native_stages": 3, "original_binders": 17, "original_premises": 14,
                  "conclusion_branch_implications": 5}
             and source_review["static_verification"]["status"] == "PASS"
             and source_review["static_verification"]["check_count"] == 1268
             and source_review["static_verification"]["passed"] == 1268
             and source_review["static_verification"]["failed"] == 0
             and source_review["static_verification"]["whole_candidate_files"] == 74
             and source_review["static_verification"]["whole_candidate_bytes"] == 1810409
             and source_review["approval_limits"]["source_only"] is True
             and all(source_review["approval_limits"][k] is False for k in
                     ("current_module_compiled", "current_module_officially_replayed",
                      "current_full_type_audit_executed", "control_approval", "native_activation"))
             and source_review["approval_limits"]["mathematical_source_blockers_found"] == 0,
             "Genuine Eight16 complete source-review schema or scope differs")
        input_authority = source_review["input_authority"]
        need(input_authority["manifest"]["sha256"] ==
                 digest(packet / "current_source/authority/ACCEPTED_INPUTS43.json") ==
                 digest(packet / "eight18_source/ACCEPTED_INPUTS43.json") ==
                 "ae17b59b597f33fd3b6c8612dad93eceafd4cd0746c62a0aa5f39b0f8df00df1"
             and input_authority["exact_current_input_count"] == 43
             and input_authority["pending_input_count"] == 0
             and all(input_authority[k] is True for k in
                     ("original42_plus_accepted_Eight49", "all_original_authority_fields_preserved",
                      "original_null_trace_and_key_fields_preserved", "unknown_original_source_modes_preserved"))
             and input_authority["new_old_object_revalidation_claimed"] is False
             and input_authority["accepted49_custody"]["commit"] ==
                 "d7493b9d9a69416f562034db819e02e266ce8e36",
             "Exact43 original input authority differs")
        need(current_bindings.stat().st_size == 926065
             and digest(current_bindings) == "77067518cd44cce6d6d3ce6f51eb20ce9568874fda8feacb45f7c00ec958e0c2",
             "Genuine complete source-review companion bytes differ")
        binding = read_json(current_bindings)
        need(binding["schema"] == 1
             and binding["status"] == "COMPLETE_INDEPENDENT_SOURCE_BINDINGS_UNCOMPILED"
             and binding["candidate"] == source_review["candidate"]
             and binding["total_files"] == 74 and binding["total_bytes"] == 1810409
             and binding["independent_check_count"] == 1268
             and len(binding["independent_checks"]) == 1268
             and all(row["passed"] is True for row in binding["independent_checks"])
             and all(value == 0 for value in binding["no_evaluation"].values())
             and binding["current_source_and_audit"] ==
                 {"source": source_review["source"], "audit": source_review["audit"]},
             "Genuine source-review companion schema differs")
        rows = binding["current_packet_files"]
        need(len(rows) == len({row["path"] for row in rows}) == 74
             and sum(row["bytes"] for row in rows) == 1810409,
             "Complete source packet map differs")
        for row in rows:
            name = "current_source/" + relative(row["path"]).as_posix()
            path = packet / name
            raw = path.read_bytes()
            need(name in files and files[name] == row["sha256"]
                 and len(raw) == row["bytes"] and digest(path) == row["sha256"]
                 and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                     row["git_blob_sha1"] and row["mode"] == "100644",
                 "Current exact source/reuse packet body differs: " + name)
        source_text = (packet / target["source_file"]).read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        need((packet / "current_source/draft/OuterElevenTenEightFourNineSixteen.lean.txt").read_text() ==
                 source_text
             and (packet / "current_source/draft/FullTypeAudit.lean.txt").read_text() == audit_text,
             "Selected source/audit differs from reviewed original packet")
        marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Full literal endpoint/audit is ambiguous")
        literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
        audit_literal = audit_text.split("\nexample", 1)[1].split(" :=", 1)[0]
        public = read_json(packet / "current_source/PUBLIC_TYPES.json")
        predicate_marker = "def SixteenTenthSupport (w q : Nat) : Prop :=\n"
        predicate_use = "SixteenTenthSupport (columnSum d L 10) (Q (columnSum d L) L 9)"
        need(source_text.count(predicate_marker) == 1 and literal.count(predicate_use) == 1,
             "Reviewed support predicate is ambiguous")
        predicate = source_text.split(predicate_marker, 1)[1].split("\n\n", 1)[0].strip()
        expanded_predicate = re.sub(r"\bw\b", "columnSum d L 10", predicate)
        expanded_predicate = re.sub(r"\bq\b", "Q (columnSum d L) L 9", expanded_predicate)
        expanded = literal.replace(predicate_use, "(" + expanded_predicate + ")")
        type_hash = hashlib.sha256(literal.encode()).hexdigest()
        audit_hash = hashlib.sha256(audit_literal.encode()).hexdigest()
        expected_pairs = [[9, 10], [9, 11], [11, 14], [12, 14], [13, 14], [14, 14],
                          [14, 15], [15, 15], [16, 15], [16, 16], [17, 16], [18, 16]]
        need(endpoint["literal_type"] == literal == "\n" + public["full_type"] ==
                 source_review["source_public_type"] == source_review["full_type"] ==
                 source_review["complete_source_type"]
             and endpoint["audit_literal_type"] == audit_literal == expanded ==
                 "\n" + public["full_literal_type"] == source_review["full_literal_type"] ==
                 source_review["expanded_literal_audit_type"] == source_review["complete_literal_audit_type"]
             and endpoint["literal_type_sha256"] == type_hash
             and endpoint["audit_literal_type_sha256"] == audit_hash
             and source_review["public_telescope"] == "\n" + public["public_telescope"] ==
                 literal.split(" :\n", 1)[0] + " :\n"
             and source_review["full_audit_text"] == audit_text
             and endpoint["original_binders"] == public["original_binders"] == 17
             and endpoint["original_premises"] == public["original_premises"] == 14
             and public["new_premises"] == [] and public["native_acceptance"] is False
             and public["branch_conditions_as_conclusion_implications"] == 5
             and source_review["literal_pairs"] == public["support_pairs"] == expected_pairs
             and endpoint["predicate_expansion"] ==
                 {"name": "SixteenTenthSupport", "pairs": expected_pairs,
                  "source_type_is_predicate_form": True, "audit_type_is_full_expansion": True}
             and public["module"] == target["module"] and public["endpoint"] == target["endpoints"][0],
             "Exact reviewed17/14 source type or expanded12-pair audit differs")
        source_closure = read_json(packet / "current_source/EXACT_SOURCE_CLOSURE.json")
        closure = read_json(packet / "EXACT_SOURCE_CLOSURE.json")
        need(source_closure["new_root"] == target["module"] and source_closure["accepted_inputs"] == 43
             and source_closure["pending_inputs"] == 0 and source_closure["new_modules"] == 1
             and source_closure["new_endpoints"] == 1 and source_closure["source_nodes"] == 44
             and source_closure["project_edges"] == 80 and source_closure["standard_edges"] == 5
             and closure["source_candidate_commit"] == authority["candidate_commit"]
             and closure["source_graph_sha256"] == digest(packet / "current_source/EXACT_SOURCE_CLOSURE.json"),
             "Current reviewed source closure differs")
    validate_current_memory_repair(packet, pins, files, targets, endpoints)
    chain_bindings = read_json(packet / "CHAIN_SOURCE_BINDINGS.json")
    need(chain_bindings["schema"] == 1
         and chain_bindings["carrier_commit"] == "0f8b4280d4272a4eb48eb3917ed9883f24f0de3a"
         and chain_bindings["packet_tree"] == "4a1ad6de37787c5de46db24bd0c39dec544e9392"
         and chain_bindings["file_count"] == len(chain_bindings["files"]) == 69
         and len({row["path"] for row in chain_bindings["files"]}) == 69
         and sum(row["bytes"] for row in chain_bindings["files"]) == 3156529,
         "Complete genuine source-chain carrier bindings differ")
    for row in chain_bindings["files"]:
        path = packet / "chain_source" / relative(row["path"])
        raw = path.read_bytes()
        need(("chain_source/" + row["path"]) in files and row["mode"] == "100644"
             and len(raw) == row["bytes"] and digest(path) == row["sha256"]
             and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
                 row["git_blob_sha1"], "Exact chain source-carrier body differs: " + row["path"])
    need((packet / "chain_source/authority/ACCEPTED_INPUTS43.json").read_bytes() ==
             (packet / "current_source/authority/ACCEPTED_INPUTS43.json").read_bytes(),
         "Chain source changes the original43 accepted authority")
    for index, (target, endpoint) in enumerate(zip(targets[1:], endpoints[1:]), 1):
        authority = EXACT_SOURCE_AUTHORITIES[target["module"]]
        review_path = packet / authority["file"]
        source_review = read_json(review_path)
        source_text = (packet / target["source_file"]).read_text()
        audit_text = (packet / target["audit_file"]).read_text()
        marker = "theorem " + target["endpoints"][0].rsplit(".", 1)[1]
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "New chain endpoint or full literal audit is ambiguous")
        literal = source_text.split(marker, 1)[1].split(" := by", 1)[0]
        audit_literal = audit_text.split("\nexample", 1)[1].split(" :=", 1)[0]
        public_file = ("chain_source/prior87/PUBLIC_TYPES.json" if index == 1
                       else "chain_source/PUBLIC_TYPES.json")
        copy_file = ("chain_source/prior87_review/INDEPENDENT_SOURCE_REVIEW.json" if index == 1
                     else "chain_review85/INDEPENDENT_SOURCE_REVIEW.json")
        source_file = ("chain_source/prior87/draft/OuterElevenTenEightFourNineSixteenEleventh.lean.txt"
                       if index == 1 else "chain_source/draft/OuterElevenTenEightSixteenEightyFiveSupport.lean.txt")
        audit_file = ("chain_source/prior87/draft/FullTypeAudit.lean.txt" if index == 1
                      else "chain_source/draft/FullTypeAudit.lean.txt")
        public = read_json(packet / public_file)
        prefix = "\n" if index == 1 else ""
        public_source = public["full_type"] if index == 1 else public["complete_source_type"]
        public_audit = public["full_literal_type"] if index == 1 else public["complete_literal_audit_type"]
        need(authority["sha256"] == files[authority["file"]]
             and review_path.stat().st_size == authority["bytes"]
             and (packet / copy_file).read_bytes() == review_path.read_bytes()
             and source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["module"] == target["module"]
             and source_review["endpoint"] == target["endpoints"][0]
             and source_review["source"]["sha256"] == target["source_sha256"]
             and source_review["audit"]["sha256"] == target["audit_sha256"]
             and source_review["source"]["bytes"] == target["source_bytes"] ==
                 (packet / target["source_file"]).stat().st_size
             and source_review["audit"]["bytes"] == target["audit_bytes"] ==
                 (packet / target["audit_file"]).stat().st_size
             and source_review["exact_source_scope"] == {"new_modules": 1, "endpoints": 1}
             and source_review["original_binders"] == public["original_binders"] == 17
             and source_review["original_premises"] == public["original_premises"] == 14
             and source_review["conclusion_implications"] == public["conclusion_implications"] == 5
             and endpoint["original_binders"] == 17 and endpoint["original_premises"] == 14
             and endpoint["public_type_file"] == public_file and endpoint["review_copy_file"] == copy_file
             and endpoint["source_candidate_commit"] == authority["candidate_commit"]
             and endpoint["review_commit"] == authority["review_commit"]
             and endpoint["literal_type"] == literal == prefix + public_source ==
                 prefix + source_review["complete_source_type"]
             and endpoint["audit_literal_type"] == audit_literal == prefix + public_audit ==
                 prefix + source_review["complete_literal_audit_type"]
             and literal.split(" :\n", 1)[0] == endpoints[0]["literal_type"].split(" :\n", 1)[0]
             and audit_literal.split(" :\n", 1)[0] == literal.split(" :\n", 1)[0]
             and endpoint["literal_type_sha256"] == hashlib.sha256(literal.encode()).hexdigest()
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_literal.encode()).hexdigest()
             and (packet / source_file).read_text() == source_text
             and (packet / audit_file).read_text() == audit_text,
             "Genuine chain source review, exact17/14 or expanded full audit differs")
        if index == 1:
            dependency = source_review["dependency_scope"]
            need(dependency["accepted_inputs"] == 43 and dependency["pending_inputs"] == 1
                 and dependency["graph_nodes"] == 45 and dependency["project_edges"] == 81
                 and dependency["standard_edges"] == 5
                 and dependency["pending"]["module"] == targets[0]["module"]
                 and dependency["pending"]["commit"] == EXACT_SOURCE_AUTHORITIES[targets[0]["module"]]["candidate_commit"]
                 and dependency["pending"]["source"]["sha256"] ==
                     "7e958092e5a53bf91066f0d70b22ebb2bc071ce8d5d9254b4549da758147889f"
                 and dependency["pending"]["source_review"]["commit"] ==
                     EXACT_SOURCE_AUTHORITIES[targets[0]["module"]]["review_commit"]
                 and dependency["pending"]["object"] is None and dependency["pending"]["native_acceptance"] is None
                 and source_review["independent_static_verification"]["check_count"] == 1685
                 and source_review["independent_static_verification"]["all_pass"] is True
                 and source_review["body_coverage"]["current_files"] == 45
                 and source_review["native_status"]["native_acceptance"] is None
                 and public["new_premises"] == [] and public["native_acceptance"] is None
                 and len(public["eleventh_quadruples"]) == 87,
                 "Genuine87 source-only dependency/schema qualification differs")
        else:
            need(source_review["candidate"]["exact_identity_carrier"] ==
                     "0f8b4280d4272a4eb48eb3917ed9883f24f0de3a"
                 and source_review["candidate"]["packet_tree"] == "4a1ad6de37787c5de46db24bd0c39dec544e9392"
                 and source_review["dependency_scope"] ==
                     {"accepted_inputs": 43, "pending_dependencies": 2, "new_modules": 1,
                      "source_nodes": 46, "project_edges": 82, "standard_edges": 5,
                      "pending_modules": [targets[0]["module"], targets[1]["module"]]}
                 and source_review["independent_static_verification"]["checks"] ==
                     source_review["independent_static_verification"]["passed"] == 671
                 and source_review["body_coverage"]["current_files"] == 69
                 and source_review["body_coverage"]["complete_bytes"] == 3156529
                 and source_review["native_status"]["new_object"] is None
                 and source_review["native_status"]["whole_native_gate_approval"] is False
                 and public["status"] == "SOURCE_ONLY_UNCOMPILED"
                 and len(public["retained_quadruples"]) == 85
                 and public["removed_quadruples"] == [[17, 16, 15, 8], [17, 16, 16, 8]],
                 "Genuine85 source-only dependency/schema qualification differs")
        need(all(value == 0 for value in source_review["execution"].values()),
             "Source review is not the exact unexecuted mathematical approval")
    cache_review = read_json(packet / "transport/review/INDEPENDENT_SOURCE_CACHE_REVIEW.json")
    cache_review_path = packet / "transport/review/INDEPENDENT_SOURCE_CACHE_REVIEW.json"
    original_preseed = (packet / "transport/proposal/PROPOSED_PRESEED.py.txt").read_text()
    adapted_preseed = (packet / "transport/CACHE_PRESEED.py.txt").read_text()
    need(cache_review_path.stat().st_size == 12608
         and digest(cache_review_path) == "96b6948b8c582fa8bf3be560051fa613403716d45041130739560a51e74a5656"
         and cache_review["schema"] == 1
         and cache_review["status"] == "PASS_AUTHENTICATED_CACHE_TRANSPORT_UNIT_REVIEW_UNEXECUTED"
         and cache_review["candidate"]["commit"] == "a76bd59ccb99dc546f8ffcd75d4392ff63b0a797"
         and cache_review["independent_data_checks"]["count"] == 101
         and cache_review["independent_data_checks"]["all_passed"] is True
         and cache_review["complete_preseed_source"] == original_preseed
         and cache_review["preseed_identity"]["sha256"] ==
             digest(packet / "transport/proposal/PROPOSED_PRESEED.py.txt") ==
             "aaf23d626100af993597e98d5c073408a420356eb5eb8cb19b9505f509fb6e34"
         and original_preseed.count("'r64-eight18-tenth-native-cache'") == 1
         and adapted_preseed.startswith(original_preseed.replace("'r64-eight18-tenth-native-cache'",
                                                                 "'r64-eight16-symbolic-chain-native-cache'") + "\n")
         and cache_review["approval_limits"]["unit_review_only"] is True
         and cache_review["approval_limits"]["complete_R1_control_gate_approval"] is False
         and cache_review["approval_limits"]["later_provider_availability"] == "UNKNOWN",
         "Exact genuine cache-unit review or permitted adaptation differs")
    object_review_path = packet / "object_cache_transport_review/INDEPENDENT_OBJECT_CACHE_REVIEW.json"
    object_review = read_json(object_review_path)
    object_preseed = (packet / "object_cache_transport/PROPOSED_OBJECT_PRESEED.py.txt").read_text()
    composed_preseed = (packet / "object_cache_transport/PROPOSED_SOURCE_THEN_OBJECT.py.txt").read_text()
    object_contract = read_json(packet / "object_cache_transport/CACHE_OBJECT_TRANSPORT_CONTRACT.json")
    need(object_review_path.stat().st_size == 29183
         and digest(object_review_path) == "44d319631bed520b33dff7d8387d5b980921a03e01c521d687122ca0c5905b33"
         and object_review["schema"] == 1
         and object_review["status"] == "PASS_AUTHENTICATED_OBJECT_CACHE_TRANSPORT_UNIT_REVIEW_UNEXECUTED"
         and object_review["candidate"]["commit"] == "926b29916957e503d5004b663af19d3e3b73d534"
         and object_review["independent_data_checks"]["count"] == object_review["independent_data_checks"]["passed"] == 434
         and object_review["whole_native_gate_approval"] is False and object_review["unit_execution"] is False
         and object_review["approved_scope"]["exact_unit_only"] is True
         and object_review["approved_scope"]["source_and_object_descriptors_immutable"] is True
         and object_review["approved_scope"]["requires_new_full_current_gate_review_for_any_integration"] is True
         and digest(packet / "object_cache_transport/PROPOSED_OBJECT_PRESEED.py.txt") ==
             object_review["operative_files"]["object"]["sha256"] ==
             "e159b1f3678320c98324c047c42aba36079ad19458c3926b5f2155cb9ab737b9"
         and digest(packet / "object_cache_transport/PROPOSED_SOURCE_THEN_OBJECT.py.txt") ==
             object_review["operative_files"]["composed"]["sha256"] ==
             "0753ead8077214b6bfae2ae11897b7820e4f31966a9ca83f917a0aa929ae767b"
         and digest(packet / "object_cache_transport/CACHE_OBJECT_TRANSPORT_CONTRACT.json") ==
             object_review["operative_files"]["contract"]["sha256"] ==
             "0ad5e6f190e3d52b428952a5e207767270813de606c1883579c4bf37d8a0b0fd"
         and composed_preseed == original_preseed + "\n" + object_preseed
         and composed_preseed.count("r64-eight18-tenth-native-cache") == 2
         and adapted_preseed == composed_preseed.replace("r64-eight18-tenth-native-cache",
                                                         "r64-eight16-symbolic-chain-native-cache")
         and digest(packet / "object_cache_carrier/MANIFEST.json") ==
             object_contract["carrier"]["manifest"]["sha256"] ==
             "42cd817b060698bdeacd9f384a5e6a22082bd8c77ae9c91ee95d2a5463a6a4e1"
         and object_contract["carrier"]["parts"] == 22
         and object_review["operative_files"]["unchanged_helper"]["sha256"] ==
             digest(packet / "restore_imports.py") == EXACT_HELPERS["restore_imports.py"],
         "Exact approved source/object cache unit or bounded basename adaptation differs")
    carrier = read_json(packet / "object_cache_carrier/MANIFEST.json")
    for index in range(22):
        name = "object_cache_carrier/parts/object.part%03d.base64" % index
        need(name in files, "Missing complete object carrier part")
    cached_row = read_json(packet / "accepted_imports.json")["imports"][42]
    need(cached_row["module"] == "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"
         and cached_row["source"] == object_contract["unchanged_source_provider"]
         and cached_row["object"] == object_contract["original_object_provider"]
         and cached_row["source"]["original_mode"] is None
         and cached_row["object"]["original_mode"] == 420,
         "Unchanged original43 source/object descriptors differ")
    manifest_for_cache = read_json(packet / "accepted_imports.json")
    source_rows = [row["source"] for row in manifest_for_cache["imports"] if row["module"] ==
                   "P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext"]
    retained_source = packet / "current_source/reference/accepted_sources/P196/Actual196NongrowthAdjacency/OuterElevenTenEightFourNineNext.lean.txt"
    raw = retained_source.read_bytes()
    need(len(source_rows) == 1 and source_rows[0] == cache_review["selected_original_descriptor"]
         and source_rows[0]["original_mode"] is None and len(raw) == 51474
         and hashlib.sha256(raw).hexdigest() == source_rows[0]["sha256"] ==
             "3958670674a0c3f9eaa7baebaed5c886ff5e1d3f4843d21acdee75f3c739021c"
         and hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() ==
             source_rows[0]["git_blob"] == "cfff4b3829f52c193e4c6aa75afda36370579381",
         "Original provider descriptor or retained cache-source bytes differ")
    workflow_text = (packet / "WORKFLOW.yml").read_text()
    preseed_block = ("          python3 - <<'P196_EIGHT49_CACHE_PRESEED'\n" +
                    "".join("          " + line + "\n" for line in adapted_preseed.splitlines()) +
                    "          P196_EIGHT49_CACHE_PRESEED\n")
    need(workflow_text.count(preseed_block) == 1
         and workflow_text.index(preseed_block) > workflow_text.index(" --check\n")
         and workflow_text.index(preseed_block) <
             workflow_text.index("      - name: Restore the exact previously exported runtime"),
         "Reviewed DATA preseed is absent or follows runtime/provider restoration")
    handoff, manifest, modules, graph = validate_original_authority(packet, pins, helper, restore)
    need({t["module"]: t["source_imports"] for t in targets} == handoff["target_graph"]
         and pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA,
         "New source or exact current runtime dependency differs")
    saved_chain = read_json(packet / "chain_source/EXACT_SOURCE_CLOSURE.json")
    saved_graph = {row["module"]: row["imports"] for row in saved_chain["nodes"]}
    need(saved_chain["accepted_inputs"] == 43 and saved_chain["pending_inputs"] == 2
         and saved_chain["new_modules"] == saved_chain["endpoints"] == 1
         and len(saved_chain["nodes"]) == 46 and len(saved_chain["project_edges"]) == 82
         and len(saved_chain["standard_edges"]) == 5
         and saved_graph == {**graph, **{t["module"]: t["source_imports"] for t in targets}}
         and saved_chain["pending_modules"] == [targets[0]["module"], targets[1]["module"]]
         and saved_chain["target"] == targets[2]["module"],
         "Historical source-only closure is not the exact current ordered chain")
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
                      accepted_eight49_count=1,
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
        need(len(record["targets"]) == 3 and len(record["stages"]) == 9
             and record["native_processes_started"] == 9 and record["native_launch_attempts"] == 9
             and len(objects) == 3 and sum(len(t["endpoint_axioms"]) for t in record["targets"]) == 3
             and [(r["module"], r["stage"]) for r in record["stages"]] ==
             [(t["module"], stage_name) for t in targets for stage_name in ("compile", "official_replay", "imported_audit")],
             "Exact three-module/three-endpoint/nine-stage scope differs")
        record["status"] = "passed"
        record["acceptance_scope"] = "Only the ordered Eight16, Eleventh87 and EightyFive full-type targets; forty-three accepted inputs unchanged. Completed earlier targets retain their exact original objects and stage receipts if a later stage fails; no old proof replay, canonical ledger/key or main publication."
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
