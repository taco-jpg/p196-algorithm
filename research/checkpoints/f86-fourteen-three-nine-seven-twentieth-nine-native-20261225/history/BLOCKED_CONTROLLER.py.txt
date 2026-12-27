#!/usr/bin/env python3
"""Blocked TwentiethNine61 preparation: exact Case38 admitted60; Twentieth admission unresolved; one new full endpoint only."""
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
SCHEMA = 'p196-r64-fourteen-three-nine-seven-twentieth-nine-native-v1'
TASK = "p196-r64-fourteen-three-nine-seven-twentieth-nine-native-61-1-1"
NATIVE_FENCE = 6
BRANCH = "research/f86-fourteen-three-nine-seven-twentieth-nine-native-20261225"
SCOPE = {"accepted_inputs": 61, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original60/run_gate.py", "original60/original59/run_gate.py", "original60/original59/original58/run_gate.py", "original60/original59/original58/original57/run_gate.py", "original60/original59/original58/original57/original56/run_gate.py", "original60/original59/original58/original57/original56/original54/run_gate.py", "original60/original59/original58/original57/original56/original54/original51/run_gate.py", "original60/original59/original58/original57/original56/original54/original51/original50/run_gate.py")
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion","a4989ec3d475ef8902d1ac25b1949cabd11fa62eb9ad43f5a40f8a369da753be","e570be2242d9c7839a6183407f655f6bfb8d172f3f1f5ccddd1b792cc6c73d97"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion":"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_nine_exclusion"}
EXACT_TARGET_IMPORTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport"]}
EXACT_SIGNATURES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion":{"explicit_arguments":17,"proof_premises":14,"conclusion_implications":5,"explicit_argument_names":["t","ht","d","L","hcan","hL","hcU","hcT","hcR","hQ","hg","h0","h1","h2","hpal","hQone","hUthree"],"source_print_names":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_nine_exclusion"],"audit_print_names":["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_nine_exclusion"]}}
CURRENT_SOURCE_REVIEW_COMPLETE = True
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion":{"review_commit":"f32a8c779daa8cd2c304458f6d93b49abc874ce4","candidate_commit":"8116aece4109f227756450cec7b0d808813494a1","file":"twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json","bytes":70342,"sha256":"b6a678e60ee1b9d614965b450dd88c06ea689c724fa51c44d77782d81d20842f","git_blob_sha1":"ccf0fdff1ccf246e4fc96154d0e960e5896ec46c","mode":"100644","bindings_file":"twentieth_nine_review/INDEPENDENT_BINDINGS.json","bindings_bytes":1325,"bindings_sha256":"fd8f1b50cdaab232f3c1367a8de4fe84c484b93babbdd6488ec0512ef57cadbb","bindings_git_blob_sha1":"130b892cdbbd0c4b047a655a0dd2217628822277","exact_source_scope":{"new_modules":1,"endpoints":1},"source_file":"twentieth_nine_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion.lean.txt","audit_file":"twentieth_nine_source/draft/FullTypeAudit.lean.txt","public_telescope_schema":"\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)","public_telescope_kind":"string","review_import_fields":{},"review_source":{"file":"draft/OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethNineExclusion.lean.txt","bytes":68843,"sha256":"a4989ec3d475ef8902d1ac25b1949cabd11fa62eb9ad43f5a40f8a369da753be","git_blob_sha1":"0d0cfdb1ddf558a05dae328a2a1f435aa401d686","mode":"100644"},"review_audit":{"file":"draft/FullTypeAudit.lean.txt","bytes":14467,"sha256":"e570be2242d9c7839a6183407f655f6bfb8d172f3f1f5ccddd1b792cc6c73d97","git_blob_sha1":"e502229aaa25793ce49f29d21b22f0a57858da0b","mode":"100644"},"check_count":479,"bindings_candidate":{"commit":"8116aece4109f227756450cec7b0d808813494a1","tree":"0cc5514b906bfac16f065541da2690c800a63637","root":"research/checkpoints/f86-fourteen-three-nine-seven-twentieth-nine-exclusion-source-20261225","packet_tree":"19020e823eb7ea387806a6a80a6f12e59df90903"}}}
CURRENT_PROVIDER_INTERFACE_COMPLETE = False
ADMISSION_COMMIT = None
ACCEPTED_PREFIX = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethSupport"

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


def validate_original_authority(packet, pins, helper, restore):
    """Case38 is genuinely admitted; the Twentieth admission and complete61 provider remain blocked."""
    case_path = packet / "case38_admission/ROOT_NATIVE_ACCEPTANCE.json"
    need(digest(case_path) == "c95b5c26ec4a60f55789b892617f6e1d104bd40e0f888f9f9a54d020bb539f8f",
         "Exact Root Case38 admission body differs")
    case = read_json(case_path)
    need(case["schema"] == 1
         and case["status"] == "ROOT_ACCEPTED_EXACT_EIGHTEENTH_CASE_DECLARATION38_LOW_CARRY_NATIVE_ORIGINAL"
         and case["native_acceptance"] is True
         and case["admission_owner"] == "Root64 / bowen"
         and case["scope"] == {"accepted_inputs_before":59,"newly_admitted_modules":1,
             "newly_admitted_full_endpoints":1,"admitted_source_context_after":60,"native_stages":3}
         and case["limits"] == {"memory_bytes":8589934592,"cpu_seconds":300,
             "wall_seconds":300,"cpus":1,"stack_bytes":67108864}
         and case["source"]["sha256"] == "6ea453186d294b648bf0af7395016574d6a90fc1c126f2f55c3c9daf3e5001f3"
         and case["audit"]["sha256"] == "9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"
         and case["new_object"]["sha256"] == "f84844a03b7d6be4e973f1aebb18c2bad9cea0676b5d26453bbf2b5e40efa988",
         "Genuine admitted Case38 prefix binding differs")
    current_path = packet / "CURRENT_ACCEPTED60_IMPORTS.json"
    need(digest(current_path) == "37db1036ac54b326c0eb734526ad2396460379621c0666f2da95d027391a2b50",
         "Exact currently accepted60 manifest differs")
    current = read_json(current_path)
    need(len(current["imports"]) == 60 and current["records"] == []
         and current["imports"][-1]["module"] ==
             "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport",
         "Current admitted prefix must be exactly60 with Case38 last")
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None,
         "Actual Twentieth original object and genuine Root admission remain unresolved")
    raise RuntimeError("TwentiethNine61 provider interface is not sealed: accepted61 is not inferred")


def validate_current_source_boundary(packet, pins, files, targets, helper):
    """Bind the full repaired source packet, genuine review and Root authentication; preserve frozen historical pending labels."""
    binding = read_json(packet / "SOURCE_CURRENT_BINDINGS.json")
    need(binding["schema"] == 1 and binding["status"] == "ONE_GENUINE_SOURCE_REVIEW_NATIVE_PENDING"
         and binding["source_authorities"] == EXACT_SOURCE_AUTHORITIES
         and binding["target_order"] == [t["module"] for t in targets]
         and binding["native_acceptance"] is None and binding["historical_pending_labels_unchanged"] is True,
         "Current one-source authority boundary differs")
    seen = set()
    for graft in binding["grafts"]:
        prefix = graft["prefix"]
        root = packet / relative(prefix)
        expected = {r["path"] for r in graft["rows"]}
        need(len(expected) == len(graft["rows"]) == graft["file_count"]
             and {p.relative_to(root).as_posix() for p in root.rglob("*") if p.is_file()} == expected
             and not any(p.is_symlink() for p in root.rglob("*")),
             "Whole source/review graft inventory differs")
        for row in graft["rows"]:
            name = prefix+"/"+row["path"]
            path = packet / relative(name)
            raw = path.read_bytes()
            need(name not in seen and row["mode"] == "100644" and regular(path)
                 and len(raw) == row["bytes"] and digest(path) == row["sha256"] == files[name]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
                 "Whole current source/review graft identity differs: "+name)
            seen.add(name)
    need(set(binding["graft_prefixes"]) == {g["prefix"] for g in binding["grafts"]}
         and len(binding["graft_prefixes"]) == 3
         and all(a["source_file"] in seen and a["audit_file"] in seen and a["file"] in seen
                 and a["bindings_file"] in seen for a in EXACT_SOURCE_AUTHORITIES.values()),
         "Exact complete repaired source, review and Root authentication coverage differs")
    resolution = read_json(packet / "DEPENDENCY_ADMISSION_RESOLUTION.json")
    need(resolution["root_prefix_acceptance_commit"] == ADMISSION_COMMIT
         and resolution["historical_source_freeze_labels_unchanged"] is True
         and resolution["source_reviews_are_not_native_admission"] is True
         and resolution["current_new_source_order"] == [t["module"] for t in targets]
         and resolution["current_accepted_input_count"] == 61
         and resolution["supplier_native_accepted_now"] is True
         and resolution["supplier_native_admission"] == ADMISSION_COMMIT,
         "Actual admitted predecessors and new source-only consumers are not separated")
    root = read_json(packet / "twentieth_nine_root_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    review = read_json(packet / "twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json")
    need(files["twentieth_nine_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"] == "1f0c1a51b9f39ee0f3c5417722828ac10772c1a1188ff599993a79c689dee67c"
         and root["schema"] == 1
         and root["status"] == "PASS_ROOT_GENUINE_TWENTIETH_NINE_SOURCE_AUTHENTICATION"
         and root["source"] == review["candidate"]
         and root["source"]["commit"] == "8116aece4109f227756450cec7b0d808813494a1"
         and root["source"]["packet_tree"] == "19020e823eb7ea387806a6a80a6f12e59df90903"
         and root["genuine_source_review"]["commit"] == "f32a8c779daa8cd2c304458f6d93b49abc874ce4"
         and root["genuine_source_review"]["packet_tree"] == "76b4291df4ef6b8577b4f5b542d546e088d56d5f"
         and root["genuine_source_review"]["sha256"] == files["twentieth_nine_review/INDEPENDENT_SOURCE_REVIEW.json"]
         and root["source_binding"] == review["source"]
         and root["audit_binding"] == review["audit"]
         and root["module"] == review["module"] == targets[0]["module"]
         and root["endpoint"] == review["endpoint"] == EXACT_ENDPOINTS[targets[0]["module"]]
         and root["complete_source_type"] == review["complete_source_type"]
         and root["complete_literal_audit_type"] == review["complete_literal_audit_type"]
         and root["public_telescope"] == review["public_telescope"]
         and (root["original_binders"],root["original_premises"],root["conclusion_implications"]) == (17,14,5)
         and type(root["additional_public_premises"]) is int and root["additional_public_premises"] == 0
         and root["new_public_premises"] == [] and root["whole_prior_conclusion_preserved"] is True
         and root["source_only_uncompiled"] is True and root["native_acceptance"] is False
         and root["control_approval"] is False
         and root["root_actual_reproduction"]["status"] == "PASS_ROOT_BOUNDED_SCHEMA_AND_BINDINGS"
         and root["root_actual_reproduction"]["actual_root_schema"]["check_count"] == 29
         and root["root_actual_reproduction"]["actual_root_schema"]["failed_count"] == 0
         and root["root_actual_reproduction"]["actual_root_bindings"]["check_count"] == 13
         and root["root_actual_reproduction"]["actual_root_bindings"]["failed"] == []
         and root["root_actual_reproduction"]["root_independent479_suite_reexecuted"] is False
         and root["root_actual_reproduction"]["root_author1266_suite_reexecuted"] is False
         and root["current_source_context"] == review["current_source_context"]
         and root["current_source_context"]["accepted_inputs"] == 58
         and len(root["current_source_context"]["pending_dependencies"]) == 3
         and root["current_native_dependency_resolution"]["accepted_inputs_now"] == 59
         and root["current_native_dependency_resolution"]["Eighteenth_admission"] ==
             "d8bffbc9d22b4c529aeb0799afa286e3b28e38ad"
         and root["current_native_dependency_resolution"]["Case_source_only_pending"] is True
         and root["current_native_dependency_resolution"]["Twentieth_source_only_pending"] is True
         and root["current_native_dependency_resolution"]["native_gate_context_required_after_Twentieth_admission"] ==
             {"accepted_inputs":61,"new_modules":1,"endpoints":1,"native_stages":3,
              "nodes":62,"project_edges":99,"standard_edges":5},
         "Exact current TwentiethNine source authentication or historical source-only boundary differs")


def preflight(packet, pins):
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None
         and type(TASK) is str and type(NATIVE_FENCE) is int,
         "Actual admitted61 provider and exact owned TwentiethNine claim are required")
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-fourteen-three-nine-seven-twentieth-nine-native-20261225.yml",
         "Disabled or changed native scope/resources/route")
    need(os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
         and os.environ.get("GITHUB_REF") == "refs/heads/"+BRANCH,"Exact first owned push attempt required")
    need(CURRENT_SOURCE_REVIEW_COMPLETE is True, "Current genuine source review binding is required")
    files = pins["files"]
    required = set(CODE) | {
        "WORKFLOW.yml","ACTUAL_NATIVE_CLAIM.json","accepted_imports.json","runtime_manifest.json",
        "ENDPOINTS.json","EXACT_SOURCE_CLOSURE.json","CONTROL_REVIEW_REQUIREMENTS.json",
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE60_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","TWENTIETH60_ADMISSION_BINDING.json",
        "ONE_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED61_HANDOFF.json",
        "ACCEPTED_SUPPLIER_FULL_TYPES.json","CONTROLLER_DELTA.json","WORKFLOW_DELTA.json","CONFIG_DELTA.json"}
    required |= {a[k] for a in EXACT_SOURCE_AUTHORITIES.values() for k in ("file","bindings_file")}
    need(required.issubset(files),"Missing complete frozen current authority")
    frozen = {str(packet/"gate_pins.json"):digest(packet/"gate_pins.json")}
    for name, expected in files.items():
        path = packet / relative(name)
        need(isinstance(expected,str) and re.fullmatch("[0-9a-f]{64}",expected) is not None
             and regular(path) and digest(path) == expected,"Frozen payload differs: "+name)
        frozen[str(path)] = expected
    need({p.relative_to(packet).as_posix() for p in packet.rglob("*") if p.is_file()} ==
              set(files)|{"gate_pins.json"}
         and not any(p.is_symlink() for p in packet.rglob("*"))
         and Path(__file__).resolve() == packet/"run_gate.py"
         and all(files[name] == value for name,value in EXACT_HELPERS.items()),
         "Complete packet or original runtime/restoration validators changed")
    review = read_json(packet/"INDEPENDENT_CONTROL_REVIEW.json")
    immutable = {n:h for n,h in files.items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
    need(review.get("schema") == 1
         and review.get("status") == "PASS_FOURTEEN_THREE_NINE_SEVEN_TWENTIETH_NINE61_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED61_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":61},"Exact operative review/closure descriptors differ")
    claim = read_json(packet/"ACTUAL_NATIVE_CLAIM.json")["task"]
    need(claim.get("taskId") == TASK and claim.get("agentNumber") == 64 and claim.get("owner") == "bowen"
         and type(claim.get("fence")) is int and claim["fence"] == NATIVE_FENCE
         and type(pins.get("native_task_fence")) is int and pins["native_task_fence"] == NATIVE_FENCE
         and claim.get("status") == "active" and claim.get("resultEventId") is None
         and type(claim.get("updatedAt")) is int and type(claim.get("expiresAt")) is int
         and claim["expiresAt"]-claim["updatedAt"] == 900000,
         "Exact owned current task/fence issuance differs")
    helper, restore = load_helper(packet,"runtime_helpers"), load_helper(packet,"restore_imports")
    need((helper.MEMORY_BYTES,helper.WALL_SECONDS,helper.STACK_BYTES) ==
              (LIMITS["memory_bytes"],LIMITS["wall_seconds"],LIMITS["stack_bytes"]),
         "Original native resource helper differs")
    targets = pins["targets"]
    need([(t["module"],t["source_sha256"],t["audit_sha256"]) for t in targets] ==
              [tuple(r) for r in EXACT_TARGETS]
         and len(targets) == 1 and pins["source_authorities"] == EXACT_SOURCE_AUTHORITIES,
         "Exact single repaired target source or genuine review binding differs")
    endpoints = read_json(packet/"ENDPOINTS.json")["endpoints"]
    need(len(endpoints) == 1 and [e["module"] for e in endpoints] == [t["module"] for t in targets]
         and [e["endpoint"] for e in endpoints] == [EXACT_ENDPOINTS[t["module"]] for t in targets],
         "Exactly one complete original17/14/five endpoint required")
    for target, endpoint in zip(targets,endpoints):
        name = target["module"]
        need(target["endpoints"] == [EXACT_ENDPOINTS[name]]
             and target["audit_print_names"] == {EXACT_ENDPOINTS[name]:EXACT_SIGNATURES[name]["audit_print_names"][0]}
             and target["audit_imports"] == [name] and target["source_imports"] == EXACT_TARGET_IMPORTS[name],
             "Exact new endpoint/import mapping changed")
        for role in ("source","audit"):
            path = packet / relative(target[role+"_file"])
            need(target[role+"_file"] in files and files[target[role+"_file"]] == target[role+"_sha256"]
                 and path.stat().st_size == target[role+"_bytes"]
                 and helper.imports(path.read_text()) == target[role+"_imports"],
                 "Current source/audit/import identity differs")
        source_text = (packet/target["source_file"]).read_text()
        audit_text = (packet/target["audit_file"]).read_text()
        short = target["endpoints"][0].rsplit(".",1)[1]
        marker = "theorem "+short
        need(source_text.count(marker) == 1 and audit_text.count("\nexample\n") == 1,
             "Ambiguous complete source theorem or literal audit")
        source_type = source_text.split(marker,1)[1].split(" := by",1)[0]
        audit_type = audit_text.split("\nexample",1)[1].split(" :=",1)[0]
        signature = EXACT_SIGNATURES[name]
        authority = EXACT_SOURCE_AUTHORITIES[name]
        source_review = read_json(packet/relative(authority["file"]))
        pair_bindings = read_json(packet/relative(authority["bindings_file"]))
        for field in ("file","bindings_file"):
            path = packet/relative(authority[field])
            prefix = "" if field == "file" else "bindings_"
            raw = path.read_bytes()
            need(regular(path) and len(raw) == authority[prefix+"bytes"]
                 and digest(path) == authority[prefix+"sha256"]
                 and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == authority[prefix+"git_blob_sha1"],
                 "Whole genuine current source review or bindings differ")
        need(source_review["schema"] == 1 and source_review["status"] == "PASS_UNCOMPILED"
             and pair_bindings["candidate"] == authority["bindings_candidate"]
             and set(pair_bindings["candidate"]) == {"commit","tree","root","packet_tree"}
             and pair_bindings["candidate"] == {k:source_review["candidate"][k]
                 for k in ("commit","tree","root","packet_tree")}
             and source_review["candidate"]["commit"] == authority["candidate_commit"]
             and source_review["module"] == name and source_review["endpoint"] == EXACT_ENDPOINTS[name]
             and source_review["exact_source_scope"] == {"new_modules":1,"endpoints":1}
             and source_review["complete_source_type"] == source_review["full_type"] == source_type
             and source_review["complete_literal_audit_type"] == source_review["full_literal_type"] == audit_type
             and source_review["public_telescope"] == authority["public_telescope_schema"]
             and ((authority["public_telescope_kind"] == "object_text"
                   and isinstance(source_review["public_telescope"], dict)
                   and source_review["public_telescope"]["text"] == endpoint["public_telescope"])
                  or (authority["public_telescope_kind"] == "string"
                      and isinstance(source_review["public_telescope"], str)
                      and source_review["public_telescope"] == endpoint["public_telescope"]))
             and source_review["original_binders"] == signature["explicit_arguments"] == 17
             and source_review["original_premises"] == signature["proof_premises"] == 14
             and source_review["original_conclusion_implications"] == signature["conclusion_implications"] == 5
             and {key:source_review[key] for key in ("source_imports","audit_imports") if key in source_review}
                 == authority["review_import_fields"]
             and all(value == target[key] for key,value in authority["review_import_fields"].items())
             and source_review["static_verification"]["check_count"] == authority["check_count"]
             and source_review["static_verification"]["failed"] == 0
             and type(source_review["additional_public_premises"]) is int
             and source_review["additional_public_premises"] == 0
             and source_review["new_public_premises"] == []
             and source_review["native_acceptance"] is source_review["new_object"] is None,
             "Actual per-target source-review schema or complete public contract differs")
        for role in ("source","audit"):
            actual = source_review[role]
            raw = (packet/target[role+"_file"]).read_bytes()
            need(actual == authority["review_"+role]
                 and actual["bytes"] == len(raw) and actual["sha256"] == hashlib.sha256(raw).hexdigest()
                 and actual["git_blob_sha1"] == hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                 and actual["mode"] == "100644",
                 "Genuine current source/audit identity does not match selected original bytes")
        need(endpoint["source_sha256"] == target["source_sha256"] and endpoint["audit_sha256"] == target["audit_sha256"]
             and endpoint["literal_type"] == source_type
             and endpoint["full_declaration"] == marker+source_type
             and endpoint["literal_type_sha256"] == hashlib.sha256(source_type.encode()).hexdigest()
             and endpoint["audit_literal_type"] == audit_type
             and endpoint["audit_literal_type_sha256"] == hashlib.sha256(audit_type.encode()).hexdigest()
             and source_type.startswith(endpoint["public_telescope"])
             and audit_type.startswith(endpoint["public_telescope"])
             and endpoint["explicit_arguments"] == signature["explicit_arguments"]
             and endpoint["proof_premises"] == signature["proof_premises"]
             and endpoint["conclusion_implications"] == signature["conclusion_implications"]
             and [n for g in re.findall(r"\(([^()\n:]+)\s*:",endpoint["public_telescope"]) for n in g.split()] == signature["explicit_argument_names"]
             and endpoint["native_acceptance"] is None
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",source_text) == signature["source_print_names"]
             and re.findall(r"(?m)^#print axioms\s+(\S+)\s*$",audit_text) == signature["audit_print_names"],
             "Exact per-target full telescope, literal audit or print mapping differs")
    validate_current_source_boundary(packet,pins,files,targets,helper)
    handoff,manifest,modules,graph = validate_original_authority(packet,pins,helper,restore)
    available = set(modules)
    for target in targets:
        need(target["module"] not in available and set(target["source_imports"]).issubset(available),
             "Target imports a later or unavailable object")
        available.add(target["module"])
    need(pins["runtime"]["inventory"]["sha256"] == RUNTIME_SHA
         and {t["module"]:t["source_imports"] for t in targets} == handoff["target_graph"],
         "Exact sequential source graph or runtime differs")
    return helper,restore,targets,handoff,manifest,modules,graph,frozen


def bind_restored(packet, cache_root, import_root, evidence_root, snapshot,
                  handoff, manifest, modules, helper, frozen):
    intake = read_json(evidence_root / "intake.json")
    need(intake["status"] == "passed" and intake["native_commands_run"] == 0
         and len(intake["modules"]) == 61, "Sixty-one original inputs were not restored")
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
                      accepted_qfour_count=1, accepted_qonetwo_count=1, accepted_twelve_count=1,
                      accepted_fourteen_count=1, accepted_third_column_count=1,
                      accepted_fourth_column_count=1, accepted_fourth_pruning_count=1, accepted_fifth_column_count=1,
                      accepted_generic_mirror_tail_count=1, accepted_three_zero_cut_count=1,
                      accepted_three_fifteenth_count=1, accepted_seventeenth_count=1, accepted_eighteenth_count=1,
                      accepted_eighteenth_case_count=1,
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
        record["acceptance_scope"] = "Only the SevenTwentiethNine original17/14/five full endpoint. Exactly61 genuinely admitted inputs remain unchanged and restore-only, including CaseExclusion and SevenTwentieth. Historical failed attempts remain unchanged. No accepted recompilation/replay, canonical key or main publication."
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
