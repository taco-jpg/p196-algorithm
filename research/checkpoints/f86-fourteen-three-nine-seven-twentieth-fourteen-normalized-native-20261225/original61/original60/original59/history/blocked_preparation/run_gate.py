#!/usr/bin/env python3
"""Disabled CaseExclusion preparation: exact59-provider admission unresolved; one new full endpoint only."""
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
SCHEMA = 'p196-r64-eighteenth-case-exclusion-native-v1'
TASK = "p196-r64-eighteenth-case-exclusion-native-59-1-1"
NATIVE_FENCE = 1
BRANCH = "research/f86-eighteenth-case-exclusion-native-20261225"
SCOPE = {"accepted_inputs": 59, "new_modules": 1, "new_endpoints": 1, "native_stages": 3}
LIMITS = {'memory_bytes': 8589934592, 'cpu_seconds': 1200, 'wall_seconds': 1200, 'cpus': 1, 'stack_bytes': 67108864}
EXACT_HELPERS = {'runtime_helpers.py': '9d19e6ed73b13e9213d9596601decf76fffa4d242b0d1d9e7eca9b9bf6799429', 'restore_imports.py': '0797f1f7669fd3077e497491f8192266331b9dfef52d8c5f8e352d35a0d83802', 'consumer_runtime_hydrate.py': '801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867'}
RUNTIME_SHA = '7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9'
RUNTIME_RECORD_SHA = '8a28c68d6e0ffd72f4f4096f85ea807acb6862762bffc1eeacaec073424b5229'
CODE = ("run_gate.py", "runtime_helpers.py", "restore_imports.py", "consumer_runtime_hydrate.py", "original58/run_gate.py", "original58/original57/run_gate.py", "original58/original57/original56/run_gate.py", "original58/original57/original56/original54/run_gate.py", "original58/original57/original56/original54/original51/run_gate.py", "original58/original57/original56/original54/original51/original50/run_gate.py")
EXACT_TARGETS = [["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport", "551ef560de949f5427a2a02ae0771cb27bc34bf829148b4a6b287897b3370f8a", "9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9"]]
EXACT_ENDPOINTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_case_exclusion_support"}
EXACT_TARGET_IMPORTS = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"]}
EXACT_SIGNATURES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": {"explicit_arguments": 17, "proof_premises": 14, "conclusion_implications": 5, "explicit_argument_names": ["t", "ht", "d", "L", "hcan", "hL", "hcU", "hcT", "hcR", "hQ", "hg", "h0", "h1", "h2", "hpal", "hQone", "hUthree"], "source_print_names": ["actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_case_exclusion_support"], "audit_print_names": ["P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_eighteenth_case_exclusion_support"]}}
CURRENT_SOURCE_REVIEW_COMPLETE = True
EXACT_SOURCE_AUTHORITIES = {"P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport": {"review_commit": "27d140de8d040acb94331bbaf7a340e48f72e326", "candidate_commit": "47a745402c0fea72bf5bfaea94250811aace412b", "file": "case_review/INDEPENDENT_SOURCE_REVIEW.json", "bytes": 59455, "sha256": "c21294d5bcaed1dea989063b3bf7e9f4fa3ac7f9915a2d5c5cb558c918c58d8f", "git_blob_sha1": "e55701ecc91baeb0e2e5a82d800ed9fcd7b3154b", "mode": "100644", "bindings_file": "case_review/REVIEW_INPUT_BINDINGS.json", "bindings_bytes": 76106, "bindings_sha256": "5219c05a257810103f78d351b608603ea09e22d1f5d2502c210292f37983e62b", "bindings_git_blob_sha1": "20c10398704e7a048f8d7b7a4adf056d3d696ef4", "exact_source_scope": {"new_modules": 1, "endpoints": 1}, "source_file": "case_source/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt", "audit_file": "case_source/draft/FullTypeAudit.lean.txt", "public_telescope_schema": "\n    (t : Nat) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hL : 3 ≤ L)\n    (hcU : carry (columnSum d L) L = 0)\n    (hcT : carry (T (columnSum d L) L) L = 0)\n    (hcR : carry (R (columnSum d L) L) L = 0)\n    (hQ : Q (columnSum d L) L 0 = 11)\n    (hg : carry (Q (columnSum d L) L) L = 1)\n    (h0 : carry (nextColumns (Q (columnSum d L) L) L) (L + 1) = 0)\n    (h1 : carry (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1) = 0)\n    (h2 : carry (nextColumns (nextColumns (nextColumns (Q (columnSum d L) L) L)\n      (L + 1)) (L + 1)) (L + 1) = 0)\n    (hpal : Palindrome (orbit 196 (t + 7)))\n    (hQone : Q (columnSum d L) L 1 = 2)\n    (hUthree : columnSum d L 3 = 10)", "public_telescope_kind": "string", "review_import_fields": {}, "review_source": {"file": "draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt", "bytes": 96184, "sha256": "551ef560de949f5427a2a02ae0771cb27bc34bf829148b4a6b287897b3370f8a", "git_blob_sha1": "619566ea7f04b9980ccc777d31f96ca13fb701ad", "mode": "100644", "path": "research/checkpoints/f86-fourteen-three-nine-eighteenth-case-supplier-normalization-source-20261225/draft/OuterElevenTenEightSeventeenFourteenThreeNineEighteenthCaseExclusionSupport.lean.txt"}, "review_audit": {"file": "draft/FullTypeAudit.lean.txt", "bytes": 13914, "sha256": "9bc62dc72f641381b57726c681dbbd94d5f6d07814e5d985dda587456b58f4d9", "git_blob_sha1": "9ca5c0f49b0bcfcfc71544c4fa6409315537b7e2", "mode": "100644", "path": "research/checkpoints/f86-fourteen-three-nine-eighteenth-case-supplier-normalization-source-20261225/draft/FullTypeAudit.lean.txt"}, "check_count": 5084, "bindings_candidate": {"commit": "47a745402c0fea72bf5bfaea94250811aace412b", "root": "research/checkpoints/f86-fourteen-three-nine-eighteenth-case-supplier-normalization-source-20261225", "packet_tree": "0a192944614b37753091e6901964ea5825857536"}}}
CURRENT_PROVIDER_INTERFACE_COMPLETE = False
ADMISSION_COMMIT = None
ACCEPTED_PREFIX = "P196.Actual196NongrowthAdjacency.OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"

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


def validate_reviewed_eighteenth58(packet, pins, helper, restore):
    """Read exact prior accepted58 DATA only; never call its main or preflight."""
    binding = read_json(packet / "EIGHTEENTH58_ADMISSION_BINDING.json")
    need(binding.get("resolved") is True and CURRENT_PROVIDER_INTERFACE_COMPLETE is True,
         "Actual Eighteenth original evidence and genuine Root admission remain unresolved")
    prior = packet / "original58"
    prior_pins = read_json(prior / "gate_pins.json")
    prior_review = read_json(prior / "INDEPENDENT_CONTROL_REVIEW.json")
    expected = binding["actual_baseline"]
    preservation = read_json(packet / "BASELINE58_PRESERVATION.json")
    rows = preservation["rows"]
    need(expected["head"] == preservation["head"] == binding["original_run"]["head"]
         and expected["head"] == "5612974443bd9191dcbc5f43bc05e3c87a273f20"
         and expected["packet_tree"] == preservation["packet_tree"]
         and expected["packet_tree"] == "1674a4b75ca961547330a4408e3d18c21d5d7263"
         and preservation["mapping_prefix"] == "original58/"
         and len(rows) == preservation["file_count"] == expected["file_count"] == 3373
         and len({r["path"] for r in rows}) == len(rows)
         and {p.relative_to(prior).as_posix() for p in prior.rglob("*") if p.is_file()}
             == {r["path"] for r in rows}
         and not any(p.is_symlink() for p in prior.rglob("*")),
         "Exact actual Eighteenth58 bootstrap inventory differs")
    for row in rows:
        path = prior / relative(row["path"])
        raw = path.read_bytes()
        need(row["mode"] == "100644" and regular(path) and len(raw) == row["bytes"]
             and hashlib.sha256(raw).hexdigest() == row["sha256"] == pins["files"]["original58/"+row["path"]]
             and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha1"],
             "Changed prior Eighteenth58 body: "+row["path"])
    need(digest(prior/"gate_pins.json") == expected["pins_sha256"]
         and digest(prior/"run_gate.py") == "eb82bd3866206f45ba22fe44f2d15c722867ac0057647a524a0f449ec07346f2"
         and digest(prior/"WORKFLOW.yml") == "7054bca8d4314bd1aa872493810f0debf72ddd0fb2a3b648553633e7bd17a6f2"
         and prior_pins["schema"] == "p196-r64-eighteenth-carry-modulo-native-v1"
         and prior_pins["enabled"] is True
         and prior_pins["new_scope"] == {"accepted_inputs":58,"new_modules":1,"new_endpoints":1,"native_stages":3}
         and prior_pins["limits"] == LIMITS and prior_pins["runtime"] == pins["runtime"]
         and set(prior_pins["files"]) | {"gate_pins.json"} == {r["path"] for r in rows}
         and all(prior_pins["files"].get(r["path"]) == r["sha256"]
                 for r in rows if r["path"] != "gate_pins.json"),
         "Actual Eighteenth58 code, runtime, resources or map differ")
    need(digest(prior/"INDEPENDENT_CONTROL_REVIEW.json") == expected["control_review_sha256"]
         and expected["control_review_commit"] == "b22d60e9d99faf365c398d714c27ced2e4930f53"
         and expected["control_review_sha256"] == "e5f3a4d69c10ba24a32523e41c32746f99b68af905b7384d0a1fd35d94e70fe1"
         and prior_review["schema"] == 1
         and prior_review["status"] == "PASS_EIGHTEENTH_CARRY_MODULO58_SOURCE_CONTROL_REVIEW_INACTIVE"
         and prior_review["candidate"]["commit"] == "5904fa489d41acec30c233287ce84a397a18975c"
         and prior_review["approved_scope"] == prior_pins["new_scope"]
         and prior_review["approved_limits"] == LIMITS
         and prior_review["approved_immutable_input_sha256"] ==
             {n:h for n,h in prior_pins["files"].items() if n != "INDEPENDENT_CONTROL_REVIEW.json"}
         and prior_review["approved_workflow_sha256"] == prior_pins["files"]["WORKFLOW.yml"]
         and prior_review["approved_input_handoff_sha256"] == prior_pins["files"]["ACCEPTED58_HANDOFF.json"]
         and prior_review["native_acceptance"] is False,
         "Genuine prior Eighteenth58 controls differ")
    baseline = load_helper(prior,"run_gate")
    need(prior_review["approved_code_sha256"] == {n:prior_pins["files"][n] for n in baseline.CODE},
         "Prior Eighteenth58 historical CODE mapping differs")
    return baseline.validate_original_authority(prior,prior_pins,helper,restore)


def validate_original_authority(packet, pins, helper, restore):
    """Preparation stop: actual Eighteenth Root admission schema has not been supplied."""
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None,
         "Genuine Eighteenth Root admission and exact accepted59 provider are pending")
    raise RuntimeError("Pending explicit actual Eighteenth admission/provider implementation; this preparation cannot run")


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
         and resolution["current_accepted_input_count"] == 59
         and resolution["supplier_native_accepted_now"] is True
         and resolution["supplier_native_admission"] == ADMISSION_COMMIT,
         "Actual admitted predecessors and new source-only consumers are not separated")
    root = read_json(packet / "case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json")
    review = read_json(packet / "case_review/INDEPENDENT_SOURCE_REVIEW.json")
    need(files["case_root_authentication/ROOT_SOURCE_AUTHENTICATION.json"] == "60e95004543298e89619efb1822d7bf273f9c4b5120894ee1088135ba071c8c0"
         and root["schema"] == 1 and root["status"] == "PASS_ROOT_COMPLETE_SOURCE_AUTHENTICATION"
         and root["candidate"]["commit"] == review["candidate"]["commit"] == "47a745402c0fea72bf5bfaea94250811aace412b"
         and root["candidate"]["packet_tree"] == review["candidate"]["packet_tree"]
         and root["candidate"]["files"] == 128 and root["candidate"]["bytes"] == 5026450
         and root["genuine"]["commit"] == "27d140de8d040acb94331bbaf7a340e48f72e326"
         and root["genuine"]["packet_tree"] == "5031d5c7cc6c1d175de60e4202cc9e24db12364c"
         and root["genuine"]["files"] == 18 and root["genuine"]["bytes"] == 1674430
         and root["reproduction"]["status"] == "PASS_EXACT_CLOUD_DATA_REPRODUCTION"
         and root["reproduction"]["candidate_commit"] == review["candidate"]["commit"]
         and root["reproduction"]["genuine_review_commit"] == "27d140de8d040acb94331bbaf7a340e48f72e326"
         and [(r["name"],r["check_count"],r["failed"],r["byte_exact"]) for r in root["reproduction"]["results"]] ==
             [("independent",5084,0,True),("author",2673,0,True),("schema",34,0,True)]
         and root["compiled"] is False and root["native_acceptance"] is None
         and root["approved_for_native"] is False
         and root["scope"] == {"accepted_inputs":57,"pending_inputs":2,"new_modules":1,"endpoints":1,
             "nodes":60,"project_edges":97,"standard_edges":5,"original_binders":17,
             "original_premises":14,"conclusion_implications":5,"additional_public_premises":[]}
         and root["pending_dependencies"] == [
             "OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport",
             "OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport"],
         "Exact current Case source authentication or historical source-only boundary differs")


def preflight(packet, pins):
    need(CURRENT_PROVIDER_INTERFACE_COMPLETE is True and ADMISSION_COMMIT is not None
         and type(TASK) is str and type(NATIVE_FENCE) is int,
         "Actual admitted59 provider and exact owned CaseExclusion claim are required")
    need(pins.get("schema") == SCHEMA and pins.get("enabled") is True
         and pins.get("toolchain") == "leanprover/lean4:v4.19.0"
         and pins.get("new_scope") == SCOPE and pins.get("limits") == LIMITS
         and pins.get("activation_blockers") == [] and pins.get("proposed_branch") == BRANCH
         and pins.get("proposed_workflow") == ".github/workflows/research-f86-eighteenth-case-exclusion-native-20261225.yml",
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
        "INDEPENDENT_CONTROL_REVIEW.json","BASELINE58_PRESERVATION.json",
        "SOURCE_CURRENT_BINDINGS.json","EIGHTEENTH58_ADMISSION_BINDING.json",
        "ONE_ACCEPTED_COMPONENT.json","DEPENDENCY_ADMISSION_RESOLUTION.json","ACCEPTED59_HANDOFF.json",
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
         and review.get("status") == "PASS_EIGHTEENTH_CASE_EXCLUSION59_SOURCE_CONTROL_REVIEW_INACTIVE"
         and review.get("approved_scope") == SCOPE and review.get("approved_limits") == LIMITS
         and review.get("approved_code_sha256") == {n:files[n] for n in CODE}
         and review.get("approved_immutable_input_sha256") == immutable
         and review.get("approved_workflow_sha256") == files["WORKFLOW.yml"]
         and review.get("approved_input_handoff_sha256") == files["ACCEPTED59_HANDOFF.json"],
         "Complete genuine current independent control approval missing")
    need(pins["control_review"] == {"file":"INDEPENDENT_CONTROL_REVIEW.json",
              "sha256":files["INDEPENDENT_CONTROL_REVIEW.json"]}
         and pins["closure"] == {"file":"accepted_imports.json","sha256":files["accepted_imports.json"],
              "expected_import_count":59},"Exact operative review/closure descriptors differ")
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
             and set(pair_bindings["candidate"]) == {"commit","root","packet_tree"}
             and pair_bindings["candidate"] == {k:source_review["candidate"][k]
                 for k in ("commit","root","packet_tree")}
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
         and len(intake["modules"]) == 59, "Fifty-nine original inputs were not restored")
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
        record["acceptance_scope"] = "Only the CaseExclusion original17/14/five full endpoint. Exactly59 genuinely admitted inputs remain unchanged and restore-only, including Eighteenth. Historical failed attempts remain unchanged. No accepted recompilation/replay, canonical key or main publication."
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
