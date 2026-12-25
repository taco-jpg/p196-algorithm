#!/usr/bin/env python3
'Reuse the exact364 original pairs from one terminal artifact; no proof command.'
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = 'fcb8fe706150f63ced4820be738c0a219dacb5e0eb44675bd732e96390fcb470'
CORE364_SHA = 'e852d5452b1002cb92bcddd8e928f8e00d9bc433452635dc7cbbf6965d474937'
BASE352_ADAPTER_SHA = '31a43fbd2362dec928a5e33ef46bd2d1ce9add3c35360a8f17ac7cf53aa4f8ff'
GATE_SHA = '95b5af53bec0a9e5c9740256abec85649922f9610d514a4e813adc37656e196a'
ARTIFACT_ID = 17816883640
ARTIFACT_BYTES = 226564757
ARTIFACT_SHA = '0e6b2c34b8f79a74787ff4c40ad78f22ca24bf97c996dd12d80a900e548d08b4'
PARSER_RELATIVE = 'prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
BUILDER_RELATIVE = 'prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py'
ORIGINAL_BINDINGS_SHA = '44bf5e6f40c12cf5decae8fea2531595481c97fcecc197eb29ff1154067010cb'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG['prior352_files'].items():
    bootstrap_pin(HERE/'prior352'/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/'prior352/intake_reuse352.py'
bootstrap_pin(_path, BASE352_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location('p196_accepted364_base352', _path)
base352 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base352)
helpers, prior, original = base352.helpers, base352.prior, base352.original
sha, digest, require, pinned = base352.sha, base352.digest, base352.require, base352.pinned
put, atomic_json, timestamp = base352.put, base352.atomic_json, base352.timestamp
exact_zip_bytes, validate_imports = base352.exact_zip_bytes, base352.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base352.BUILD_SHA, base352.PARSER_SHA, base352.LIMITS
LEAN_SHA, CHECKER_SHA = base352.LEAN_SHA, base352.CHECKER_SHA
CORE352_SHA = base352.CORE352_SHA
history_helpers = base352.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == 'p196-exact364-original-cohort-bindings/v1'
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51707429543 and CONFIG["job"] == 159843161435
        and CONFIG["source_commit"] == "987d91285f86538f853be878f3915c0be5fec802"
        and CONFIG['core364_sha256'] == CORE364_SHA
        and CONFIG['core352_sha256'] == CORE352_SHA
        and CONFIG['prior352_adapter_sha256'] == BASE352_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG['prior352_files']) == 305
        and len(CONFIG["prior_history_members"]) == 2250
        and COHORT["label"] == 'completion24' and len(COHORT["files"]) == 142
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (26, 62, 12, 31, 6, 8)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        'Frozen single-artifact exact364 scope differs')

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/'prior_completion24'

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original prior352 history size differs')
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                'Preserved prior352 history changed')

def verify_prior352_intake(data, rows):
    intake = data["intake.json"]
    expected = base352.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin('accepted352.json')
            and data['accepted352.json'] == rows,
            'Original352 intake/receipt-derived manifest differs')
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin('accepted352.json'), "exact_reused_pairs":352,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, 'Original352 reuse preparation differs')

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == 'p196-completion24-source-immutable-tree-binding/v1'
            and tree["status"] == "ALL115_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree['accepted352_core_sha256'] == CORE352_SHA
            and tree["source_commit"] == plan["source_commit"] == "0199296cb3cab764de58462bca6678873c319412"
            and tree["actual_tree"] == plan["source_tree"] == "5a6c1a3f25450301c3ed171f548f0efe589a7883"
            and tree["sole_parent"] == "a60a30e26f50216d2190395a869e7c9fc82a8f82"
            and tree["base_tree"] == "1e7fbe29b918012c237e514b9677054064e9fc39"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 115
            and tree["frozen_utf8_bytes"] == 1137556
            and tree["accepted_pairs"] == 352 and tree["new_module_count"] == 26
            and tree["new_endpoint_audit_count"] == 62 and tree["new_registry_roots"] == 10
            and tree["accepted_direct_dependencies"] == 31
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False
            and tree["all_new_proof_checks"] == "PENDING"
            and tree["p196_decided"] is False
            and all(tree[k] == 0 for k in ["compiler_calls","official_checker_calls",
                                         "numeric_or_cap_queries","object_files_written"]),
            "Original immutable source-tree binding differs")
    prefix = tree["source_prefix"]+"/"
    names, total_bytes = [], 0
    for bound in tree["actual_tree_file_readbacks"]:
        require(bound["path"].startswith(prefix) and bound["exact"] is True,
                "Original source-tree path or result differs")
        name = "source_publication/"+bound["path"][len(prefix):]
        require(name in COHORT["files"]
                and COHORT["files"][name]["sha256"] == bound["source_sha256"]
                and COHORT["files"][name]["bytes"] == bound["utf8_bytes"],
                "Preserved source-publication pin differs")
        raw = pinned(history(work)/name, bound["source_sha256"])
        require(len(raw) == bound["utf8_bytes"]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == bound["git_blob_sha"],
                "Original source Git blob differs")
        names.append(name); total_bytes += len(raw)
    require(len(names) == len(set(names)) == 115 and total_bytes == 1137556
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete115 publication differs")

def load_cohort_controls(work, accepted352):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion24 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 16
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    verify_prior352_intake(data, accepted352)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion24-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 352 and manifest['accepted352_core_sha256'] == CORE352_SHA
            and manifest["new_module_count"] == len(targets) == 26
            and manifest["endpoint_audit_count"] == 62
            and manifest["total_module_count"] == 378
            and sum(len(r["endpoints"]) for r in targets) == 62
            and set(registry) == {COHORT["registry_key"]}, 'Original completion24 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 10
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion24 registry differs')
    available = {r["module"] for r in accepted352}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion24 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact352-completion24-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE352_ADAPTER_SHA
            and plan['core352_sha256'] == CORE352_SHA
            and plan["reuse_cohort_binding_sha256"] == base352.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 26 and plan["new_endpoints"] == 62
            and plan["accepted"] == accepted352 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base352.GATE_SHA
            and plan["prior_artifact_id"] == base352.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base352.ARTIFACT_SHA
            and plan['completion23_original_bindings_sha256'] == base352.ORIGINAL_BINDINGS_SHA,
            'Original completion24 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":352, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":26, "new_endpoints":62}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted352_core_sha256'] == CORE352_SHA
            and review["source_bindings"] == projected
            and review['original_completion23_bindings_sha256'] == base352.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted352_core_sha256'] == CORE352_SHA
            and review["accepted_context"]['completion23']["original_gate_sha256"] == base352.GATE_SHA
            and review["accepted_context"]['completion23']["original_run"] == base352.CONFIG["run"]
            and review["accepted_context"]['completion23']["original_job"] == base352.CONFIG["job"]
            and review["accepted_context"]['completion23']["original_artifact"] == base352.ARTIFACT_ID
            and review["accepted_context"]['completion23']["new_original_passes"] == 15
            and review["accepted_context"]['completion23']["new_original_endpoint_audits"] == 33
            and review["accepted_context"]['completion23']["previous_accepted_count"] == 337
            and review["accepted_context"]['completion23']["whole_original_gate_passed"] is False
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (352, 26, 62, 31)
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted352}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 31,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    peer_prefix = "supplemental_git_evidence/completion24-peer-review-20261224/"
    actual_tree = json_pin(HERE/(peer_prefix+"actual_tree_file_bindings.json"),
        CONFIG["supplemental_git_files"][peer_prefix+"actual_tree_file_bindings.json"]["sha256"])
    actual_files = {r["path"]:r for r in actual_tree["files"]}
    required_actual = {
        ".github/workflows/ffba-completion24.yml":file_pin("original_workflow.yml"),
        "research/checkpoints/ffba-left-tail-verified52/completion24-hosted-20261224/completion24_runner.py":file_pin("original_controller.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion24-hosted-20261224/control_manifest.json":file_pin("original_control_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion24-hosted-20261224/validate_static.py":file_pin("original_hosted_validator.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion24-hosted-20261224/source_tree_binding.json":file_pin("source_tree_binding.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion24-hosted-20261224/source_interface_review.json":file_pin("source_interface_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/accepted352-intake-controls-20261224/accepted352_core.json":CORE352_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted352-intake-controls-20261224/intake_reuse352.py":BASE352_ADAPTER_SHA}
    wp, wc, wx = wrapper["pins"], wrapper["counts"], wrapper["execution_context"]
    require(wrapper["schema"] == "p196-completion24-independent-controller-peer-review/v1"
            and wrapper["status"] == "PASS_STATIC_SOURCE_CONTROL_AND_LOCAL_METADATA_VALIDATION"
            and wrapper["candidate_commit"] == "3d8dceb36674e975335a5bdac99cb234a9ea6a83"
            and wrapper["actual_tree"] == "28575d72e50233bbbcce202f69b8686c60ddd62c"
            and wrapper["ordered_parents"] == ["0199296cb3cab764de58462bca6678873c319412",
                "4cc9db83f960be568fd29613836ca5930fdd0cff"]
            and wp["runner_sha256"] == file_pin("original_controller.py")
            and wp["workflow_sha256"] == file_pin("original_workflow.yml")
            and wp["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and wp["validator_sha256"] == file_pin("original_hosted_validator.py")
            and wp["source_manifest_sha256"] == file_pin("target_manifest.json")
            and wp["source_registry_sha256"] == file_pin("registry.json")
            and wp["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and wp["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and wp["intake_adapter_sha256"] == BASE352_ADAPTER_SHA
            and wp["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and wp["accepted352_core_sha256"] == CORE352_SHA
            and wp["original_completion23_bindings_sha256"] == base352.ORIGINAL_BINDINGS_SHA
            and wp["lean_sha256"] == LEAN_SHA and wp["checker_sha256"] == CHECKER_SHA
            and wp["trusted_build_sha256"] == BUILD_SHA and wp["parser_sha256"] == PARSER_SHA
            and (wc["accepted_pairs"], wc["new_modules"], wc["new_endpoint_audits"],
                 wc["accepted_direct_dependencies"], wc["new_registry_roots"])
                == (352, 26, 62, 31, 10)
            and (wc["actual_tree_files_checked"], wc["pinned_execution_inputs"],
                 wc["source_files"], wc["intake_files"], wc["local_frozen_files_unchanged"],
                 wc["remote_supplemental_files"], wc["negative_fixtures_rejected"])
                == (437, 427, 115, 305, 430, 7, 40)
            and wx["actual_environment"] == "LOCAL_NATIVE_METADATA_ONLY"
            and wx["original_validator_exit_code"] == wx["independent_harness_exit_code"] == 0
            and wx["hosted_execution_claimed"] is False
            and wx["raw_report_label_is_not_hosted_execution_evidence"] is True
            and wrapper["limits"] == LIMITS and wrapper["p196_decided"] is False
            and all(wrapper[k] == 0 for k in ["artifact_downloads","controller_or_source_mutations",
                "new_or_accepted_proof_calls","numeric_queries","prepare_calls","read_intake_calls","ref_updates"])
            and actual_tree["status"] == "ALL437_ACTUAL_TREE_BYTES_MATCH"
            and actual_tree["candidate_commit"] == wrapper["candidate_commit"]
            and actual_tree["candidate_tree"] == wrapper["actual_tree"]
            and len(actual_tree["files"]) == len(actual_files) == 437
            and all(actual_files.get(path, {}).get("sha256") == wanted
                    for path, wanted in required_actual.items())
            and controls["schema"] == "p196-exact352-completion24-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (352, 26, 62), "Original supplemental wrapper/control review differs")
    evidence_names = []
    for bound in wrapper["evidence"]:
        rel = peer_prefix+bound["path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel]
                    == {"bytes":bound["bytes"],"sha256":bound["sha256"]},
                "Original peer-review evidence binding differs")
        evidence_names.append(bound["path"])
    require(len(evidence_names) == len(set(evidence_names)) == 21,
            "Original peer-review evidence set differs")
    peer = json_pin(HERE/(peer_prefix+"peer_validation.json"),
        CONFIG["supplemental_git_files"][peer_prefix+"peer_validation.json"]["sha256"])
    require(peer["schema"] == "p196-completion24-independent-peer-metadata-validation/v1"
            and peer["status"] == "PASS_LOCAL_DATA_ONLY"
            and peer["candidate_commit"] == wrapper["candidate_commit"]
            and peer["actual_tree"] == wrapper["actual_tree"]
            and peer["ordered_parents"] == wrapper["ordered_parents"]
            and peer["process_or_network_attempts"] == []
            and peer["unchanged_baseline_functions"] == ["read_plan","gate_targets","main"]
            and peer["limits"] == LIMITS
            and all(peer[k] == wc[k] for k in wc)
            and all(peer[k] == 0 for k in ["artifact_downloads","gate_targets_calls","new_or_accepted_proof_calls",
                "numeric_queries","prepare_calls","read_intake_calls","ref_updates"]),
            "Original independent metadata validation differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion24-supplemental-git-activation-evidence/v1"
            and origin["status"] == "EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT"
            and origin["original_artifact_id"] == ARTIFACT_ID
            and origin["original_artifact_sha256"] == ARTIFACT_SHA
            and origin["records_count"] == len(origin["records"]) == 44
            and len(CONFIG["supplemental_git_files"]) == 45,
            "Supplemental Git activation evidence origin differs")
    source_commits = {"completion24-peer-review-20261224":"8d02e4630bfde0ba9a298bc99b4a9e6b6998d21d",
                      "completion24-activation-20261224":CONFIG["source_commit"]}
    for row in origin["records"]:
        rel = "supplemental_git_evidence/"+row["relative_path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel] == {"bytes":row["bytes"],"sha256":row["sha256"]}
                and row["path"] == "research/checkpoints/ffba-left-tail-verified52/"+row["relative_path"]
                and row["commit"] == source_commits[row["relative_path"].split("/")[0]],
                "Supplemental activation original byte binding differs")
        raw = pinned(HERE/rel,row["sha256"])
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha"],
                "Supplemental Git blob differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion24-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (427, 115, 305, 352, 26, 62, 31)
            and static["actual_source_tree_binding_required"] is True
            and static["full_reviewed_rows_and_aggregate_projection_match"] is True
            and static["general_yaml_parser_executed"] is False
            and static["workflow_execution_requires_github_yaml_parse"] is True
            and static["workflow_structure_asserted"] is True
            and static["workflow_python_blocks"] == 5
            and static["prepare_calls"] == static["read_intake_calls"]
                == static["artifact_downloads"] == static["subprocess_calls"] == 0
            and static["proof_execution"] is False and static["p196_decided"] is False,
            "Actual original hosted validation differs")
    require(gate["schema"] == "p196-new-cohort-independent-target-gate/v1"
            and gate["status"] == 'FAILED_INDIVIDUAL_RESULTS_PRESERVED'
            and gate["plan_sha256"] == file_pin("plan.json")
            and gate["intake_receipt_sha256"] == file_pin("intake.json")
            and gate["prior_gate_receipt_sha256"] == plan["prior_gate_receipt_sha256"]
            and gate["accepted_object_pairs_unchanged"] == 352
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 12 and gate["endpoint_audits_checked"] == 31
            and gate["requested_endpoint_audits"] == 62
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 26 and gate["p196_decided"] is False,
            'Original terminal completion24 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted352}
    for row, record in zip(targets, gate["targets"]):
        require(all(record[k] == row[k] for k in ["module", "source_sha256", "endpoints"]),
                "Original terminal target binding differs")
        missing = [d for d in row["imports"] if d.startswith("P196.") and d not in available]
        if record["status"] == "PASSED":
            require(not missing, "Original pass lacks an accepted dependency")
            passed.append((row, record))
            available.add(row["module"])
        elif record["status"] == "FAILED_NOT_ACCEPTED":
            require(not missing, "Original failed target should have been blocked")
            failed.append(row["module"])
        elif record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
            require(missing and record["missing_imports"] == missing, "Original blocked imports differ")
            blocked.append(row["module"])
        else:
            raise ValueError('Incomplete original target cannot enter exact364')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 31,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted352 = base352.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted352)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted352)
    for row, record in passed:
        name = row["module"]
        rows.append({"module":name, "source_sha256":row["source_sha256"],
            "object_sha256":record["object_sha256"], "imports":row["imports"],
            "source_relative":name.replace(".", "/")+".lean",
            "object_relative":name.replace(".", "/")+".olean",
            "endpoints":row["endpoints"],
            "acceptance_receipt_sha256":record["builder_receipt_sha256"],
            "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"],
            "prior_gate_receipt_sha256":GATE_SHA, "original_artifact_id":ARTIFACT_ID,
            "recovery_action":"EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"})
    seen = set()
    for row in rows:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in seen
                and row["source_relative"] == row["module"].replace(".", "/")+".lean"
                and row["object_relative"] == row["module"].replace(".", "/")+".olean"
                and all(not d.startswith("P196.") or d in seen for d in row["imports"]),
                'Accepted364 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 364, 'Accepted364 count differs')
    core = json_pin(HERE/'accepted364_core.json', CORE364_SHA)
    require(core["schema"] == 'p196-accepted364-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 352 and core["previous_core_sha256"] == CORE352_SHA
            and core["individual_passes"] == 12 and core["individual_endpoint_audits"] == 31
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact364 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/'completion24_original_bindings.json', ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings['accepted352_core_sha256'] == CORE352_SHA
            and bindings['accepted364_core_sha256'] == CORE364_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 115 and bindings["published_peer_review_files"] == 44
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 12, "Preserved accepted addition count differs")
    by_name = {r["module"]:r for r in gate["targets"]}
    for name in bindings["failed_modules"]:
        record = by_name[name]
        raw = json_pin(history(work)/"records"/name.replace(".", "_")/"receipt.json",
                       record["builder_receipt_sha256"])
        require(record["status"] == "FAILED_NOT_ACCEPTED"
                and raw["source_sha256"] == record["source_sha256"]
                and raw["passed"] is False, "Preserved failure history differs")
    return rows

def check_context(root, rows, parser):
    names = {r["module"] for r in rows}
    for row in rows:
        source_path, object_path = root/row["source_relative"], root/row["object_relative"]
        require(not source_path.is_symlink() and not object_path.is_symlink(),
                'Exact364 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion24 target entered exact364')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted364 context')

def evidence_pins():
    pins = {'prior352/'+rel:pin["sha256"] for rel, pin in CONFIG['prior352_files'].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, 'accepted364_core.json':CORE364_SHA,
        'completion24_original_bindings.json':ORIGINAL_BINDINGS_SHA,
        'intake_reuse364.py':sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":352,
        "individual_passes":12, "individual_endpoint_audits":31,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":'p196-exact364-single-artifact-reuse-intake/v1',
        "status":'EXACT364_REUSED_ZERO_PROOF_EXECUTION',
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), 'prior352_original_cohort':base352.original_summary(),
        "reused_pair_count":364, "previously_accepted_pair_count":352,
        "individual_passes_reused":12, "individual_endpoint_audits_preserved":31,
        "original_failed_targets_preserved":6, "original_blocked_targets_preserved":8,
        'preserved_prior352_history_files':2250, "observed_core_sha256":CORE364_SHA,
        "preserved_current_source_files":115, "preserved_current_peer_review_files":0,
        "preserved_current_control_files":16, "preserved_preflight_history_files":0,
        "supplemental_git_activation_files":44,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "previous_core_sha256":CORE352_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, 'base352_adapter_sha256':BASE352_ADAPTER_SHA,
        "original_bindings_sha256":ORIGINAL_BINDINGS_SHA,
        "trusted_build_sha256":BUILD_SHA, "parser_sha256":PARSER_SHA,
        "parser_relative_path":"evidence/"+PARSER_RELATIVE,
        "lean_sha256":LEAN_SHA, "checker_sha256":CHECKER_SHA, "limits":LIMITS,
        "accepted_source_compilations":0, "accepted_object_replays":0,
        "new_source_compilations":0, "new_object_replays":0, "endpoint_audits_executed":0,
        "new_mathematical_credit":False, "target_cohort":None,
        "unknown75487":"HISTORICAL_UNKNOWN_NOT_RESUMED"}

def prepare(args):
    work = Path(args.work).resolve()
    archive_path = Path(args.artifact).resolve()
    require(work != HERE and work not in HERE.parents and HERE not in work.parents,
            "Fresh work overlaps frozen controls")
    require(work != archive_path and work not in archive_path.parents,
            "Fresh work overlaps the original artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            'Original completion24 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted364_parser')
    root = work/"lean"
    root.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        history_helpers.validate_zip(archive)
        copy_prior_history(archive, work)
        history_helpers.copy_cohort_history(archive, work, COHORT)
        rows = accepted_rows(work)
        for row in rows:
            raw = exact_zip_bytes(archive, "lean/"+row["source_relative"], row["source_sha256"])
            validate_imports(parser, raw, row["imports"])
            obj = exact_zip_bytes(archive, "lean/"+row["object_relative"], row["object_sha256"])
            put(root/row["source_relative"], raw)
            put(root/row["object_relative"], obj)
        put(work/"trusted_build.py", exact_zip_bytes(archive, "trusted_build.py", BUILD_SHA))
    require(pinned(work/"trusted_build.py", BUILD_SHA) == pinned(HERE/BUILDER_RELATIVE, BUILD_SHA),
            "Original trusted builder differs from unchanged published controls")
    check_context(root, rows, parser)
    for relative, wanted in evidence_pins().items():
        put(work/"evidence"/relative, pinned(HERE/relative, wanted))
    atomic_json(work/'accepted364.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted364.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted364.json'), "exact_reused_pairs":364,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted364 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted364.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted364 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted364_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion24 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
