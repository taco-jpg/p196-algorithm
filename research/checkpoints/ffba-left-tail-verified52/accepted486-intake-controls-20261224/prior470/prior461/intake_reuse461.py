#!/usr/bin/env python3
"""Reuse exact461 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "4e877069be7d10bfe6f6c53383a181805c24d245a7a549a5b6722093390fafd0"
CORE461_SHA = "b9b6f42f571d3e979fa1b1615b8c49ffaf5502055b5ae1cda837623e68ad6ab5"
BASE444_ADAPTER_SHA = "00c192a28372ed0cbec1da9358640cfaee67eb36027a93806ec5259e3bed3433"
GATE_SHA = "8685b49d1f146cd4f8387cc67acde2982e83f0eef4b2ba0604151be79a75ec8c"
ARTIFACT_ID = 17841401048
ARTIFACT_BYTES = 392606497
ARTIFACT_SHA = "e23e0e9fad79383189fa880d72e9e131785cd479d4c2cb3e64d97e0277cab848"
PARSER_RELATIVE = "prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "3e7dd41c330c7049c4fb6e2d33b72605edd0112effe3745184a1f5e1f7cd028f"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior444_files"].items():
    bootstrap_pin(HERE/"prior444"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior444/intake_reuse444.py"
bootstrap_pin(_path, BASE444_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted461_base444", _path)
base444 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base444)
helpers, prior, original = base444.helpers, base444.prior, base444.original
sha, digest, require, pinned = base444.sha, base444.digest, base444.require, base444.pinned
put, atomic_json, timestamp = base444.put, base444.atomic_json, base444.timestamp
exact_zip_bytes, validate_imports = base444.exact_zip_bytes, base444.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base444.BUILD_SHA, base444.PARSER_SHA, base444.LIMITS
LEAN_SHA, CHECKER_SHA = base444.LEAN_SHA, base444.CHECKER_SHA
CORE444_SHA = base444.CORE444_SHA
history_helpers = base444.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact461-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51765564354 and CONFIG["job"] == 160030557938
        and CONFIG["source_commit"] == "d3c742cb6c50ffeeef4e63277ffe66cbcfbc6687"
        and CONFIG["core461_sha256"] == CORE461_SHA and CONFIG["core444_sha256"] == CORE444_SHA
        and CONFIG["prior444_adapter_sha256"] == BASE444_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior444_files"]) == 756
        and len(CONFIG["prior_history_members"]) == 4360
        and COHORT["label"] == "completion31"
        and len(COHORT["files"]) == 151
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (45, 80, 17, 28, 6, 22)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact461 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))


def history(work):
    return work/"prior_completion31"


def file_pin(name):
    return COHORT["files"][name]["sha256"]


def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior444 history size differs")
        put(work/relative, raw)


def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior444 history changed")


def verify_prior444_intake(data, rows):
    intake = data["intake.json"]
    expected = base444.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted444.json")
            and data["accepted444.json"] == rows,
            "Original444 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted444.json"), "exact_reused_pairs":444,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original444 reuse preparation differs")


def validate_source_tree(work, tree, plan):
    require(tree == CONFIG["source_tree_contract"],
            "Original exact source-tree contract differs")
    require(tree["schema"] == "p196-completion31-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL101_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted444_core_sha256"] == CORE444_SHA
            and tree["source_commit"] == plan["source_commit"] == "b22d15729847a0c1426bcc9da8dc617343092abc"
            and tree["source_tree"] == plan["source_tree"] == "27020c645fe9eb7608f9560f4957c5024ef07a1d"
            and tree["source_subtree"] == "5b33ea75a7f94d38ded460e26959a415a0e0d450"
            and tree["source_packet_file_count"] == len(tree["actual_tree_file_readbacks"]) == 101
            and tree["source_packet_utf8_bytes"] == 1813757
            and tree["accepted_count"] == 444 and tree["new_module_count"] == 45
            and tree["endpoint_audit_count"] == 80
            and tree["new_registry_roots"] == CONFIG["new_registry_roots"]
            and len(tree["new_registry_roots"]) == 6
            and len(tree["accepted_direct_dependencies"]) == 30
            and tree["accepted_modules_selected"] == 0
            and tree["source_frozen_revision"] == 2
            and tree["complete_endpoint_statement_count"] == 80
            and tree["complete_endpoint_statements_sha256"]
                == file_pin("source_publication/endpoint_statements.json")
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False and tree["source_frozen_bytes_modified"] is False
            and tree["selected_lean_sources_modified"] is False and tree["registry_modified"] is False
            and tree["all_selected_proof_checks"] == "PENDING"
            and all(tree[k] == 0 for k in ["compiler_calls","checker_calls","numeric_queries",
                "intake_calls","accepted_object_reads","accepted_proof_reruns"]),
            "Original immutable source-tree binding differs")
    require(tree["sole_parent"] is None and len(tree["parents"]) == 9
            and tree["primary_parent"] == tree["parents"][0]
            and tree["additional_parents"] == tree["parents"][1:],
            "Original source nine-parent ancestry differs")
    prefix = tree["source_prefix"]+"/"
    names, total_bytes = [], 0
    for bound in tree["actual_tree_file_readbacks"]:
        require(bound["path"] == prefix+bound["relative_path"] and bound["exact"] is True
                and bound["source_sha256"] == bound["sha256"]
                and bound["git_blob_sha"] == bound["git_blob"],
                "Original source-tree path/alias/result differs")
        name = "source_publication/"+bound["relative_path"]
        require(name in COHORT["files"]
                and COHORT["files"][name]["sha256"] == bound["source_sha256"]
                and COHORT["files"][name]["bytes"] == bound["utf8_bytes"],
                "Preserved source-publication pin differs")
        raw = pinned(history(work)/name, bound["source_sha256"])
        require(len(raw) == bound["utf8_bytes"]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == bound["git_blob_sha"],
                "Original source Git blob differs")
        names.append(name); total_bytes += len(raw)
    require(len(names) == len(set(names)) == 101 and total_bytes == 1813757
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete101 publication differs")
def validate_peer_review(work, data, tree):
    wrapper = data["control_publication/activation/peer_review.json"]
    require(wrapper == CONFIG["peer_review_contract"],
            "Original exact embedded peer contract differs")
    wc, wp = wrapper["candidate"], wrapper["pins"]
    require(wrapper["schema"] == "p196-completion31-independent-controller-review/v1"
            and wrapper["status"] == "PASS_CLOUD_SOURCE_CONTROL_AND_ACTUAL_TREE_REVIEW_HOSTED_RUNTIME_PENDING"
            and wc["commit"] == "7bb94ca2292ceea358ae17dd84e85f62dece522f"
            and wc["tree"] == "d8ec7d8cc1895127e46e42f3a239ab48bac1a92d"
            and wc["sole_parent"] == "1d5308b98a7f7a58f522cce9c6afcaa359dde430"
            and wrapper["p196_decided"] is False,
            "Original embedded peer scope differs")
    for key, name in [("runner","original_controller.py"),
                      ("validator","original_hosted_validator.py"),
                      ("control_manifest","original_control_manifest.json"),
                      ("workflow","original_workflow.yml")]:
        require(wp[key]["sha256"] == file_pin(name)
                and wp[key]["bytes"] == COHORT["files"][name]["bytes"]
                and wp[key]["exact"] is True,
                "Original peer executable pin differs")
        raw = pinned(history(work)/name, file_pin(name))
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                == wp[key]["blob"], "Original peer executable Git identity differs")
    source, intake = wrapper["source"], wrapper["intake"]
    require(source["commit"] == tree["source_commit"]
            and source["subtree"] == tree["source_subtree"]
            and source["binding_sha256"] == file_pin("source_tree_binding.json")
            and source["independent_review_sha256"]
                == file_pin("control_publication/source_independent_review.json")
            and source["unchanged_in_candidate"] is True
            and (source["file_count"],source["modules"],source["endpoints"],
                 source["roots"],source["direct_accepted_tuples"]) == (101,45,80,6,30)
            and intake["commit"] == "c2d8a78344a29d6fa1a69b0fec5861de252ecd03"
            and intake["subtree"] == "fa11a42517f256ef1bd03119820aa1896e079f3f"
            and intake["binding_sha256"] == file_pin("control_publication/intake_publication_binding.json")
            and intake["independent_review_sha256"] == file_pin("intake_independent_review.json")
            and intake["unchanged_in_candidate"] is True
            and intake["file_count"] == 756 and intake["accepted_pairs"] == 444
            and intake["artifact"] == base444.CONFIG["artifact"],
            "Original peer source/intake binding differs")
    validation = wrapper["validation"]
    require(validation["checks"] == 940 and validation["all_passed"] is True
            and validation["actual_current_controller_files"] == 24
            and validation["current_review_closure_files"] == 882
            and validation["execution_pin_files"] == 866
            and all(validation[key] is True for key in
                ["source101_and_intake756_subtrees_unchanged","full45_source_rows_and80_audits_exact",
                 "all444_accepted_excluded","full_six_root_and30_direct_arrays_exact",
                 "gate_targets_read_plan_main_byte_identical_to_corrected30",
                 "corrected30_baseline13_ast_review_adopted","actual_workflow_blob_bound",
                 "source_binding_schema_satisfied"])
            and validation["first_current_hosted_ast_import_runtime"] == "PENDING_BLOCKING_WORKFLOW_STEP"
            and all(value == 0 for value in wrapper["execution"].values())
            and wrapper["narrow_final_review_sha256"]
                == file_pin("control_publication/activation/narrow_workflow_review.json"),
            "Original peer historical validation context differs")
    limits = wrapper["limits"]
    require(all(limits[k] == v for k,v in LIMITS.items())
            and limits["job_minutes"] == 360 and limits["target_gate_minutes"] == 330,
            "Original peer limits differ")
    contract = wrapper["gate_contract"]
    require(contract["accepted_compilation"] == contract["accepted_replay"] == 0
            and all(contract[key] is True for key in
                ["single_original_archive","each_new_source_requires_same_object_official_replay",
                 "imported_endpoint_audits_required","standard_axiom_allowlist_unchanged",
                 "failed_objects_quarantined","dependents_blocked","independent_targets_continue",
                 "full_partial_receipts_retained","whole_gate_failure_preserves_individual_passes"]),
            "Original peer proof boundary differs")
    intent = data["control_publication/activation/activation_intent.json"]
    require(intent["schema"] == "p196-completion31-one-run-activation-intent/v1"
            and intent["parent_candidate"] == wc["commit"] and intent["base_tree"] == wc["tree"]
            and intent["activation_records"] == 8
            and (intent["accepted_pairs"],intent["new_modules"],intent["new_endpoints"]) == (444,45,80)
            and intent["original30_reexecution"] is False and intent["branch_creation_count"] == 1
            and intent["expected_run_attempt"] == 1,
            "Original single activation intent differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin == CONFIG["supplemental_origin_contract"]
            and origin["archive_members"] is False
            and origin["original_terminal_commit"] == "0dbde21193405682b5aa2665474306f1d8740695"
            and len(origin["files"]) == 3 and len(CONFIG["supplemental_git_files"]) == 4,
            "Later independent acceptance evidence origin differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Later acceptance evidence pin differs")
def load_cohort_controls(work, accepted444):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion31 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 32
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    require(sum(member.startswith("published_controls/activation/") for member in control_members) == 8,
            "Original eight activation records differ")
    verify_prior444_intake(data, accepted444)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = data["control_publication/activation/peer_review.json"]
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion31-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 444 and manifest['accepted444_core_sha256'] == CORE444_SHA
            and manifest["new_module_count"] == len(targets) == 45
            and manifest["endpoint_audit_count"] == 80
            and manifest["total_module_count"] == 489
            and sum(len(r["endpoints"]) for r in targets) == 80
            and set(registry) == {COHORT["registry_key"]}, 'Original completion31 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == len(tree["new_registry_roots"]) == 6
            and derived_roots == set(tree["new_registry_roots"])
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion31 registry differs')
    available = {r["module"] for r in accepted444}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion31 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact444-completion31-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE444_ADAPTER_SHA
            and plan['core444_sha256'] == CORE444_SHA
            and plan["reuse_cohort_binding_sha256"] == base444.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 45 and plan["new_endpoints"] == 80
            and plan["accepted"] == accepted444 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base444.GATE_SHA
            and plan["prior_artifact_id"] == base444.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base444.ARTIFACT_SHA
            and plan['completion30_original_bindings_sha256'] == base444.ORIGINAL_BINDINGS_SHA,
            'Original completion31 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":444, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":45, "new_endpoints":80}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted444_core_sha256'] == CORE444_SHA
            and review["source_bindings"] == projected
            and review['original_completion30_gate_sha256'] == base444.GATE_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted444_core_sha256'] == CORE444_SHA
            and review["accepted_context"]['completion30']["original_gate_sha256"] == base444.GATE_SHA
            and review["accepted_context"]['completion30']["original_run"] == base444.CONFIG["run"]
            and review["accepted_context"]['completion30']["original_job"] == base444.CONFIG["job"]
            and review["accepted_context"]['completion30']["original_artifact"] == base444.ARTIFACT_ID
            and review["accepted_context"]['completion30']["new_original_passes"] == 5
            and review["accepted_context"]['completion30']["new_original_endpoint_audits"] == 11
            and review["accepted_context"]['completion30']["previous_accepted_count"] == 439
            and review["accepted_context"]['completion30']["whole_original_gate_passed"] is False
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == CONFIG["accepted_context"]
            and review["accepted_context"]["all_selected_proof_checks"] == "PENDING"
            and all(review["accepted_context"][key] == 0 for key in
                ["checker_calls","compiler_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted444}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 30
            and tree["accepted_direct_dependencies"] == review["accepted_direct_dependencies"],
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted444-independent-intake-review/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE444_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == base444.CONFIG_SHA
            and intake_review["pins"]["accepted444_core_sha256"] == CORE444_SHA
            and intake_review["pins"]["original_bindings_sha256"] == base444.ORIGINAL_BINDINGS_SHA
            and intake_review["original_evidence"]["gate_sha256"] == base444.GATE_SHA
            and intake_review["current_adapter_runtime_metadata_validated"] is False
            and intake_review["accepted_proof_reruns"] == 0,
            "Original444 independent intake review differs")
    validate_peer_review(work, data, tree)
    require(controls["schema"] == "p196-exact444-completion31-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (444,45,80),
            "Original control manifest boundary differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion31-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (866, 101, 756, 444, 45, 80, 30)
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
            and gate["accepted_object_pairs_unchanged"] == 444
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 17 and gate["endpoint_audits_checked"] == 28
            and gate["requested_endpoint_audits"] == 80
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 45 and gate["p196_decided"] is False,
            'Original terminal completion31 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted444}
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
            raise ValueError('Incomplete original target cannot enter exact461')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 28,
            "Original terminal partition differs")
    return targets, gate, passed


def accepted_rows(work):
    verify_prior_history(work)
    accepted444 = base444.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted444)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted444)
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
                'Accepted461 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 461, 'Accepted461 count differs')
    core = json_pin(HERE/'accepted461_core.json', CORE461_SHA)
    require(core["schema"] == 'p196-exact461-accepted-source-object-pairs/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 444 and core["previous_core_sha256"] == CORE444_SHA
            and core["individual_passes"] == 17 and core["individual_endpoint_audits"] == 28
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact461 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/"original_completion31_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["schema"] == "p196-original-completion31-individual-outcomes/v1"
            and bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_bytes"] == ARTIFACT_BYTES
            and bindings["artifact_sha256"] == ARTIFACT_SHA and bindings["gate_sha256"] == GATE_SHA
            and bindings["run"] == CONFIG["run"] and bindings["job"] == CONFIG["job"]
            and bindings["source_commit"] == CONFIG["source_commit"]
            and bindings["accepted444_core_sha256"] == CORE444_SHA
            and bindings["accepted461_core_sha256"] == CORE461_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["source_manifest_sha256"] == file_pin("target_manifest.json")
            and bindings["source_registry_sha256"] == file_pin("registry.json")
            and bindings["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and bindings["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and bindings["published_source_file_count"] == 101
            and bindings["published_peer_review_files"] == 0
            and bindings["published_control_file_count"] == 32
            and bindings["published_activation_records_in_controls"] == 8
            and bindings["accepted_prior_pairs_unchanged"] == 444
            and bindings["individual_passes"] == 17 and bindings["individual_endpoint_audits"] == 28
            and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"]
            and bindings["accepted_new_modules"] == COHORT["passed"]
            and bindings["p196_decided"] is False,
            "Original preservation binding differs")
    require(len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 17,
            "Preserved accepted addition count differs")
    for bound, (row, record) in zip(CONFIG["new_original_tuple_receipts"], passed):
        require(all(bound[k] == row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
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
                'Exact461 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion31 target entered exact461')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted461 context')


def evidence_pins():
    pins = {"prior444/"+rel:pin["sha256"] for rel,pin in CONFIG["prior444_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted461_core.json":CORE461_SHA,
        "original_completion31_bindings.json":ORIGINAL_BINDINGS_SHA,"intake_reuse461.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins


def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"),"gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False,"original_accepted_pairs":444,
        "individual_passes":17,"individual_endpoint_audits":28,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}


def intake_fields():
    return {"schema":"p196-exact461-single-artifact-reuse-intake/v1",
        "status":"EXACT461_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior444_original_cohort":base444.original_summary(),
        "reused_pair_count":461,"previously_accepted_pair_count":444,
        "individual_passes_reused":17,"individual_endpoint_audits_preserved":28,
        "original_failed_targets_preserved":6,"original_blocked_targets_preserved":22,
        "preserved_prior444_history_files":len(CONFIG["prior_history_members"]),"observed_core_sha256":CORE461_SHA,
        "preserved_current_source_files":101,"preserved_current_peer_review_files":0,
        "preserved_current_control_files":32,"preserved_preflight_history_files":0,
        "preserved_current_activation_files":8,"supplemental_git_peer_review_files":0,
        "supplemental_git_original_acceptance_records":3,
        "original_peer_review_embedded_in_activation":True,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "original_peer_review_sha256":file_pin("control_publication/activation/peer_review.json"),
        "metadata_recovery_report_sha256":CONFIG["metadata_recovery"]["report_sha256"],
        "previous_core_sha256":CORE444_SHA,"controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA,"base444_adapter_sha256":BASE444_ADAPTER_SHA,
        "original_bindings_sha256":ORIGINAL_BINDINGS_SHA,
        "trusted_build_sha256":BUILD_SHA,"parser_sha256":PARSER_SHA,
        "parser_relative_path":"evidence/"+PARSER_RELATIVE,
        "lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,"limits":LIMITS,
        "accepted_source_compilations":0,"accepted_object_replays":0,
        "new_source_compilations":0,"new_object_replays":0,"endpoint_audits_executed":0,
        "new_mathematical_credit":False,"target_cohort":None,
        "unknown75487":"HISTORICAL_UNKNOWN_NOT_RESUMED"}


def prepare(args):
    work = Path(args.work).resolve()
    archive_path = Path(args.artifact).resolve()
    require(work != HERE and work not in HERE.parents and HERE not in work.parents,
            "Fresh work overlaps frozen controls")
    require(work != archive_path and work not in archive_path.parents,
            "Fresh work overlaps the original artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            'Original completion31 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted461_parser')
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
    atomic_json(work/'accepted461.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted461.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted461.json'), "exact_reused_pairs":461,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")


def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted461 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted461.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted461 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted461_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion31 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
