#!/usr/bin/env python3
"""Reuse exact506 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = '937306cd00c6d3d6a9054157c50d848dd85e7ff63bbdeba1ae2ca14f25d72088'
CORE501_SHA = '794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77'
CORE506_SHA = 'cca8c6d63a224f00abb825f96c45bfce19d46fec775cb708a0a0171d39e2dc57'
BASE501_ADAPTER_SHA = '96e1953200d5fcb5492d6cdf3359487f82c53fd04d59d8a84422e7472e4ae5e4'
BASE501_CONFIG_SHA = '8ecf35c34687d7245721ef24967d88febbcf58457c9eb8efa84ad310abc43a94'
GATE_SHA = '089ed8565bcc1be7507d16f4af4c8c7661e47c16afd892f6550922797ddacd94'
ARTIFACT_ID = 17860712870
ARTIFACT_BYTES = 153528871
ARTIFACT_SHA = 'c4db6749790229c5ad5781f816f1c6cd2e630cf7046b4861e15560def4a7cca1'
PARSER_RELATIVE = 'helpers/lean_source.py'
BUILDER_RELATIVE = 'helpers/build.py'
ORIGINAL_BINDINGS_SHA = 'abe50a906262191be2970b237ff2c5d5a52eec67bef5141b796fe73e28c03698'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _relative, _pin in CONFIG["evidence_files"].items():
    bootstrap_pin(HERE/_relative, _pin["sha256"], _pin["bytes"])
_path = HERE/"helpers/cohort_history.py"
_spec = importlib.util.spec_from_file_location("p196_accepted506_history_helpers", _path)
history_helpers = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(history_helpers)
helpers = history_helpers.helpers
prior = helpers
original = helpers.original
sha, digest, require, pinned = helpers.sha, helpers.digest, helpers.require, helpers.pinned
put, atomic_json, timestamp = helpers.put, helpers.atomic_json, helpers.timestamp
exact_zip_bytes, validate_imports = helpers.exact_zip_bytes, helpers.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = helpers.BUILD_SHA, helpers.PARSER_SHA, helpers.LIMITS
LEAN_SHA, CHECKER_SHA = helpers.LEAN_SHA, helpers.CHECKER_SHA
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact506-checkpoint-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID,"bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51818078399 and CONFIG["job"] == 160198367334
        and CONFIG["source_commit"] == "e93ebf8f64f29fc8703b26f482e685a881cb9adc"
        and CONFIG["core506_sha256"] == CORE506_SHA and CONFIG["core501_sha256"] == CORE501_SHA
        and CONFIG["prior501_adapter_sha256"] == BASE501_ADAPTER_SHA and CONFIG["prior501_config_sha256"] == BASE501_CONFIG_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and CONFIG["checkpoint_manifest_sha256"] == COHORT["files"]["accepted501.json"]["sha256"]
        and len(CONFIG["prior_history_members"]) == 6 and len(CONFIG["evidence_files"]) == 173
        and COHORT["label"] == "completion36" and len(COHORT["files"]) == 98
        and (COHORT["new_modules"],COHORT["new_endpoints"],len(COHORT["passed"]),COHORT["passed_endpoints"],len(COHORT["failed"]),len(COHORT["blocked"])) == (24,61,5,13,2,17)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen compact exact506 checkpoint scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/"prior_completion36"

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior501 history size differs")
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior501 history changed")

def checkpoint_rows(work):
    """Adopt the byte-pinned native501 manifest, preserving every historical row field."""
    rows = json_pin(history(work)/"accepted501.json", file_pin("accepted501.json"))
    core = json_pin(HERE/"accepted501_core.json", CORE501_SHA)
    intake = json_pin(history(work)/"intake.json", file_pin("intake.json"))
    status = json_pin(history(work)/"reuse_prepare_status.json", file_pin("reuse_prepare_status.json"))
    require(len(rows) == 501 and core["schema"] == "p196-exact501-core-from-original35/v1"
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            "Native501 checkpoint differs from its adopted ordered core")
    require(intake["schema"] == "p196-exact501-single-artifact-reuse-intake/v1"
            and intake["status"] == "EXACT501_REUSED_ZERO_PROOF_EXECUTION"
            and intake["accepted_manifest_sha256"] == file_pin("accepted501.json")
            and intake["controller_sha256"] == BASE501_ADAPTER_SHA
            and intake["cohort_binding_sha256"] == BASE501_CONFIG_SHA
            and intake["observed_core_sha256"] == CORE501_SHA
            and intake["reused_pair_count"] == 501
            and intake["artifact_id"] == core["original_artifact"] == 17855232578
            and intake["artifact_sha256"] == core["original_artifact_sha256"]
            and intake["prior_gate_receipt_sha256"] == core["original_gate_receipt_sha256"]
            and intake["trusted_build_sha256"] == BUILD_SHA and intake["parser_sha256"] == PARSER_SHA
            and intake["lean_sha256"] == LEAN_SHA and intake["checker_sha256"] == CHECKER_SHA
            and intake["limits"] == LIMITS and intake["target_cohort"] is None
            and intake["new_mathematical_credit"] is False
            and all(intake[k] == 0 for k in ["accepted_source_compilations","accepted_object_replays",
                "new_source_compilations","new_object_replays","endpoint_audits_executed"]),
            "Original successful501 native intake differs")
    require(status == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted501.json"),"exact_reused_pairs":501,
        "source_compilations":0,"object_replays":0,"endpoint_audits_executed":0,"new_target_cohort":None},
        "Original successful501 reuse status differs")
    return rows


def evidence_document(relative):
    return json_pin(HERE/relative, CONFIG["evidence_files"][relative]["sha256"])


def validate_source_tree(work, data, plan):
    tree = data["source_tree_binding.json"]
    contract = CONFIG["source_binding_contract"]
    require(tree["schema"] == "p196-completion36-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL952_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["source_commit"] == plan["source_commit"] == contract["commit"]
            and tree["source_tree"] == plan["source_tree"] == contract["tree"]
            and tree["source_subtree"] == contract["subtree"]
            and tree["source_packet_file_count"] == len(tree["actual_tree_file_readbacks"]) == 952
            and tree["source_packet_utf8_bytes"] == 13769288
            and tree["accepted_count"] == 501 and tree["new_module_count"] == 24
            and tree["endpoint_audit_count"] == tree["complete_endpoint_statement_count"] == 61
            and tree["accepted501_core_sha256"] == CORE501_SHA
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["inventory_sha256"] == file_pin("source_publication/inventory.json")
            and tree["complete_endpoint_statements_sha256"] == file_pin("source_publication/endpoint_statements.json")
            and tree["source_frozen_revision"] == 2 and tree["accepted_modules_selected"] == 0
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["all_selected_proof_checks"] == "PENDING"
            and all(tree[k] is False for k in ["source_frozen_bytes_modified","selected_lean_sources_modified","registry_modified","branch_or_ref_updated"])
            and all(tree[k] == 0 for k in ["compiler_calls","checker_calls","numeric_queries","intake_calls","accepted_object_reads","accepted_proof_reruns"]),
            "Original source immutable binding differs")
    require(tree["parents"] == [tree["sole_parent"]] and tree["additional_parents"] == []
            and tree["sole_parent"] == "cabcae1a481ac31387b957c66f718aa6b26928e5",
            "Original source ancestry differs")
    inventory = data["source_publication/inventory.json"]
    declared = {r["path"]:{"sha256":r["sha256"],"utf8_bytes":r["utf8_bytes"]} for r in inventory["files"]}
    require(len(declared) == len(inventory["files"]) == inventory["file_count_excluding_inventory"] == 951,
            "Original source inventory differs")
    declared["inventory.json"] = {"sha256":file_pin("source_publication/inventory.json"),
                                  "utf8_bytes":COHORT["files"]["source_publication/inventory.json"]["bytes"]}
    bound = {}
    for row in tree["actual_tree_file_readbacks"]:
        name = row["relative_path"]
        require(name not in bound and row["path"] == row["full_path"] == tree["source_prefix"]+"/"+name
                and row["exact"] is True and row["source_sha256"] == row["sha256"]
                and row["git_blob_sha"] == row["git_blob"]
                and declared.get(name) == {"sha256":row["sha256"],"utf8_bytes":row["utf8_bytes"]},
                "Original source inventory/tree tuple differs")
        bound[name] = row
    require(set(bound) == set(declared) and sum(r["utf8_bytes"] for r in bound.values()) == 13769288,
            "Complete original source publication ledger differs")
    for row in plan["new_targets"]:
        b = bound[row["source_path"]]
        raw = pinned(history(work)/"records"/row["module"].replace(".","_")/"source.lean", row["source_sha256"])
        require(b["sha256"] == row["source_sha256"] and len(raw) == b["utf8_bytes"] == row["source_utf8_bytes"]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == b["git_blob_sha"],
                "Original selected source bytes differ from the immutable Git binding")


def validate_peer_review(work, data):
    final = evidence_document("original_peer/root/review.json")
    adopted = evidence_document("original_peer/root/current_publication_adoption.json")
    peer = evidence_document("original_peer/environment/review.json")
    contract = CONFIG["controller_binding_contract"]
    require(final["schema"] == "p196-completion36-root-final-activation-review/v1"
            and final["status"] == "PASS_READY_FOR_ONE_NATIVE_GATE_AFTER_REVIEW_PUBLICATION"
            and final["candidate"]["commit"] == adopted["commit"] == contract["commit"]
            and final["candidate"]["tree"] == adopted["tree"] == contract["tree"]
            and final["candidate"]["controller_subtree"] == adopted["controller_subtree"] == contract["subtree"]
            and final["candidate"]["parent"] == adopted["parent"] == CONFIG["source_binding_contract"]["commit"]
            and final["immutable_inputs"] == {"intake_commit":"cabcae1a481ac31387b957c66f718aa6b26928e5",
                "intake_files":1004,"source_commit":CONFIG["source_binding_contract"]["commit"],"source_files":952,
                "execution_pins":1966,"selected_modules":24,"endpoint_audits":61,"accepted_reused":501,
                "accepted_modules_selected":0,"direct_accepted_tuples":13,"terminal_roots":5}
            and final["native_result"] == "PENDING" and final["p196_decided"] is False
            and final["review_does_not_authorize_accepted_proof_reexecution"] is True,
            "Original final Root approval boundary differs")
    require(peer["schema"] == "p196-completion36-environment-independent-final-integration-review/v1"
            and peer["status"] == "PASS_STATIC_CURRENT_COMMIT_SOURCE_WORKFLOW_AND_INTEGRATION"
            and peer["blockers"] == []
            and final["environment_independent_review"]["sha256"] == CONFIG["evidence_files"]["original_peer/environment/review.json"]["sha256"]
            and final["environment_independent_review"]["checks"] == 6052,
            "Original independent controller review differs")
    names = {"completion36_runner.py":"original_controller.py","validate_static.py":"original_hosted_validator.py",
        "control_manifest.json":"original_control_manifest.json","workflow.yml.txt":"original_workflow.yml",
        "intake_independent_review.json":"intake_independent_review.json","source_tree_binding.json":"source_tree_binding.json",
        "source_interface_review.json":"source_interface_review.json"}
    for name, alias in names.items():
        require(final["pins"][name] == file_pin(alias), "Original Root controller pin differs")
    require(adopted["status"] == "PASS_ACTUAL_CURRENT_COMMIT_ALL77_FILE_IDENTITIES_AND_WORKFLOW_CONTENT"
            and adopted["controller_files"] == len(adopted["files"]) == 76
            and adopted["all_modes_paths_sizes_and_blobs_exact"] is True
            and adopted["active_workflow_content_exact"] is True,
            "Original current controller publication adoption differs")
    found = set()
    for row in adopted["files"]:
        name = "control_publication/"+row["path"]
        require(name not in found and name in COHORT["files"] and row["mode"] == "100644",
                "Original controller path/mode differs")
        raw = pinned(history(work)/name, file_pin(name))
        require(len(raw) == row["size"] and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["sha"],
                "Original controller actual Git blob differs")
        found.add(name)
    require(found == {n for n in COHORT["files"] if n.startswith("control_publication/")},
            "Original complete76 controller files differ")
    workflow = pinned(history(work)/"original_workflow.yml", file_pin("original_workflow.yml"))
    require(hashlib.sha1(b"blob "+str(len(workflow)).encode()+b"\0"+workflow).hexdigest() == adopted["workflow_git_blob"],
            "Original active workflow content differs")
    prior_publication = data["control_publication/intake_publication_binding.json"]
    require(prior_publication["commit"] == "cabcae1a481ac31387b957c66f718aa6b26928e5"
            and prior_publication["subtree"] == "eb4e0efdf4e5ef08926f56e58c65fa94b6c27669"
            and prior_publication["file_count"] == prior_publication["published_file_count"] == 1004
            and prior_publication["accepted_pairs"] == 501
            and prior_publication["manifest_sha256"] == CONFIG["evidence_files"]["baseline501/control_manifest.json"]["sha256"],
            "Original complete501 checkpoint publication differs")


def load_cohort_controls(work, accepted501):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original36 control size differs")
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == "p196-completion36-source-manifest/v1"
            and manifest["status"] == "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["source_revision"] == 2 and manifest["accepted_count"] == 501
            and manifest["accepted501_core_sha256"] == CORE501_SHA
            and manifest["new_module_count"] == len(targets) == 24
            and manifest["endpoint_audit_count"] == sum(len(r["endpoints"]) for r in targets) == 61
            and manifest["total_module_count"] == 525 and set(registry) == {COHORT["registry_key"]},
            "Original36 frozen source scope differs")
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(endpoints) == len(set(endpoints))
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and roots == set(tree["new_registry_roots"]) == set(CONFIG["new_registry_roots"]) and len(roots) == 5,
            "Original36 complete endpoint registry differs")
    available = {r["module"] for r in accepted501}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".","/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                "Original36 source/import order differs")
        available.add(row["module"])
    require(plan["schema"] == "p196-exact501-completion36-plan/v1"
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["accepted"] == data["accepted501.json"] == accepted501 and plan["new_targets"] == targets
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE501_ADAPTER_SHA
            and plan["core501_sha256"] == CORE501_SHA and plan["reuse_cohort_binding_sha256"] == BASE501_CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json") and plan["registry_sha256"] == file_pin("registry.json")
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == [] and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 24 and plan["new_endpoints"] == 61
            and plan["prior_gate_receipt_sha256"] == data["intake.json"]["prior_gate_receipt_sha256"]
            and plan["prior_artifact_id"] == data["intake.json"]["artifact_id"]
            and plan["prior_artifact_sha256"] == data["intake.json"]["artifact_sha256"]
            and plan["completion35_original_bindings_sha256"] == CONFIG["evidence_files"]["baseline501/original_completion35_bindings.json"]["sha256"],
            "Original36 plan/tool/reuse binding differs")
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"),"intake_receipt_sha256":file_pin("intake.json"),"exact_reused_pairs":501,
        "accepted_to_compile":0,"accepted_replays":0,"new_modules":24,"new_endpoints":61},
        "Original36 target preparation differs")
    projected = [{k:r[k] for k in ["module","source_path","target_source_path","source_sha256","source_utf8_bytes","imports","endpoints"]} for r in targets]
    require(review["schema"] == "p196-completion36-source-interface-review/v1"
            and review["status"] == "PASS_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["source_revision"] == 2 and review["source_bindings"] == projected
            and review["manifest_sha256"] == file_pin("target_manifest.json") and review["registry_sha256"] == file_pin("registry.json")
            and review["accepted501_core_sha256"] == CORE501_SHA
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == manifest["accepted_context"] == CONFIG["accepted_context"]
            and review["all_selected_proof_checks"] == "PENDING" and review["p196_decided"] is False,
            "Original36 complete source review differs")
    by_name = {r["module"]:r for r in accepted501}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"] == tree["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 13,
            "Original36 direct accepted dependencies differ")
    for row in review["accepted_direct_dependencies"]:
        require(row == {k:by_name[row["module"]][k] for k in FIELDS}, "Original36 accepted dependency tuple differs")
    validate_source_tree(work, data, plan)
    validate_peer_review(work, data)
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted501-independent-review-standard-interface/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE501_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == BASE501_CONFIG_SHA
            and intake_review["pins"]["accepted501_core_sha256"] == CORE501_SHA
            and intake_review["original_evidence"]["gate_sha256"] == plan["prior_gate_receipt_sha256"]
            and intake_review["proof_calls"] == intake_review["adapter_function_calls"] == 0,
            "Original501 independent standard review differs")
    controls = data["original_control_manifest.json"]
    require(controls["schema"] == "p196-exact501-completion36-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (501,24,61),
            "Original36 control manifest differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == "p196-completion36-hosted-static-validation/v1"
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and (static["input_files"],static["source_files"],static["intake_files"],static["accepted_pairs"],static["new_modules"],static["endpoints"],static["accepted_direct_dependencies"]) == (1966,952,1004,501,24,61,13)
            and static["actual_source_tree_binding_required"] is True and static["full_reviewed_rows_and_aggregate_projection_match"] is True
            and static["gate_function_identical_to_reviewed_completion13"] is True and static["read_plan_identical"] is True
            and static["prepare_calls"] == static["read_intake_calls"] == static["artifact_downloads"] == static["subprocess_calls"] == 0
            and static["proof_execution"] is False and static["p196_decided"] is False,
            "Actual original36 blocking static validation differs")
    require(gate["schema"] == "p196-new-cohort-independent-target-gate/v1"
            and gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == file_pin("plan.json") and gate["intake_receipt_sha256"] == file_pin("intake.json")
            and gate["prior_gate_receipt_sha256"] == plan["prior_gate_receipt_sha256"]
            and gate["accepted_object_pairs_unchanged"] == 501
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 5 and gate["endpoint_audits_checked"] == 13
            and gate["requested_endpoint_audits"] == 61 and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 24 and gate["p196_decided"] is False,
            "Original36 terminal gate differs")
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted501}
    for row, record in zip(targets, gate["targets"]):
        require(all(record[k] == row[k] for k in ["module","source_sha256","endpoints"]), "Original36 target binding differs")
        missing = [d for d in row["imports"] if d.startswith("P196.") and d not in available]
        if record["status"] == "PASSED":
            require(not missing, "Original36 pass lacks an accepted import")
            passed.append((row,record)); available.add(row["module"])
        elif record["status"] == "FAILED_NOT_ACCEPTED":
            require(not missing, "Original36 failed target should have been blocked")
            failed.append(row["module"])
        elif record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
            require(missing and record["missing_imports"] == missing, "Original36 blocked imports differ")
            blocked.append(row["module"])
        else:
            raise ValueError("Incomplete original36 target cannot enter exact506")
    require([r["module"] for r,_ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r,_ in passed) == 13, "Original36 terminal partition differs")
    return targets, gate, passed


def accepted_rows(work):
    verify_prior_history(work)
    accepted501 = checkpoint_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted501)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted501)
    for row, record in passed:
        name = row["module"]
        rows.append({"module":name,"source_sha256":row["source_sha256"],
            "object_sha256":record["object_sha256"],"imports":row["imports"],
            "source_relative":name.replace(".","/")+".lean","object_relative":name.replace(".","/")+".olean",
            "endpoints":row["endpoints"],"acceptance_receipt_sha256":record["builder_receipt_sha256"],
            "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"],
            "prior_gate_receipt_sha256":GATE_SHA,"original_artifact_id":ARTIFACT_ID,
            "recovery_action":"EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"})
    seen = set()
    for row in rows:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in seen
                and row["source_relative"] == row["module"].replace(".","/")+".lean"
                and row["object_relative"] == row["module"].replace(".","/")+".olean"
                and all(not d.startswith("P196.") or d in seen for d in row["imports"]),
                "Accepted506 duplicate/order/path/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 506, "Accepted506 count differs")
    core = json_pin(HERE/"accepted506_core.json", CORE506_SHA)
    require(core["schema"] == "p196-exact506-core-from-original36/v1"
            and core["original_artifact"] == ARTIFACT_ID and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 501 and core["previous_core_sha256"] == CORE501_SHA
            and core["individual_passes"] == 5 and core["individual_endpoint_audits"] == 13
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            "Exact506 core differs from the original native checkpoint and receipts")
    bindings = json_pin(HERE/"original_completion36_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["schema"] == "p196-original-completion36-individual-outcomes/v1"
            and bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_bytes"] == ARTIFACT_BYTES
            and bindings["artifact_sha256"] == ARTIFACT_SHA and bindings["gate_sha256"] == GATE_SHA
            and bindings["run"] == CONFIG["run"] and bindings["job"] == CONFIG["job"]
            and bindings["source_commit"] == CONFIG["source_commit"]
            and bindings["accepted501_core_sha256"] == CORE501_SHA and bindings["accepted506_core_sha256"] == CORE506_SHA
            and bindings["accepted501_manifest_sha256"] == file_pin("accepted501.json")
            and bindings["source_manifest_sha256"] == file_pin("target_manifest.json")
            and bindings["source_registry_sha256"] == file_pin("registry.json")
            and bindings["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and bindings["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["published_source_file_count"] == 952 and bindings["published_control_file_count"] == 76
            and bindings["accepted_prior_pairs_unchanged"] == 501 and bindings["individual_passes"] == 5
            and bindings["individual_endpoint_audits"] == 13 and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"] and bindings["blocked_modules"] == COHORT["blocked"]
            and bindings["accepted_new_modules"] == COHORT["passed"]
            and bindings["whole_original_gate_passed"] is False and bindings["p196_decided"] is False,
            "Original36 preservation binding differs")
    require(len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 5, "Original36 accepted addition count differs")
    for bound, (row, record) in zip(CONFIG["new_original_tuple_receipts"], passed):
        require(all(bound[k] == row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Original36 full acceptance tuple differs")
    for record in gate["targets"]:
        if record["status"] == "FAILED_NOT_ACCEPTED":
            built = json_pin(history(work)/"records"/record["module"].replace(".","_")/"receipt.json", record["builder_receipt_sha256"])
            require(built["passed"] is False and built["source_sha256"] == record["source_sha256"],
                    "Original36 failure history differs")
    return rows


def evidence_pins():
    pins = {relative:pin["sha256"] for relative,pin in CONFIG["evidence_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted501_core.json":CORE501_SHA,
        "accepted506_core.json":CORE506_SHA,"original_completion36_bindings.json":ORIGINAL_BINDINGS_SHA,
        "intake_reuse506.py":sha(__file__)})
    return pins


def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),"intake_sha256":file_pin("intake.json"),
        "gate_receipt_sha256":GATE_SHA,"whole_original_gate_passed":False,"original_accepted_pairs":501,
        "individual_passes":5,"individual_endpoint_audits":13,"failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}


def intake_fields():
    prior_intake = json_pin(HERE/"original36/intake.json", file_pin("intake.json"))
    return {"schema":"p196-exact506-single-artifact-reuse-intake/v1","status":"EXACT506_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,"original_cohort":original_summary(),
        "prior501_original_cohort":prior_intake["original_cohort"],
        "reused_pair_count":506,"previously_accepted_pair_count":501,"individual_passes_reused":5,
        "individual_endpoint_audits_preserved":13,"original_failed_targets_preserved":2,"original_blocked_targets_preserved":17,
        "checkpoint_mode":"EXACT_NATIVE501_MANIFEST_PLUS_ORIGINAL36_INDIVIDUAL_PASSES",
        "checkpoint_manifest_sha256":file_pin("accepted501.json"),"checkpoint_prior_intake_sha256":file_pin("intake.json"),
        "preserved_prior501_checkpoint_files":len(CONFIG["prior_history_members"]),
        "historical_evidence_retained_in_original_archive":True,"historical_controls_recursively_copied":False,
        "original_published_source_file_count":952,"preserved_selected_source_records":24,"preserved_current_control_files":76,
        "preserved_current_metadata_aliases":len(COHORT["files"]),"observed_core_sha256":CORE506_SHA,"previous_core_sha256":CORE501_SHA,
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_peer_review_sha256":CONFIG["evidence_files"]["original_peer/root/review.json"]["sha256"],
        "original_independent_acceptance_review_sha256":CONFIG["evidence_files"]["original_acceptance/independent/review.json"]["sha256"],
        "original_root_acceptance_review_sha256":CONFIG["evidence_files"]["original_acceptance/root/root_acceptance.json"]["sha256"],
        "controller_sha256":sha(__file__),"cohort_binding_sha256":CONFIG_SHA,"base501_adapter_sha256":BASE501_ADAPTER_SHA,
        "original_bindings_sha256":ORIGINAL_BINDINGS_SHA,"trusted_build_sha256":BUILD_SHA,"parser_sha256":PARSER_SHA,
        "parser_relative_path":"evidence/"+PARSER_RELATIVE,"lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,"limits":LIMITS,
        "accepted_source_compilations":0,"accepted_object_replays":0,"new_source_compilations":0,"new_object_replays":0,
        "endpoint_audits_executed":0,"new_mathematical_credit":False,"target_cohort":None,
        "unknown75487":"HISTORICAL_UNKNOWN_NOT_RESUMED"}


def check_context(root, rows, parser):
    names = {r["module"] for r in rows}
    for row in rows:
        source_path, object_path = root/row["source_relative"], root/row["object_relative"]
        require(not source_path.is_symlink() and not object_path.is_symlink(),
                'Exact506 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion36 target entered exact506')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted506 context')

def prepare(args):
    work = Path(args.work).resolve()
    archive_path = Path(args.artifact).resolve()
    require(work != HERE and work not in HERE.parents and HERE not in work.parents,
            "Fresh work overlaps frozen controls")
    require(work != archive_path and work not in archive_path.parents,
            "Fresh work overlaps the original artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            'Original completion36 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted506_parser')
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
    atomic_json(work/'accepted506.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted506.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted506.json'), "exact_reused_pairs":506,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted506 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted506.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted506 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted506_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion36 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
