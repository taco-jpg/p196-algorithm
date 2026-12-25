#!/usr/bin/env python3
"""Reuse exact486 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "4e2dceb2396d6fd346f14cb154d63d02fe5131cbbf8dc9961cf878aa58d0d23f"
CORE486_SHA = "90a55598bd67c0b58f3ca999c80fe07c57d49fd65eb1e6721f4c9128e0d78aee"
BASE470_ADAPTER_SHA = "77e5df81871f46580db0ea3e2587b24bb9ba8712fe5fc775d558ef64371533a0"
GATE_SHA = "bf608b6fe7a29bcc2dba5f2fff16dd1cd83f499f527c85ad4b742dda85188d3c"
ARTIFACT_ID = 17847905705
ARTIFACT_BYTES = 462905302
ARTIFACT_SHA = "45f7518aaa4283cb0564c8ec9b446127b7244ef34a5687c98bfe37fa0adc3d21"
PARSER_RELATIVE = "prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "56756447d2f2fbc56f31c2d1e133a6addd8e6b19afa668fbe29c43381b25e0d6"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior470_files"].items():
    bootstrap_pin(HERE/"prior470"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior470/intake_reuse470.py"
bootstrap_pin(_path, BASE470_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted486_base470", _path)
base470 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base470)
helpers, prior, original = base470.helpers, base470.prior, base470.original
sha, digest, require, pinned = base470.sha, base470.digest, base470.require, base470.pinned
put, atomic_json, timestamp = base470.put, base470.atomic_json, base470.timestamp
exact_zip_bytes, validate_imports = base470.exact_zip_bytes, base470.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base470.BUILD_SHA, base470.PARSER_SHA, base470.LIMITS
LEAN_SHA, CHECKER_SHA = base470.LEAN_SHA, base470.CHECKER_SHA
CORE470_SHA = base470.CORE470_SHA
history_helpers = base470.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact486-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51783003146 and CONFIG["job"] == 160086570292
        and CONFIG["source_commit"] == "0325dc076d45ad3a13f0bc15eb7cfa9d6c181e24"
        and CONFIG["core486_sha256"] == CORE486_SHA and CONFIG["core470_sha256"] == CORE470_SHA
        and CONFIG["prior470_adapter_sha256"] == BASE470_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior470_files"]) == 845
        and len(CONFIG["prior_history_members"]) == 4954
        and COHORT["label"] == "completion33"
        and len(COHORT["files"]) == 366
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (33, 68, 16, 38, 3, 14)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact486 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))


def history(work):
    return work/"prior_completion33"


def file_pin(name):
    return COHORT["files"][name]["sha256"]


def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior470 history size differs")
        put(work/relative, raw)


def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior470 history changed")


def verify_prior470_intake(data, rows):
    intake = data["intake.json"]
    expected = base470.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted470.json")
            and data["accepted470.json"] == rows,
            "Original470 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted470.json"), "exact_reused_pairs":470,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original470 reuse preparation differs")


def validate_source_tree(work, tree, plan):
    require(tree == CONFIG["source_tree_contract"],
            "Original exact source-tree contract differs")
    require(tree["schema"] == "p196-completion33-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL321_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted470_core_sha256"] == CORE470_SHA
            and tree["source_commit"] == plan["source_commit"] == "eb87fa7ec32a16457a1676d5a608174102415625"
            and tree["source_tree"] == plan["source_tree"] == "42ee139f6a3aabf8cf109ab5ea53339bdfb370ef"
            and tree["source_subtree"] == "08e17de38fa63c5b72dcf37ec2325d4f394b9959"
            and tree["source_packet_file_count"] == len(tree["actual_tree_file_readbacks"]) == 321
            and tree["source_packet_utf8_bytes"] == 4933002
            and tree["accepted_count"] == 470 and tree["new_module_count"] == 33
            and tree["endpoint_audit_count"] == 68
            and tree["new_registry_roots"] == CONFIG["new_registry_roots"]
            and len(tree["new_registry_roots"]) == 4
            and len(tree["accepted_direct_dependencies"]) == 18
            and tree["accepted_modules_selected"] == 0
            and tree["source_frozen_revision"] == 1
            and tree["complete_endpoint_statement_count"] == 68
            and tree["complete_endpoint_statements_sha256"]
                == file_pin("source_publication/endpoint_statements.json")
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False and tree["source_frozen_bytes_modified"] is False
            and tree["selected_lean_sources_modified"] is False and tree["registry_modified"] is False
            and tree["all_selected_proof_checks"] == "PENDING"
            and all(tree[k] == 0 for k in ["compiler_calls","checker_calls","numeric_queries",
                "intake_calls","accepted_object_reads","accepted_proof_reruns"]),
            "Original immutable source-tree binding differs")
    require(tree["sole_parent"] == tree["primary_parent"] == "926df97772b34c85438805d8a3f86e59b9ff4e87"
            and tree["parents"] == [tree["sole_parent"]]
            and tree["additional_parents"] == [],
            "Original source sole-parent ancestry differs")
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
    require(len(names) == len(set(names)) == 321 and total_bytes == 4933002
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete321 publication differs")

def validate_peer_review(work, data, tree):
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin == CONFIG["supplemental_origin_contract"]
            and origin["archive_members"] is False
            and origin["original_terminal_commit"] == "715088652fbfd10095e61bbb86c82995983508bb"
            and len(origin["files"]) == 10 and len(CONFIG["supplemental_git_files"]) == 11
            and origin["activation_record_count"] == 7 and origin["acceptance_custody_record_count"] == 3,
            "Supplemental Git evidence origin differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Supplemental exact evidence pin differs")
    def supplemental(relative):
        name = "supplemental_git_evidence/"+relative
        return json_pin(HERE/name, CONFIG["supplemental_git_files"][name]["sha256"])
    wrapper = supplemental("activation33/review.json")
    require(wrapper == CONFIG["peer_review_contract"]
            and wrapper["schema"] == "p196-completion33-complete-independent-root-controller-review/v1"
            and wrapper["status"] == "PASS_STATIC_ACTUAL_SOURCE_INTAKE_CONTROLLER_AND_WORKFLOW"
            and wrapper["p196_decided"] is False,
            "Original exact supplemental peer contract differs")
    candidate = wrapper["candidate"]
    require(candidate["commit"] == "090f50b7630f4329af73abc68a4fad7710f7b145"
            and candidate["tree"] == "ec2b37d63a02fc2f52fb3ddf2fb12c4bbb8afacc"
            and candidate["sole_parent"] == tree["source_commit"]
            and candidate["publication_binding_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation33/controller_publication_binding.json"]["sha256"],
            "Original peer candidate differs")
    require(wrapper["scope"] == {
        "accepted_pairs":470,"new_modules":33,"endpoint_audits":68,"roots":4,
        "direct_accepted_dependencies":18,"source_files":321,"intake_files":845,
        "published_controller_history_files":27,"existing_downloader_files":1,
        "current_closure_files":1194,"execution_input_files":1175},
        "Original peer exact source/intake/controller scope differs")
    pins = wrapper["critical_pins"]
    require(set(pins) == {"runner","validator","control_manifest","workflow"},
            "Original peer executable pin keys differ")
    for key, name in [("runner","original_controller.py"),
                      ("validator","original_hosted_validator.py"),
                      ("control_manifest","original_control_manifest.json"),
                      ("workflow","original_workflow.yml")]:
        require(pins[key]["sha256"] == file_pin(name)
                and pins[key]["utf8_bytes"] == COHORT["files"][name]["bytes"],
                "Original peer executable pin differs")
        raw = pinned(history(work)/name, file_pin(name))
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                == pins[key]["blob"], "Original peer executable Git identity differs")
    require(wrapper["adopted_reviews"]["intake_static"]["sha256"]
                == file_pin("intake_independent_review.json")
            and wrapper["adopted_reviews"]["intake_actual"]["commit"]
                == "656d69f7dc8b62a53dfd50bfe0719f13bc1d2703",
            "Original peer independent intake adoption differs")
    require(wrapper["validation"]["checks"] == 1300
            and wrapper["validation"]["all_pass"] is True
            and wrapper["validation"]["current_content_readbacks"] == 27
            and wrapper["validation"]["fresh_current_content_fetches"] == 16
            and wrapper["validation"]["exact_previously_read_immutable_contents"] == 11
            and wrapper["validation"]["validation_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation33/validation.json"]["sha256"]
            and all(wrapper[k] == 0 for k in ["proof_calls","intake_calls","artifact_downloads","accepted_proof_replays"]),
            "Original peer historical validation context differs")
    narrow = supplemental("activation33/cap_final_review.json")
    require(narrow == CONFIG["narrow_peer_review_contract"]
            and narrow["schema"] == "p196-completion33-final-cap-narrow-controller-review/v1"
            and narrow["status"] == "PASS_STATIC_NARROW_WORKFLOW_SCHEMA_AND_ACTUAL_TREE_BINDING"
            and narrow["candidate"]["commit"] == candidate["commit"]
            and narrow["candidate"]["tree"] == candidate["tree"]
            and narrow["candidate"]["parents"] == [tree["source_commit"]]
            and narrow["candidate"]["actual_current_files"] == 27
            and narrow["validation"]["status"] == "PASS_FINAL_NARROW_DELTA_ACTUAL_TREE_AND_SCHEMA"
            and narrow["validation"]["final_delta_checks"] == 36
            and narrow["validation"]["all_final_checks_pass"] is True
            and narrow["validation"]["prior_narrow_checks_adopted"] == 63
            and narrow["prior_review"]["sha256"] == file_pin("control_publication/cap_narrow_draft_review.json")
            and narrow["source_binding"]["sha256"] == file_pin("source_tree_binding.json")
            and narrow["source_binding"]["roots"] == tree["new_registry_roots"]
            and narrow["source_binding"]["source_commit"] == tree["source_commit"]
            and narrow["source_binding"]["source_tree"] == tree["source_tree"]
            and narrow["source_binding"]["accepted_direct_dependencies"] == tree["accepted_direct_dependencies"]
            and narrow["intake"]["publication_commit"] == "656d69f7dc8b62a53dfd50bfe0719f13bc1d2703"
            and narrow["intake"]["binding_sha256"] == file_pin("control_publication/intake_publication_binding.json")
            and narrow["intake"]["core_sha256"] == CORE470_SHA
            and narrow["intake"]["original32_bindings_sha256"] == base470.ORIGINAL_BINDINGS_SHA
            and narrow["intake"]["adopted_root_review_sha256"] == file_pin("intake_independent_review.json")
            and narrow["scope"] == {
                "new_modules":33,"endpoint_audits":68,"accepted_pairs":470,
                "source_files":321,"intake_files":845,"root_execution_controls":8,"downloader":1,
                "execution_inputs":1175,"current_controller_and_workflow_files":27,
                "current_review_closure":1194,"accepted_modules_selected":0,
                "accepted_source_compilations":0,"accepted_object_replays":0}
            and narrow["activation_performed"] is False
            and narrow["branch_or_ref_updated"] is False and narrow["p196_decided"] is False
            and all(narrow[k] == 0 for k in ["native_calls","python_calls","compiler_calls",
                "checker_calls","intake_calls","artifact_downloads","accepted_object_reads","accepted_proof_reruns"])
            and wrapper["adopted_reviews"]["cap_final"]["sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation33/cap_final_review.json"]["sha256"],
            "Original narrow peer and complete review differ")
    require(set(narrow["critical_pins"]) == set(pins)
            and all(narrow["critical_pins"][key] == {
                "git_blob":pin["blob"],"sha256":pin["sha256"],"utf8_bytes":pin["utf8_bytes"]}
                for key,pin in pins.items()), "Original narrow executable pins differ")
    publication = supplemental("activation33/controller_publication_binding.json")
    require(publication == CONFIG["controller_publication_contract"]
            and publication["schema"] == "p196-completion33-controller-immutable-publication-binding/v1"
            and publication["status"] == "ALL27_CURRENT_FILES_AND_SOURCE_INTAKE_CLOSURES_EXACT"
            and publication["commit"] == candidate["commit"] and publication["tree"] == candidate["tree"]
            and publication["sole_parent"] == tree["source_commit"]
            and publication["ordered_parents"] == [tree["source_commit"]]
            and publication["source_subtree"] == tree["source_subtree"]
            and publication["source_binding_sha256"] == file_pin("source_tree_binding.json")
            and publication["intake_subtree"] == "1ca4a5fdffc854649561005445a91607288cac80"
            and publication["intake_binding_sha256"] == file_pin("control_publication/intake_publication_binding.json")
            and publication["file_count"] == len(publication["files"]) == 27
            and publication["utf8_bytes"] == 4478884
            and publication["execution_inputs"] == 1175
            and publication["execution_partition"] == {"source":321,"intake":845,"controller":8,"downloader":1}
            and publication["complete_current_review_closure"] == 1194
            and publication["complete_closure_partition"] == {
                "source":321,"intake":845,"published_controller_history_and_workflow":27,"downloader":1}
            and publication["critical_pins"] == pins
            and publication["all_source_and_intake_files_unchanged"] is True
            and publication["all_unrelated_tree_entries_unchanged"] is True
            and publication["branch_or_ref_updated"] is False,
            "Original complete controller publication differs")
    prefix = publication["prefix"]+"/"
    names, total_bytes = [], 0
    for bound in publication["files"]:
        if bound["path"] == ".github/workflows/ffba-completion33.yml":
            relative = "workflow.yml.txt"
        else:
            require(bound["path"].startswith(prefix), "Original controller publication path differs")
            relative = bound["path"][len(prefix):]
        name = "control_publication/"+relative
        require(name in COHORT["files"]
                and bound["actual_tree_exact"] is True and bound["content_readback_exact"] is True
                and bound["sha256"] == COHORT["files"][name]["sha256"]
                and bound["utf8_bytes"] == COHORT["files"][name]["bytes"],
                "Preserved controller publication pin differs")
        raw = pinned(history(work)/name, bound["sha256"])
        require(len(raw) == bound["utf8_bytes"]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == bound["git_blob_sha"],
                "Original controller publication Git identity differs")
        names.append(name); total_bytes += len(raw)
    require(len(names) == len(set(names)) == 27 and total_bytes == 4478884
            and set(names) == {n for n in COHORT["files"] if n.startswith("control_publication/")},
            "Original complete27 controller publication differs")
    activation = wrapper["activation"]
    require(activation["owner"] == "ROOT_ONLY"
            and activation["branch"] == "research/ffba-completion33-20261224"
            and activation["intended_single_push"] is True
            and activation["performed_by_this_review"] is False
            and activation["requires_absent_branch_and_zero_existing_runs"] is True,
            "Original reviewed activation boundary differs")

def load_cohort_controls(work, accepted470):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion33 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 27
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    require(sum(member.startswith("published_controls/activation/") for member in control_members) == 0,
            "Original activation records must remain separate supplemental Git evidence")
    verify_prior470_intake(data, accepted470)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-completion33-source-manifest/v1'
            and manifest["status"] == "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 470 and manifest['accepted470_core_sha256'] == CORE470_SHA
            and manifest["new_module_count"] == len(targets) == 33
            and manifest["endpoint_audit_count"] == 68
            and manifest["total_module_count"] == 503
            and sum(len(r["endpoints"]) for r in targets) == 68
            and set(registry) == {COHORT["registry_key"]}, 'Original completion33 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == len(tree["new_registry_roots"]) == 4
            and derived_roots == set(tree["new_registry_roots"])
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion33 registry differs')
    available = {r["module"] for r in accepted470}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion33 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact470-completion33-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE470_ADAPTER_SHA
            and plan['core470_sha256'] == CORE470_SHA
            and plan["reuse_cohort_binding_sha256"] == base470.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 33 and plan["new_endpoints"] == 68
            and plan["accepted"] == accepted470 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base470.GATE_SHA
            and plan["prior_artifact_id"] == base470.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base470.ARTIFACT_SHA
            and plan['completion32_original_bindings_sha256'] == base470.ORIGINAL_BINDINGS_SHA,
            'Original completion33 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":470, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":33, "new_endpoints":68}, "Original target preparation differs")
    projected = [{k:row[k] for k in ["module","source_path","target_source_path",
                  "source_sha256","source_utf8_bytes","imports","endpoints"]} for row in targets]
    require(review["status"] == "PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted470_core_sha256'] == CORE470_SHA
            and review["source_bindings"] == projected
            and review['original_completion32_gate_sha256'] == base470.GATE_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted470_core_sha256'] == CORE470_SHA
            and review["accepted_context"]['completion32']["original_gate_sha256"] == base470.GATE_SHA
            and review["accepted_context"]['completion32']["original_run"] == base470.CONFIG["run"]
            and review["accepted_context"]['completion32']["original_job"] == base470.CONFIG["job"]
            and review["accepted_context"]['completion32']["original_artifact"] == base470.ARTIFACT_ID
            and review["accepted_context"]['completion32']["new_original_passes"] == 9
            and review["accepted_context"]['completion32']["new_original_endpoint_audits"] == 21
            and review["accepted_context"]['completion32']["previous_accepted_count"] == 461
            and review["accepted_context"]['completion32']["whole_original_gate_passed"] is False
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == CONFIG["accepted_context"]
            and review["accepted_context"]["all_selected_proof_checks"] == "PENDING"
            and all(review["accepted_context"][key] == 0 for key in
                ["checker_calls","compiler_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted470}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 18
            and tree["accepted_direct_dependencies"] == review["accepted_direct_dependencies"],
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted470-independent-intake-review/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE470_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == base470.CONFIG_SHA
            and intake_review["pins"]["accepted470_core_sha256"] == CORE470_SHA
            and intake_review["pins"]["original_bindings_sha256"] == base470.ORIGINAL_BINDINGS_SHA
            and intake_review["original_evidence"]["gate_sha256"] == base470.GATE_SHA
            and intake_review["current_adapter_runtime_metadata_validated"] is False
            and intake_review["accepted_proof_reruns"] == 0,
            "Original470 independent intake review differs")
    validate_peer_review(work, data, tree)
    require(controls["schema"] == "p196-exact470-completion33-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (470,33,68),
            "Original control manifest boundary differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion33-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (1175, 321, 845, 470, 33, 68, 18)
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
            and gate["accepted_object_pairs_unchanged"] == 470
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 16 and gate["endpoint_audits_checked"] == 38
            and gate["requested_endpoint_audits"] == 68
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 33 and gate["p196_decided"] is False,
            'Original terminal completion33 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted470}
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
            raise ValueError('Incomplete original target cannot enter exact486')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 38,
            "Original terminal partition differs")
    return targets, gate, passed


def accepted_rows(work):
    verify_prior_history(work)
    accepted470 = base470.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted470)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted470)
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
                'Accepted486 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 486, 'Accepted486 count differs')
    core = json_pin(HERE/'accepted486_core.json', CORE486_SHA)
    require(core["schema"] == 'p196-exact486-core-from-original33/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 470 and core["previous_core_sha256"] == CORE470_SHA
            and core["individual_passes"] == 16 and core["individual_endpoint_audits"] == 38
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact486 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/"original_completion33_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["schema"] == "p196-original-completion33-individual-outcomes/v1"
            and bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_bytes"] == ARTIFACT_BYTES
            and bindings["artifact_sha256"] == ARTIFACT_SHA and bindings["gate_sha256"] == GATE_SHA
            and bindings["run"] == CONFIG["run"] and bindings["job"] == CONFIG["job"]
            and bindings["source_commit"] == CONFIG["source_commit"]
            and bindings["accepted470_core_sha256"] == CORE470_SHA
            and bindings["accepted486_core_sha256"] == CORE486_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["source_manifest_sha256"] == file_pin("target_manifest.json")
            and bindings["source_registry_sha256"] == file_pin("registry.json")
            and bindings["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and bindings["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and bindings["published_source_file_count"] == 321
            and bindings["published_peer_review_files"] == 0
            and bindings["published_draft_peer_review_files"] == 1
            and bindings["published_control_file_count"] == 27
            and bindings["published_activation_records_in_controls"] == 0
            and bindings["supplemental_git_activation_file_count"] == 7
            and bindings["supplemental_activation_records_are_original_zip_members"] is False
            and bindings["accepted_prior_pairs_unchanged"] == 470
            and bindings["individual_passes"] == 16 and bindings["individual_endpoint_audits"] == 38
            and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"]
            and bindings["accepted_new_modules"] == COHORT["passed"]
            and bindings["p196_decided"] is False,
            "Original preservation binding differs")
    require(len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 16,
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
                'Exact486 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion33 target entered exact486')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted486 context')


def evidence_pins():
    pins = {"prior470/"+rel:pin["sha256"] for rel,pin in CONFIG["prior470_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted486_core.json":CORE486_SHA,
        "original_completion33_bindings.json":ORIGINAL_BINDINGS_SHA,"intake_reuse486.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins


def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"),"gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False,"original_accepted_pairs":470,
        "individual_passes":16,"individual_endpoint_audits":38,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}


def intake_fields():
    return {"schema":"p196-exact486-single-artifact-reuse-intake/v1",
        "status":"EXACT486_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior470_original_cohort":base470.original_summary(),
        "reused_pair_count":486,"previously_accepted_pair_count":470,
        "individual_passes_reused":16,"individual_endpoint_audits_preserved":38,
        "original_failed_targets_preserved":3,"original_blocked_targets_preserved":14,
        "preserved_prior470_history_files":len(CONFIG["prior_history_members"]),"observed_core_sha256":CORE486_SHA,
        "preserved_current_source_files":321,"preserved_current_peer_review_files":0,
        "preserved_current_draft_peer_review_files":1,
        "preserved_current_control_files":27,"preserved_preflight_history_files":0,
        "preserved_current_activation_files":0,"supplemental_git_peer_review_files":7,
        "supplemental_git_original_acceptance_records":3,
        "original_peer_review_embedded_in_activation":False,
        "original_peer_review_embedded_in_original_zip":False,
        "original_peer_review_present_in_git_activation":True,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "original_peer_review_sha256":CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation33/review.json"]["sha256"],
        "metadata_recovery_report_sha256":CONFIG["metadata_recovery"]["report_sha256"],
        "previous_core_sha256":CORE470_SHA,"controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA,"base470_adapter_sha256":BASE470_ADAPTER_SHA,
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
            'Original completion33 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted486_parser')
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
    atomic_json(work/'accepted486.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted486.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted486.json'), "exact_reused_pairs":486,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")


def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted486 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted486.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted486 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted486_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion33 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
