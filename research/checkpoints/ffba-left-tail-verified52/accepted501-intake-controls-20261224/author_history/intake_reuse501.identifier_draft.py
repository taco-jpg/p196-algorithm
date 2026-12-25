#!/usr/bin/env python3
"""Reuse exact501 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "ccc7d977ce7757ac94f936633a9b8fcbbbd4c5fdf2ede83676510b5410e81c2a"
CORE501_SHA = "910d97066c6dcccb92f58b4fb3bcd524320f50a17dff3e123452d26ff948e42c"
BASE488_ADAPTER_SHA = "1f5437bde66c6c72cf9410648b3f8fbf08837c99a0400302fdf4beaaa830635a"
GATE_SHA = "be9b4c5451a2384b93e1c89634f89a3f445c0c05de80f8197f8b501dd23ff8ae"
ARTIFACT_ID = 17852346797
ARTIFACT_BYTES = 496036075
ARTIFACT_SHA = "7c2ef9d240a5281231fe24d728afd8b1201cf504439ef26fc1255508297ec599"
PARSER_RELATIVE = "prior488/prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior488/prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "b266d0093f25fd899cbbfb24daa60e409aa0c32ab22dc0071f5ece185382bc53"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior488_files"].items():
    bootstrap_pin(HERE/"prior488"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior488/intake_reuse488.py"
bootstrap_pin(_path, BASE488_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted501_base488", _path)
base488 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base488)
helpers, prior, original = base488.helpers, base488.prior, base488.original
sha, digest, require, pinned = base488.sha, base488.digest, base488.require, base488.pinned
put, atomic_json, timestamp = base488.put, base488.atomic_json, base488.timestamp
exact_zip_bytes, validate_imports = base488.exact_zip_bytes, base488.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base488.BUILD_SHA, base488.PARSER_SHA, base488.LIMITS
LEAN_SHA, CHECKER_SHA = base488.LEAN_SHA, base488.CHECKER_SHA
CORE488_SHA = base488.CORE488_SHA
history_helpers = base488.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact501-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51794174954 and CONFIG["job"] == 160122233004
        and CONFIG["source_commit"] == "7dbb458041370d69ac7d9c9b98fcb3d6021eb12a"
        and CONFIG["core501_sha256"] == CORE501_SHA and CONFIG["core488_sha256"] == CORE488_SHA
        and CONFIG["prior488_adapter_sha256"] == BASE488_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior488_files"]) == 894
        and len(CONFIG["prior_history_members"]) == 5439
        and COHORT["label"] == "completion35"
        and len(COHORT["files"]) == 511
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (27, 57, 2, 6, 4, 21)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact501 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))


def history(work):
    return work/"prior_completion35"


def file_pin(name):
    return COHORT["files"][name]["sha256"]


def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior488 history size differs")
        put(work/relative, raw)


def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior488 history changed")


def verify_prior488_intake(data, rows):
    intake = data["intake.json"]
    expected = base488.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted488.json")
            and data["accepted488.json"] == rows,
            "Original488 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted488.json"), "exact_reused_pairs":488,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original488 reuse preparation differs")


def validate_source_tree(work, tree, plan):
    require(tree == CONFIG["source_tree_contract"],
            "Original exact source-tree contract differs")
    require(tree["schema"] == "p196-completion35-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL465_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted488_core_sha256"] == CORE488_SHA
            and tree["source_commit"] == plan["source_commit"] == "59ebe796a73bb1f8a58f2ce82fd83a6d5b69c7d0"
            and tree["source_tree"] == plan["source_tree"] == "75888ca8b0b89af448c97e728db7126c0e031fa8"
            and tree["source_subtree"] == "29c106b92268abe2a2bfdb5d8857307cbea57582"
            and tree["source_packet_file_count"] == len(tree["actual_tree_file_readbacks"]) == 465
            and tree["source_packet_utf8_bytes"] == 6745885
            and tree["accepted_count"] == 488 and tree["new_module_count"] == 27
            and tree["endpoint_audit_count"] == 57
            and tree["new_registry_roots"] == CONFIG["new_registry_roots"]
            and len(tree["new_registry_roots"]) == 2
            and len(tree["accepted_direct_dependencies"]) == 17
            and tree["accepted_modules_selected"] == 0
            and tree["source_frozen_revision"] == 1
            and tree["complete_endpoint_statement_count"] == 57
            and tree["complete_endpoint_statements_sha256"]
                == file_pin("source_publication/endpoint_statements.json")
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False and tree["source_frozen_bytes_modified"] is False
            and tree["selected_lean_sources_modified"] is False and tree["registry_modified"] is False
            and tree["all_selected_proof_checks"] == "PENDING"
            and all(tree[k] == 0 for k in ["compiler_calls","checker_calls","numeric_queries",
                "intake_calls","accepted_object_reads","accepted_proof_reruns"]),
            "Original immutable source-tree binding differs")
    require(tree["sole_parent"] == tree["primary_parent"] == "3b119c690b6470094ff5f678a76012abd8a295bb"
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
    require(len(names) == len(set(names)) == 465 and total_bytes == 6745885
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete465 publication differs")

def validate_peer_review(work, data, tree):
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin == CONFIG["supplemental_origin_contract"]
            and origin["archive_members"] is False
            and origin["original_terminal_commit"] == "6bb44cfdafdd2ad03e2ed4bf69ad0f4508774e08"
            and len(origin["files"]) == 11 and len(CONFIG["supplemental_git_files"]) == 12
            and origin["activation_record_count"] == 8 and origin["acceptance_custody_record_count"] == 3,
            "Supplemental Git evidence origin differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Supplemental exact evidence pin differs")
    def supplemental(relative):
        name = "supplemental_git_evidence/"+relative
        return json_pin(HERE/name, CONFIG["supplemental_git_files"][name]["sha256"])
    wrapper = supplemental("activation35/review.json")
    require(wrapper == CONFIG["peer_review_contract"]
            and wrapper["schema"] == "p196-completion35-final-root-controller-review/v1"
            and wrapper["status"] == "PASS_STATIC_FINAL_CONTROLLER_SOURCE_INTAKE_AND_ACTUAL_TREE_NATIVE_PENDING"
            and wrapper["p196_decided"] is False,
            "Original exact supplemental peer contract differs")
    candidate = wrapper["candidate"]
    require(candidate["commit"] == "e203ff8a6fdcaffc3738d68c11d70acaed0cb652"
            and candidate["tree"] == "e4d50cd033054528a80330e11c191afc0b5dc249"
            and candidate["parent"] == "ec3b498811f6eaa3cbb0be8191976e497a61e488"
            and candidate["source_commit"] == tree["source_commit"]
            and candidate["source_tree"] == tree["source_tree"]
            and candidate["intake_commit"] == tree["sole_parent"]
            and candidate["publication_binding_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation35/controller_publication_binding.json"]["sha256"],
            "Original peer candidate differs")
    require(wrapper["scope"] == {
        "accepted_pairs":488,"new_modules":27,"new_endpoint_audits":57,
        "source_files":465,"intake_files":894,"published_controller_files":28,
        "execution_inputs":1368,"complete_reviewed_input_closure":1388,
        "accepted_proof_replays":0,"new_numeric_queries":0},
        "Original peer exact source/intake/controller scope differs")
    pins = wrapper["critical_pins"]
    pin_names = {"runner_sha256":"original_controller.py",
                 "validator_sha256":"original_hosted_validator.py",
                 "control_manifest_sha256":"original_control_manifest.json",
                 "workflow_sha256":"original_workflow.yml",
                 "source_tree_binding_sha256":"source_tree_binding.json"}
    require(set(pins) == set(pin_names)
            and all(pins[key] == file_pin(name) for key,name in pin_names.items()),
            "Original peer final executable/context pins differ")
    require(wrapper["adopted_reviews"]["intake"]["sha256"]
                == file_pin("intake_independent_review.json")
            and wrapper["adopted_reviews"]["combined_source_intake"]["commit"]
                == candidate["parent"]
            and wrapper["adopted_reviews"]["combined_source_intake"]["sha256"]
                == file_pin("control_publication/source_independent_review.json")
            and wrapper["adopted_reviews"]["cap_draft"]["sha256"]
                == file_pin("control_publication/workflow_schema_draft_review.json"),
            "Original final peer adoption differs")
    require(wrapper["validation"]["checks"] == 1478
            and wrapper["validation"]["all_pass"] is True
            and wrapper["validation"]["all28_exact_git_blob_ids_and_contents_verified"] is True
            and wrapper["validation"]["all1368_execution_pins_bound"] is True
            and wrapper["validation"]["all_six_actual_ancestor_deltas_exact"] is True
            and wrapper["validation"]["current_Python_AST_import_intake_executed"] is False
            and wrapper["validation"]["workflow_trigger_count"] == 45
            and wrapper["validation"]["only_matching_workflow"] == "ffba-completion35.yml"
            and all(wrapper[k] == 0 for k in ["proof_calls","intake_calls","artifact_downloads","accepted_proof_replays"]),
            "Original final peer validation context differs")
    narrow = supplemental("activation35/cap_draft_review.json")
    require(narrow == CONFIG["narrow_peer_review_contract"]
            and narrow == data["control_publication/workflow_schema_draft_review.json"]
            and narrow["schema"] == "p196-completion35-narrow-workflow-schema-review/v1"
            and narrow["status"] == "PASS_NARROW_DRAFT_WORKFLOW_SCHEMA_FINAL_PINS_PENDING"
            and narrow["counts"] == {
                "accepted":488,"modules":27,"endpoints":57,"source_files":465,
                "source_bytes":6745885,"intake_files":894,"root_controls":8,"downloader":1,
                "execution_inputs":1368,"roots":2,"direct_accepted":17}
            and narrow["validation"]["checks"] == 122
            and narrow["validation"]["all_pass"] is True
            and narrow["final_activation_clearance"] is False
            and narrow["p196_decided"] is False
            and all(v == 0 for v in narrow["execution"].values()),
            "Original adopted narrow draft review differs")
    for key,name in [("manifest","target_manifest.json"),("registry","registry.json"),
                     ("source_aggregate","source_interface_review.json"),
                     ("validator","original_hosted_validator.py")]:
        require(narrow["pins"][key]["sha256"] == file_pin(name),
                "Original narrow unchanged pin differs")
    require(narrow["pins"]["core488"]["sha256"] == CORE488_SHA
            and narrow["pins"]["intake_publication"]["binding_sha256"]
                == file_pin("control_publication/intake_publication_binding.json")
            and narrow["pins"]["intake_review"]["sha256"] == file_pin("intake_independent_review.json"),
            "Original narrow accepted-context adoption differs")
    publication = supplemental("activation35/controller_publication_binding.json")
    require(publication == CONFIG["controller_publication_contract"]
            and publication["schema"] == "p196-completion35-controller-immutable-publication-binding/v1"
            and publication["status"] == "ALL28_CONTROLLER_FILES_EXACT_CURRENT_TREE_AND_CONTENT_BINDINGS_PASS"
            and publication["commit"] == candidate["commit"] and publication["tree"] == candidate["tree"]
            and publication["sole_parent"] == candidate["parent"]
            and publication["ordered_parents"] == [candidate["parent"]]
            and publication["source_commit"] == tree["source_commit"]
            and publication["source_tree"] == tree["source_tree"]
            and publication["source_subtree"] == tree["source_subtree"]
            and publication["source_binding"]["sha256"] == file_pin("source_tree_binding.json")
            and publication["intake_commit"] == tree["sole_parent"]
            and publication["intake_subtree"] == "23376f8cf5e691783e067b9045623ffd201daeb8"
            and publication["intake_binding"]["sha256"]
                == file_pin("control_publication/intake_publication_binding.json")
            and publication["published_files"] == len(publication["all_file_bindings"]) == 28
            and publication["published_utf8_bytes"] == 4808755
            and publication["execution_input_count"] == 1368
            and publication["execution_partition"] == {
                "source":465,"intake":894,"pinned_controller_context":8,"downloader":1}
            and publication["complete_reviewed_input_closure_files"] == 1388
            and publication["closure_partition"] == {
                "source":465,"intake":894,"controller_and_history_including_workflow":28,"downloader":1}
            and publication["current_pins"] == pins
            and publication["source_and_intake_subtrees_unchanged"] is True
            and all(r["all_other_entries_unchanged"] is True for r in publication["ancestor_delta_checks"])
            and len(publication["ancestor_delta_checks"]) == 6
            and publication["runtime"]["ref_mutations"] == 0
            and publication["runtime"]["workflow_activation"] is False,
            "Original complete controller publication differs")
    delta = publication["final_literal_delta"]
    require(delta == data["control_publication/history/final_binding_delta.json"]
            and delta["status"] == "EXACT_TWO_BINDING_LITERAL_REPLACEMENTS"
            and delta["draft"]["sha256"] == narrow["pins"]["draft"]["sha256"]
            and delta["runner"]["before_sha256"] == narrow["pins"]["runner"]["sha256"]
            and delta["runner"]["after_sha256"] == pins["runner_sha256"]
            and delta["workflow"]["before_sha256"] == narrow["pins"]["workflow"]["sha256"]
            and delta["workflow"]["after_sha256"] == pins["workflow_sha256"]
            and delta["validator"]["sha256"] == pins["validator_sha256"]
            and delta["validator"]["byte_identical_to_intake_bound_draft"] is True
            and delta["source_frozen_packet_modified"] is False
            and delta["intake_modified"] is False and delta["protected_mechanisms_modified"] is False,
            "Original narrow-draft to final-binding transition differs")
    prefix = publication["controller_prefix"]+"/"
    names, total_bytes = [], 0
    for bound in publication["all_file_bindings"]:
        if bound["path"] == ".github/workflows/ffba-completion35.yml":
            relative = "workflow.yml.txt"
        else:
            require(bound["path"].startswith(prefix), "Original controller publication path differs")
            relative = bound["path"][len(prefix):]
        name = "control_publication/"+relative
        require(name in COHORT["files"]
                and bound["exact_tree_binding"] is True and bound["exact_content_readback"] is True
                and bound["actual_git_blob_sha"] == bound["git_blob_sha"]
                and bound["actual_utf8_bytes"] == bound["utf8_bytes"]
                and bound["sha256"] == COHORT["files"][name]["sha256"]
                and bound["utf8_bytes"] == COHORT["files"][name]["bytes"],
                "Preserved controller publication pin differs")
        raw = pinned(history(work)/name, bound["sha256"])
        require(len(raw) == bound["utf8_bytes"]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == bound["git_blob_sha"],
                "Original controller publication Git identity differs")
        names.append(name); total_bytes += len(raw)
    require(len(names) == len(set(names)) == 28 and total_bytes == 4808755
            and set(names) == {n for n in COHORT["files"] if n.startswith("control_publication/")},
            "Original complete28 controller publication differs")
    activation = wrapper["activation"]
    require(activation["owner"] == "/root"
            and activation["branch"] == "research/ffba-completion35-20261224"
            and activation["performed"] is False,
            "Original historical reviewed activation boundary differs")

def load_cohort_controls(work, accepted488):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion35 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 28
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    require(sum(member.startswith("published_controls/activation/") for member in control_members) == 0,
            "Original activation records must remain separate supplemental Git evidence")
    verify_prior488_intake(data, accepted488)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-completion35-source-manifest/v1'
            and manifest["status"] == "FROZEN_SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 488 and manifest['accepted488_core_sha256'] == CORE488_SHA
            and manifest["new_module_count"] == len(targets) == 27
            and manifest["endpoint_audit_count"] == 57
            and manifest["total_module_count"] == 513
            and sum(len(r["endpoints"]) for r in targets) == 57
            and set(registry) == {COHORT["registry_key"]}, 'Original completion35 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == len(tree["new_registry_roots"]) == 2
            and derived_roots == set(tree["new_registry_roots"])
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion35 registry differs')
    available = {r["module"] for r in accepted488}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion35 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact488-completion35-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE488_ADAPTER_SHA
            and plan['core488_sha256'] == CORE488_SHA
            and plan["reuse_cohort_binding_sha256"] == base488.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 27 and plan["new_endpoints"] == 57
            and plan["accepted"] == accepted488 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base488.GATE_SHA
            and plan["prior_artifact_id"] == base488.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base488.ARTIFACT_SHA
            and plan['completion34_original_bindings_sha256'] == base488.ORIGINAL_BINDINGS_SHA,
            'Original completion35 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":488, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":27, "new_endpoints":57}, "Original target preparation differs")
    projected = [{k:row[k] for k in ["module","source_path","target_source_path",
                  "source_sha256","source_utf8_bytes","imports","endpoints"]} for row in targets]
    require(review["status"] == "PASS_CLOUD_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted488_core_sha256'] == CORE488_SHA
            and review["source_bindings"] == projected
            and review['original_completion34_gate_sha256'] == base488.GATE_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted488_core_sha256'] == CORE488_SHA
            and review["accepted_context"]['completion34']["original_gate_sha256"] == base488.GATE_SHA
            and review["accepted_context"]['completion34']["original_run"] == base488.CONFIG["run"]
            and review["accepted_context"]['completion34']["original_job"] == base488.CONFIG["job"]
            and review["accepted_context"]['completion34']["original_artifact"] == base488.ARTIFACT_ID
            and review["accepted_context"]['completion34']["new_original_passes"] == 16
            and review["accepted_context"]['completion34']["new_original_endpoint_audits"] == 38
            and review["accepted_context"]['completion34']["previous_accepted_count"] == 470
            and review["accepted_context"]['completion34']["whole_original_gate_passed"] is False
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == CONFIG["accepted_context"]
            and review["accepted_context"]["all_selected_proof_checks"] == "PENDING"
            and all(review["accepted_context"][key] == 0 for key in
                ["checker_calls","compiler_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted488}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 17
            and tree["accepted_direct_dependencies"] == review["accepted_direct_dependencies"],
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted488-independent-intake-review/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE488_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == base488.CONFIG_SHA
            and intake_review["pins"]["accepted488_core_sha256"] == CORE488_SHA
            and intake_review["pins"]["original_bindings_sha256"] == base488.ORIGINAL_BINDINGS_SHA
            and intake_review["original_evidence"]["gate_sha256"] == base488.GATE_SHA
            and intake_review["current_adapter_runtime_metadata_validated"] is False
            and intake_review["accepted_proof_reruns"] == 0,
            "Original488 independent intake review differs")
    validate_peer_review(work, data, tree)
    require(controls["schema"] == "p196-exact488-completion35-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (488,27,57),
            "Original control manifest boundary differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion35-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (1368, 465, 894, 488, 27, 57, 17)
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
            and gate["accepted_object_pairs_unchanged"] == 488
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 2 and gate["endpoint_audits_checked"] == 6
            and gate["requested_endpoint_audits"] == 57
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 27 and gate["p196_decided"] is False,
            'Original terminal completion35 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted488}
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
            raise ValueError('Incomplete original target cannot enter exact501')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 6,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted488 = base488.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted488)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted488)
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
                'Accepted501 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 501, 'Accepted501 count differs')
    core = json_pin(HERE/'accepted501_core.json', CORE501_SHA)
    require(core["schema"] == 'p196-exact501-core-from-original35/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 488 and core["previous_core_sha256"] == CORE488_SHA
            and core["individual_passes"] == 2 and core["individual_endpoint_audits"] == 6
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact501 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/"original_completion35_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["schema"] == "p196-original-completion35-individual-outcomes/v1"
            and bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_bytes"] == ARTIFACT_BYTES
            and bindings["artifact_sha256"] == ARTIFACT_SHA and bindings["gate_sha256"] == GATE_SHA
            and bindings["run"] == CONFIG["run"] and bindings["job"] == CONFIG["job"]
            and bindings["source_commit"] == CONFIG["source_commit"]
            and bindings["accepted488_core_sha256"] == CORE488_SHA
            and bindings["accepted501_core_sha256"] == CORE501_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["source_manifest_sha256"] == file_pin("target_manifest.json")
            and bindings["source_registry_sha256"] == file_pin("registry.json")
            and bindings["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and bindings["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and bindings["published_source_file_count"] == 465
            and bindings["published_peer_review_files"] == 0
            and bindings["published_draft_peer_review_files"] == 1
            and bindings["published_control_file_count"] == 28
            and bindings["published_activation_records_in_controls"] == 0
            and bindings["supplemental_git_activation_file_count"] == 8
            and bindings["supplemental_activation_records_are_original_zip_members"] is False
            and bindings["accepted_prior_pairs_unchanged"] == 488
            and bindings["individual_passes"] == 2 and bindings["individual_endpoint_audits"] == 6
            and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"]
            and bindings["accepted_new_modules"] == COHORT["passed"]
            and bindings["p196_decided"] is False,
            "Original preservation binding differs")
    require(len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 2,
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
                'Exact501 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion35 target entered exact501')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted501 context')


def evidence_pins():
    pins = {"prior488/"+rel:pin["sha256"] for rel,pin in CONFIG["prior488_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted501_core.json":CORE501_SHA,
        "original_completion35_bindings.json":ORIGINAL_BINDINGS_SHA,"intake_reuse501.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins


def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"),"gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False,"original_accepted_pairs":488,
        "individual_passes":2,"individual_endpoint_audits":6,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":"p196-exact501-single-artifact-reuse-intake/v1",
        "status":"EXACT501_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior488_original_cohort":base488.original_summary(),
        "reused_pair_count":501,"previously_accepted_pair_count":488,
        "individual_passes_reused":2,"individual_endpoint_audits_preserved":6,
        "original_failed_targets_preserved":4,"original_blocked_targets_preserved":21,
        "preserved_prior488_history_files":len(CONFIG["prior_history_members"]),"observed_core_sha256":CORE501_SHA,
        "preserved_current_source_files":465,"preserved_current_peer_review_files":0,
        "preserved_current_draft_peer_review_files":1,
        "preserved_current_control_files":28,"preserved_preflight_history_files":0,
        "preserved_current_activation_files":0,"supplemental_git_peer_review_files":8,
        "supplemental_git_original_acceptance_records":3,
        "original_peer_review_embedded_in_activation":False,
        "original_peer_review_embedded_in_original_zip":False,
        "original_peer_review_present_in_git_activation":True,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "original_peer_review_sha256":CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation35/review.json"]["sha256"],
        "metadata_recovery_report_sha256":CONFIG["metadata_recovery"]["report_sha256"],
        "previous_core_sha256":CORE488_SHA,"controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA,"base488_adapter_sha256":BASE488_ADAPTER_SHA,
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
            'Original completion35 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted501_parser')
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
    atomic_json(work/'accepted501.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted501.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted501.json'), "exact_reused_pairs":501,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")


def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted501 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted501.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted501 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted501_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion35 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
