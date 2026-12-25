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
CONFIG_SHA = "8ecf35c34687d7245721ef24967d88febbcf58457c9eb8efa84ad310abc43a94"
CORE501_SHA = "794da0de6b5bf1c1d96c03126efac2d193aa9aa392c320143209a982d6a61f77"
BASE488_ADAPTER_SHA = "dd2f7e4f98fd0d1b99fc7fdcad9be8cba58b8326bffb95a95d3a6ca0f2652d11"
GATE_SHA = "ef4491c5587ffdd19d157fe715fcfc81e1e99d5a4e68d742aa179c604b7ad3ca"
ARTIFACT_ID = 17855232578
ARTIFACT_BYTES = 541178142
ARTIFACT_SHA = "ea9295528ce3d92458a297970f12b2c38cf4d89a51083725ea66362c3deacc6a"
PARSER_RELATIVE = "prior488/prior486/prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior488/prior486/prior470/prior461/prior444/prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "d09bdad80832015b913fd8dea0dc1172ee7bd391f2a50cc8146eb9e2b8f613fb"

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
        and CONFIG["run"] == 51802970569 and CONFIG["job"] == 160150227511
        and CONFIG["source_commit"] == "b46b5169afd98dd2065fe1145de7f95cf5155805"
        and CONFIG["core501_sha256"] == CORE501_SHA and CONFIG["core488_sha256"] == CORE488_SHA
        and CONFIG["prior488_adapter_sha256"] == BASE488_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior488_files"]) == 932
        and len(CONFIG["prior_history_members"]) == 5995
        and COHORT["label"] == "completion35"
        and len(COHORT["files"]) == 686
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (29, 64, 13, 24, 3, 13)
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
            and tree["status"] == "ALL633_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted488_core_sha256"] == CORE488_SHA
            and tree["source_commit"] == plan["source_commit"] == "860e1a9a6b382c32df2dca724d3d46527529ced2"
            and tree["source_tree"] == plan["source_tree"] == "d4e3ecd851f8734756d364d87686f3b6d84d66d8"
            and tree["source_subtree"] == "ecaa19a3532bd60044acceb43043e7f2350c8558"
            and tree["source_packet_file_count"] == len(tree["actual_tree_file_readbacks"]) == 633
            and tree["source_packet_utf8_bytes"] == 8811792
            and tree["accepted_count"] == 488 and tree["new_module_count"] == 29
            and tree["endpoint_audit_count"] == 64
            and tree["new_registry_roots"] == CONFIG["new_registry_roots"]
            and len(tree["new_registry_roots"]) == 5
            and len(tree["accepted_direct_dependencies"]) == 20
            and tree["accepted_modules_selected"] == 0
            and tree["source_frozen_revision"] == 1
            and tree["complete_endpoint_statement_count"] == 64
            and tree["complete_endpoint_statements_sha256"]
                == file_pin("source_publication/endpoint_statements.json")
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False and tree["source_frozen_bytes_modified"] is False
            and tree["selected_lean_sources_modified"] is False and tree["registry_modified"] is False
            and tree["all_selected_proof_checks"] == "PENDING"
            and all(tree[k] == 0 for k in ["compiler_calls","checker_calls","numeric_queries",
                "intake_calls","accepted_object_reads","accepted_proof_reruns"]),
            "Original immutable source-tree binding differs")
    require(tree["sole_parent"] == tree["primary_parent"] == "5550af1daed9077d1a80ac13f61b589b7b00333f"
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
    require(len(names) == len(set(names)) == 633 and total_bytes == 8811792
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete633 publication differs")

def validate_peer_review(work, data, tree):
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin == CONFIG["supplemental_origin_contract"]
            and origin["archive_members"] is False
            and origin["activation_record_count"] == 16
            and origin["acceptance_custody_record_count"] == 3
            and len(origin["files"]) == 19
            and len(CONFIG["supplemental_git_files"]) == 20,
            "Supplemental exact original35 evidence boundary differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Supplemental exact evidence pin differs")
    def supplemental(relative):
        name = "supplemental_git_evidence/"+relative
        return json_pin(HERE/name, CONFIG["supplemental_git_files"][name]["sha256"])
    wrapper = supplemental("activation35/review.json")
    require(wrapper == CONFIG["peer_review_contract"]
            and wrapper["schema"] == "p196-completion35-root-final-controller-review/v1"
            and wrapper["status"] == "PASS_STATIC_AND_LOCAL_METADATA_READY_FOR_ONE_ORIGINAL_RUN"
            and wrapper["controller_commit"] == "9bc4c8ce3b2f31c3303ab672e880d5e738639e4e"
            and wrapper["controller_tree"] == "41882b34801e311d224f919d7a98d21f40234ef3"
            and wrapper["controller_subtree"] == "b44672559253e33167e830ae9e155bf0233ce2fb"
            and wrapper["controller_parent"] == "9e78ec664911cfe1796043f38a9501e2c88a8736"
            and wrapper["source_commit"] == tree["source_commit"]
            and wrapper["intake_commit"] == tree["sole_parent"]
            and wrapper["controller_binding_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation35/controller_publication_binding.json"]["sha256"]
            and wrapper["p196_decided"] is False,
            "Original exact supplemental final peer contract differs")
    require(wrapper["scope"] == {
        "accepted_pairs":488,"new_modules":29,"endpoint_audits":64,
        "direct_accepted_tuples":20,"roots":5}
            and wrapper["preserved_subtrees"] == {
                "source":"ecaa19a3532bd60044acceb43043e7f2350c8558",
                "intake":"b11a57c433e07cd365a07c43a9e29df43d9eea5e",
                "source_unchanged":True,"intake_unchanged":True},
            "Original peer source/intake scope differs")
    pin_names = {"completion35_runner.py":"original_controller.py",
        "validate_static.py":"original_hosted_validator.py",
        "control_manifest.json":"original_control_manifest.json",
        "workflow.yml.txt":"original_workflow.yml",
        "source_tree_binding.json":"source_tree_binding.json",
        "intake_independent_review.json":"intake_independent_review.json"}
    require(set(wrapper["pins"]) == set(pin_names)
            and all(wrapper["pins"][key] == file_pin(name) for key,name in pin_names.items())
            and wrapper["static_checks"] == 1650 and wrapper["static_checks_pass"] is True
            and wrapper["actual_controller_files"] == 36
            and wrapper["actual_ancestor_delta_checks"] == 6
            and wrapper["local_checkout_files"] == 1602 and wrapper["execution_inputs"] == 1574
            and wrapper["protected_gate_functions_unchanged_from13_and34"]
                == ["gate_targets","read_plan","main"]
            and all(wrapper[k] == 0 for k in [
                "compiler_calls","checker_calls","archive_reads","full_intake_calls","accepted_proof_replays"]),
            "Original peer protected boundary and validation counts differ")
    local = wrapper["local_metadata_preflight"]
    require(local["location"] == "LOCAL_NATIVE_PYTHON"
            and local["invocations"] == 1 and local["returncode"] == 0
            and local["elapsed_seconds"] == 6.344130911999855
            and local["execution_record_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation35/local_static_execution.json"]["sha256"]
            and local["original_output_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation35/local_static_validation.json"]["sha256"]
            and local["original_log_sha256"]
                == CONFIG["supplemental_git_files"]["supplemental_git_evidence/activation35/local_static_validation.log"]["sha256"],
            "Original single local metadata preflight differs")
    require(wrapper["workflow_trigger"] == {
        "branch":"research/ffba-completion35-20261224",
        "file":".github/workflows/ffba-completion35.yml",
        "old_workflows_unchanged":45,"old_selectors_matching_branch":0,"intended_matches":1}
            and wrapper["activation"] == "NOT_YET_PERFORMED"
            and wrapper["new_theorem_acceptance"]
                == "PENDING_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_AND_IMPORTED_AXIOM_AUDITS",
            "Historical peer activation/proof boundary differs")
    narrow = supplemental("activation35/cap_independent_review.json")
    require(narrow == CONFIG["narrow_peer_review_contract"]
            and narrow == data["control_publication/independent_workflow_review/review.json"]
            and narrow["schema"] == "p196-completion35-workflow-schema-cap-review/v1"
            and narrow["status"] == "PASS_STATIC_NARROW_WORKFLOW_SCHEMA_AND_FAILURE_PRESERVATION"
            and wrapper["cap_independent_review_sha256"]
                == file_pin("control_publication/independent_workflow_review/review.json")
            and narrow["scope"] == {
                "selected_modules":29,"endpoint_audits":64,"accepted_count":488,
                "source_files":633,"intake_files":932,"root_controls":8,"downloader_files":1,
                "execution_inputs":1574,"source_utf8_bytes":8811792,
                "accepted_direct_tuples":20,"new_roots":5}
            and narrow["source_commit"] == tree["source_commit"]
            and narrow["source_tree"] == tree["source_tree"]
            and narrow["source_parents"] == tree["parents"]
            and narrow["accepted488_core_sha256"] == CORE488_SHA
            and narrow["original_completion34_bindings_sha256"] == base488.ORIGINAL_BINDINGS_SHA
            and narrow["data_validation"]["checks_passed"] == 115
            and narrow["data_validation"]["checks_total"] == 115
            and narrow["native_validation_pending"] is True
            and all(narrow[k] == 0 for k in [
                "compiler_calls","checker_calls","python_execution","controller_imports",
                "intake_calls","prepare_calls","artifact_downloads","numeric_queries",
                "accepted_proof_reruns","ref_updates"]),
            "Original independent narrow review differs")
    for key, row in narrow["pins"].items():
        alias = "control_publication/"+key
        require(alias in COHORT["files"] and row["sha256"] == file_pin(alias)
                and row["utf8_bytes"] == COHORT["files"][alias]["bytes"],
                "Original narrow exact source/control pin differs")
    publication = supplemental("activation35/controller_publication_binding.json")
    require(publication == CONFIG["controller_publication_contract"]
            and publication["schema"] == "p196-completion35-controller-immutable-publication-binding/v1"
            and publication["status"] == "ALL36_ACTUAL_TREE_CONTENT_BINDINGS_PASS"
            and publication["commit"] == wrapper["controller_commit"]
            and publication["tree"] == wrapper["controller_tree"]
            and publication["controller_subtree"] == wrapper["controller_subtree"]
            and publication["sole_parent"] == wrapper["controller_parent"]
            and publication["parents"] == [wrapper["controller_parent"]]
            and publication["source_commit"] == tree["source_commit"]
            and publication["intake_commit"] == tree["sole_parent"]
            and publication["preserved_subtrees"] == wrapper["preserved_subtrees"]
            and publication["controller_directory_files"] == 35
            and publication["workflow_files"] == 1
            and publication["new_actual_tree_files"] == 36
            and len(publication["file_readbacks"]) == 36
            and publication["complete_review_closure"] == {
                "source":633,"intake":932,"controller_directory":35,"workflow":1,
                "downloader":1,"total":1602}
            and publication["execution_input_partition"] == {
                "source":633,"intake":932,"controller_context":8,"downloader":1,"total":1574}
            and publication["cap_review"]["sha256"] == wrapper["cap_independent_review_sha256"]
            and publication["cap_review"]["checks"] == 115
            and publication["native_preflight"] == "PENDING_ROOT_OWNED_SEPARATE_RECORD"
            and all(publication[k] == 0 for k in [
                "compiler_calls","checker_calls","intake_calls","accepted_proof_replays",
                "artifact_downloads","ref_updates"]),
            "Original complete controller publication differs")
    actual = publication["actual_commit"]
    require(actual["sha"] == publication["commit"]
            and actual["tree"]["sha"] == publication["tree"]
            and [r["sha"] for r in actual["parents"]] == publication["parents"]
            and publication["actual_controller_tree"]["sha"] == publication["controller_subtree"]
            and publication["actual_controller_tree"]["truncated"] is False
            and len(publication["ancestor_deltas"]) == 6
            and all(r["exact"] is True for r in publication["ancestor_deltas"]),
            "Original publication actual Git identities differ")
    prefix = publication["prefix"]+"/"
    names = []
    for bound in publication["file_readbacks"]:
        if bound["path"] == ".github/workflows/ffba-completion35.yml":
            relative = "workflow.yml.txt"
        else:
            require(bound["path"].startswith(prefix),
                    "Original controller publication path differs")
            relative = bound["path"][len(prefix):]
        name = "control_publication/"+relative
        require(name in COHORT["files"] and bound["exact"] is True
                and bound["full_path"] == bound["path"]
                and bound["git_blob_sha"] == bound["git_blob"]
                and bound["bytes"] == bound["utf8_bytes"]
                and bound["sha256"] == file_pin(name)
                and bound["utf8_bytes"] == COHORT["files"][name]["bytes"],
                "Preserved original controller publication pin differs")
        raw = pinned(history(work)/name, bound["sha256"])
        require(len(raw) == bound["utf8_bytes"]
                and hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                    == bound["git_blob_sha"],
                "Original controller Git blob differs")
        names.append(name)
    require(len(names) == 36 and len(set(names)) == 35
            and names.count("control_publication/workflow.yml.txt") == 2
            and all(names.count(name) == 1 for name in set(names)
                    if name != "control_publication/workflow.yml.txt")
            and set(names) == {n for n in COHORT["files"] if n.startswith("control_publication/")},
            "Original complete35 control files and duplicate workflow binding differ")

def load_cohort_controls(work, accepted488):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion35 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 35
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
            and manifest["new_module_count"] == len(targets) == 29
            and manifest["endpoint_audit_count"] == 64
            and manifest["total_module_count"] == 517
            and sum(len(r["endpoints"]) for r in targets) == 64
            and set(registry) == {COHORT["registry_key"]}, 'Original completion35 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == len(tree["new_registry_roots"]) == 5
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
            and plan["new_modules"] == 29 and plan["new_endpoints"] == 64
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
        "new_modules":29, "new_endpoints":64}, "Original target preparation differs")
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
            and review["accepted_context"]['completion34']["new_original_passes"] == 2
            and review["accepted_context"]['completion34']["new_original_endpoint_audits"] == 6
            and review["accepted_context"]['completion34']["previous_accepted_count"] == 486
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
            and len(review["accepted_direct_dependencies"]) == 20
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
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (488,29,64),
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
                 static["accepted_direct_dependencies"]) == (1574, 633, 932, 488, 29, 64, 20)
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
            and gate["new_objects_checked"] == 13 and gate["endpoint_audits_checked"] == 24
            and gate["requested_endpoint_audits"] == 64
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 29 and gate["p196_decided"] is False,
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
            and sum(len(r["endpoints"]) for r, _ in passed) == 24,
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
            and core["individual_passes"] == 13 and core["individual_endpoint_audits"] == 24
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
            and bindings["published_source_file_count"] == 633
            and bindings["published_peer_review_files"] == 1
            and bindings["published_draft_peer_review_files"] == 0
            and bindings["published_control_file_count"] == 35
            and bindings["published_activation_records_in_controls"] == 0
            and bindings["supplemental_git_activation_file_count"] == 16
            and bindings["supplemental_activation_records_are_original_zip_members"] is False
            and bindings["accepted_prior_pairs_unchanged"] == 488
            and bindings["individual_passes"] == 13 and bindings["individual_endpoint_audits"] == 24
            and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"]
            and bindings["accepted_new_modules"] == COHORT["passed"]
            and bindings["p196_decided"] is False,
            "Original preservation binding differs")
    require(len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 13,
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
        "individual_passes":13,"individual_endpoint_audits":24,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":"p196-exact501-single-artifact-reuse-intake/v1",
        "status":"EXACT501_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior488_original_cohort":base488.original_summary(),
        "reused_pair_count":501,"previously_accepted_pair_count":488,
        "individual_passes_reused":13,"individual_endpoint_audits_preserved":24,
        "original_failed_targets_preserved":3,"original_blocked_targets_preserved":13,
        "preserved_prior488_history_files":len(CONFIG["prior_history_members"]),"observed_core_sha256":CORE501_SHA,
        "preserved_current_source_files":633,"preserved_current_peer_review_files":1,
        "preserved_current_draft_peer_review_files":0,
        "preserved_current_control_files":35,"preserved_preflight_history_files":0,
        "preserved_current_activation_files":0,"supplemental_git_peer_review_files":16,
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
