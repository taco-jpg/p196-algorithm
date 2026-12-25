#!/usr/bin/env python3
"""Reuse exact426 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "b46ebc42d9f2bedbc7dcf0492787276a02ac4c8b991005148e59b579018265f2"
CORE426_SHA = "4bbd2eb62408512c3e6bf7e4a3afb64ae226ccf250d01b18b692519b65a3832d"
BASE417_ADAPTER_SHA = "7f67f5d6b48230fc13f41e01a844c2e9351c4f75f5b7ab6cf15324a5d857e563"
GATE_SHA = "5815748d5b993e27c7adde5eb7d1d8184df7f61c49a7ee98743dc9ced9775810"
ARTIFACT_ID = 17829385052
ARTIFACT_BYTES = 318175091
ARTIFACT_SHA = "224badd4a773be611bf7d0df5fcad23995c3bfc94427053f8ea0077ca59a2458"
PARSER_RELATIVE = "prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "7a03aabd9f1b00a52ed9d735fdbde6a78cd9506ebc416df3d884937dab54e3ce"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior417_files"].items():
    bootstrap_pin(HERE/"prior417"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior417/intake_reuse417.py"
bootstrap_pin(_path, BASE417_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted426_base417", _path)
base417 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base417)
helpers, prior, original = base417.helpers, base417.prior, base417.original
sha, digest, require, pinned = base417.sha, base417.digest, base417.require, base417.pinned
put, atomic_json, timestamp = base417.put, base417.atomic_json, base417.timestamp
exact_zip_bytes, validate_imports = base417.exact_zip_bytes, base417.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base417.BUILD_SHA, base417.PARSER_SHA, base417.LIMITS
LEAN_SHA, CHECKER_SHA = base417.LEAN_SHA, base417.CHECKER_SHA
CORE417_SHA = base417.CORE417_SHA
history_helpers = base417.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact426-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51735367690 and CONFIG["job"] == 159933661420
        and CONFIG["source_commit"] == "9685b274ed0f89ba038b8ce7b751492f820a526e"
        and CONFIG["core426_sha256"] == CORE426_SHA and CONFIG["core417_sha256"] == CORE417_SHA
        and CONFIG["prior417_adapter_sha256"] == BASE417_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior417_files"]) == 595
        and len(CONFIG["prior_history_members"]) == 3456
        and COHORT["label"] == "completion28_transport1"
        and len(COHORT["files"]) == 177
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (23, 45, 9, 18, 7, 7)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact426 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/"prior_completion28_transport1"

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior417 history size differs")
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior417 history changed")

def verify_prior417_intake(data, rows):
    intake = data["intake.json"]
    expected = base417.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted417.json")
            and data["accepted417.json"] == rows,
            "Original417 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted417.json"), "exact_reused_pairs":417,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original417 reuse preparation differs")

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion28-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL122_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted417_core_sha256"] == CORE417_SHA
            and tree["source_commit"] == plan["source_commit"] == "595db9639fe44cd151e6904efcdc3bb32bf312dc"
            and tree["actual_tree"] == plan["source_tree"] == "342a66348fc7d7798fc17fa00b80f7bf0e4b0380"
            and tree["sole_parent"] == "7dc44ba34788b2376e63f238a17928f7259adee6"
            and tree["base_tree"] == "05d84e928a46d6047c30c7fa82943ce5bce65ba3"
            and tree["parents"] == [tree["sole_parent"]]
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 122
            and tree["frozen_utf8_bytes"] == 1456113
            and tree["accepted_pairs"] == 417 and tree["new_module_count"] == 23
            and tree["new_endpoint_audit_count"] == 45 and tree["new_registry_roots"] == 4
            and tree["accepted_direct_dependencies"] == 15 and tree["accepted_modules_selected"] == 0
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False and tree["source_frozen_bytes_modified"] is False
            and tree["all_selected_proof_checks"] == "PENDING"
            and all(tree[k] == 0 for k in ["compiler_calls","checker_calls","numeric_queries",
                "intake_calls","accepted_object_reads","accepted_proof_reruns"]),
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
    require(len(names) == len(set(names)) == 122 and total_bytes == 1456113
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete122 publication differs")


def validate_peer_review(work, data, tree):
    prefix = "supplemental_git_evidence/completion28-peer-review-20261224/"
    def read(name):
        rel = prefix+name
        return json_pin(HERE/rel, CONFIG["supplemental_git_files"][rel]["sha256"])
    wrapper = read("review.json")
    contract = CONFIG["peer_review_contract"]
    require({k:wrapper[k] for k in contract} == contract,
            "Original exact supplemental peer contract differs")
    wc, wp = wrapper["candidate"], wrapper["pins"]
    require(wrapper["schema"] == "p196-completion28-independent-controller-peer-review/v1"
            and wrapper["status"] == "PASS_INDEPENDENT_CURRENT_TREE_SOURCE_CONTROL_AND_METADATA_FIXTURES"
            and wc["commit"] == "cf6858376addc248dd8d5545b890ed8effb82a71"
            and wc["tree"] == "a34997df55a70a798c0585922aca24553cd2b922"
            and wc["parents"] == [tree["source_commit"]]
            and wc["source_commit"] == tree["source_commit"] and wc["source_tree"] == tree["actual_tree"]
            and wc["intake_commit"] == tree["sole_parent"]
            and wrapper["counts"] == {"actual_tree_files":737,"source_files":122,"intake_files":595,
                "published_controller_files":19,"additional_pinned_downloader_files":1,
                "execution_pins":726,"accepted_pairs":417,"new_modules":23,
                "new_imported_endpoint_audits":45,"accepted_direct_tuples":15,
                "final_registry_roots":4,"dependency_entry_modules":9}
            and all(wrapper["limits"][k] == v for k,v in LIMITS.items())
            and wrapper["limits"]["workflow_minutes"] == 360
            and wrapper["limits"]["new_target_step_minutes"] == 330
            and wrapper["blockers"] == [] and wrapper["p196_decided"] is False,
            "Original supplemental peer scope differs")
    links = {
        "runner_sha256":file_pin("original_controller.py"),
        "control_manifest_sha256":file_pin("original_control_manifest.json"),
        "workflow_sha256":file_pin("original_workflow.yml"),
        "validator_sha256":file_pin("original_hosted_validator.py"),
        "source_manifest_sha256":file_pin("target_manifest.json"),
        "registry_sha256":file_pin("registry.json"),
        "aggregate_source_review_sha256":file_pin("source_interface_review.json"),
        "source_binding_sha256":file_pin("source_tree_binding.json"),
        "accepted417_core_sha256":CORE417_SHA,"intake_adapter_sha256":BASE417_ADAPTER_SHA,
        "adopted_root_intake_review_sha256":file_pin("intake_independent_review.json"),
        "baseline13_sha256":file_pin("control_publication/baseline_completion13_runner.py"),
        "adopted_original417_metadata_report_sha256":file_pin("control_publication/original417_metadata_report.json")}
    require(all(wp[k] == v for k,v in links.items()), "Original peer pin/interface binding differs")
    old = wrapper["original_acceptance"]
    require(old["run"] == base417.CONFIG["run"] and old["job"] == base417.CONFIG["job"]
            and old["artifact"] == base417.ARTIFACT_ID and old["artifact_bytes"] == base417.ARTIFACT_BYTES
            and old["artifact_sha256"] == base417.ARTIFACT_SHA and old["gate_sha256"] == base417.GATE_SHA
            and old["previous_accepted_count"] == 394
            and old["individual_new_passes"] == 23 and old["individual_endpoint_audits"] == 48
            and old["whole_original_gate_passed"] is False, "Original peer acceptance boundary differs")
    validation = wrapper["validation"]
    require(validation["execution_context"] == "LOCAL_NATIVE_METADATA_ONLY"
            and validation["validator_executions"] == 1 and validation["validator_exit_code"] == 0
            and validation["negative_fixtures"] == validation["negative_rejections"] == 47
            and validation["postflight_unchanged_files"] == 737
            and validation["forbidden_attempts"] == []
            and all(validation[k] == 0 for k in ["accepted_rows_calls","prepare_calls","read_intake_calls",
                "compiler_calls","checker_calls","numeric_queries","object_bytes_read","artifact_downloads",
                "accepted_proof_reruns","branch_or_ref_updates"]),
            "Original peer execution boundary differs")
    negative, executions = read("negative_fixture_results.json"), read("native_execution_records.json")
    context, postflight = read("local_execution_context.json"), read("postflight_files.json")
    actual = read("actual_tree_file_bindings.json")
    require(negative["status"] == "PASS_ALL47_REJECTED"
            and negative["fixture_count"] == len(negative["fixtures"]) == 47
            and all(r["status"] == "REJECTED" for r in negative["fixtures"])
            and negative["forbidden_attempts"] == [] and negative["reviewed_files_unchanged"] == 737
            and context["execution_context"] == "LOCAL_NATIVE_METADATA_ONLY"
            and context["validator_executions"] == 1 and context["metadata_harness_attempts"] == 2
            and executions["native_positive"]["exit_code"] == 0
            and executions["native_fixture_initial"]["exit_code"] == 1
            and executions["native_fixture_final"]["exit_code"] == 0
            and len(postflight) == len(actual) == len({r["path"] for r in actual}) == 737
            and {r["path"]:r["bytes"] for r in postflight}
                == {r["path"]:r["utf8_bytes"] for r in actual},
            "Original peer fixtures, tree and initial harness failure differ")
    manifest = read("manifest.json")
    require(manifest["schema"] == "completion28-peer-evidence-manifest/v1"
            and manifest["status"] == "PASS_STATIC_METADATA_ONLY"
            and manifest["candidate_commit"] == wc["commit"] and manifest["candidate_tree"] == wc["tree"]
            and manifest["file_count_excluding_manifest"] == len(manifest["files"]) == 27,
            "Original peer evidence inventory differs")
    for row in manifest["files"]:
        require(CONFIG["supplemental_git_files"][prefix+row["path"]]
                == {"sha256":row["sha256"],"bytes":row["utf8_bytes"]},
                "Original peer evidence file differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion28-supplemental-peer-origin/v1"
            and origin["source_commit"] == "2b61236f7dc1644c8d22490e6b817c657a11b04d"
            and origin["archive_members"] is False and len(origin["files"]) == 28
            and origin["review_sha256"] == CONFIG["supplemental_git_files"][prefix+"review.json"]["sha256"]
            and len(CONFIG["supplemental_git_files"]) == 29,
            "Original supplemental Git origin differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Original supplemental Git pin differs")

def validate_transport(work, data):
    binding = data["transport_successor/transport_binding.json"]
    peer = data["transport_successor/activation/root_adopted_peer_review.json"]
    intent = data["transport_successor/activation/activation_intent.json"]
    root_failure = data["transport_successor/activation/original28_root_review.json"]
    custody = data["transport_successor/activation/original28_custody.json"]
    library = data["transport_successor/activation/original28_library_receipt.json"]
    require(binding["schema"] == "p196-completion28-toolchain-transport-successor/v1"
            and binding["status"] == "SOURCE_COMPLETE_NARROW_TRANSPORT_REVIEW_PENDING"
            and binding["original_workflow"]["sha256"] == file_pin("original_workflow.yml")
            and binding["successor_workflow"]["sha256"] == file_pin("transport_workflow.yml")
            and binding["successor_workflow"]["branch"] == "research/ffba-completion28-transport1-20261224"
            and binding["unchanged"]["controller"] == file_pin("original_controller.py")
            and binding["unchanged"]["validator"] == file_pin("original_hosted_validator.py")
            and binding["unchanged"]["controls"] == file_pin("original_control_manifest.json")
            and (binding["unchanged"]["accepted_pairs"], binding["unchanged"]["new_modules"],
                 binding["unchanged"]["imported_endpoint_audits"]) == (417,23,45)
            and binding["unchanged"]["all_gate_functions_and_limits"] is True
            and len(binding["literal_replacements"]) == 6,
            "Original transport successor binding differs")
    old = pinned(history(work)/"original_workflow.yml", file_pin("original_workflow.yml")).decode()
    new = old
    for change in binding["literal_replacements"]:
        require(new.count(change["before"]) == 1, "Transport forward replacement is not unique")
        new = new.replace(change["before"], change["after"], 1)
    actual = pinned(history(work)/"transport_workflow.yml", file_pin("transport_workflow.yml")).decode()
    require(new == actual, "Active transport workflow differs from the reviewed exact delta")
    inverse = actual
    for change in reversed(binding["literal_replacements"]):
        require(inverse.count(change["after"]) == 1, "Transport inverse replacement is not unique")
        inverse = inverse.replace(change["after"], change["before"], 1)
    require(inverse == old, "Original workflow cannot be reconstructed exactly")
    require(peer["schema"] == "p196-completion28-transport1-independent-peer-review/v1"
            and peer["status"] == "PASS_STATIC_TRANSPORT_DELTA"
            and peer["candidate_commit"] == intent["candidate_commit"] == "30c900ba28af783875f4513ecff4ea72d3020bd1"
            and peer["candidate_tree"] == "9bd0f08afba2d97ce78115fdf7a8a73d01084183"
            and peer["transport_binding_sha256"] == file_pin("transport_successor/transport_binding.json")
            and peer["successor_workflow"] == intent["workflow"]
            and peer["successor_workflow"]["sha256"] == file_pin("transport_workflow.yml")
            and peer["reviewed_baseline"]["review_sha256"]
                == CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"]
            and intent["schema"] == "p196-completion28-transport1-single-activation-intent/v1"
            and intent["status"] == "REVIEWED_PENDING_SINGLE_FRESH_PUSH"
            and intent["peer_review_sha256"] == file_pin("transport_successor/activation/root_adopted_peer_review.json")
            and intent["accepted_proofs_to_rerun"] == []
            and peer["blockers"] == [] and peer["p196_decided"] is False
            and all(peer["validation"][k] == 0 for k in ["controller_imports","workflow_executions",
                "installer_executions","compiler_calls","checker_calls","intake_calls","artifact_downloads",
                "numeric_queries","accepted_proof_reruns","branch_or_ref_updates"]),
            "Original transport peer/activation boundary differs")
    predecessor = binding["predecessor"]
    require(predecessor["run"] == root_failure["run"] == custody["run"] == 51733817418
            and predecessor["job"] == root_failure["job"] == custody["job"] == 159928726595
            and predecessor["accepted_intake"] == "SKIPPED"
            and predecessor["compiler_calls"] == predecessor["checker_calls"] == predecessor["new_accepted"] == 0
            and predecessor["never_reactivate"] is True
            and root_failure["status"] == "CONFIRMED_TRANSPORT_FAILURE_BEFORE_INTAKE_AND_PROOFS"
            and root_failure["library_receipt_sha256"] == file_pin("transport_successor/activation/original28_library_receipt.json")
            and root_failure["original_log_sha256"] == file_pin("transport_successor/original_job159928726595.log")
            and custody["artifact_id"] == 17826959684
            and custody["sha256"] == "0a025227d164c8cdc09a9bfa0e9066fb739cb1dd2650e7d252913dd22e9acf64"
            and custody["accepted_count"] == 417 and custody["new_acceptance"] == custody["object_members"] == 0
            and library["original_artifact"] == custody
            and library["library_file_id"] == "libfile_22ee5ba0908881918aa6bc09f2deb458"
            and library["status"] == "FULL_ORIGINAL_SAVED_ONCE_IDENTITY_VERIFIED"
            and library["proof_calls"] == library["intake_calls"] == 0,
            "Original zero-proof transport-failure history differs")

def load_cohort_controls(work, accepted417):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion28 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 19
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    require(sum(name.startswith("transport_successor/") for name in COHORT["files"]) == 17,
            "Original complete transport packet differs")
    verify_prior417_intake(data, accepted417)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion28-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 417 and manifest['accepted417_core_sha256'] == CORE417_SHA
            and manifest["new_module_count"] == len(targets) == 23
            and manifest["endpoint_audit_count"] == 45
            and manifest["total_module_count"] == 440
            and sum(len(r["endpoints"]) for r in targets) == 45
            and set(registry) == {COHORT["registry_key"]}, 'Original completion28 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 4
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion28 registry differs')
    available = {r["module"] for r in accepted417}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion28 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact417-completion28-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE417_ADAPTER_SHA
            and plan['core417_sha256'] == CORE417_SHA
            and plan["reuse_cohort_binding_sha256"] == base417.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 23 and plan["new_endpoints"] == 45
            and plan["accepted"] == accepted417 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base417.GATE_SHA
            and plan["prior_artifact_id"] == base417.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base417.ARTIFACT_SHA
            and plan['completion27_original_bindings_sha256'] == base417.ORIGINAL_BINDINGS_SHA,
            'Original completion28 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":417, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":23, "new_endpoints":45}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted417_core_sha256'] == CORE417_SHA
            and review["source_bindings"] == projected
            and review['original_completion27_bindings_sha256'] == base417.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted417_core_sha256'] == CORE417_SHA
            and review["accepted_context"]['completion27']["original_gate_sha256"] == base417.GATE_SHA
            and review["accepted_context"]['completion27']["original_run"] == base417.CONFIG["run"]
            and review["accepted_context"]['completion27']["original_job"] == base417.CONFIG["job"]
            and review["accepted_context"]['completion27']["original_artifact"] == base417.ARTIFACT_ID
            and review["accepted_context"]['completion27']["new_original_passes"] == 23
            and review["accepted_context"]['completion27']["new_original_endpoint_audits"] == 48
            and review["accepted_context"]['completion27']["previous_accepted_count"] == 394
            and review["accepted_context"]['completion27']["whole_original_gate_passed"] is False
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == CONFIG["accepted_context"]
            and review["accepted_context"]["all_selected_proof_checks"] == "PENDING"
            and all(review["accepted_context"][key] == 0 for key in
                ["checker_calls","compiler_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted417}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 15,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted417-independent-intake-review/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_AND_HOSTED_DATA_VALIDATION"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE417_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == base417.CONFIG_SHA
            and intake_review["pins"]["accepted417_core_sha256"] == CORE417_SHA
            and intake_review["pins"]["original_bindings_sha256"] == base417.ORIGINAL_BINDINGS_SHA
            and intake_review["original_evidence"]["gate_sha256"] == base417.GATE_SHA
            and intake_review["current_adapter_runtime_metadata_validated"] is True
            and intake_review["accepted_proof_reruns"] == 0,
            "Original417 independent intake review differs")
    validate_peer_review(work, data, tree)
    validate_transport(work, data)
    require(controls["schema"] == "p196-exact417-completion28-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (417,23,45),
            "Original control manifest boundary differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion28-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (726, 122, 595, 417, 23, 45, 15)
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
            and gate["accepted_object_pairs_unchanged"] == 417
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 9 and gate["endpoint_audits_checked"] == 18
            and gate["requested_endpoint_audits"] == 45
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 23 and gate["p196_decided"] is False,
            'Original terminal completion28 transport1 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted417}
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
            raise ValueError('Incomplete original target cannot enter exact426')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 18,
            "Original terminal partition differs")
    return targets, gate, passed


def accepted_rows(work):
    verify_prior_history(work)
    accepted417 = base417.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted417)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted417)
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
                'Accepted426 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 426, 'Accepted426 count differs')
    core = json_pin(HERE/'accepted426_core.json', CORE426_SHA)
    require(core["schema"] == 'p196-accepted426-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 417 and core["previous_core_sha256"] == CORE417_SHA
            and core["individual_passes"] == 9 and core["individual_endpoint_audits"] == 18
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact426 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/'completion28_original_bindings.json', ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings['accepted417_core_sha256'] == CORE417_SHA
            and bindings['accepted426_core_sha256'] == CORE426_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 122 and bindings["published_peer_review_files"] == 0
            and bindings["published_control_file_count"] == 19 and bindings["transport_successor_file_count"] == 17
            and bindings["original28_zero_proof_failure_preserved"] is True
            and bindings["transport_peer_review_sha256"] == file_pin("transport_successor/activation/root_adopted_peer_review.json")
            and bindings["original28_library_receipt_sha256"] == file_pin("transport_successor/activation/original28_library_receipt.json")
            and bindings["accepted_prior_pairs_unchanged"] == 417
            and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 9, "Preserved accepted addition count differs")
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
                'Exact426 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion28 transport1 target entered exact426')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted426 context')


def evidence_pins():
    pins = {"prior417/"+rel:pin["sha256"] for rel,pin in CONFIG["prior417_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted426_core.json":CORE426_SHA,
        "completion28_original_bindings.json":ORIGINAL_BINDINGS_SHA,"intake_reuse426.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins

def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"),"gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False,"original_accepted_pairs":417,
        "individual_passes":9,"individual_endpoint_audits":18,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"],
        "earlier_transport_failure_run":51733817418,"earlier_transport_failure_new_passes":0}

def intake_fields():
    return {"schema":"p196-exact426-single-artifact-reuse-intake/v1",
        "status":"EXACT426_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior417_original_cohort":base417.original_summary(),
        "reused_pair_count":426,"previously_accepted_pair_count":417,
        "individual_passes_reused":9,"individual_endpoint_audits_preserved":18,
        "original_failed_targets_preserved":7,"original_blocked_targets_preserved":7,
        "preserved_prior417_history_files":3456,"observed_core_sha256":CORE426_SHA,
        "preserved_current_source_files":122,"preserved_current_peer_review_files":0,
        "preserved_current_control_files":19,"preserved_preflight_history_files":0,
        "preserved_transport_successor_files":17,"supplemental_git_peer_review_files":28,
        "original28_zero_proof_failure_preserved":True,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "transport_workflow_sha256":file_pin("transport_workflow.yml"),
        "transport_peer_review_sha256":file_pin("transport_successor/activation/root_adopted_peer_review.json"),
        "metadata_recovery_report_sha256":CONFIG["metadata_recovery"]["report_sha256"],
        "previous_core_sha256":CORE417_SHA,"controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA,"base417_adapter_sha256":BASE417_ADAPTER_SHA,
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
            'Original completion28 transport1 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted426_parser')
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
    atomic_json(work/'accepted426.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted426.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted426.json'), "exact_reused_pairs":426,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")


def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted426 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted426.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted426 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted426_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion28 transport1 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()


