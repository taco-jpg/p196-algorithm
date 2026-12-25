#!/usr/bin/env python3
"""Reuse exact444 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "d24e92c1498432d6e2fb92f475c9909889cadb5c78dd8b8b7fc131eef61f25f5"
CORE444_SHA = "98d054e45e981c1632920c326552ed9fae2e47a426c2eedbd01d184c5781c205"
BASE439_ADAPTER_SHA = "5cefefe9c6d68643f849b60886929f4a8abb7f44fe94da6ec74a5985dfeac504"
GATE_SHA = "59c0ecb0ec931b1237fa460c81d929ab896e0f96d9a7e093b48aff504c9d8024"
ARTIFACT_ID = 17837690759
ARTIFACT_BYTES = 357648625
ARTIFACT_SHA = "19c9151f5f01b8bed53e0539bc19ebd223f6921de4ee858c317af9e716d2d7b9"
PARSER_RELATIVE = "prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior439/prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "468376e96f59b4362a09818b335c8e25b332c414acd8638bdcd16b51452f2b8e"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior439_files"].items():
    bootstrap_pin(HERE/"prior439"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior439/intake_reuse439.py"
bootstrap_pin(_path, BASE439_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted444_base439", _path)
base439 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base439)
helpers, prior, original = base439.helpers, base439.prior, base439.original
sha, digest, require, pinned = base439.sha, base439.digest, base439.require, base439.pinned
put, atomic_json, timestamp = base439.put, base439.atomic_json, base439.timestamp
exact_zip_bytes, validate_imports = base439.exact_zip_bytes, base439.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base439.BUILD_SHA, base439.PARSER_SHA, base439.LIMITS
LEAN_SHA, CHECKER_SHA = base439.LEAN_SHA, base439.CHECKER_SHA
CORE439_SHA = base439.CORE439_SHA
history_helpers = base439.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact444-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51755670342 and CONFIG["job"] == 159998735818
        and CONFIG["source_commit"] == "087ab42e9cfe8e149ffb5c77b600f11ef0cd8bd8"
        and CONFIG["core444_sha256"] == CORE444_SHA and CONFIG["core439_sha256"] == CORE439_SHA
        and CONFIG["prior439_adapter_sha256"] == BASE439_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior439_files"]) == 698
        and len(CONFIG["prior_history_members"]) == 4119
        and COHORT["label"] == "completion30"
        and len(COHORT["files"]) == 162
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (36, 68, 5, 11, 9, 22)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact444 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))


def history(work):
    return work/"prior_completion30"


def file_pin(name):
    return COHORT["files"][name]["sha256"]


def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior439 history size differs")
        put(work/relative, raw)


def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior439 history changed")


def verify_prior439_intake(data, rows):
    intake = data["intake.json"]
    expected = base439.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted439.json")
            and data["accepted439.json"] == rows,
            "Original439 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted439.json"), "exact_reused_pairs":439,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original439 reuse preparation differs")


def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion30-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted439_core_sha256"] == CORE439_SHA
            and tree["original_completion29_bindings_sha256"] == base439.ORIGINAL_BINDINGS_SHA
            and tree["source_commit"] == plan["source_commit"] == "b8564636841ec2179f752f78686f480c374dacac"
            and tree["actual_tree"] == plan["source_tree"] == "d76bd8d6369564f19ab4dfa437d20a1a5debfe7e"
            and tree["source_subtree"] == "5aba88c7d56d4100ff57fb3a3ee9037224d30b85"
            and tree["sole_parent"] is True
            and tree["primary_parent"] == "3118bbc53f4dea2bf8b5d8bbe714d3bfb73e3512"
            and tree["base_tree"] == "dea04ed9b9219490871656371aba1379b5b63594"
            and tree["parents"] == [tree["primary_parent"]]
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 117
            and tree["frozen_utf8_bytes"] == 1309626
            and tree["accepted_pairs"] == 439 and tree["new_module_count"] == 36
            and tree["new_endpoint_audit_count"] == 68
            and tree["new_registry_roots"] == CONFIG["new_registry_roots"]
            and len(tree["new_registry_roots"]) == 3
            and len(tree["accepted_direct_dependencies"]) == 24
            and tree["accepted_modules_selected"] == 0
            and tree["source_frozen_revision"] == 2
            and tree["source_revision_predecessor"] == tree["primary_parent"]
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
    require(len(names) == len(set(names)) == 117 and total_bytes == 1309626
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete117 publication differs")
    require(tree["metadata_files_changed"] == 6 and tree["metadata_history_files_added"] == 1
            and tree["metadata_revision"]["changed_endpoint_records"] == 13
            and tree["metadata_revision"]["unchanged_endpoint_records"] == 55
            and tree["metadata_revision"]["all_36_source_bytes_and_registry_unchanged"] is True
            and tree["metadata_revision"]["original_partial_headers_sha256"]
                == file_pin("source_publication/history/endpoint_statements_original_partial.json"),
            "Original endpoint-metadata revision history differs")

def validate_peer_review(work, data, tree):
    prefix = "supplemental_git_evidence/completion30-peer-review-20261224/"
    def read(name):
        rel = prefix+name
        return json_pin(HERE/rel, CONFIG["supplemental_git_files"][rel]["sha256"])
    wrapper = read("review.json")
    require(wrapper == CONFIG["peer_review_contract"],
            "Original exact supplemental peer contract differs")
    wc, wp = wrapper["candidate"], wrapper["pins"]
    require(wrapper["schema"] == "p196-completion30-independent-controller-peer-review/v1"
            and wrapper["status"] == "PASS_CLOUD_SOURCE_DATA_AND_ACTUAL_TREE_REVIEW_HOSTED_RUNTIME_PENDING"
            and wc["commit"] == "c8b9592144f780b995c81e1e61b0ab654cc830a5"
            and wc["tree"] == "87ded8707d69451d4b6b68d121d0ead752fad913"
            and wc["sole_parent"] == "c9c066629a2d83d379556dd480ec66ad8c98372a"
            and wrapper["fixed_scope"] == {
                "accepted_pairs":439,"new_modules":36,"new_endpoint_audits":68,
                "accepted_direct_tuples":24,"new_registry_roots":3,"source_files":117,
                "intake_files":698,"execution_context_files":8,"downloader_files":1,
                "execution_pins":824,"current_controller_workflow_records":19,
                "complete_reviewed_closure":835,"accepted_source_compilations":0,
                "accepted_object_replays":0,"numeric_queries":0}
            and wrapper["p196_decided"] is False,
            "Original supplemental peer scope differs")
    source, intake = wrapper["source"], wrapper["intake"]
    require(source["commit"] == tree["source_commit"] and source["tree"] == tree["actual_tree"]
            and source["subtree"] == tree["source_subtree"] and source["source_revision"] == 2
            and source["all117_bytes_unchanged"] is True
            and source["complete68_statement_metadata_adopted"] is True
            and intake["commit"] == "5c9cdd304cc9a556044387bdf12b47512fff70c5"
            and intake["subtree"] == "ed2d4000e3f34aae874b9fcc54c3afc92084d7a3"
            and intake["adapter"] == "intake_reuse439.py"
            and intake["adapter_sha256"] == BASE439_ADAPTER_SHA
            and intake["config_sha256"] == base439.CONFIG_SHA and intake["core_sha256"] == CORE439_SHA
            and intake["current51_content_readbacks_exact"] is True
            and intake["inherited647_subtree_exact"] == "aa7c48cfb20747c23c95b6851b83aeac2a54d93c"
            and intake["root_full_independent_review_adopted"] is True
            and intake["first_current_runtime_pending"] is True,
            "Original peer source/intake revision differs")
    links = {
        "runner_sha256":file_pin("original_controller.py"),
        "control_manifest_sha256":file_pin("original_control_manifest.json"),
        "workflow_sha256":file_pin("original_workflow.yml"),
        "validator_sha256":file_pin("original_hosted_validator.py"),
        "source_tree_binding_sha256":file_pin("source_tree_binding.json"),
        "source_peer_review_sha256":file_pin("control_publication/source_independent_review.json"),
        "intake_root_review_sha256":file_pin("intake_independent_review.json"),
        "cap_narrow_review_sha256":file_pin("control_publication/activation/narrow_workflow_review.json"),
        "baseline_sha256":file_pin("control_publication/baseline_completion13_runner.py")}
    require(all(wp[k] == v for k,v in links.items()), "Original peer pin/interface binding differs")
    old = wrapper["original_acceptance"]
    require(old["run"] == base439.CONFIG["run"] and old["job"] == base439.CONFIG["job"]
            and old["attempt"] == 1
            and old["artifact"] == base439.ARTIFACT_ID and old["artifact_bytes"] == base439.ARTIFACT_BYTES
            and old["artifact_sha256"] == base439.ARTIFACT_SHA and old["gate_sha256"] == base439.GATE_SHA
            and old["previous426"] == 426 and old["individual_new_passes"] == 13
            and old["individual_endpoint_audits"] == 24 and old["failed"] == 5 and old["blocked"] == 9
            and old["whole_original_gate_passed"] is False
            and old["live_original_metadata_read"] is True
            and old["original_archive_downloaded_by_peer"] is False,
            "Original peer acceptance boundary differs")
    validation = wrapper["validation"]
    require(validation["mode"] == "FUNCTIONS_V8_SOURCE_TEXT_JSON_HASH_AND_ACTUAL_GIT_METADATA_ONLY"
            and validation["positive_checks"] == 2017 and validation["positive_all_passed"] is True
            and validation["negative_fixture_count"] == 20 and validation["negative_all_rejected"] is True
            and validation["complete_actual_tree_bindings"] == 835
            and validation["execution_pin_bindings"] == 824
            and validation["raw_content_rechecks"] == 188
            and validation["historical_reused_bindings"] == 647
            and validation["cap_final_checks"] == 65
            and validation["data_validation_sha256"]
                == CONFIG["supplemental_git_files"][prefix+"data_validation.json"]["sha256"]
            and validation["negative_report_sha256"]
                == CONFIG["supplemental_git_files"][prefix+"negative_fixture_results.json"]["sha256"]
            and all(value == 0 for value in wrapper["execution"].values()),
            "Original peer historical execution context differs")
    binding = data["control_publication/activation/peer_publication_binding.json"]
    require(binding["schema"] == "p196-completion30-peer-publication-binding/v1"
            and binding["status"] == "ALL24_EXACT_IMMUTABLE_READBACKS_PASS"
            and binding["commit"] == "fd011c19c6baaef004da62e1f29b162385d5c758"
            and binding["tree"] == "936a94d27f93c135ec0db3d092deda6d2021d7e4"
            and binding["subtree"] == "4fa189a8265eeb1333035373a32ed133b2fe760f"
            and binding["sole_parent"] == wc["commit"] and binding["base_tree"] == wc["tree"]
            and binding["file_count"] == len(binding["files"]) == 24
            and binding["total_bytes"] == 4025488
            and binding["review_sha256"] == CONFIG["supplemental_git_files"][prefix+"review.json"]["sha256"]
            and binding["actual_commit_and_tree_reread"] is True
            and binding["all_existing835_scoped_inputs_and_metadata_unchanged"] is True
            and binding["current_execution_pins824_unchanged"] is True
            and binding["native_python_validation_executed"] is False
            and binding["all_passed"] is True
            and data["control_publication/activation/peer_review.json"] == wrapper,
            "Original embedded peer adoption differs")
    names = []
    for row in binding["files"]:
        require(row["exact"] is True and row["path"] == binding["prefix"]+"/"+row["relative_path"]
                and CONFIG["supplemental_git_files"][prefix+row["relative_path"]]
                    == {"sha256":row["sha256"],"bytes":row["utf8_bytes"]},
                "Original peer publication file differs")
        raw = pinned(HERE/prefix/row["relative_path"], row["sha256"])
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()
                == row["git_blob_sha"], "Original supplemental peer Git blob differs")
        names.append(row["relative_path"])
    require(len(names) == len(set(names)) == 24, "Original peer file set differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion30-supplemental-peer-origin/v1"
            and origin["source_commit"] == binding["commit"] and origin["source_tree"] == binding["tree"]
            and origin["archive_members"] is False and len(origin["files"]) == 24
            and origin["review_sha256"] == binding["review_sha256"]
            and len(CONFIG["supplemental_git_files"]) == 25,
            "Original supplemental Git origin differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Original supplemental Git pin differs")

def load_cohort_controls(work, accepted439):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion30 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 27
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    require(sum(member.startswith("published_controls/activation/") for member in control_members) == 8,
            "Original eight activation records differ")
    verify_prior439_intake(data, accepted439)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion30-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 439 and manifest['accepted439_core_sha256'] == CORE439_SHA
            and manifest["new_module_count"] == len(targets) == 36
            and manifest["endpoint_audit_count"] == 68
            and manifest["total_module_count"] == 475
            and sum(len(r["endpoints"]) for r in targets) == 68
            and set(registry) == {COHORT["registry_key"]}, 'Original completion30 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == len(tree["new_registry_roots"]) == 3
            and derived_roots == set(tree["new_registry_roots"])
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion30 registry differs')
    available = {r["module"] for r in accepted439}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion30 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact439-completion30-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE439_ADAPTER_SHA
            and plan['core439_sha256'] == CORE439_SHA
            and plan["reuse_cohort_binding_sha256"] == base439.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 36 and plan["new_endpoints"] == 68
            and plan["accepted"] == accepted439 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base439.GATE_SHA
            and plan["prior_artifact_id"] == base439.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base439.ARTIFACT_SHA
            and plan['completion29_original_bindings_sha256'] == base439.ORIGINAL_BINDINGS_SHA,
            'Original completion30 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":439, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":36, "new_endpoints":68}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted439_core_sha256'] == CORE439_SHA
            and review["source_bindings"] == projected
            and review['original_completion29_bindings_sha256'] == base439.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted439_core_sha256'] == CORE439_SHA
            and review["accepted_context"]['completion29']["original_gate_sha256"] == base439.GATE_SHA
            and review["accepted_context"]['completion29']["original_run"] == base439.CONFIG["run"]
            and review["accepted_context"]['completion29']["original_job"] == base439.CONFIG["job"]
            and review["accepted_context"]['completion29']["original_artifact"] == base439.ARTIFACT_ID
            and review["accepted_context"]['completion29']["new_original_passes"] == 13
            and review["accepted_context"]['completion29']["new_original_endpoint_audits"] == 24
            and review["accepted_context"]['completion29']["previous_accepted_count"] == 426
            and review["accepted_context"]['completion29']["whole_original_gate_passed"] is False
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == CONFIG["accepted_context"]
            and review["accepted_context"]["all_selected_proof_checks"] == "PENDING"
            and all(review["accepted_context"][key] == 0 for key in
                ["checker_calls","compiler_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted439}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 24
            and tree["accepted_direct_dependencies"] == review["accepted_direct_dependencies"],
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted439-independent-intake-review/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE439_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == base439.CONFIG_SHA
            and intake_review["pins"]["accepted439_core_sha256"] == CORE439_SHA
            and intake_review["pins"]["original_bindings_sha256"] == base439.ORIGINAL_BINDINGS_SHA
            and intake_review["original_evidence"]["gate_sha256"] == base439.GATE_SHA
            and intake_review["current_adapter_runtime_metadata_validated"] is False
            and intake_review["accepted_proof_reruns"] == 0,
            "Original439 independent intake review differs")
    validate_peer_review(work, data, tree)
    require(controls["schema"] == "p196-exact439-completion30-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (439,36,68),
            "Original control manifest boundary differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion30-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (824, 117, 698, 439, 36, 68, 24)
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
            and gate["accepted_object_pairs_unchanged"] == 439
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 5 and gate["endpoint_audits_checked"] == 11
            and gate["requested_endpoint_audits"] == 68
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 36 and gate["p196_decided"] is False,
            'Original terminal completion30 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted439}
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
            raise ValueError('Incomplete original target cannot enter exact444')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 11,
            "Original terminal partition differs")
    return targets, gate, passed


def accepted_rows(work):
    verify_prior_history(work)
    accepted439 = base439.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted439)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted439)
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
                'Accepted444 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 444, 'Accepted444 count differs')
    core = json_pin(HERE/'accepted444_core.json', CORE444_SHA)
    require(core["schema"] == 'p196-accepted444-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 439 and core["previous_core_sha256"] == CORE439_SHA
            and core["individual_passes"] == 5 and core["individual_endpoint_audits"] == 11
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact444 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/"original_completion30_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["schema"] == "p196-original-completion30-individual-outcomes/v1"
            and bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_bytes"] == ARTIFACT_BYTES
            and bindings["artifact_sha256"] == ARTIFACT_SHA and bindings["gate_sha256"] == GATE_SHA
            and bindings["run"] == CONFIG["run"] and bindings["job"] == CONFIG["job"]
            and bindings["source_commit"] == CONFIG["source_commit"]
            and bindings["accepted439_core_sha256"] == CORE439_SHA
            and bindings["accepted444_core_sha256"] == CORE444_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["source_manifest_sha256"] == file_pin("target_manifest.json")
            and bindings["source_registry_sha256"] == file_pin("registry.json")
            and bindings["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and bindings["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and bindings["published_source_file_count"] == 117
            and bindings["published_peer_review_files"] == 24
            and bindings["published_control_file_count"] == 27
            and bindings["accepted_prior_pairs_unchanged"] == 439
            and bindings["individual_passes"] == 5 and bindings["individual_endpoint_audits"] == 11
            and bindings["old_source_compilations"] == bindings["old_object_replays"] == 0
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"]
            and bindings["accepted_new_modules"] == COHORT["passed"]
            and bindings["p196_decided"] is False,
            "Original preservation binding differs")
    require(len(CONFIG["new_original_tuple_receipts"]) == len(passed) == 5,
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
                'Exact444 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion30 target entered exact444')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted444 context')


def evidence_pins():
    pins = {"prior439/"+rel:pin["sha256"] for rel,pin in CONFIG["prior439_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted444_core.json":CORE444_SHA,
        "original_completion30_bindings.json":ORIGINAL_BINDINGS_SHA,"intake_reuse444.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins


def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"),"gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False,"original_accepted_pairs":439,
        "individual_passes":5,"individual_endpoint_audits":11,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}


def intake_fields():
    return {"schema":"p196-exact444-single-artifact-reuse-intake/v1",
        "status":"EXACT444_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior439_original_cohort":base439.original_summary(),
        "reused_pair_count":444,"previously_accepted_pair_count":439,
        "individual_passes_reused":5,"individual_endpoint_audits_preserved":11,
        "original_failed_targets_preserved":9,"original_blocked_targets_preserved":22,
        "preserved_prior439_history_files":len(CONFIG["prior_history_members"]),"observed_core_sha256":CORE444_SHA,
        "preserved_current_source_files":117,"preserved_current_peer_review_files":0,
        "preserved_current_control_files":27,"preserved_preflight_history_files":0,
        "preserved_current_activation_files":8,"supplemental_git_peer_review_files":24,
        "original_peer_review_embedded_in_activation":True,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "original_peer_review_sha256":file_pin("control_publication/activation/peer_review.json"),
        "metadata_recovery_report_sha256":CONFIG["metadata_recovery"]["report_sha256"],
        "previous_core_sha256":CORE439_SHA,"controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA,"base439_adapter_sha256":BASE439_ADAPTER_SHA,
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
            'Original completion30 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted444_parser')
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
    atomic_json(work/'accepted444.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted444.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted444.json'), "exact_reused_pairs":444,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")


def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted444 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted444.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted444 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted444_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion30 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
