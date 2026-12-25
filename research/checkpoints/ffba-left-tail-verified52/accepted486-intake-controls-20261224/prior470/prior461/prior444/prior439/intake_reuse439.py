#!/usr/bin/env python3
"""Reuse exact439 original pairs from one pinned terminal archive, without proof calls."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "97ee5bfa4979e06a644992a56f0453742ce074a9e0bddabdbc396cdf738deba5"
CORE439_SHA = "dbc7ac56a96907f0a969587a44878f1ac414e6096897f9b826981d3cfc6ce1d7"
BASE426_ADAPTER_SHA = "0a46628800454381f6d07090f013c39d0d5476db086f5932760bc412240bff05"
GATE_SHA = "b796752d9d8446c7757b419d48c5332a3d8e99d1767c54f2da6efd35b2b9d79e"
ARTIFACT_ID = 17834065800
ARTIFACT_BYTES = 339026645
ARTIFACT_SHA = "9152040f8583876775740dffea72b4efeddf49765eb44f34ee34023b1df8231d"
PARSER_RELATIVE = "prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior426/prior417/prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "9b2d365cd07518f0382a72aeb66205787175fb85fa87b5bb7a0b3358fee7949d"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior426_files"].items():
    bootstrap_pin(HERE/"prior426"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior426/intake_reuse426.py"
bootstrap_pin(_path, BASE426_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted439_base426", _path)
base426 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base426)
helpers, prior, original = base426.helpers, base426.prior, base426.original
sha, digest, require, pinned = base426.sha, base426.digest, base426.require, base426.pinned
put, atomic_json, timestamp = base426.put, base426.atomic_json, base426.timestamp
exact_zip_bytes, validate_imports = base426.exact_zip_bytes, base426.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base426.BUILD_SHA, base426.PARSER_SHA, base426.LIMITS
LEAN_SHA, CHECKER_SHA = base426.LEAN_SHA, base426.CHECKER_SHA
CORE426_SHA = base426.CORE426_SHA
history_helpers = base426.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact439-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51744705349 and CONFIG["job"] == 159963522560
        and CONFIG["source_commit"] == "464b6e8c81be46b9ff41dd1fa865d95deb4fd440"
        and CONFIG["core439_sha256"] == CORE439_SHA and CONFIG["core426_sha256"] == CORE426_SHA
        and CONFIG["prior426_adapter_sha256"] == BASE426_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior426_files"]) == 647
        and len(CONFIG["prior_history_members"]) == 3715
        and COHORT["label"] == "completion29"
        and len(COHORT["files"]) == 302
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (27, 52, 13, 24, 5, 9)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact439 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))


def history(work):
    return work/"prior_completion29"


def file_pin(name):
    return COHORT["files"][name]["sha256"]


def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior426 history size differs")
        put(work/relative, raw)


def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior426 history changed")


def verify_prior426_intake(data, rows):
    intake = data["intake.json"]
    expected = base426.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted426.json")
            and data["accepted426.json"] == rows,
            "Original426 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted426.json"), "exact_reused_pairs":426,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original426 reuse preparation differs")


def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion29-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL256_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted426_core_sha256"] == CORE426_SHA
            and tree["original_completion28_bindings_sha256"] == base426.ORIGINAL_BINDINGS_SHA
            and tree["source_commit"] == plan["source_commit"] == "8c8604051a1a44181c3cfbb11b3bf114b6847ed4"
            and tree["actual_tree"] == plan["source_tree"] == "0e919b77bcf13f70953a66da685f976880d5131b"
            and tree["sole_parent"] == "49c66a42b76bc699d3b8a78a8c2cd09f3168ffd9"
            and tree["base_tree"] == "b5c6df0dbd7c2ea96d89d8d3ab09dc450135f057"
            and tree["parents"] == [tree["sole_parent"]]
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 256
            and tree["frozen_utf8_bytes"] == 2284072
            and tree["accepted_pairs"] == 426 and tree["new_module_count"] == 27
            and tree["new_endpoint_audit_count"] == 52 and tree["new_registry_roots"] == 3
            and tree["accepted_direct_dependencies"] == 12 and tree["accepted_modules_selected"] == 0
            and tree["inherited_intake_files"] == 647
            and tree["inherited_separate_metadata_recovery_terminal_files"] == 9
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False and tree["source_frozen_bytes_modified"] is False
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
    require(len(names) == len(set(names)) == 256 and total_bytes == 2284072
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete256 publication differs")
    old_name = "control_publication/history/original_source_tree_binding.json"
    require(tree["original_binding_sha256"] == file_pin(old_name)
            and tree["original_binding_git_blob"] == "67a64e9aff754895bc8801b8437eb4e192a0b2af"
            and tree["binding_interface_revision"] == "FULL_REPOSITORY_PATH_AND_CONTROLLER_KEY_ALIASES",
            "Original source-binding predecessor differs")
    reconstructed = copy.deepcopy(tree)
    for key in ["original_binding_sha256","original_binding_git_blob",
                "binding_interface_revision","transport_note"]:
        del reconstructed[key]
    for row in reconstructed["actual_tree_file_readbacks"]:
        row["path"] = row.pop("relative_path")
        del row["source_sha256"]
        del row["git_blob_sha"]
    require(reconstructed == json_pin(history(work)/old_name, file_pin(old_name)),
            "Source-binding alias inverse differs from exact original metadata")


def validate_peer_review(work, data, tree):
    prefix = "supplemental_git_evidence/completion29-peer-review-20261224/"
    def read(name):
        rel = prefix+name
        return json_pin(HERE/rel, CONFIG["supplemental_git_files"][rel]["sha256"])
    wrapper = read("review.json")
    require(wrapper == CONFIG["peer_review_contract"],
            "Original exact supplemental peer contract differs")
    wc, wp = wrapper["candidate"], wrapper["pins"]
    require(wrapper["schema"] == "p196-completion29-independent-static-peer-review/v1"
            and wrapper["status"] == "PASS_STATIC_CURRENT_SOURCE_CONTROL_AND_WORKFLOW_RUNTIME_PENDING"
            and wc["commit"] == "f84f2ba4003fb4dc0bbfaf98729d0d5a4c5df165"
            and wc["tree"] == "0e2b1f44a73e0d919c700b1ce4cf34dbffb89158"
            and wc["parents"] == [tree["source_commit"]]
            and wrapper["actual_tree"]["source_commit"] == tree["source_commit"]
            and wrapper["actual_tree"]["source_tree"] == tree["actual_tree"]
            and wrapper["actual_tree"]["intake_commit"] == tree["sole_parent"]
            and wrapper["counts"] == {"closure":925,"pins":912,"source":256,"intake":647,
                "controls_and_workflow":21,"downloader":1,"fresh_raw_readbacks":399,
                "intake_fresh_raw_readbacks":121,"intake_inherited_git_bindings":526,
                "selected_modules":27,"selected_endpoint_headers":52,"accepted_pairs":426,
                "direct_accepted":12,"roots":3}
            and all(wrapper["baseline_gate"]["limits"][k] == v for k,v in LIMITS.items())
            and wrapper["workflow"]["job_timeout_minutes"] == 360
            and wrapper["workflow"]["verification_step_timeout_minutes"] == 330
            and wrapper["blockers"] == [] and wrapper["p196_decided"] is False,
            "Original supplemental peer scope differs")
    links = {
        "controller_sha256":file_pin("original_controller.py"),
        "control_manifest_sha256":file_pin("original_control_manifest.json"),
        "workflow_sha256":file_pin("original_workflow.yml"),
        "validator_sha256":file_pin("original_hosted_validator.py"),
        "source_manifest_sha256":file_pin("target_manifest.json"),
        "source_registry_sha256":file_pin("registry.json"),
        "source_review_sha256":file_pin("source_interface_review.json"),
        "source_binding_sha256":file_pin("source_tree_binding.json"),
        "original_source_binding_sha256":file_pin("control_publication/history/original_source_tree_binding.json"),
        "accepted426_core_sha256":CORE426_SHA,"intake_adapter_sha256":BASE426_ADAPTER_SHA,
        "cohort_binding_sha256":base426.CONFIG_SHA,
        "baseline13_sha256":file_pin("control_publication/baseline_completion13_runner.py")}
    require(all(wp[k] == v for k,v in links.items()), "Original peer pin/interface binding differs")
    old = wrapper["original_acceptance"]
    require(old["run"] == base426.CONFIG["run"] and old["job"] == base426.CONFIG["job"]
            and old["artifact"] == base426.ARTIFACT_ID and old["artifact_bytes"] == base426.ARTIFACT_BYTES
            and old["artifact_sha256"] == base426.ARTIFACT_SHA and old["gate_sha256"] == base426.GATE_SHA
            and old["original_passes"] == 9 and old["endpoint_audits"] == 18
            and old["failed"] == old["blocked"] == 7
            and old["whole_gate_passed"] is False,
            "Original peer acceptance boundary differs")
    context, runtime = wrapper["review_context"], wrapper["runtime_boundary"]
    require(context["native_environment"] == "OFFLINE"
            and context["execution_environment"] == "FUNCTIONS_V8_CLOUD_TEXT_JSON_AND_HASH_CHECKS"
            and context["python_ast_executed"] is False
            and context["python_imports_executed"] is False
            and context["production_static_validator_executed"] is False
            and context["full_intake_executed"] is False
            and runtime["first_current426_python_ast_and_import_validation"]
                == "PENDING_IN_BLOCKING_HOSTED_STATIC_STEP_BEFORE_ARCHIVE_DOWNLOAD"
            and runtime["first_prepare_and_read_intake"]
                == "PENDING_INSIDE_COMPLETION29_AFTER_STATIC_VALIDATION_AND_TOOLCHAIN_CHECKS"
            and runtime["static_failure_blocks_download_intake_and_proofs"] is True
            and runtime["production_runtime_negative_fixtures_executed"] is False
            and all(value == 0 for value in wrapper["execution"].values()),
            "Original peer historical execution context differs")
    summary = read("data_validation_summary.json")
    require(summary["schema"] == "p196-completion29-peer-v8-data-checks/v1"
            and summary["status"] == "PASS_CLOUD_V8_DATA_AND_SOURCE_INTERFACE_CHECKS"
            and summary["check_count"] == 2653 and summary["counts"] == wrapper["counts"]
            and set(summary["roots"]) == set(CONFIG["new_registry_roots"])
            and summary["python_ast_or_import_or_validator_executed"] is False
            and all(summary[k] == 0 for k in ["prepare_calls","read_intake_calls","proof_calls",
                                             "artifact_downloads","queries"]),
            "Original peer cloud data checks differ")
    inventory = read("inventory.json")
    require(inventory["schema"] == "p196-completion29-peer-evidence-inventory/v1"
            and inventory["self_excluded"] is True
            and inventory["file_count_excluding_self"] == len(inventory["files"]) == 26
            and inventory["file_count_including_self"] == 27
            and len({r["path"] for r in inventory["files"]}) == 26,
            "Original peer evidence inventory differs")
    for row in inventory["files"]:
        require(CONFIG["supplemental_git_files"][prefix+row["path"]]
                == {"sha256":row["sha256"],"bytes":row["utf8_bytes"]},
                "Original peer evidence file differs")
    scope = read("publication_scope.json")
    require(scope["sole_parent"] == wc["commit"] and scope["base_tree"] == wc["tree"]
            and scope["all_new_proof_checks"] == "PENDING",
            "Original peer publication boundary differs")
    binding = data["control_publication/activation/peer_publication_binding.json"]
    require(binding["schema"] == "p196-completion29-peer-publication-binding/v1"
            and binding["status"] == "ALL27_EXACT_READBACKS_PASS"
            and binding["commit"] == "f359677aa76e3f59532fe7c39654343ef5e74057"
            and binding["tree"] == "22ff99ed668ca17875209a4c0c029d2642687a8b"
            and binding["sole_parent"] == wc["commit"] and binding["file_count"] == len(binding["files"]) == 27
            and binding["review_sha256"] == CONFIG["supplemental_git_files"][prefix+"review.json"]["sha256"]
            and data["control_publication/activation/peer_review.json"] == wrapper,
            "Original embedded peer adoption differs")
    for row in binding["files"]:
        require(row["exact"] is True and row["path"] == binding["prefix"]+"/"+row["relative_path"]
                and CONFIG["supplemental_git_files"][prefix+row["relative_path"]]
                    == {"sha256":row["sha256"],"bytes":row["utf8_bytes"]},
                "Original peer publication file differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
                     CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion29-supplemental-peer-origin/v1"
            and origin["source_commit"] == binding["commit"] and origin["source_tree"] == binding["tree"]
            and origin["archive_members"] is False and len(origin["files"]) == 27
            and origin["review_sha256"] == binding["review_sha256"]
            and len(CONFIG["supplemental_git_files"]) == 28,
            "Original supplemental Git origin differs")
    for relative, pin in origin["files"].items():
        require(CONFIG["supplemental_git_files"][relative] == pin,
                "Original supplemental Git pin differs")


def load_cohort_controls(work, accepted426):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion29 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 28
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    require(sum(member.startswith("published_controls/activation/") for member in control_members) == 7,
            "Original seven activation records differ")
    verify_prior426_intake(data, accepted426)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion29-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 426 and manifest['accepted426_core_sha256'] == CORE426_SHA
            and manifest["new_module_count"] == len(targets) == 27
            and manifest["endpoint_audit_count"] == 52
            and manifest["total_module_count"] == 453
            and sum(len(r["endpoints"]) for r in targets) == 52
            and set(registry) == {COHORT["registry_key"]}, 'Original completion29 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 3
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion29 registry differs')
    available = {r["module"] for r in accepted426}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion29 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact426-completion29-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE426_ADAPTER_SHA
            and plan['core426_sha256'] == CORE426_SHA
            and plan["reuse_cohort_binding_sha256"] == base426.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 27 and plan["new_endpoints"] == 52
            and plan["accepted"] == accepted426 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base426.GATE_SHA
            and plan["prior_artifact_id"] == base426.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base426.ARTIFACT_SHA
            and plan['completion28_original_bindings_sha256'] == base426.ORIGINAL_BINDINGS_SHA,
            'Original completion29 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":426, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":27, "new_endpoints":52}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted426_core_sha256'] == CORE426_SHA
            and review["source_bindings"] == projected
            and review['original_completion28_bindings_sha256'] == base426.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted426_core_sha256'] == CORE426_SHA
            and review["accepted_context"]['completion28_transport1']["original_gate_sha256"] == base426.GATE_SHA
            and review["accepted_context"]['completion28_transport1']["original_run"] == base426.CONFIG["run"]
            and review["accepted_context"]['completion28_transport1']["original_job"] == base426.CONFIG["job"]
            and review["accepted_context"]['completion28_transport1']["original_artifact"] == base426.ARTIFACT_ID
            and review["accepted_context"]['completion28_transport1']["new_original_passes"] == 9
            and review["accepted_context"]['completion28_transport1']["new_original_endpoint_audits"] == 18
            and review["accepted_context"]['completion28_transport1']["previous_accepted_count"] == 417
            and review["accepted_context"]['completion28_transport1']["whole_original_gate_passed"] is False
            and review["scope"] == manifest["scope"] == CONFIG["source_scope"]
            and review["accepted_context"] == CONFIG["accepted_context"]
            and review["accepted_context"]["all_selected_proof_checks"] == "PENDING"
            and all(review["accepted_context"][key] == 0 for key in
                ["checker_calls","compiler_calls","numeric_queries","native_prepare_calls","native_read_intake_calls"])
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted426}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 12,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    intake_review = data["intake_independent_review.json"]
    require(intake_review["schema"] == "p196-accepted426-independent-intake-review/v1"
            and intake_review["status"] == "PASS_STATIC_INTAKE_SOURCE_AND_ORIGINAL_METADATA"
            and intake_review["pins"]["intake_adapter_sha256"] == BASE426_ADAPTER_SHA
            and intake_review["pins"]["config_sha256"] == base426.CONFIG_SHA
            and intake_review["pins"]["accepted426_core_sha256"] == CORE426_SHA
            and intake_review["pins"]["original_bindings_sha256"] == base426.ORIGINAL_BINDINGS_SHA
            and intake_review["original_evidence"]["gate_sha256"] == base426.GATE_SHA
            and intake_review["current_adapter_runtime_metadata_validated"] is False
            and intake_review["accepted_proof_reruns"] == 0,
            "Original417 independent intake review differs")
    validate_peer_review(work, data, tree)
    require(controls["schema"] == "p196-exact426-completion29-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (426,27,52),
            "Original control manifest boundary differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion29-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (912, 256, 647, 426, 27, 52, 12)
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
            and gate["accepted_object_pairs_unchanged"] == 426
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 13 and gate["endpoint_audits_checked"] == 24
            and gate["requested_endpoint_audits"] == 52
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 27 and gate["p196_decided"] is False,
            'Original terminal completion29 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted426}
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
            raise ValueError('Incomplete original target cannot enter exact439')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 24,
            "Original terminal partition differs")
    return targets, gate, passed


def accepted_rows(work):
    verify_prior_history(work)
    accepted426 = base426.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted426)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted426)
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
                'Accepted439 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 439, 'Accepted439 count differs')
    core = json_pin(HERE/'accepted439_core.json', CORE439_SHA)
    require(core["schema"] == 'p196-accepted439-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 426 and core["previous_core_sha256"] == CORE426_SHA
            and core["individual_passes"] == 13 and core["individual_endpoint_audits"] == 24
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact439 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/"completion29_original_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["schema"] == "p196-original-completion29-individual-outcomes/v1"
            and bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_bytes"] == ARTIFACT_BYTES
            and bindings["artifact_sha256"] == ARTIFACT_SHA and bindings["gate_sha256"] == GATE_SHA
            and bindings["run"] == CONFIG["run"] and bindings["job"] == CONFIG["job"]
            and bindings["source_commit"] == CONFIG["source_commit"]
            and bindings["accepted426_core_sha256"] == CORE426_SHA
            and bindings["accepted439_core_sha256"] == CORE439_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["source_manifest_sha256"] == file_pin("target_manifest.json")
            and bindings["source_registry_sha256"] == file_pin("registry.json")
            and bindings["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and bindings["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and bindings["published_source_file_count"] == 256
            and bindings["published_peer_review_files"] == 27
            and bindings["published_control_file_count"] == 28
            and bindings["accepted_prior_pairs_unchanged"] == 426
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
                'Exact439 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion29 target entered exact439')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted439 context')


def evidence_pins():
    pins = {"prior426/"+rel:pin["sha256"] for rel,pin in CONFIG["prior426_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA,"accepted439_core.json":CORE439_SHA,
        "completion29_original_bindings.json":ORIGINAL_BINDINGS_SHA,"intake_reuse439.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins


def original_summary():
    return {"run":CONFIG["run"],"job":CONFIG["job"],"source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"],"plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"),"gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False,"original_accepted_pairs":426,
        "individual_passes":13,"individual_endpoint_audits":24,
        "failed_modules":COHORT["failed"],"blocked_modules":COHORT["blocked"]}


def intake_fields():
    return {"schema":"p196-exact439-single-artifact-reuse-intake/v1",
        "status":"EXACT439_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"),"prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "original_cohort":original_summary(),"prior426_original_cohort":base426.original_summary(),
        "reused_pair_count":439,"previously_accepted_pair_count":426,
        "individual_passes_reused":13,"individual_endpoint_audits_preserved":24,
        "original_failed_targets_preserved":5,"original_blocked_targets_preserved":9,
        "preserved_prior426_history_files":3715,"observed_core_sha256":CORE439_SHA,
        "preserved_current_source_files":256,"preserved_current_peer_review_files":0,
        "preserved_current_control_files":28,"preserved_preflight_history_files":0,
        "preserved_current_activation_files":7,"supplemental_git_peer_review_files":27,
        "original_peer_review_embedded_in_activation":True,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "original_peer_review_sha256":file_pin("control_publication/activation/peer_review.json"),
        "metadata_recovery_report_sha256":CONFIG["metadata_recovery"]["report_sha256"],
        "previous_core_sha256":CORE426_SHA,"controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA,"base426_adapter_sha256":BASE426_ADAPTER_SHA,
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
            'Original completion29 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted439_parser')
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
    atomic_json(work/'accepted439.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted439.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted439.json'), "exact_reused_pairs":439,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")


def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted439 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted439.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted439 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted439_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion29 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
