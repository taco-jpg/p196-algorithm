#!/usr/bin/env python3
'Reuse the exact380 original pairs from one terminal artifact; no proof command.'
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = '29d2cfdd55bed5c001213f6827a97215206ca22a31ecc7fa3add66c90ae6adc0'
CORE380_SHA = '3d39aef31df20505ba879c4b504e8d421c7d514a53d31cc36cb579a1e9ac797b'
BASE364_ADAPTER_SHA = 'e692507ea0ce24e84469193403a3a50d200ab2bfa988e236e5461eab284ce95a'
GATE_SHA = '4ee7b304f1bf6d5a0651e22963a1ce995709fff1eeb2a70ff0a06e1d21482fc5'
ARTIFACT_ID = 17820976277
ARTIFACT_BYTES = 249564181
ARTIFACT_SHA = 'a1ef4404d4350cc23a8ae9127fa9e5402cb465fed03f500c5ff3a2476bd0c08c'
PARSER_RELATIVE = 'prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
BUILDER_RELATIVE = 'prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py'
ORIGINAL_BINDINGS_SHA = '862ff971ea715b8b7002f895fe618233542ef7c4ddf0cb63920346478dce5e05'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG['prior364_files'].items():
    bootstrap_pin(HERE/'prior364'/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/'prior364/intake_reuse364.py'
bootstrap_pin(_path, BASE364_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location('p196_accepted380_base364', _path)
base364 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base364)
helpers, prior, original = base364.helpers, base364.prior, base364.original
sha, digest, require, pinned = base364.sha, base364.digest, base364.require, base364.pinned
put, atomic_json, timestamp = base364.put, base364.atomic_json, base364.timestamp
exact_zip_bytes, validate_imports = base364.exact_zip_bytes, base364.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base364.BUILD_SHA, base364.PARSER_SHA, base364.LIMITS
LEAN_SHA, CHECKER_SHA = base364.LEAN_SHA, base364.CHECKER_SHA
CORE364_SHA = base364.CORE364_SHA
history_helpers = base364.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == 'p196-exact380-original-cohort-bindings/v1'
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51714347724 and CONFIG["job"] == 159865672109
        and CONFIG["source_commit"] == "2a50f44ed2fc3669dc1e34027b0c5534081c85d0"
        and CONFIG['core380_sha256'] == CORE380_SHA
        and CONFIG['core364_sha256'] == CORE364_SHA
        and CONFIG['prior364_adapter_sha256'] == BASE364_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG['prior364_files']) == 379
        and len(CONFIG["prior_history_members"]) == 2490
        and COHORT["label"] == 'completion25' and len(COHORT["files"]) == 246
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (32, 59, 16, 33, 6, 10)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        'Frozen single-artifact exact380 scope differs')

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/'prior_completion25'

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original prior364 history size differs')
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                'Preserved prior364 history changed')

def verify_prior364_intake(data, rows):
    intake = data["intake.json"]
    expected = base364.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin('accepted364.json')
            and data['accepted364.json'] == rows,
            'Original364 intake/receipt-derived manifest differs')
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin('accepted364.json'), "exact_reused_pairs":364,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, 'Original364 reuse preparation differs')

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == 'p196-completion25-source-immutable-tree-binding/v1'
            and tree["status"] == "ALL219_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree['accepted364_core_sha256'] == CORE364_SHA
            and tree["source_commit"] == plan["source_commit"] == "890225ef19967826894963973714bc9c7c4cbc11"
            and tree["actual_tree"] == plan["source_tree"] == "1654531737d2dfb46d5258329a7c180c9c20ff21"
            and tree["sole_parent"] == "271696d9e22dbcd5ce2aa5778c50de1d25cbcd26"
            and tree["base_tree"] == "57598be240b147cb7e806261773c87cfb64eb332"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 219
            and tree["frozen_utf8_bytes"] == 1928658
            and tree["accepted_pairs"] == 364 and tree["new_module_count"] == 32
            and tree["new_endpoint_audit_count"] == 59 and tree["new_registry_roots"] == 10
            and tree["accepted_direct_dependencies"] == 21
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
    require(len(names) == len(set(names)) == 219 and total_bytes == 1928658
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete219 publication differs")

def load_cohort_controls(work, accepted364):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion25 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 16
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    verify_prior364_intake(data, accepted364)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion25-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 364 and manifest['accepted364_core_sha256'] == CORE364_SHA
            and manifest["new_module_count"] == len(targets) == 32
            and manifest["endpoint_audit_count"] == 59
            and manifest["total_module_count"] == 396
            and sum(len(r["endpoints"]) for r in targets) == 59
            and set(registry) == {COHORT["registry_key"]}, 'Original completion25 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 10
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion25 registry differs')
    available = {r["module"] for r in accepted364}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion25 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact364-completion25-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE364_ADAPTER_SHA
            and plan['core364_sha256'] == CORE364_SHA
            and plan["reuse_cohort_binding_sha256"] == base364.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 32 and plan["new_endpoints"] == 59
            and plan["accepted"] == accepted364 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base364.GATE_SHA
            and plan["prior_artifact_id"] == base364.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base364.ARTIFACT_SHA
            and plan['completion24_original_bindings_sha256'] == base364.ORIGINAL_BINDINGS_SHA,
            'Original completion25 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":364, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":32, "new_endpoints":59}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted364_core_sha256'] == CORE364_SHA
            and review["source_bindings"] == projected
            and review['original_completion24_bindings_sha256'] == base364.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted364_core_sha256'] == CORE364_SHA
            and review["accepted_context"]['completion24']["original_gate_sha256"] == base364.GATE_SHA
            and review["accepted_context"]['completion24']["original_run"] == base364.CONFIG["run"]
            and review["accepted_context"]['completion24']["original_job"] == base364.CONFIG["job"]
            and review["accepted_context"]['completion24']["original_artifact"] == base364.ARTIFACT_ID
            and review["accepted_context"]['completion24']["new_original_passes"] == 12
            and review["accepted_context"]['completion24']["new_original_endpoint_audits"] == 31
            and review["accepted_context"]['completion24']["previous_accepted_count"] == 352
            and review["accepted_context"]['completion24']["whole_original_gate_passed"] is False
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (364, 32, 59, 21)
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted364}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 21,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    peer_prefix = 'supplemental_git_evidence/completion25-peer-review-20261224/'
    actual_tree = json_pin(HERE/(peer_prefix+"actual_tree_file_bindings.json"),
        CONFIG["supplemental_git_files"][peer_prefix+"actual_tree_file_bindings.json"]["sha256"])
    actual_files = {r["path"]:r for r in actual_tree["files"]}
    required_actual = {
        ".github/workflows/ffba-completion25.yml":file_pin("original_workflow.yml"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-hosted-20261224/completion25_runner.py":file_pin("original_controller.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-hosted-20261224/control_manifest.json":file_pin("original_control_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-hosted-20261224/validate_static.py":file_pin("original_hosted_validator.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-hosted-20261224/source_tree_binding.json":file_pin("source_tree_binding.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-hosted-20261224/source_interface_review.json":file_pin("source_interface_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-hosted-20261224/intake_independent_review.json":file_pin("intake_independent_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-source-20261224/manifest.json":file_pin("target_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion25-source-20261224/endpoint_registry.json":file_pin("registry.json"),
        "research/checkpoints/ffba-left-tail-verified52/accepted364-intake-controls-20261224/accepted364_core.json":CORE364_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted364-intake-controls-20261224/intake_reuse364.py":BASE364_ADAPTER_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted364-intake-controls-20261224/completion24_original_bindings.json":base364.ORIGINAL_BINDINGS_SHA}
    wp, ws, wn = wrapper["pins"], wrapper["scope"], wrapper["native_validation"]
    wa = wrapper["acceptance_and_execution_controls"]
    expected_scope = {
        "accepted_direct_dependencies":21,"accepted_pairs_reused_only":364,
        "actual24_accepted_modules_selected":0,"actual_tree_files":615,"intake_files":379,
        "local_frozen_files_unchanged":608,"new_endpoint_audits":59,"new_modules":32,
        "new_registry_roots":10,"new_reviewed_sources":18,"pinned_execution_inputs":605,
        "published_controller_files_including_workflow":16,"remote_supplemental_files":7,
        "repaired_actual24_failures":6,"source_files":219,"unchanged_actual24_blocked_targets":8}
    require(wrapper["schema"] == "p196-completion25-independent-controller-peer-review/v1"
            and wrapper["status"] == "PASS_STATIC_CONTROLLER_AND_LOCAL_METADATA_VALIDATION"
            and wrapper["candidate_commit"] == "857f2141413aad869ce60c01da3857d1d46a36ad"
            and wrapper["actual_candidate_tree"] == "eb14648a5094ac477ed8a7decbdc3697c22aee90"
            and wrapper["ordered_parents"] == ["890225ef19967826894963973714bc9c7c4cbc11",
                "5e897b8dd132bd458dfc19ae5ba6a954ad987b71"]
            and wrapper["source_commit"] == tree["source_commit"]
            and wrapper["source_tree"] == tree["actual_tree"]
            and wp["runner_sha256"] == file_pin("original_controller.py")
            and wp["workflow_sha256"] == file_pin("original_workflow.yml")
            and wp["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and wp["validator_sha256"] == file_pin("original_hosted_validator.py")
            and wp["intake_adapter_sha256"] == BASE364_ADAPTER_SHA
            and wp["accepted364_core_sha256"] == CORE364_SHA
            and wp["lean_sha256"] == LEAN_SHA and wp["checker_sha256"] == CHECKER_SHA
            and wp["trusted_build_sha256"] == BUILD_SHA and wp["parser_sha256"] == PARSER_SHA
            and ws == expected_scope
            and wn["execution_kind"] == "LOCAL_NATIVE_METADATA_ONLY"
            and wn["blocking_validator_exit_code"] == wn["peer_harness_exit_code"] == 0
            and wn["blocked_call_attempts"] == [] and wn["negative_fixtures_rejected"] == 40
            and wn["general_yaml_parser_executed"] is False
            and all(wn[k] is True for k in [
                "legacy_raw_HOSTED_label_preserved_with_explicit_LOCAL_context",
                "subprocess_network_prepare_read_intake_gate_calls_blocked_in_peer_harness",
                "workflow_requires_actual_GitHub_YAML_parse",
                "workflow_structural_checks_and_five_embedded_python_AST_checks_passed"])
            and wa["limits"] == LIMITS and wrapper["p196_decided"] is False
            and all(wrapper[k] == 0 for k in ["artifact_downloads","compiler_calls","official_checker_calls",
                "new_mathematical_credit","numeric_or_cap_queries","object_files_read_or_written",
                "prepare_calls","read_intake_calls","ref_updates"])
            and all(value is True for value in wrapper["actual_tree_binding"].values())
            and all(wa[k] is True for k in [
                "accepted_direct_source_object_import_tuples_exact","always_preserve_original_and_individual_receipts",
                "blocking_static_validation_before_artifact_download","complete59_endpoint_registry_and_endpoint_owners_exact",
                "failed_outputs_quarantined","independent_new_targets_continue_after_failure",
                "new_source_imports_parsed_and_topological","no_silent_restart",
                "only_missing_accepted_imports_block_dependents","reviewed_full32_target_rows_and_provenance_exact",
                "single_original_artifact_pinned","source_accepted_sets_disjoint",
                "strict_compile_official_replay_and_imported_axiom_audit_required",
                "whole_gate_requires32_passes_and59_audits","workflow_read_only_permissions",
                "workflow_single_branch_and_non_cancelling_concurrency",
                "zero_accepted_source_compilation_and_object_replay_plan"])
            and set(wa["unchanged_baseline_functions"]) == {"gate_targets","read_plan","main"}
            and actual_tree["status"] == "ALL615_ACTUAL_TREE_BYTES_MATCH"
            and actual_tree["candidate_commit"] == wrapper["candidate_commit"]
            and actual_tree["candidate_tree"] == wrapper["actual_candidate_tree"]
            and len(actual_tree["files"]) == len(actual_files) == 615
            and all(actual_files.get(path, {}).get("sha256") == wanted
                    for path, wanted in required_actual.items())
            and controls["schema"] == "p196-exact364-completion25-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (364, 32, 59), "Original supplemental wrapper/control review differs")
    require(wrapper["original24"]["run"] == base364.CONFIG["run"]
            and wrapper["original24"]["job"] == base364.CONFIG["job"]
            and wrapper["original24"]["source_commit"] == base364.CONFIG["source_commit"]
            and wrapper["original24"]["artifact"] == base364.CONFIG["artifact"]
            and wrapper["original24"]["gate_sha256"] == base364.GATE_SHA
            and wrapper["original24"]["whole_original_gate_passed"] is False,
            "Original wrapper predecessor evidence differs")
    evidence_names = []
    for bound in wrapper["evidence_files"]:
        rel = peer_prefix+bound["path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel]
                    == {"bytes":bound["utf8_bytes"],"sha256":bound["sha256"]},
                "Original peer-review evidence binding differs")
        evidence_names.append(bound["path"])
    require(len(evidence_names) == len(set(evidence_names)) == 29,
            "Original peer-review evidence set differs")
    peer = json_pin(HERE/(peer_prefix+"peer_validation.json"),
        CONFIG["supplemental_git_files"][peer_prefix+"peer_validation.json"]["sha256"])
    peer_scope = {"accepted_pairs":364,"new_modules":32,"new_endpoint_audits":59,
        "accepted_direct_dependencies":21,"new_registry_roots":10,"actual_tree_files_checked":615,
        "pinned_execution_inputs":605,"source_files":219,"intake_files":379,
        "local_frozen_files_unchanged":608,"remote_supplemental_files":7,"negative_fixtures_rejected":40}
    require(peer["schema"] == "p196-completion25-independent-peer-metadata-validation/v1"
            and peer["status"] == "PASS_LOCAL_DATA_ONLY"
            and peer["candidate_commit"] == wrapper["candidate_commit"]
            and peer["actual_tree"] == wrapper["actual_candidate_tree"]
            and peer["ordered_parents"] == wrapper["ordered_parents"]
            and peer["process_or_network_attempts"] == []
            and peer["unchanged_baseline_functions"] == ["read_plan","gate_targets","main"]
            and peer["limits"] == LIMITS and peer["p196_decided"] is False
            and all(peer[k] == v for k,v in peer_scope.items())
            and all(peer[k] == 0 for k in ["artifact_downloads","gate_targets_calls","new_or_accepted_proof_calls",
                "numeric_queries","prepare_calls","read_intake_calls","ref_updates"]),
            "Original independent metadata validation differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion25-supplemental-git-activation-evidence/v1"
            and origin["status"] == "EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT"
            and origin["original_artifact_id"] == ARTIFACT_ID
            and origin["original_artifact_sha256"] == ARTIFACT_SHA
            and origin["records_count"] == len(origin["records"]) == 34
            and len(CONFIG["supplemental_git_files"]) == 35,
            "Supplemental Git activation evidence origin differs")
    source_commits = {"completion25-peer-review-20261224":"c612c125786da8cc391d888679a54b13c8feebcf",
                      "completion25-activation-20261224":CONFIG["source_commit"],
                      "accepted364-publication-binding-20261224":CONFIG["source_commit"]}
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
    require(static["schema"] == 'p196-completion25-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (605, 219, 379, 364, 32, 59, 21)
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
            and gate["accepted_object_pairs_unchanged"] == 364
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 16 and gate["endpoint_audits_checked"] == 33
            and gate["requested_endpoint_audits"] == 59
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 32 and gate["p196_decided"] is False,
            'Original terminal completion25 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted364}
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
            raise ValueError('Incomplete original target cannot enter exact380')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 33,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted364 = base364.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted364)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted364)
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
                'Accepted380 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 380, 'Accepted380 count differs')
    core = json_pin(HERE/'accepted380_core.json', CORE380_SHA)
    require(core["schema"] == 'p196-accepted380-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 364 and core["previous_core_sha256"] == CORE364_SHA
            and core["individual_passes"] == 16 and core["individual_endpoint_audits"] == 33
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact380 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/'completion25_original_bindings.json', ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings['accepted364_core_sha256'] == CORE364_SHA
            and bindings['accepted380_core_sha256'] == CORE380_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 219 and bindings["published_peer_review_files"] == 34
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 16, "Preserved accepted addition count differs")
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
                'Exact380 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion25 target entered exact380')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted380 context')

def evidence_pins():
    pins = {'prior364/'+rel:pin["sha256"] for rel, pin in CONFIG['prior364_files'].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, 'accepted380_core.json':CORE380_SHA,
        'completion25_original_bindings.json':ORIGINAL_BINDINGS_SHA,
        'intake_reuse380.py':sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":364,
        "individual_passes":16, "individual_endpoint_audits":33,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":'p196-exact380-single-artifact-reuse-intake/v1',
        "status":'EXACT380_REUSED_ZERO_PROOF_EXECUTION',
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), 'prior364_original_cohort':base364.original_summary(),
        "reused_pair_count":380, "previously_accepted_pair_count":364,
        "individual_passes_reused":16, "individual_endpoint_audits_preserved":33,
        "original_failed_targets_preserved":6, "original_blocked_targets_preserved":10,
        'preserved_prior364_history_files':2490, "observed_core_sha256":CORE380_SHA,
        "preserved_current_source_files":219, "preserved_current_peer_review_files":0,
        "preserved_current_control_files":16, "preserved_preflight_history_files":0,
        "supplemental_git_activation_files":34,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "previous_core_sha256":CORE364_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, 'base364_adapter_sha256':BASE364_ADAPTER_SHA,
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
            'Original completion25 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted380_parser')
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
    atomic_json(work/'accepted380.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted380.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted380.json'), "exact_reused_pairs":380,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted380 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted380.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted380 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted380_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion25 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
