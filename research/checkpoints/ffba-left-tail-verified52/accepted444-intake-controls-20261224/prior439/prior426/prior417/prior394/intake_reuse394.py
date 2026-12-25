#!/usr/bin/env python3
'Reuse the exact394 original pairs from one terminal artifact; no proof command.'
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = '0d75c5b40b400f36beea360405b7b9c6a17ba3bce78060bf0ce58e03f0fd5ba7'
CORE394_SHA = 'fcec92cacf4a0db559cabac91920ca4c217ade69a22e54cae9b285d470c06477'
BASE380_ADAPTER_SHA = '468469450d665c557e869afe54c48735b7eecca97a3c67f339421d0a8cd79490'
GATE_SHA = '7d20425ad35742cf1f990803b6a54194e5914cf2979e01cae7f07eec9f46458a'
ARTIFACT_ID = 17822782833
ARTIFACT_BYTES = 275462570
ARTIFACT_SHA = '7a7ce9998893df61c511721ef9e531fbd815ccd9e0b836e7cdd63fcbb7ec7ba0'
PARSER_RELATIVE = 'prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
BUILDER_RELATIVE = 'prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py'
ORIGINAL_BINDINGS_SHA = '023afd4fd4687dd6bb56a7e4dad3e8ccc2faea1c113f6bb7aaf56774637eb26b'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG['prior380_files'].items():
    bootstrap_pin(HERE/'prior380'/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/'prior380/intake_reuse380.py'
bootstrap_pin(_path, BASE380_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location('p196_accepted394_base380', _path)
base380 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base380)
helpers, prior, original = base380.helpers, base380.prior, base380.original
sha, digest, require, pinned = base380.sha, base380.digest, base380.require, base380.pinned
put, atomic_json, timestamp = base380.put, base380.atomic_json, base380.timestamp
exact_zip_bytes, validate_imports = base380.exact_zip_bytes, base380.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base380.BUILD_SHA, base380.PARSER_SHA, base380.LIMITS
LEAN_SHA, CHECKER_SHA = base380.LEAN_SHA, base380.CHECKER_SHA
CORE380_SHA = base380.CORE380_SHA
history_helpers = base380.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == 'p196-exact394-original-cohort-bindings/v1'
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51719063285 and CONFIG["job"] == 159881058905
        and CONFIG["source_commit"] == "497da5c5c78ecca84a68b4b003f41da006f919de"
        and CONFIG['core394_sha256'] == CORE394_SHA
        and CONFIG['core380_sha256'] == CORE380_SHA
        and CONFIG['prior380_adapter_sha256'] == BASE380_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG['prior380_files']) == 449
        and len(CONFIG["prior_history_members"]) == 2860
        and COHORT["label"] == 'completion26' and len(COHORT["files"]) == 181
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (28, 49, 14, 24, 6, 8)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        'Frozen single-artifact exact394 scope differs')

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/'prior_completion26'

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original prior380 history size differs')
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                'Preserved prior380 history changed')

def verify_prior380_intake(data, rows):
    intake = data["intake.json"]
    expected = base380.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin('accepted380.json')
            and data['accepted380.json'] == rows,
            'Original380 intake/receipt-derived manifest differs')
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin('accepted380.json'), "exact_reused_pairs":380,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, 'Original380 reuse preparation differs')

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == 'p196-completion26-source-immutable-tree-binding/v1'
            and tree["status"] == "ALL154_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree['accepted380_core_sha256'] == CORE380_SHA
            and tree["source_commit"] == plan["source_commit"] == "782d4a4c0966ac6be397adf81e3750c7915ad189"
            and tree["actual_tree"] == plan["source_tree"] == "1ad43942815ce23debfa91c5ea755a990dcd3849"
            and tree["sole_parent"] == "474a7c204656fc4ea3168fa2eff930335c26d975"
            and tree["base_tree"] == "078f03b68bace1a1130fd597fc4303c0ed60147a"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 154
            and tree["frozen_utf8_bytes"] == 1648951
            and tree["accepted_pairs"] == 380 and tree["new_module_count"] == 28
            and tree["new_endpoint_audit_count"] == 49 and tree["new_registry_roots"] == 9
            and tree["accepted_direct_dependencies"] == 20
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
    require(len(names) == len(set(names)) == 154 and total_bytes == 1648951
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete154 publication differs")

def load_cohort_controls(work, accepted380):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion26 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 16
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    verify_prior380_intake(data, accepted380)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion26-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 380 and manifest['accepted380_core_sha256'] == CORE380_SHA
            and manifest["new_module_count"] == len(targets) == 28
            and manifest["endpoint_audit_count"] == 49
            and manifest["total_module_count"] == 408
            and sum(len(r["endpoints"]) for r in targets) == 49
            and set(registry) == {COHORT["registry_key"]}, 'Original completion26 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 9
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion26 registry differs')
    available = {r["module"] for r in accepted380}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion26 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact380-completion26-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE380_ADAPTER_SHA
            and plan['core380_sha256'] == CORE380_SHA
            and plan["reuse_cohort_binding_sha256"] == base380.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 28 and plan["new_endpoints"] == 49
            and plan["accepted"] == accepted380 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base380.GATE_SHA
            and plan["prior_artifact_id"] == base380.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base380.ARTIFACT_SHA
            and plan['completion25_original_bindings_sha256'] == base380.ORIGINAL_BINDINGS_SHA,
            'Original completion26 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":380, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":28, "new_endpoints":49}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted380_core_sha256'] == CORE380_SHA
            and review["source_bindings"] == projected
            and review['original_completion25_bindings_sha256'] == base380.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted380_core_sha256'] == CORE380_SHA
            and review["accepted_context"]['completion25']["original_gate_sha256"] == base380.GATE_SHA
            and review["accepted_context"]['completion25']["original_run"] == base380.CONFIG["run"]
            and review["accepted_context"]['completion25']["original_job"] == base380.CONFIG["job"]
            and review["accepted_context"]['completion25']["original_artifact"] == base380.ARTIFACT_ID
            and review["accepted_context"]['completion25']["new_original_passes"] == 16
            and review["accepted_context"]['completion25']["new_original_endpoint_audits"] == 33
            and review["accepted_context"]['completion25']["previous_accepted_count"] == 364
            and review["accepted_context"]['completion25']["whole_original_gate_passed"] is False
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (380, 28, 49, 20)
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted380}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 20,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    peer_prefix = 'supplemental_git_evidence/completion26-peer-review-20261224/'
    actual_tree = json_pin(HERE/(peer_prefix+"actual_tree_file_bindings.json"),
        CONFIG["supplemental_git_files"][peer_prefix+"actual_tree_file_bindings.json"]["sha256"])
    actual_files = {r["path"]:r for r in actual_tree["files"]}
    required_actual = {
        ".github/workflows/ffba-completion26.yml":file_pin("original_workflow.yml"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-hosted-20261224/completion26_runner.py":file_pin("original_controller.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-hosted-20261224/control_manifest.json":file_pin("original_control_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-hosted-20261224/validate_static.py":file_pin("original_hosted_validator.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-hosted-20261224/source_tree_binding.json":file_pin("source_tree_binding.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-hosted-20261224/source_interface_review.json":file_pin("source_interface_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-hosted-20261224/intake_independent_review.json":file_pin("intake_independent_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-source-20261224/manifest.json":file_pin("target_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion26-source-20261224/registry.json":file_pin("registry.json"),
        "research/checkpoints/ffba-left-tail-verified52/accepted380-intake-controls-20261224/accepted380_core.json":CORE380_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted380-intake-controls-20261224/intake_reuse380.py":BASE380_ADAPTER_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted380-intake-controls-20261224/completion25_original_bindings.json":base380.ORIGINAL_BINDINGS_SHA}
    wp, ws, wn = wrapper["pins"], wrapper["scope"], wrapper["local_validation"]
    expected_scope = {"accepted_pairs":380,"new_modules":28,"new_endpoint_audits":49,
        "accepted_direct_dependencies":20,"new_registry_roots":9,"source_files":154,"intake_files":449,
        "pinned_inputs":610,"complete_relevant_tree_files":620,"controller_and_workflow_files":16,
        "actual25_repairs":6,"actual25_blocked":10,"new_reviewed_sources":12,"accepted16_selected":0}
    require(wrapper["schema"] == "p196-completion26-independent-controller-peer-review/v1"
            and wrapper["status"] == "PASS_STATIC_CURRENT_TREE_SOURCE_BOUNDARY_AND_METADATA_CONTROLS"
            and wrapper["candidate_commit"] == "9fb7cbfb520058f5eec1acc08e7d6907d45c8d42"
            and wrapper["candidate_tree"] == "1761edb55f35f418daa0df56216857e74616f894"
            and wrapper["ordered_parents"] == ["782d4a4c0966ac6be397adf81e3750c7915ad189"]
            and wrapper["source_commit"] == tree["source_commit"]
            and wrapper["source_tree"] == tree["actual_tree"]
            and wp["runner"] == file_pin("original_controller.py")
            and wp["workflow"] == file_pin("original_workflow.yml")
            and wp["control_manifest"] == file_pin("original_control_manifest.json")
            and wp["validator"] == file_pin("original_hosted_validator.py")
            and wp["intake_adapter"] == BASE380_ADAPTER_SHA
            and wp["source_manifest"] == file_pin("target_manifest.json")
            and wp["registry"] == file_pin("registry.json")
            and wp["source_binding"] == file_pin("source_tree_binding.json")
            and ws == expected_scope
            and wn["actual_environment"] == "LOCAL_NATIVE_METADATA_ONLY"
            and wn["peer_exit_code"] == wn["unchanged_blocking_validator_exit_code"] == 0
            and wn["blocked_call_attempts"] == [] and wn["negative_fixtures_rejected"] == 40
            and wn["hosted_execution_claimed"] is False
            and wn["legacy_hosted_label_preserved_with_explicit_local_context"] is True
            and wn["process_and_network_entry_points_blocked"] is True
            and wrapper["limits"] == LIMITS and wrapper["p196_decided"] is False
            and all(wrapper[k] == 0 for k in ["proof_calls","accepted_replays","prepare_calls","read_intake_calls",
                "gate_targets_calls","artifact_downloads","numeric_queries","object_bytes_read","ref_updates"])
            and actual_tree["status"] == "ALL620_ACTUAL_TREE_BYTES_MATCH"
            and actual_tree["candidate_commit"] == wrapper["candidate_commit"]
            and actual_tree["candidate_tree"] == wrapper["candidate_tree"]
            and len(actual_tree["files"]) == len(actual_files) == 620
            and all(actual_files.get(path, {}).get("sha256") == wanted for path,wanted in required_actual.items())
            and controls["schema"] == "p196-exact380-completion26-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (380,28,49),
            "Original supplemental wrapper/control review differs")
    require(wrapper["original_evidence"] == {
        "run":base380.CONFIG["run"],"job":base380.CONFIG["job"],"artifact":base380.ARTIFACT_ID,
        "bytes":base380.ARTIFACT_BYTES,"sha256":base380.ARTIFACT_SHA,"gate_sha256":base380.GATE_SHA},
        "Original wrapper predecessor evidence differs")
    def peer_json(name):
        rel=peer_prefix+name
        return json_pin(HERE/rel,CONFIG["supplemental_git_files"][rel]["sha256"])
    peer=peer_json("peer_validation.json")
    peer_scope={"accepted_pairs":380,"new_modules":28,"new_endpoint_audits":49,
        "accepted_direct_dependencies":20,"new_registry_roots":9,"actual_tree_files_checked":620,
        "pinned_execution_inputs":610,"source_files":154,"intake_files":449,
        "local_frozen_files_unchanged":620,"remote_supplemental_files":0,"negative_fixtures_rejected":40}
    require(peer["schema"] == "p196-completion26-independent-peer-metadata-validation/v1"
            and peer["status"] == "PASS_LOCAL_DATA_ONLY"
            and peer["candidate_commit"] == wrapper["candidate_commit"]
            and peer["actual_tree"] == wrapper["candidate_tree"]
            and peer["ordered_parents"] == wrapper["ordered_parents"]
            and peer["process_or_network_attempts"] == []
            and peer["unchanged_baseline_functions"] == ["read_plan","gate_targets","main"]
            and peer["limits"] == LIMITS and peer["p196_decided"] is False
            and peer["original_artifact"] == base380.CONFIG["artifact"]
            and peer["lean_sha256"] == LEAN_SHA and peer["checker_sha256"] == CHECKER_SHA
            and peer["trusted_build_sha256"] == BUILD_SHA and peer["parser_sha256"] == PARSER_SHA
            and all(peer[k] == v for k,v in peer_scope.items())
            and all(peer[k] == 0 for k in ["artifact_downloads","gate_targets_calls","new_or_accepted_proof_calls",
                "numeric_queries","prepare_calls","read_intake_calls","ref_updates"]),
            "Original independent metadata validation differs")
    require(wn["peer_report_sha256"] == CONFIG["supplemental_git_files"][peer_prefix+"peer_validation.json"]["sha256"]
            and wn["peer_script_sha256"] == CONFIG["supplemental_git_files"][peer_prefix+"validate_peer.py"]["sha256"]
            and wn["negative_fixture_report_sha256"] == CONFIG["supplemental_git_files"][peer_prefix+"negative_fixtures.json"]["sha256"]
            and wn["unchanged_blocking_validator_report_sha256"] == CONFIG["supplemental_git_files"][peer_prefix+"original_blocking_validator_report.json"]["sha256"],
            "Original peer execution evidence pins differ")
    evidence=peer_json("evidence_manifest.json")
    require(evidence["schema"] == "p196-completion26-peer-evidence-manifest/v1"
            and evidence["status"] == "FROZEN_METADATA_ONLY_REVIEW"
            and evidence["candidate_commit"] == wrapper["candidate_commit"]
            and evidence["activation_calls"] == evidence["proof_calls"] == 0
            and len(evidence["files"]) == len({r["path"] for r in evidence["files"]}) == 26,
            "Original peer evidence inventory differs")
    for bound in evidence["files"]:
        rel=peer_prefix+bound["path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel] == {"bytes":bound["bytes"],"sha256":bound["sha256"]},
                "Original peer evidence file differs")
    pubrel="supplemental_git_evidence/completion26-activation-20261224/peer_publication_binding.json"
    pub=json_pin(HERE/pubrel,CONFIG["supplemental_git_files"][pubrel]["sha256"])
    require(pub["schema"] == "p196-completion26-peer-publication-binding/v1"
            and pub["status"] == "ALL27_EXACT_IMMUTABLE_READBACKS_PASS"
            and pub["peer_commit"] == "c9f993fb15ebb11adb3cde79c4c2ebf8e259b9f3"
            and pub["peer_tree"] == "9442271672d34a31c988172d37873dedea2dc363"
            and pub["parents"] == [wrapper["candidate_commit"]]
            and pub["base_tree"] == wrapper["candidate_tree"]
            and pub["review_sha256"] == CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"]
            and len(pub["files"]) == len({r["path"] for r in pub["files"]}) == 27
            and all(pub[k] == 0 for k in ["candidate_execution_inputs_changed","compiler_calls","checker_calls",
                "artifact_downloads","full_intake_calls","ref_updates","activation_calls"]),
            "Original supplemental peer publication binding differs")
    origin=json_pin(HERE/CONFIG["supplemental_origin"],CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion26-supplemental-git-activation-evidence/v1"
            and origin["status"] == "EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT"
            and origin["original_artifact_id"] == ARTIFACT_ID and origin["original_artifact_sha256"] == ARTIFACT_SHA
            and origin["records_count"] == len(origin["records"]) == 31
            and len(CONFIG["supplemental_git_files"]) == 32,"Supplemental Git activation evidence origin differs")
    source_commits={"completion26-peer-review-20261224":pub["peer_commit"],
                    "completion26-activation-20261224":CONFIG["source_commit"]}
    by_git_path={r["path"]:r for r in origin["records"]}
    require(len(by_git_path)==31,"Duplicate supplemental Git path")
    for row in origin["records"]:
        rel="supplemental_git_evidence/"+row["relative_path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel] == {"bytes":row["bytes"],"sha256":row["sha256"]}
                and row["path"] == "research/checkpoints/ffba-left-tail-verified52/"+row["relative_path"]
                and row["commit"] == source_commits[row["relative_path"].split("/")[0]],
                "Supplemental activation original byte binding differs")
        raw=pinned(HERE/rel,row["sha256"])
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()==row["git_blob_sha"],
                "Supplemental Git blob differs")
    for row in pub["files"]:
        require(row["path"] in by_git_path and row["exact"] is True
                and all(row[k]==by_git_path[row["path"]][k] for k in ["sha256","bytes","git_blob_sha"]),
                "Peer publication readback differs from preserved supplemental bytes")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion26-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (610, 154, 449, 380, 28, 49, 20)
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
            and gate["accepted_object_pairs_unchanged"] == 380
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 14 and gate["endpoint_audits_checked"] == 24
            and gate["requested_endpoint_audits"] == 49
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 28 and gate["p196_decided"] is False,
            'Original terminal completion26 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted380}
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
            raise ValueError('Incomplete original target cannot enter exact394')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 24,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted380 = base380.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted380)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted380)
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
                'Accepted394 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 394, 'Accepted394 count differs')
    core = json_pin(HERE/'accepted394_core.json', CORE394_SHA)
    require(core["schema"] == 'p196-accepted394-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 380 and core["previous_core_sha256"] == CORE380_SHA
            and core["individual_passes"] == 14 and core["individual_endpoint_audits"] == 24
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact394 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/'completion26_original_bindings.json', ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings['accepted380_core_sha256'] == CORE380_SHA
            and bindings['accepted394_core_sha256'] == CORE394_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 154 and bindings["published_peer_review_files"] == 31
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 14, "Preserved accepted addition count differs")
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
                'Exact394 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion26 target entered exact394')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted394 context')

def evidence_pins():
    pins = {'prior380/'+rel:pin["sha256"] for rel, pin in CONFIG['prior380_files'].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, 'accepted394_core.json':CORE394_SHA,
        'completion26_original_bindings.json':ORIGINAL_BINDINGS_SHA,
        'intake_reuse394.py':sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":380,
        "individual_passes":14, "individual_endpoint_audits":24,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":'p196-exact394-single-artifact-reuse-intake/v1',
        "status":'EXACT394_REUSED_ZERO_PROOF_EXECUTION',
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), 'prior380_original_cohort':base380.original_summary(),
        "reused_pair_count":394, "previously_accepted_pair_count":380,
        "individual_passes_reused":14, "individual_endpoint_audits_preserved":24,
        "original_failed_targets_preserved":6, "original_blocked_targets_preserved":8,
        'preserved_prior380_history_files':2860, "observed_core_sha256":CORE394_SHA,
        "preserved_current_source_files":154, "preserved_current_peer_review_files":0,
        "preserved_current_control_files":16, "preserved_preflight_history_files":0,
        "supplemental_git_activation_files":31,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "previous_core_sha256":CORE380_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, 'base380_adapter_sha256':BASE380_ADAPTER_SHA,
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
            'Original completion26 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted394_parser')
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
    atomic_json(work/'accepted394.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted394.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted394.json'), "exact_reused_pairs":394,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted394 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted394.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted394 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted394_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion26 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
