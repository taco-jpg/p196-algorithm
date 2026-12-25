#!/usr/bin/env python3
'Reuse the exact417 original pairs from one terminal artifact; no proof command.'
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "3168614faf126a6ed7098ac1a409b95b21cf88b40088fdc093018e4355ee80b9"
CORE417_SHA = "7ed8122b101ee12f2a504d6abf3ce4144f3194ac23ce1d714577052116246172"
BASE394_ADAPTER_SHA = "e93d59dfdbf9fc3c283cd80262fd15ad84f08dcfae3a054d2ba19df36252daa7"
GATE_SHA = "cb5c1437f3f946fe187eb7176b45469452cfc617bd0a7d3937b3f11477a1f020"
ARTIFACT_ID = 17825720970
ARTIFACT_BYTES = 302139741
ARTIFACT_SHA = "23eb5cb6243161729e3d0948132e9657baa770ecaf88a3bf86c30c589acdd3c4"
PARSER_RELATIVE = "prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior394/prior380/prior364/prior352/prior337/prior328/prior321/prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "788a80a4cb9b3051394bd5a43a8eee7eb526f8521f2062295a2a093fe07b9b5a"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG['prior394_files'].items():
    bootstrap_pin(HERE/'prior394'/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/'prior394/intake_reuse394.py'
bootstrap_pin(_path, BASE394_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location('p196_accepted417_base394', _path)
base394 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base394)
helpers, prior, original = base394.helpers, base394.prior, base394.original
sha, digest, require, pinned = base394.sha, base394.digest, base394.require, base394.pinned
put, atomic_json, timestamp = base394.put, base394.atomic_json, base394.timestamp
exact_zip_bytes, validate_imports = base394.exact_zip_bytes, base394.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base394.BUILD_SHA, base394.PARSER_SHA, base394.LIMITS
LEAN_SHA, CHECKER_SHA = base394.LEAN_SHA, base394.CHECKER_SHA
CORE394_SHA = base394.CORE394_SHA
history_helpers = base394.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == 'p196-exact417-original-cohort-bindings/v1'
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51725989712 and CONFIG["job"] == 159903643805
        and CONFIG["source_commit"] == "3fb694b56e9be4da66997ac0101216a537a6b74a"
        and CONFIG['core417_sha256'] == CORE417_SHA
        and CONFIG['core394_sha256'] == CORE394_SHA
        and CONFIG['prior394_adapter_sha256'] == BASE394_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG['prior394_files']) == 515
        and len(CONFIG["prior_history_members"]) == 3151
        and COHORT["label"] == 'completion27' and len(COHORT["files"]) == 158
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (28, 56, 23, 48, 2, 3)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        'Frozen single-artifact exact417 scope differs')

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/'prior_completion27'

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original prior394 history size differs')
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                'Preserved prior394 history changed')

def verify_prior394_intake(data, rows):
    intake = data["intake.json"]
    expected = base394.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin('accepted394.json')
            and data['accepted394.json'] == rows,
            'Original394 intake/receipt-derived manifest differs')
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin('accepted394.json'), "exact_reused_pairs":394,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, 'Original394 reuse preparation differs')

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion27-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL129_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted394_core_sha256"] == CORE394_SHA
            and tree["source_commit"] == plan["source_commit"] == "a7dd5ce4580085ee7643b25496d6382800ebe9ab"
            and tree["actual_tree"] == plan["source_tree"] == "2f8fcbf9c0b3b79918fae886635937b112fac0dc"
            and tree["sole_parent"] == "dfd22ed920e0edc7e651779c91877e94f33c7c58"
            and tree["base_tree"] == "7394da8449857068756c85d5b5d9e1e8cb67f237"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 129
            and tree["frozen_utf8_bytes"] == 1313634
            and tree["accepted_pairs"] == 394 and tree["new_module_count"] == 28
            and tree["new_endpoint_audit_count"] == 56 and tree["new_registry_roots"] == 6
            and tree["accepted_direct_dependencies"] == 17 and tree["accepted_modules_selected"] == 0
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
    require(len(names) == len(set(names)) == 129 and total_bytes == 1313634
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete129 publication differs")

def load_cohort_controls(work, accepted394):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], 'Original completion27 control size differs')
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 18
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    verify_prior394_intake(data, accepted394)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == 'p196-source-only-completion27-v1'
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 394 and manifest['accepted394_core_sha256'] == CORE394_SHA
            and manifest["new_module_count"] == len(targets) == 28
            and manifest["endpoint_audit_count"] == 56
            and manifest["total_module_count"] == 422
            and sum(len(r["endpoints"]) for r in targets) == 56
            and set(registry) == {COHORT["registry_key"]}, 'Original completion27 source scope differs')
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 6
            and derived_roots == set(CONFIG["new_registry_roots"]),
            'Original completion27 registry differs')
    available = {r["module"] for r in accepted394}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                'Original completion27 names/import order differ')
        available.add(row["module"])
    require(plan["schema"] == 'p196-exact394-completion27-plan/v1'
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE394_ADAPTER_SHA
            and plan['core394_sha256'] == CORE394_SHA
            and plan["reuse_cohort_binding_sha256"] == base394.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 28 and plan["new_endpoints"] == 56
            and plan["accepted"] == accepted394 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base394.GATE_SHA
            and plan["prior_artifact_id"] == base394.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base394.ARTIFACT_SHA
            and plan['completion26_original_bindings_sha256'] == base394.ORIGINAL_BINDINGS_SHA,
            'Original completion27 plan/tool/reuse binding differs')
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":394, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":28, "new_endpoints":56}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review['accepted394_core_sha256'] == CORE394_SHA
            and review["source_bindings"] == projected
            and review['original_completion26_bindings_sha256'] == base394.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]['accepted394_core_sha256'] == CORE394_SHA
            and review["accepted_context"]['completion26']["original_gate_sha256"] == base394.GATE_SHA
            and review["accepted_context"]['completion26']["original_run"] == base394.CONFIG["run"]
            and review["accepted_context"]['completion26']["original_job"] == base394.CONFIG["job"]
            and review["accepted_context"]['completion26']["original_artifact"] == base394.ARTIFACT_ID
            and review["accepted_context"]['completion26']["new_original_passes"] == 14
            and review["accepted_context"]['completion26']["new_original_endpoint_audits"] == 24
            and review["accepted_context"]['completion26']["previous_accepted_count"] == 380
            and review["accepted_context"]['completion26']["whole_original_gate_passed"] is False
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (394, 28, 56, 17)
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted394}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 17,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    peer_prefix = "supplemental_git_evidence/completion27-peer-review-20261224/"
    def peer_json(name):
        rel = peer_prefix+name
        return json_pin(HERE/rel, CONFIG["supplemental_git_files"][rel]["sha256"])
    actual_tree = peer_json("actual_tree_file_bindings.json")
    actual_files = {r["path"]:r for r in actual_tree["files"]}
    required_actual = {
        ".github/workflows/ffba-completion27.yml":file_pin("original_workflow.yml"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224/completion27_runner.py":file_pin("original_controller.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224/control_manifest.json":file_pin("original_control_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224/validate_static.py":file_pin("original_hosted_validator.py"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224/source_tree_binding.json":file_pin("source_tree_binding.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224/source_interface_review.json":file_pin("source_interface_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224/intake_independent_review.json":file_pin("intake_independent_review.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-source-20261224/manifest.json":file_pin("target_manifest.json"),
        "research/checkpoints/ffba-left-tail-verified52/completion27-source-20261224/registry.json":file_pin("registry.json"),
        "research/checkpoints/ffba-left-tail-verified52/accepted394-intake-controls-20261224/accepted394_core.json":CORE394_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted394-intake-controls-20261224/intake_reuse394.py":BASE394_ADAPTER_SHA,
        "research/checkpoints/ffba-left-tail-verified52/accepted394-intake-controls-20261224/completion26_original_bindings.json":base394.ORIGINAL_BINDINGS_SHA}
    wc, wp, ws = wrapper["candidate"], wrapper["pins"], wrapper["scope"]
    expected_scope = {"accepted_pairs":394, "new_modules":28, "new_endpoint_audits":56,
        "accepted_direct_dependency_tuples":17, "new_DAG_roots":6, "source_files":129,
        "intake_files":515, "pinned_execution_inputs":651, "published_subtotal":662,
        "complete_current_tree_files":663, "unchanged_files_after_fixtures":663,
        "negative_fixtures_rejected":54}
    expected_peer_pins = {
        "runner_sha256":file_pin("original_controller.py"),
        "control_manifest_sha256":file_pin("original_control_manifest.json"),
        "validator_sha256":file_pin("original_hosted_validator.py"),
        "workflow_sha256":file_pin("original_workflow.yml"),
        "source_manifest_sha256":file_pin("target_manifest.json"),
        "source_registry_sha256":file_pin("registry.json"),
        "source_review_sha256":file_pin("source_interface_review.json"),
        "source_binding_sha256":file_pin("source_tree_binding.json"),
        "accepted394_core_sha256":CORE394_SHA,
        "accepted394_adapter_sha256":BASE394_ADAPTER_SHA,
        "accepted394_root_review_sha256":CONFIG["prior394_files"]["root_independent/review.json"]["sha256"],
        "baseline_runner_sha256":file_pin("original_baseline_controller.py"),
        "trusted_builder_sha256":BUILD_SHA, "parser_sha256":PARSER_SHA,
        "lean_sha256":LEAN_SHA, "official_checker_sha256":CHECKER_SHA}
    expected_original_boundary = {
        "run_id":base394.CONFIG["run"], "job_id":base394.CONFIG["job"],
        "artifact":base394.CONFIG["artifact"], "gate_sha256":base394.GATE_SHA,
        "original_whole_gate_passed":False, "individual_passed_modules":14,
        "individual_passed_endpoint_audits":24, "accepted_prior380_plus14":394,
        "original14_excluded_from_new_targets":True}
    require(wrapper["schema"] == "p196-completion27-independent-controller-peer-review/v1"
            and wrapper["status"] == "PASS_STATIC_AND_LOCAL_METADATA_VALIDATION"
            and wc == {
                "commit":"2912e8926b48b2c76521fb07a0a036d1db1d5fcd",
                "tree":"6e491b665db4c05857e9e7127a280d05aec59012",
                "ordered_parents":["a7dd5ce4580085ee7643b25496d6382800ebe9ab"],
                "repository":"taco-jpg/p196-algorithm",
                "packet":"research/checkpoints/ffba-left-tail-verified52/completion27-hosted-20261224",
                "workflow":".github/workflows/ffba-completion27.yml"}
            and wc["ordered_parents"] == [tree["source_commit"]]
            and wp == expected_peer_pins and ws == expected_scope
            and wrapper["original_boundary"] == expected_original_boundary
            and wrapper["limits"] == LIMITS and wrapper["blockers"] == []
            and wrapper["proof_status"] == {
                "new_or_accepted_proof_calls":0, "prepare_calls":0, "read_intake_calls":0,
                "gate_targets_calls":0, "accepted_object_reads":0, "artifact_downloads":0,
                "numeric_queries":0, "ref_mutations":0, "p196_decided":False,
                "new_theorems_accepted_by_this_review":0}
            and actual_tree["status"] == "ALL663_ACTUAL_TREE_BYTES_MATCH"
            and actual_tree["candidate_commit"] == wc["commit"]
            and actual_tree["candidate_tree"] == wc["tree"]
            and len(actual_tree["files"]) == len(actual_files) == 663
            and all(actual_files.get(path, {}).get("sha256") == wanted for path,wanted in required_actual.items())
            and controls["schema"] == "p196-exact394-completion27-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"],controls["new_modules"],controls["new_endpoint_audits"]) == (394,28,56),
            "Original supplemental wrapper/control review differs")
    peer = peer_json("peer_validation.json")
    peer_scope = {"accepted_pairs":394, "new_modules":28, "new_endpoint_audits":56,
        "accepted_direct_dependencies":17, "new_registry_roots":6,
        "actual_tree_files_checked":663, "pinned_execution_inputs":651,
        "source_files":129, "intake_files":515, "local_frozen_files_unchanged":663,
        "remote_supplemental_files":9, "negative_fixtures_rejected":54,
        "published_controller_and_history_files":18, "published_file_subtotal":662,
        "unchanged_downloader_files":1}
    require(peer["schema"] == "p196-completion27-independent-peer-metadata-validation/v1"
            and peer["status"] == "PASS_LOCAL_DATA_ONLY"
            and peer["candidate_commit"] == wc["commit"] and peer["actual_tree"] == wc["tree"]
            and peer["ordered_parents"] == wc["ordered_parents"]
            and peer["process_or_network_attempts"] == []
            and peer["unchanged_baseline_functions"] == ["read_plan","gate_targets","main"]
            and peer["limits"] == LIMITS and peer["p196_decided"] is False
            and peer["original_artifact"] == base394.CONFIG["artifact"]
            and peer["lean_sha256"] == LEAN_SHA and peer["checker_sha256"] == CHECKER_SHA
            and peer["trusted_build_sha256"] == BUILD_SHA and peer["parser_sha256"] == PARSER_SHA
            and all(peer[k] == v for k,v in peer_scope.items())
            and all(peer[k] == 0 for k in ["artifact_downloads","gate_targets_calls",
                "new_or_accepted_proof_calls","numeric_queries","prepare_calls","read_intake_calls","ref_updates"]),
            "Original independent metadata validation differs")
    context = peer_json("local_execution_context.json")
    executions = peer_json("execution_records.json")
    negative = peer_json("negative_fixtures.json")
    postflight = peer_json("frozen_postflight.json")
    require(context["schema"] == "p196-completion27-peer-local-context/v1"
            and context["execution_context"] == "LOCAL_NATIVE_METADATA_ONLY"
            and context["file_count_boundary"]["complete_current_tree_review_closure"] == 663
            and context["file_count_boundary"]["root_published_file_subtotal"] == 662
            and context["file_count_boundary"]["unchanged_pinned_inventory_downloader"] == 1
            and context["io_boundary"]["metadata_text_files_only"] is True
            and context["io_boundary"]["forbidden_apis_blocked_before_import"] is True
            and context["io_boundary"]["frozen_inputs_unchanged"] == 663
            and context["io_boundary"]["blocked_call_attempts"] == []
            and all(context["io_boundary"][k] == 0 for k in ["accepted_object_reads","prepare_calls",
                "read_intake_calls","gate_targets_calls","lean_calls","checker_calls","numeric_queries","artifact_downloads"])
            and executions["schema"] == "p196-completion27-peer-execution-records/v1"
            and executions["context"] == "LOCAL_NATIVE_METADATA_ONLY"
            and executions["blocking_validator"]["tool_result"]["exit_code"] == 0
            and executions["independent_harness"]["tool_result"]["exit_code"] == 0
            and executions["blocking_validator"]["invocations"] == executions["independent_harness"]["invocations"] == 1
            and executions["independent_harness"]["script_sha256"] == CONFIG["supplemental_git_files"][peer_prefix+"validate_peer.py"]["sha256"]
            and all(executions[k] == 0 for k in ["proof_compiler_checker_calls","full_intake_calls",
                "artifact_downloads","accepted_object_reads","numeric_queries","ref_mutations"])
            and negative["status"] == "ALL_TARGETED_NEGATIVE_FIXTURES_REJECTED"
            and negative["count"] == len(negative["fixtures"]) == 54
            and all(r["rejected"] is True for r in negative["fixtures"])
            and negative["gate_prepare_or_intake_calls"] == 0
            and postflight["status"] == "ALL663_LOCAL_FROZEN_FILES_UNCHANGED"
            and len(postflight["files"]) == 663
            and {r["path"]:r["sha256"] for r in postflight["files"]}
                == {r["path"]:r["sha256"] for r in actual_tree["files"]},
            "Original local validation context or negative fixtures differ")
    require(wrapper["evidence"] == {
        "validation":"peer_validation.json", "negative_fixtures":"negative_fixtures.json",
        "frozen_postflight":"frozen_postflight.json", "current_tree":"actual_tree_reads.json",
        "tree_file_bindings":"actual_tree_file_bindings.json", "baseline":"baseline_function_bindings.json",
        "initial_failure_delta":"initial_schema_failure_binding.json", "execution_records":"execution_records.json",
        "execution_context":"local_execution_context.json", "adopted_workflow_review":"adopted_workflow_schema_review.json",
        "adopted_workflow_review_sha256":CONFIG["supplemental_git_files"][peer_prefix+"adopted_workflow_schema_review.json"]["sha256"]},
        "Original peer evidence references differ")
    delta = peer_json("initial_schema_failure_binding.json")
    require(delta["status"] == "PRESERVED_ORIGINAL_FAILURE_AND_NARROW_CORRECTION"
            and delta["changed_function"] == "reviews"
            and delta["source_and_intake_input_rows_unchanged"] is True
            and delta["history_excluded_from_execution_pins"] is True
            and delta["original_candidate_sha256"] == file_pin("control_publication/history/initial_candidate_files.json"),
            "Original schema failure and correction history differs")
    evidence = peer_json("evidence_manifest.json")
    require(evidence["schema"] == "p196-completion27-independent-peer-evidence-manifest/v1"
            and evidence["status"] == "PASS_STATIC_AND_LOCAL_METADATA_VALIDATION"
            and evidence["candidate_commit"] == wc["commit"] and evidence["candidate_tree"] == wc["tree"]
            and evidence["evidence_files_excluding_this_manifest"] == 35
            and len(evidence["files"]) == len({r["path"] for r in evidence["files"]}) == 35
            and evidence["checkout_excluded_from_publication"] is True
            and all(evidence[k] == 0 for k in ["proof_calls","intake_calls","artifact_downloads","numeric_queries","ref_updates"]),
            "Original peer evidence inventory differs")
    for bound in evidence["files"]:
        rel = peer_prefix+bound["path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel] == {"bytes":bound["bytes"],"sha256":bound["sha256"]},
                "Original peer evidence file differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["schema"] == "p196-completion27-supplemental-git-activation-evidence/v1"
            and origin["status"] == "EXACT_GIT_EVIDENCE_SEPARATE_FROM_ORIGINAL_ARTIFACT"
            and origin["original_artifact_id"] == ARTIFACT_ID and origin["original_artifact_sha256"] == ARTIFACT_SHA
            and origin["original_artifact_members_modified"] is False
            and origin["records_count"] == len(origin["records"]) == 42
            and len(CONFIG["supplemental_git_files"]) == 43,
            "Supplemental Git activation evidence origin differs")
    source_commits = {"completion27-peer-review-20261224":"013730f50004865cc21c826efe666491fbee0d09",
                      "completion27-activation-20261224":CONFIG["source_commit"]}
    by_git_path = {r["path"]:r for r in origin["records"]}
    require(len(by_git_path) == 42, "Duplicate supplemental Git path")
    for row in origin["records"]:
        rel = "supplemental_git_evidence/"+row["relative_path"]
        require(rel in CONFIG["supplemental_git_files"]
                and CONFIG["supplemental_git_files"][rel] == {"bytes":row["bytes"],"sha256":row["sha256"]}
                and row["path"] == "research/checkpoints/ffba-left-tail-verified52/"+row["relative_path"]
                and row["commit"] == source_commits[row["relative_path"].split("/")[0]]
                and row["byte_binding"] == "EXACT_IMMUTABLE_GIT_READBACK_SEPARATE_FROM_ORIGINAL_ZIP",
                "Supplemental activation original byte binding differs")
        raw = pinned(HERE/rel,row["sha256"])
        require(hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest() == row["git_blob_sha"],
                "Supplemental Git blob differs")
    require(sum(r["relative_path"].startswith("completion27-peer-review-20261224/") for r in origin["records"]) == 36
            and sum(r["relative_path"].startswith("completion27-activation-20261224/") for r in origin["records"]) == 6,
            "Supplemental peer/activation file partition differs")
    for bound in evidence["files"]:
        path = "research/checkpoints/ffba-left-tail-verified52/completion27-peer-review-20261224/"+bound["path"]
        require(path in by_git_path and all(bound[k] == by_git_path[path][k] for k in ["sha256","bytes","git_blob_sha"]),
                "Peer evidence Git blob binding differs")
    activation_prefix = "supplemental_git_evidence/completion27-activation-20261224/"
    intent = json_pin(HERE/(activation_prefix+"activation_intent.json"),
        CONFIG["supplemental_git_files"][activation_prefix+"activation_intent.json"]["sha256"])
    require(intent["schema"] == "p196-completion27-single-activation-intent/v1"
            and intent["status"] == "REVIEWED_SINGLE_PUSH_AUTHORIZED_NOT_YET_SUBMITTED"
            and intent["candidate_commit"] == wc["commit"] and intent["candidate_tree"] == wc["tree"]
            and intent["peer_commit"] == source_commits["completion27-peer-review-20261224"]
            and intent["peer_tree"] == "0f6d69e26fb93cd42f883faf342ce76b412bae62"
            and intent["peer_review_sha256"] == CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"]
            and intent["source_commit"] == tree["source_commit"] and intent["source_tree"] == tree["actual_tree"]
            and intent["intake_commit"] == "dfd22ed920e0edc7e651779c91877e94f33c7c58"
            and intent["pins"] == expected_peer_pins and intent["original_evidence"] == expected_original_boundary
            and intent["branch"] == "research/ffba-completion27-20261224"
            and intent["continuation"]["automatic_retries"] is False and intent["p196_decided"] is False,
            "Original activation intent differs")
    adopted = activation_prefix+"root_adopted_peer_review.json"
    require(pinned(HERE/adopted,CONFIG["supplemental_git_files"][adopted]["sha256"])
            == pinned(HERE/CONFIG["supplemental_wrapper_review"],
                CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"]),
            "Root-adopted peer review bytes differ")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == 'p196-completion27-hosted-static-validation/v1'
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (651, 129, 515, 394, 28, 56, 17)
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
            and gate["accepted_object_pairs_unchanged"] == 394
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 23 and gate["endpoint_audits_checked"] == 48
            and gate["requested_endpoint_audits"] == 56
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 28 and gate["p196_decided"] is False,
            'Original terminal completion27 scope differs')
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted394}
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
            raise ValueError('Incomplete original target cannot enter exact417')
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 48,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted394 = base394.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted394)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted394)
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
                'Accepted417 duplicate/order/path/import mismatch')
        seen.add(row["module"])
    require(len(rows) == len(seen) == 417, 'Accepted417 count differs')
    core = json_pin(HERE/'accepted417_core.json', CORE417_SHA)
    require(core["schema"] == 'p196-accepted417-source-object-core/v1'
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 394 and core["previous_core_sha256"] == CORE394_SHA
            and core["individual_passes"] == 23 and core["individual_endpoint_audits"] == 48
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            'Exact417 core differs from original receipt-derived tuples')
    bindings = json_pin(HERE/'completion27_original_bindings.json', ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings['accepted394_core_sha256'] == CORE394_SHA
            and bindings['accepted417_core_sha256'] == CORE417_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 129 and bindings["published_peer_review_files"] == 42
            and bindings["failed_modules"] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 23, "Preserved accepted addition count differs")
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
                'Exact417 context must contain copied original bytes')
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                'Unaccepted completion27 target entered exact417')
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, 'Unexpected object in accepted417 context')

def evidence_pins():
    pins = {'prior394/'+rel:pin["sha256"] for rel, pin in CONFIG['prior394_files'].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, 'accepted417_core.json':CORE417_SHA,
        'completion27_original_bindings.json':ORIGINAL_BINDINGS_SHA,
        'intake_reuse417.py':sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":394,
        "individual_passes":23, "individual_endpoint_audits":48,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":'p196-exact417-single-artifact-reuse-intake/v1',
        "status":'EXACT417_REUSED_ZERO_PROOF_EXECUTION',
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), 'prior394_original_cohort':base394.original_summary(),
        "reused_pair_count":417, "previously_accepted_pair_count":394,
        "individual_passes_reused":23, "individual_endpoint_audits_preserved":48,
        "original_failed_targets_preserved":2, "original_blocked_targets_preserved":3,
        'preserved_prior394_history_files':3151, "observed_core_sha256":CORE417_SHA,
        "preserved_current_source_files":129, "preserved_current_peer_review_files":0,
        "preserved_current_control_files":18, "preserved_preflight_history_files":0,
        "supplemental_git_activation_files":42,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "previous_core_sha256":CORE394_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, 'base394_adapter_sha256':BASE394_ADAPTER_SHA,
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
            'Original completion27 artifact size/hash differs')
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted417_parser')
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
    atomic_json(work/'accepted417.json', rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/'accepted417.json')})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/'accepted417.json'), "exact_reused_pairs":417,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            'Accepted417 intake/control differs')
    rows = accepted_rows(work)
    require(json_pin(work/'accepted417.json', intake["accepted_manifest_sha256"]) == rows,
            'Accepted417 output manifest changed')
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, 'p196_accepted417_recheck_parser')
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help='Exact original completion27 terminal artifact')
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
