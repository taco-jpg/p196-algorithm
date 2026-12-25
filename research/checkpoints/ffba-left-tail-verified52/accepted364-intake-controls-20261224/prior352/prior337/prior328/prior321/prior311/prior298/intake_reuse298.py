#!/usr/bin/env python3
"""Reuse the exact298 original pairs from one terminal artifact; no proof command."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = 'b28f6c4e89bd32255194fdf0d640f24198f5d2723a5b30ae77b3749db808c1b7'
CORE298_SHA = 'ff6b2ba9fd6853d74550e3ce24d2c35e6552df701eb9613367d94ccce2887bd3'
BASE289_ADAPTER_SHA = '0778c046f4fa544764ba95cbf35c4406f5025a5f9c142459e90d11d5317c6de8'
GATE_SHA = '2f8874c697273bdc9a77a2d567552591814e6a28ddbfdc968609656026c94715'
ARTIFACT_ID = 17803468634
ARTIFACT_BYTES = 144396058
ARTIFACT_SHA = 'f5266eae256406593fdaf107b5b76bb9788ac30ecb001cc2166d43eddf63b84c'
PARSER_RELATIVE = 'prior289/prior284/prior278/prior270/prior255/lean_source.py'
BUILDER_RELATIVE = 'prior289/prior284/prior278/prior270/prior255/build.py'
ORIGINAL_BINDINGS_SHA = 'd41222802ea55b1656aa1336088e933745d8f2d92a682a1b55677bed7c114064'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["prior289_files"].items():
    bootstrap_pin(HERE/"prior289"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior289/intake_reuse289.py"
bootstrap_pin(_path, BASE289_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted298_base289", _path)
base289 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base289)
helpers, prior, original = base289.helpers, base289.prior, base289.original
sha, digest, require, pinned = base289.sha, base289.digest, base289.require, base289.pinned
put, atomic_json, timestamp = base289.put, base289.atomic_json, base289.timestamp
exact_zip_bytes, validate_imports = base289.exact_zip_bytes, base289.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base289.BUILD_SHA, base289.PARSER_SHA, base289.LIMITS
LEAN_SHA, CHECKER_SHA = base289.LEAN_SHA, base289.CHECKER_SHA
CORE289_SHA = base289.CORE289_SHA
history_helpers = base289.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact298-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51674348198 and CONFIG["job"] == 159734195725
        and CONFIG["source_commit"] == "2b6f9e757ae1e12c8dfefc016c544245fec54239"
        and CONFIG["core298_sha256"] == CORE298_SHA
        and CONFIG["core289_sha256"] == CORE289_SHA
        and CONFIG["prior289_adapter_sha256"] == BASE289_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior289_files"]) == 80
        and len(CONFIG["prior_history_members"]) == 723
        and COHORT["label"] == "completion18" and len(COHORT["files"]) == 182
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (18, 33, 9, 17, 3, 6)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact298 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/"prior_completion18"

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior289 history size differs")
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior289 history changed")

def verify_prior289_intake(data, rows):
    intake = data["intake.json"]
    expected = base289.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted289.json")
            and data["accepted289.json"] == rows,
            "Original289 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted289.json"), "exact_reused_pairs":289,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original289 reuse preparation differs")

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion18-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL140_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted289_core_sha256"] == CORE289_SHA
            and tree["source_commit"] == plan["source_commit"] == "b094edba1f2281befa07ddd0487ace282f250051"
            and tree["actual_tree"] == plan["source_tree"] == "6e8cc50e239ba1ec75290b47ca670e9f4697e9ad"
            and tree["sole_parent"] == "d7bbf92b92d56998553f3130d4993b338f8c317c"
            and tree["base_tree"] == "9877b6c85b13674d1ae93335dfd825ac9c2ac991"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 140
            and tree["frozen_utf8_bytes"] == 1316214
            and tree["accepted_pairs"] == 289 and tree["new_module_count"] == 18
            and tree["new_endpoint_audit_count"] == 33 and tree["new_registry_roots"] == 5
            and tree["accepted_direct_dependencies"] == 16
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
    require(len(names) == len(set(names)) == 140 and total_bytes == 1316214
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete140 publication differs")

def load_cohort_controls(work, accepted289):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original completion18 control size differs")
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 31
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 6
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 15,
            "Original complete current/control/peer/preflight history differs")
    verify_prior289_intake(data, accepted289)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper, controls = data["original_wrapper_review.json"], data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == "p196-source-only-completion18-v1"
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 289 and manifest["accepted289_core_sha256"] == CORE289_SHA
            and manifest["new_module_count"] == len(targets) == 18
            and manifest["endpoint_audit_count"] == 33
            and manifest["total_module_count"] == 307
            and sum(len(r["endpoints"]) for r in targets) == 33
            and set(registry) == {COHORT["registry_key"]}, "Original completion18 source scope differs")
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(reg["roots"]) == 5 and set(reg["roots"]) <= set(reg["modules"]),
            "Original completion18 registry differs")
    available = {r["module"] for r in accepted289}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                "Original completion18 names/import order differ")
        available.add(row["module"])
    require(plan["schema"] == "p196-exact289-completion18-plan/v1"
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE289_ADAPTER_SHA
            and plan["core289_sha256"] == CORE289_SHA
            and plan["reuse_cohort_binding_sha256"] == base289.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 18 and plan["new_endpoints"] == 33
            and plan["accepted"] == accepted289 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base289.GATE_SHA
            and plan["prior_artifact_id"] == base289.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base289.ARTIFACT_SHA
            and plan["completion13_original_bindings_sha256"] == base289.ORIGINAL_BINDINGS_SHA,
            "Original completion18 plan/tool/reuse binding differs")
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":289, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":18, "new_endpoints":33}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review["accepted289_core_sha256"] == CORE289_SHA
            and review["source_bindings"] == projected
            and review["original_completion13_bindings_sha256"] == base289.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"]["original_gate_sha256"] == base289.GATE_SHA
            and review["accepted_context"]["original_run"] == base289.CONFIG["run"]
            and review["accepted_context"]["original_job"] == base289.CONFIG["job"]
            and review["accepted_context"]["original_artifact"] == base289.ARTIFACT_ID
            and review["accepted_context"]["new_original_passes"] == 5
            and review["accepted_context"]["new_original_endpoint_audits"] == 10
            and review["accepted_context"]["whole_original_gate_passed"] is False
            and manifest["accepted_context"]["accepted289_core_sha256"] == CORE289_SHA
            and manifest["accepted_context"]["completion13"]["original_gate_sha256"] == base289.GATE_SHA
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (289, 18, 33, 16)
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted289}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 16,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    require(wrapper["status"] == "PASS_STATIC_NARROW_DELTA_AND_CURRENT_TREE_BINDINGS_ONLY"
            and wrapper["controller_sha256"] == file_pin("original_controller.py")
            and wrapper["workflow_sha256"] == file_pin("original_workflow.yml")
            and wrapper["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and wrapper["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and wrapper["source_review_sha256"] == file_pin("source_interface_review.json")
            and wrapper["accepted289_core_sha256"] == CORE289_SHA
            and wrapper["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and controls["schema"] == "p196-exact289-completion18-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (289, 18, 33), "Original wrapper/control review differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == "p196-completion18-hosted-static-validation/v1"
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (227, 140, 80, 289, 18, 33, 16)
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
            and gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == file_pin("plan.json")
            and gate["intake_receipt_sha256"] == file_pin("intake.json")
            and gate["prior_gate_receipt_sha256"] == plan["prior_gate_receipt_sha256"]
            and gate["accepted_object_pairs_unchanged"] == 289
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 9 and gate["endpoint_audits_checked"] == 17
            and gate["requested_endpoint_audits"] == 33
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 18 and gate["p196_decided"] is False,
            "Original terminal completion18 scope differs")
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted289}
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
            raise ValueError("Incomplete original target cannot enter exact298")
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 17,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted289 = base289.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted289)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted289)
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
                "Accepted298 duplicate/order/path/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 298, "Accepted298 count differs")
    core = json_pin(HERE/"accepted298_core.json", CORE298_SHA)
    require(core["schema"] == "p196-accepted298-source-object-core/v1"
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 289 and core["previous_core_sha256"] == CORE289_SHA
            and core["individual_passes"] == 9 and core["individual_endpoint_audits"] == 17
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            "Exact298 core differs from original receipt-derived tuples")
    bindings = json_pin(HERE/"completion18_original_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings["accepted289_core_sha256"] == CORE289_SHA
            and bindings["accepted298_core_sha256"] == CORE298_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 140 and bindings["published_peer_review_files"] == 6
            and [r["module"] for r in bindings["failed_modules"]] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 9, "Preserved accepted9 count differs")
    by_name = {r["module"]:r for r in gate["targets"]}
    for bound in bindings["failed_modules"]:
        record = by_name[bound["module"]]
        raw = json_pin(history(work)/"records"/bound["module"].replace(".", "_")/"receipt.json",
                       record["builder_receipt_sha256"])
        require(bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["steps"] == raw["steps"], "Preserved failure history differs")
    return rows

def check_context(root, rows, parser):
    names = {r["module"] for r in rows}
    for row in rows:
        source_path, object_path = root/row["source_relative"], root/row["object_relative"]
        require(not source_path.is_symlink() and not object_path.is_symlink(),
                "Exact298 context must contain copied original bytes")
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                "Unaccepted completion18 target entered exact298")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, "Unexpected object in accepted298 context")

def evidence_pins():
    pins = {"prior289/"+rel:pin["sha256"] for rel, pin in CONFIG["prior289_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, "accepted298_core.json":CORE298_SHA,
        "completion18_original_bindings.json":ORIGINAL_BINDINGS_SHA,
        "intake_reuse298.py":sha(__file__)})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":289,
        "individual_passes":9, "individual_endpoint_audits":17,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":"p196-exact298-single-artifact-reuse-intake/v1",
        "status":"EXACT298_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), "prior289_original_cohort":base289.original_summary(),
        "reused_pair_count":298, "previously_accepted_pair_count":289,
        "individual_passes_reused":9, "individual_endpoint_audits_preserved":17,
        "original_failed_targets_preserved":3, "original_blocked_targets_preserved":6,
        "preserved_prior289_history_files":723, "observed_core_sha256":CORE298_SHA,
        "preserved_current_source_files":140, "preserved_current_peer_review_files":6,
        "preserved_current_control_files":31, "preserved_preflight_history_files":15,
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "previous_core_sha256":CORE289_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, "base289_adapter_sha256":BASE289_ADAPTER_SHA,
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
            "Original completion18 artifact size/hash differs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted298_parser")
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
    atomic_json(work/"accepted298.json", rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/"accepted298.json")})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted298.json"), "exact_reused_pairs":298,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            "Accepted298 intake/control differs")
    rows = accepted_rows(work)
    require(json_pin(work/"accepted298.json", intake["accepted_manifest_sha256"]) == rows,
            "Accepted298 output manifest changed")
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted298_recheck_parser")
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help="Exact original completion18 terminal artifact")
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
