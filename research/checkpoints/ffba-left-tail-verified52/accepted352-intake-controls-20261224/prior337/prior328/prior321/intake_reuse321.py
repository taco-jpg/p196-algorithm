#!/usr/bin/env python3
"""Reuse the exact321 original pairs from one terminal artifact; no proof command."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = 'ace31b71ddfc0c4037d15518db44507e901f9e8b53dd8836cf4b9b6a559ce8e2'
CORE321_SHA = '32cbd8bc64f3e8229d05074b3fce998f3e6db8c404d8766aed7a034252011e62'
BASE311_ADAPTER_SHA = '7fe7ffd72bb643efb0a72eb1362b8365b611a81fb74000967982f6a3e9e3d7c0'
GATE_SHA = 'a3d02f5a20460335ab90abba7f3d36995bb349ecc96bfaa2663cedfd7785e5a5'
ARTIFACT_ID = 17809249828
ARTIFACT_BYTES = 170728831
ARTIFACT_SHA = '3edf43dedd79652610e6b5b4f9073f7991dbbd092680922350bc8593e1fbb0c2'
PARSER_RELATIVE = 'prior311/prior298/prior289/prior284/prior278/prior270/prior255/lean_source.py'
BUILDER_RELATIVE = 'prior311/prior298/prior289/prior284/prior278/prior270/prior255/build.py'
ORIGINAL_BINDINGS_SHA = 'a88662791eaa7ba82a3e48f2441b7abb698145afebe2633d44f9769b2c31efc2'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["supplemental_git_files"].items():
    bootstrap_pin(HERE/_rel, _pin["sha256"], _pin["bytes"])
for _rel, _pin in CONFIG["prior311_files"].items():
    bootstrap_pin(HERE/"prior311"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior311/intake_reuse311.py"
bootstrap_pin(_path, BASE311_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted321_base311", _path)
base311 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base311)
helpers, prior, original = base311.helpers, base311.prior, base311.original
sha, digest, require, pinned = base311.sha, base311.digest, base311.require, base311.pinned
put, atomic_json, timestamp = base311.put, base311.atomic_json, base311.timestamp
exact_zip_bytes, validate_imports = base311.exact_zip_bytes, base311.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base311.BUILD_SHA, base311.PARSER_SHA, base311.LIMITS
LEAN_SHA, CHECKER_SHA = base311.LEAN_SHA, base311.CHECKER_SHA
CORE311_SHA = base311.CORE311_SHA
history_helpers = base311.history_helpers
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact321-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51685153463 and CONFIG["job"] == 159769800144
        and CONFIG["source_commit"] == "e020466119db6b97a89efcc9bdd3c910a321a038"
        and CONFIG["core321_sha256"] == CORE321_SHA
        and CONFIG["core311_sha256"] == CORE311_SHA
        and CONFIG["prior311_adapter_sha256"] == BASE311_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior311_files"]) == 114
        and len(CONFIG["prior_history_members"]) == 1350
        and COHORT["label"] == "completion20" and len(COHORT["files"]) == 139
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (19, 39, 10, 20, 4, 5)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact321 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/"prior_completion20"

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior311 history size differs")
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior311 history changed")

def verify_prior311_intake(data, rows):
    intake = data["intake.json"]
    expected = base311.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted311.json")
            and data["accepted311.json"] == rows,
            "Original311 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted311.json"), "exact_reused_pairs":311,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original311 reuse preparation differs")

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion20-source-immutable-tree-binding/v1"
            and tree["status"] == "ALL117_EXACT_ACTUAL_TREE_BINDINGS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted311_core_sha256"] == CORE311_SHA
            and tree["source_commit"] == plan["source_commit"] == "2f4e128f14167f9cb686d6b14a7143e031fc1653"
            and tree["actual_tree"] == plan["source_tree"] == "e2d9c8324ee8d8296aa4d5e2c8f5ad35e9f91703"
            and tree["sole_parent"] == "f0062724fe3ec4da66818c7462d2abb4d7f40f8e"
            and tree["base_tree"] == "b117e4a917ed12b417901bc8dd095ced069cff41"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 117
            and tree["frozen_utf8_bytes"] == 767146
            and tree["accepted_pairs"] == 311 and tree["new_module_count"] == 19
            and tree["new_endpoint_audit_count"] == 39 and tree["new_registry_roots"] == 4
            and tree["accepted_direct_dependencies"] == 13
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
    require(len(names) == len(set(names)) == 117 and total_bytes == 767146
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete117 publication differs")

def load_cohort_controls(work, accepted311):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original completion20 control size differs")
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    control_members = {pin["member"] for pin in COHORT["files"].values()
                       if pin["member"].startswith("published_controls/")}
    require(len(control_members) == 11
            and sum(member.startswith("published_controls/peer_review/") for member in control_members) == 0
            and sum(member.startswith("published_controls/preflight_history/") for member in control_members) == 0,
            "Original complete current/control/peer/preflight history differs")
    verify_prior311_intake(data, accepted311)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper = json_pin(HERE/CONFIG["supplemental_wrapper_review"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_wrapper_review"]]["sha256"])
    controls = data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == "p196-source-only-completion20-v1"
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 311 and manifest["accepted311_core_sha256"] == CORE311_SHA
            and manifest["new_module_count"] == len(targets) == 19
            and manifest["endpoint_audit_count"] == 39
            and manifest["total_module_count"] == 330
            and sum(len(r["endpoints"]) for r in targets) == 39
            and set(registry) == {COHORT["registry_key"]}, "Original completion20 source scope differs")
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    derived_roots = set(reg["modules"]) - {d for row in targets for d in row["imports"]}
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and len(derived_roots) == tree["new_registry_roots"] == 4
            and derived_roots == {
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixFirstLowCarryCases",
                "P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveExclusion",
                "P196.UniformCapLeftTailDynamics.RootEightFifthOneLowLate",
                "P196.UniformCapLeftTailDynamics.RootEightPhaseNineFiveZeroPins"},
            "Original completion20 registry differs")
    available = {r["module"] for r in accepted311}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                "Original completion20 names/import order differ")
        available.add(row["module"])
    require(plan["schema"] == "p196-exact311-completion20-plan/v1"
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE311_ADAPTER_SHA
            and plan["core311_sha256"] == CORE311_SHA
            and plan["reuse_cohort_binding_sha256"] == base311.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 19 and plan["new_endpoints"] == 39
            and plan["accepted"] == accepted311 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base311.GATE_SHA
            and plan["prior_artifact_id"] == base311.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base311.ARTIFACT_SHA
            and plan["completion19_original_bindings_sha256"] == base311.ORIGINAL_BINDINGS_SHA,
            "Original completion20 plan/tool/reuse binding differs")
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":311, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":19, "new_endpoints":39}, "Original target preparation differs")
    projected = [{**{k:row[k] for k in ["module","source_sha256","source_utf8_bytes","imports","endpoints"]},
                  "scope":row["provenance"]["scope"]} for row in targets]
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review["accepted311_core_sha256"] == CORE311_SHA
            and review["source_bindings"] == projected
            and review["original_completion19_bindings_sha256"] == base311.ORIGINAL_BINDINGS_SHA
            and review["accepted_context"] == manifest["accepted_context"]
            and review["accepted_context"]["accepted311_core_sha256"] == CORE311_SHA
            and review["accepted_context"]["completion19"]["original_gate_sha256"] == base311.GATE_SHA
            and review["accepted_context"]["completion19"]["original_run"] == base311.CONFIG["run"]
            and review["accepted_context"]["completion19"]["original_job"] == base311.CONFIG["job"]
            and review["accepted_context"]["completion19"]["original_artifact"] == base311.ARTIFACT_ID
            and review["accepted_context"]["completion19"]["new_original_passes"] == 13
            and review["accepted_context"]["completion19"]["new_original_endpoint_audits"] == 25
            and review["accepted_context"]["completion19"]["previous_accepted_count"] == 298
            and review["accepted_context"]["completion19"]["whole_original_gate_passed"] is False
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (311, 19, 39, 13)
            and review["p196_decided"] is False, "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted311}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 13,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    wp = wrapper["pins"]
    require(wrapper["status"] == "PASS_STATIC_CONTROL_LOCAL_DATA_AND_ACTUAL_IMMUTABLE_TREE_BINDING"
            and wrapper["candidate_commit"] == "42e7798bde0b7852ea0db2155545b9284b3e0d2a"
            and wp["controller_sha256"] == file_pin("original_controller.py")
            and wp["workflow_sha256"] == file_pin("original_workflow.yml")
            and wp["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and wp["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and wp["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and wp["accepted311_core_sha256"] == CORE311_SHA
            and wp["accepted311_adapter_sha256"] == BASE311_ADAPTER_SHA
            and wp["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (wrapper["scope"]["accepted_pairs"], wrapper["scope"]["new_modules"],
                 wrapper["scope"]["new_endpoint_audits"]) == (311, 19, 39)
            and controls["schema"] == "p196-exact311-completion20-controls/v1"
            and controls["blocking_hosted_static_validation"] is True
            and controls["hosted_static_validator_sha256"] == file_pin("original_hosted_validator.py")
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (311, 19, 39), "Original supplemental wrapper/control review differs")
    origin = json_pin(HERE/CONFIG["supplemental_origin"],
        CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"])
    require(origin["activation_commit"] == CONFIG["source_commit"]
            and origin["reviewed_candidate_commit"] == wrapper["candidate_commit"]
            and origin["not_original_artifact_members"] is True
            and len(CONFIG["supplemental_git_files"]) == 6,
            "Supplemental Git activation evidence origin differs")
    static = data["actual_hosted_static_validation.json"]
    require(static["schema"] == "p196-completion20-hosted-static-validation/v1"
            and static["status"] == "PASS_HOSTED_STATIC_SOURCE_CONTROL_AND_INTERFACE"
            and static["execution_kind"] == "HOSTED_PYTHON_STATIC_VALIDATION"
            and static["controller_sha256"] == file_pin("original_controller.py")
            and static["workflow_sha256"] == file_pin("original_workflow.yml")
            and static["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and static["validator_sha256"] == file_pin("original_hosted_validator.py")
            and (static["input_files"], static["source_files"], static["intake_files"],
                 static["accepted_pairs"], static["new_modules"], static["endpoints"],
                 static["accepted_direct_dependencies"]) == (238, 117, 114, 311, 19, 39, 13)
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
            and gate["accepted_object_pairs_unchanged"] == 311
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 10 and gate["endpoint_audits_checked"] == 20
            and gate["requested_endpoint_audits"] == 39
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 19 and gate["p196_decided"] is False,
            "Original terminal completion20 scope differs")
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted311}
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
            raise ValueError("Incomplete original target cannot enter exact321")
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 20,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted311 = base311.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted311)
    for row, record in zip(targets, gate["targets"]):
        history_helpers.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted311)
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
                "Accepted321 duplicate/order/path/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 321, "Accepted321 count differs")
    core = json_pin(HERE/"accepted321_core.json", CORE321_SHA)
    require(core["schema"] == "p196-accepted321-source-object-core/v1"
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 311 and core["previous_core_sha256"] == CORE311_SHA
            and core["individual_passes"] == 10 and core["individual_endpoint_audits"] == 20
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            "Exact321 core differs from original receipt-derived tuples")
    bindings = json_pin(HERE/"completion20_original_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings["accepted311_core_sha256"] == CORE311_SHA
            and bindings["accepted321_core_sha256"] == CORE321_SHA
            and bindings["hosted_static_validation_sha256"] == file_pin("actual_hosted_static_validation.json")
            and bindings["hosted_static_validation_log_sha256"] == file_pin("actual_hosted_static_validation.log")
            and bindings["published_source_file_count"] == 117 and bindings["published_peer_review_files"] == 0
            and [r["module"] for r in bindings["failed_modules"]] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 10, "Preserved accepted addition count differs")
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
                "Exact321 context must contain copied original bytes")
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                "Unaccepted completion20 target entered exact321")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, "Unexpected object in accepted321 context")

def evidence_pins():
    pins = {"prior311/"+rel:pin["sha256"] for rel, pin in CONFIG["prior311_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, "accepted321_core.json":CORE321_SHA,
        "completion20_original_bindings.json":ORIGINAL_BINDINGS_SHA,
        "intake_reuse321.py":sha(__file__)})
    pins.update({rel:pin["sha256"] for rel,pin in CONFIG["supplemental_git_files"].items()})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":311,
        "individual_passes":10, "individual_endpoint_audits":20,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":"p196-exact321-single-artifact-reuse-intake/v1",
        "status":"EXACT321_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), "prior311_original_cohort":base311.original_summary(),
        "reused_pair_count":321, "previously_accepted_pair_count":311,
        "individual_passes_reused":10, "individual_endpoint_audits_preserved":20,
        "original_failed_targets_preserved":4, "original_blocked_targets_preserved":5,
        "preserved_prior311_history_files":1350, "observed_core_sha256":CORE321_SHA,
        "preserved_current_source_files":117, "preserved_current_peer_review_files":0,
        "preserved_current_control_files":11, "preserved_preflight_history_files":0,
        "supplemental_git_activation_files":5,
        "supplemental_git_origin_sha256":CONFIG["supplemental_git_files"][CONFIG["supplemental_origin"]]["sha256"],
        "original_hosted_static_validation_sha256":file_pin("actual_hosted_static_validation.json"),
        "original_hosted_static_validation_log_sha256":file_pin("actual_hosted_static_validation.log"),
        "previous_core_sha256":CORE311_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, "base311_adapter_sha256":BASE311_ADAPTER_SHA,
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
            "Original completion20 artifact size/hash differs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted321_parser")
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
    atomic_json(work/"accepted321.json", rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/"accepted321.json")})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted321.json"), "exact_reused_pairs":321,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            "Accepted321 intake/control differs")
    rows = accepted_rows(work)
    require(json_pin(work/"accepted321.json", intake["accepted_manifest_sha256"]) == rows,
            "Accepted321 output manifest changed")
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted321_recheck_parser")
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help="Exact original completion20 terminal artifact")
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
