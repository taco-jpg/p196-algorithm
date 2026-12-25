#!/usr/bin/env python3
"""Reuse the exact284 original pairs from one terminal artifact; no proof command."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = 'a0cc6665dd6f54fd35322f8a09bd146cca824018b2a8d91de7f39cae85486317'
CORE284_SHA = '127a57a447e38dfe51aaec10e84a95d04e87ee7f5a56971742b3e72701187417'
BASE278_ADAPTER_SHA = '5c37a2ce2e4bd0a6dacc65d9d92f58de5184528a6568e5bac357e125a14c503c'
GATE_SHA = '59aa241d72e2ee4177a1fb261c48de396d037f732e5fd91dd1b290d3af6aab2d'
ARTIFACT_ID = 17798558060
ARTIFACT_BYTES = 129939336
ARTIFACT_SHA = '5e7e308ca0a613b94d9f22b6da7f5ad5b96ce3fab304d276aa014733d7b5303f'
PARSER_RELATIVE = 'prior278/prior270/prior255/lean_source.py'
BUILDER_RELATIVE = 'prior278/prior270/prior255/build.py'
ORIGINAL_BINDINGS_SHA = '603e472caee61f82d27a570aa93901473cf31f9db664b0ef629e54262b5816e7'

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["prior278_files"].items():
    bootstrap_pin(HERE/"prior278"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior278/intake_reuse278.py"
bootstrap_pin(_path, BASE278_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted284_base278", _path)
base278 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base278)
helpers, prior, original = base278.helpers, base278.prior, base278.original
sha, digest, require, pinned = base278.sha, base278.digest, base278.require, base278.pinned
put, atomic_json, timestamp = base278.put, base278.atomic_json, base278.timestamp
exact_zip_bytes, validate_imports = base278.exact_zip_bytes, base278.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base278.BUILD_SHA, base278.PARSER_SHA, base278.LIMITS
LEAN_SHA, CHECKER_SHA = base278.LEAN_SHA, base278.CHECKER_SHA
CORE278_SHA = base278.CORE278_SHA
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact284-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51660501871 and CONFIG["job"] == 159688278282
        and CONFIG["source_commit"] == "1e2e2dc7ea86f2c8f0063aa0396035c25b6b7e61"
        and CONFIG["core284_sha256"] == CORE284_SHA
        and CONFIG["core278_sha256"] == CORE278_SHA
        and CONFIG["prior278_adapter_sha256"] == BASE278_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior278_files"]) == 54
        and len(CONFIG["prior_history_members"]) == 453
        and COHORT["label"] == "completion10" and len(COHORT["files"]) == 84
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (10, 17, 6, 10, 2, 2)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact284 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/"prior_completion10"

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior278 history size differs")
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior278 history changed")

def verify_prior278_intake(data, rows):
    intake = data["intake.json"]
    expected = base278.intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items())
            and intake["accepted_manifest_sha256"] == file_pin("accepted278.json")
            and data["accepted278.json"] == rows,
            "Original278 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted278.json"), "exact_reused_pairs":278,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original278 reuse preparation differs")

def validate_source_tree(work, tree, plan):
    require(tree["schema"] == "p196-completion10-immutable-tree-binding-v1"
            and tree["status"] == "ALL64_EXACT_REMOTE_READBACKS_PASS"
            and tree["aggregate_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted278_core_sha256"] == CORE278_SHA
            and tree["source_commit"] == plan["source_commit"] == "4b3ed8991f1cbda25f7881ea7de063fa45e34595"
            and tree["actual_tree"] == plan["source_tree"] == "527d0ab5da186bf991d29502bbae9ad7ec339abb"
            and tree["sole_parent"] == "b2f59541604ce06bdd4694af0595c71566c05f77"
            and tree["frozen_file_count"] == len(tree["actual_tree_file_readbacks"]) == 64
            and tree["frozen_utf8_bytes"] == 455991
            and tree["accepted_pairs"] == 278 and tree["new_module_count"] == 10
            and tree["new_endpoint_audit_count"] == 17 and tree["new_registry_roots"] == 4
            and tree["accepted_direct_dependencies"] == 9
            and tree["commit_parent_and_tree_fetched_exactly"] is True
            and tree["branch_or_ref_updated"] is False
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
    require(len(names) == len(set(names)) == 64 and total_bytes == 455991
            and set(names) == {n for n in COHORT["files"] if n.startswith("source_publication/")},
            "Original complete64 publication differs")

def load_cohort_controls(work, accepted278):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original completion10 control size differs")
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    verify_prior278_intake(data, accepted278)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper, controls = data["original_wrapper_review.json"], data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == "p196-source-only-completion10-v1"
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 278 and manifest["accepted278_core_sha256"] == CORE278_SHA
            and manifest["new_module_count"] == len(targets) == 10
            and manifest["endpoint_audit_count"] == 17
            and manifest["total_module_count"] == 288
            and sum(len(r["endpoints"]) for r in targets) == 17
            and set(registry) == {COHORT["registry_key"]}, "Original completion10 source scope differs")
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and set(reg["roots"]) <= set(reg["modules"]), "Original completion10 registry differs")
    available = {r["module"] for r in accepted278}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                "Original completion10 names/import order differ")
        available.add(row["module"])
    require(plan["schema"] == "p196-exact278-completion10-plan/v1"
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE278_ADAPTER_SHA
            and plan["core278_sha256"] == CORE278_SHA
            and plan["reuse_cohort_binding_sha256"] == base278.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 10 and plan["new_endpoints"] == 17
            and plan["accepted"] == accepted278 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base278.GATE_SHA
            and plan["prior_artifact_id"] == base278.ARTIFACT_ID
            and plan["prior_artifact_sha256"] == base278.ARTIFACT_SHA
            and plan["completion12_original_bindings_sha256"] == base278.ORIGINAL_BINDINGS_SHA,
            "Original completion10 plan/tool/reuse binding differs")
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":278, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":10, "new_endpoints":17}, "Original target preparation differs")
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review["accepted278_core_sha256"] == CORE278_SHA
            and review["source_bindings"] == targets
            and review["accepted_context"]["original_gate_sha256"] == base278.GATE_SHA
            and review["accepted_context"]["original8_source_object_import_tuples_match"] is True
            and review["accepted_context"]["accepted278_imports_close"] is True
            and manifest["accepted_context"]["accepted278_core_sha256"] == CORE278_SHA
            and manifest["accepted_context"]["completion12"]["original_gate_sha256"] == base278.GATE_SHA
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (278, 10, 17, 9), "Original source-only review differs")
    validate_source_tree(work, tree, plan)
    by_name = {r["module"]:r for r in accepted278}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 9,
            "Original direct dependency list differs")
    for row in review["accepted_direct_dependencies"]:
        require({k:by_name[row["module"]][k] for k in FIELDS} == row,
                "Original reviewed direct dependency tuple differs")
    require(wrapper["status"] == "PASS_STATIC_CODE_SCOPE_AND_ACTUAL_TREE_ONLY"
            and wrapper["controller_sha256"] == file_pin("original_controller.py")
            and wrapper["workflow_sha256"] == file_pin("original_workflow.yml")
            and wrapper["control_manifest_sha256"] == file_pin("original_control_manifest.json")
            and wrapper["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and wrapper["source_review_sha256"] == file_pin("source_interface_review.json")
            and wrapper["accepted278_core_sha256"] == CORE278_SHA
            and controls["schema"] == "p196-exact278-completion10-controls/v1"
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (278, 10, 17), "Original wrapper/control review differs")
    require(gate["schema"] == "p196-new-cohort-independent-target-gate/v1"
            and gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == file_pin("plan.json")
            and gate["intake_receipt_sha256"] == file_pin("intake.json")
            and gate["prior_gate_receipt_sha256"] == plan["prior_gate_receipt_sha256"]
            and gate["accepted_object_pairs_unchanged"] == 278
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 6 and gate["endpoint_audits_checked"] == 10
            and gate["requested_endpoint_audits"] == 17
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 10 and gate["p196_decided"] is False,
            "Original terminal completion10 scope differs")
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted278}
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
            raise ValueError("Incomplete original target cannot enter exact284")
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 10,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted278 = base278.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted278)
    for row, record in zip(targets, gate["targets"]):
        base278.base270.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted278)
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
                "Accepted284 duplicate/order/path/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 284, "Accepted284 count differs")
    core = json_pin(HERE/"accepted284_core.json", CORE284_SHA)
    require(core["schema"] == "p196-accepted284-source-object-core/v1"
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 278 and core["previous_core_sha256"] == CORE278_SHA
            and core["individual_passes"] == 6 and core["individual_endpoint_audits"] == 10
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            "Exact284 core differs from original receipt-derived tuples")
    bindings = json_pin(HERE/"completion10_original_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings["accepted278_core_sha256"] == CORE278_SHA
            and bindings["accepted284_core_sha256"] == CORE284_SHA
            and [r["module"] for r in bindings["failed_modules"]] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 6, "Preserved accepted6 count differs")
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
                "Exact284 context must contain copied original bytes")
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                "Unaccepted completion10 target entered exact284")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, "Unexpected object in accepted284 context")

def evidence_pins():
    pins = {"prior278/"+rel:pin["sha256"] for rel, pin in CONFIG["prior278_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, "accepted284_core.json":CORE284_SHA,
        "completion10_original_bindings.json":ORIGINAL_BINDINGS_SHA,
        "intake_reuse284.py":sha(__file__)})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":278,
        "individual_passes":6, "individual_endpoint_audits":10,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":"p196-exact284-single-artifact-reuse-intake/v1",
        "status":"EXACT284_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), "prior278_original_cohort":base278.original_summary(),
        "reused_pair_count":284, "previously_accepted_pair_count":278,
        "individual_passes_reused":6, "individual_endpoint_audits_preserved":10,
        "original_failed_targets_preserved":2, "original_blocked_targets_preserved":2,
        "preserved_prior278_history_files":453, "observed_core_sha256":CORE284_SHA,
        "previous_core_sha256":CORE278_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, "base278_adapter_sha256":BASE278_ADAPTER_SHA,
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
            "Original completion10 artifact size/hash differs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted284_parser")
    root = work/"lean"
    root.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        base278.base270.validate_zip(archive)
        copy_prior_history(archive, work)
        base278.base270.copy_cohort_history(archive, work, COHORT)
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
    atomic_json(work/"accepted284.json", rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/"accepted284.json")})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted284.json"), "exact_reused_pairs":284,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            "Accepted284 intake/control differs")
    rows = accepted_rows(work)
    require(json_pin(work/"accepted284.json", intake["accepted_manifest_sha256"]) == rows,
            "Accepted284 output manifest changed")
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted284_recheck_parser")
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help="Exact original completion10 terminal artifact")
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
