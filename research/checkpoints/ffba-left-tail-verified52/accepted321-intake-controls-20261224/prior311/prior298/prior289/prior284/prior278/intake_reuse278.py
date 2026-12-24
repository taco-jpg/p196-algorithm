#!/usr/bin/env python3
"""Reuse the exact278 original pairs from one terminal artifact; no proof command."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
CONFIG_SHA = "da3ceb7ecfb87bb34b00b5701cc3e1e1627b18c84f2ff847dbc68c6380778c34"
CORE278_SHA = "5dc2cfc0c18d81afe8786cf9e05f586f31aa67061f9e600b054451c33899f246"
BASE270_ADAPTER_SHA = "70d6fa0e166e324c13b8ef84429f8ee8bfbd8b53fae706cf75a7b1ded01062b9"
GATE_SHA = "7a31ff2eccb79ddebcc73e748e33d97f1e2433275cebd479b4997ebbc8ebf32d"
ARTIFACT_ID = 17797076364
ARTIFACT_BYTES = 126447082
ARTIFACT_SHA = "9d43a496e471ee9a240041f3de2cad7d26856b31b002782e00ce4c28e66e049b"
PARSER_RELATIVE = "prior270/prior255/lean_source.py"
BUILDER_RELATIVE = "prior270/prior255/build.py"
ORIGINAL_BINDINGS_SHA = "81aa237f2a3aac585bcc1f8c35ecd2215808473b5b6f0e3fd9871044468957b6"

def bootstrap_pin(path, wanted, size=None):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != wanted or (size is not None and len(raw) != size):
        raise ValueError("Frozen control differs: "+str(path))
    return raw

CONFIG = json.loads(bootstrap_pin(HERE/"cohort_binding.json", CONFIG_SHA))
for _rel, _pin in CONFIG["prior270_files"].items():
    bootstrap_pin(HERE/"prior270"/_rel, _pin["sha256"], _pin["bytes"])
_path = HERE/"prior270/intake_reuse270.py"
bootstrap_pin(_path, BASE270_ADAPTER_SHA)
_spec = importlib.util.spec_from_file_location("p196_accepted278_base270", _path)
base270 = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(base270)
helpers, prior, original = base270.helpers, base270.prior, base270.original
sha, digest, require, pinned = base270.sha, base270.digest, base270.require, base270.pinned
put, atomic_json, timestamp = base270.put, base270.atomic_json, base270.timestamp
exact_zip_bytes, validate_imports = base270.exact_zip_bytes, base270.validate_imports
BUILD_SHA, PARSER_SHA, LIMITS = base270.BUILD_SHA, base270.PARSER_SHA, base270.LIMITS
LEAN_SHA, CHECKER_SHA = base270.LEAN_SHA, base270.CHECKER_SHA
CORE270_SHA = base270.CORE270_SHA
COHORT = CONFIG["cohort"]
FIELDS = ["module", "source_sha256", "object_sha256", "imports"]
require(CONFIG["schema"] == "p196-exact278-original-cohort-bindings/v1"
        and CONFIG["artifact"] == {"id":ARTIFACT_ID, "bytes":ARTIFACT_BYTES, "sha256":ARTIFACT_SHA}
        and CONFIG["run"] == 51655579941 and CONFIG["job"] == 159671996133
        and CONFIG["source_commit"] == "fe39bd10cd80d475190c0f8b5090a8ec4c1913a3"
        and CONFIG["core278_sha256"] == CORE278_SHA
        and CONFIG["core270_sha256"] == CORE270_SHA
        and CONFIG["prior270_adapter_sha256"] == BASE270_ADAPTER_SHA
        and CONFIG["preserved_original_bindings_sha256"] == ORIGINAL_BINDINGS_SHA
        and len(CONFIG["prior270_files"]) == 42
        and len(CONFIG["prior_history_members"]) == 375
        and COHORT["label"] == "completion12"
        and (COHORT["new_modules"], COHORT["new_endpoints"], len(COHORT["passed"]),
             COHORT["passed_endpoints"], len(COHORT["failed"]), len(COHORT["blocked"]))
            == (12, 24, 8, 17, 3, 1)
        and COHORT["files"]["gate_receipt.json"]["sha256"] == GATE_SHA,
        "Frozen single-artifact exact278 scope differs")

def json_pin(path, wanted):
    return json.loads(pinned(path, wanted))

def history(work):
    return work/"prior_completion12"

def file_pin(name):
    return COHORT["files"][name]["sha256"]

def copy_prior_history(archive, work):
    for relative, pin in CONFIG["prior_history_members"].items():
        raw = exact_zip_bytes(archive, relative, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original prior270 history size differs")
        put(work/relative, raw)

def verify_prior_history(work):
    for relative, pin in CONFIG["prior_history_members"].items():
        require(len(pinned(work/relative, pin["sha256"])) == pin["bytes"],
                "Preserved prior270 history changed")

def verify_prior270_intake(data, rows):
    intake = data["intake.json"]
    require(intake["schema"] == "p196-exact270-two-artifact-reuse-intake/v1"
            and intake["status"] == "EXACT270_REUSED_ZERO_PROOF_EXECUTION"
            and intake["original_cohorts"] == base270.original_summaries()
            and intake["shared_accepted_pair_count"] == 255
            and intake["completion16_accepted_additions"] == 13
            and intake["coupling3_accepted_additions"] == 2
            and intake["individual_passes_reused"] == 15
            and intake["individual_endpoint_audits_preserved"] == 34
            and intake["original_failed_targets_preserved"] == 3
            and intake["original_blocked_targets_preserved"] == 1
            and intake["controller_sha256"] == BASE270_ADAPTER_SHA
            and intake["cohort_bindings_sha256"] == base270.CONFIG_SHA
            and intake["base255_adapter_sha256"] == base270.BASE_ADAPTER_SHA
            and intake["observed_core_sha256"] == CORE270_SHA
            and intake["preserved268_core_sha256"] == base270.CORE268_SHA
            and intake["shared255_core_sha256"] == base270.base255.CORE255_SHA
            and intake["trusted_build_sha256"] == BUILD_SHA and intake["parser_sha256"] == PARSER_SHA
            and intake["limits"] == LIMITS
            and intake["lean_sha256"] == LEAN_SHA and intake["checker_sha256"] == CHECKER_SHA
            and intake["reused_pair_count"] == 270 and intake["target_cohort"] is None
            and intake["unknown75487"] == "HISTORICAL_UNKNOWN_NOT_RESUMED"
            and intake["new_mathematical_credit"] is False
            and all(intake[k] == 0 for k in ["accepted_source_compilations", "accepted_object_replays",
                "new_source_compilations", "new_object_replays", "endpoint_audits_executed"])
            and intake["accepted_manifest_sha256"] == file_pin("accepted270.json")
            and data["accepted270.json"] == rows,
            "Original270 intake/receipt-derived manifest differs")
    require(data["reuse_prepare_status.json"] == {
        "status":"PREPARED_NO_PROOF_EXECUTION", "intake_receipt_sha256":file_pin("intake.json"),
        "accepted_manifest_sha256":file_pin("accepted270.json"), "exact_reused_pairs":270,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None}, "Original270 reuse preparation differs")

def load_cohort_controls(work, accepted270):
    data = {}
    for name, pin in COHORT["files"].items():
        raw = pinned(history(work)/name, pin["sha256"])
        require(len(raw) == pin["bytes"], "Original completion12 control size differs")
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    verify_prior270_intake(data, accepted270)
    plan, gate = data["plan.json"], data["gate_receipt.json"]
    manifest, registry = data["target_manifest.json"], data["registry.json"]
    review, tree = data["source_interface_review.json"], data["source_tree_binding.json"]
    wrapper, controls = data["original_wrapper_review.json"], data["original_control_manifest.json"]
    targets = manifest["targets"]
    require(manifest["schema"] == "p196-source-only-completion12-v1"
            and manifest["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and manifest["accepted_count"] == 270 and manifest["accepted270_core_sha256"] == CORE270_SHA
            and manifest["new_module_count"] == len(targets) == 12
            and manifest["endpoint_audit_count"] == 24
            and manifest["total_module_count"] == 282
            and sum(len(r["endpoints"]) for r in targets) == 24
            and set(registry) == {COHORT["registry_key"]}, "Original completion12 source scope differs")
    reg = registry[COHORT["registry_key"]]
    endpoints = [e for row in targets for e in row["endpoints"]]
    require(reg["modules"] == [r["module"] for r in targets]
            and reg["endpoints"] == endpoints and len(set(endpoints)) == len(endpoints)
            and reg["endpoint_modules"] == {e:r["module"] for r in targets for e in r["endpoints"]}
            and set(reg["roots"]) <= set(reg["modules"]), "Original completion12 registry differs")
    available = {r["module"] for r in accepted270}
    for row in targets:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in available
                and row["target_source_path"] == row["module"].replace(".", "/")+".lean"
                and all(not d.startswith("P196.") or d in available for d in row["imports"]),
                "Original completion12 names/import order differ")
        available.add(row["module"])
    require(plan["schema"] == "p196-exact270-completion12-plan/v1"
            and plan["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and plan["controller_sha256"] == file_pin("original_controller.py")
            and plan["intake_adapter_sha256"] == BASE270_ADAPTER_SHA
            and plan["core270_sha256"] == CORE270_SHA
            and plan["reuse_cohort_bindings_sha256"] == base270.CONFIG_SHA
            and plan["intake_review_sha256"] == file_pin("intake_independent_review.json")
            and plan["source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and plan["source_tree_binding_sha256"] == file_pin("source_tree_binding.json")
            and plan["target_manifest_sha256"] == file_pin("target_manifest.json")
            and plan["registry_sha256"] == file_pin("registry.json")
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 12 and plan["new_endpoints"] == 24
            and plan["accepted"] == accepted270 and plan["new_targets"] == targets
            and plan["intake_receipt_sha256"] == file_pin("intake.json")
            and plan["prior_gate_receipt_sha256"] == base270.COHORTS[1]["files"]["gate_receipt.json"]["sha256"]
            and plan["prior_completion16_gate_receipt_sha256"] == base270.COHORTS[0]["files"]["gate_receipt.json"]["sha256"],
            "Original completion12 plan/tool/reuse binding differs")
    require(data["prepare_status.json"] == {"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":file_pin("plan.json"), "intake_receipt_sha256":file_pin("intake.json"),
        "exact_reused_pairs":270, "accepted_to_compile":0, "accepted_replays":0,
        "new_modules":12, "new_endpoints":24}, "Original target preparation differs")
    require(review["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and review["manifest_sha256"] == file_pin("target_manifest.json")
            and review["registry_sha256"] == file_pin("registry.json")
            and review["accepted270_core_sha256"] == CORE270_SHA
            and review["source_bindings"] == targets
            and (review["scope"]["accepted_pairs"], review["scope"]["new_modules"],
                 review["scope"]["new_endpoint_audits"], review["scope"]["accepted_direct_dependencies"])
                == (270, 12, 24, 13), "Original source-only review differs")
    require(tree["status"] == "PASS_IMMUTABLE_TREE_BINDING_SOURCE_ONLY"
            and tree["local_source_interface_review_sha256"] == file_pin("source_interface_review.json")
            and tree["manifest_sha256"] == file_pin("target_manifest.json")
            and tree["registry_sha256"] == file_pin("registry.json")
            and tree["accepted270_core_sha256"] == CORE270_SHA
            and tree["commit"] == plan["source_commit"] == "3f6d89f06acd2cc1c286a4f903fbec5f5abb586d"
            and tree["tree"] == plan["source_tree"] == "341cc233be965bac4dbd4869a24048dac528c8e6"
            and tree["scope"]["published_files"] == 49
            and all(tree["checks"].values()), "Original immutable source-tree binding differs")
    by_name = {r["module"]:r for r in accepted270}
    require(review["accepted_direct_dependencies"] == manifest["accepted_direct_dependencies"]
            and len(review["accepted_direct_dependencies"]) == 13,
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
            and wrapper["accepted270_core_sha256"] == CORE270_SHA
            and controls["schema"] == "p196-exact270-completion12-controls/v1"
            and (controls["accepted_pairs"], controls["new_modules"], controls["new_endpoint_audits"])
                == (270, 12, 24), "Original wrapper/control review differs")
    require(gate["schema"] == "p196-new-cohort-independent-target-gate/v1"
            and gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == file_pin("plan.json")
            and gate["intake_receipt_sha256"] == file_pin("intake.json")
            and gate["prior_gate_receipt_sha256"] == plan["prior_gate_receipt_sha256"]
            and gate["accepted_object_pairs_unchanged"] == 270
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 8 and gate["endpoint_audits_checked"] == 17
            and gate["requested_endpoint_audits"] == 24
            and gate["requested_new_modules"] == [r["module"] for r in targets]
            and len(gate["targets"]) == 12 and gate["p196_decided"] is False,
            "Original terminal completion12 scope differs")
    passed, failed, blocked = [], [], []
    available = {r["module"] for r in accepted270}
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
            raise ValueError("Incomplete original target cannot enter exact278")
    require([r["module"] for r, _ in passed] == COHORT["passed"]
            and failed == gate["failed_modules"] == COHORT["failed"]
            and blocked == gate["blocked_modules"] == COHORT["blocked"]
            and sum(len(r["endpoints"]) for r, _ in passed) == 17,
            "Original terminal partition differs")
    return targets, gate, passed

def accepted_rows(work):
    verify_prior_history(work)
    accepted270 = base270.accepted_rows(work)
    targets, gate, passed = load_cohort_controls(work, accepted270)
    for row, record in zip(targets, gate["targets"]):
        base270.validate_record(work, COHORT, row, record)
    rows = copy.deepcopy(accepted270)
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
                "Accepted278 duplicate/order/path/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 278, "Accepted278 count differs")
    core = json_pin(HERE/"accepted278_core.json", CORE278_SHA)
    require(core["schema"] == "p196-accepted278-source-object-core/v1"
            and core["original_artifact"] == ARTIFACT_ID
            and core["original_artifact_sha256"] == ARTIFACT_SHA
            and core["original_gate_receipt_sha256"] == GATE_SHA
            and core["previous_accepted_count"] == 270 and core["previous_core_sha256"] == CORE270_SHA
            and core["individual_passes"] == 8 and core["individual_endpoint_audits"] == 17
            and core["whole_original_gate_passed"] is False
            and core["pairs"] == [{k:r[k] for k in FIELDS} for r in rows],
            "Exact278 core differs from original receipt-derived tuples")
    bindings = json_pin(HERE/"completion12_original_bindings.json", ORIGINAL_BINDINGS_SHA)
    require(bindings["artifact_id"] == ARTIFACT_ID and bindings["artifact_sha256"] == ARTIFACT_SHA
            and bindings["gate_sha256"] == GATE_SHA
            and bindings["accepted270_core_sha256"] == CORE270_SHA
            and bindings["accepted278_core_sha256"] == CORE278_SHA
            and [r["module"] for r in bindings["failed_modules"]] == COHORT["failed"]
            and bindings["blocked_modules"] == COHORT["blocked"],
            "Original preservation binding differs")
    for bound, (row, record) in zip(bindings["accepted_new_modules"], passed):
        require(all(bound[k] == row[k] for k in ["module", "source_sha256", "source_utf8_bytes", "imports", "endpoints"])
                and bound["object_sha256"] == record["object_sha256"]
                and bound["receipt_sha256"] == record["builder_receipt_sha256"]
                and bound["imported_audit_log_sha256"] == record["imported_endpoint_audit"]["log_sha256"],
                "Preserved new acceptance tuple differs")
    require(len(bindings["accepted_new_modules"]) == 8, "Preserved accepted8 count differs")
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
                "Exact278 context must contain copied original bytes")
        raw = pinned(source_path, row["source_sha256"])
        validate_imports(parser, raw, row["imports"])
        pinned(object_path, row["object_sha256"])
    for name in COHORT["failed"]+COHORT["blocked"]:
        require(name not in names and not (root/(name.replace(".", "/")+".olean")).exists(),
                "Unaccepted completion12 target entered exact278")
    require({p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
            == {r["object_relative"] for r in rows}, "Unexpected object in accepted278 context")

def evidence_pins():
    pins = {"prior270/"+rel:pin["sha256"] for rel, pin in CONFIG["prior270_files"].items()}
    pins.update({"cohort_binding.json":CONFIG_SHA, "accepted278_core.json":CORE278_SHA,
        "completion12_original_bindings.json":ORIGINAL_BINDINGS_SHA,
        "intake_reuse278.py":sha(__file__)})
    return pins

def original_summary():
    return {"run":CONFIG["run"], "job":CONFIG["job"], "source_commit":CONFIG["source_commit"],
        "artifact":CONFIG["artifact"], "plan_sha256":file_pin("plan.json"),
        "intake_sha256":file_pin("intake.json"), "gate_receipt_sha256":GATE_SHA,
        "whole_original_gate_passed":False, "original_accepted_pairs":270,
        "individual_passes":8, "individual_endpoint_audits":17,
        "failed_modules":COHORT["failed"], "blocked_modules":COHORT["blocked"]}

def intake_fields():
    return {"schema":"p196-exact278-single-artifact-reuse-intake/v1",
        "status":"EXACT278_REUSED_ZERO_PROOF_EXECUTION",
        "artifact_id":ARTIFACT_ID, "artifact_sha256":ARTIFACT_SHA, "artifact_bytes":ARTIFACT_BYTES,
        "prior_plan_sha256":file_pin("plan.json"), "prior_intake_sha256":file_pin("intake.json"),
        "prior_gate_receipt_sha256":GATE_SHA, "prior_whole_gate_passed":False,
        "original_cohort":original_summary(), "prior270_original_cohorts":base270.original_summaries(),
        "reused_pair_count":278, "previously_accepted_pair_count":270,
        "individual_passes_reused":8, "individual_endpoint_audits_preserved":17,
        "original_failed_targets_preserved":3, "original_blocked_targets_preserved":1,
        "preserved_prior270_history_files":375, "observed_core_sha256":CORE278_SHA,
        "previous_core_sha256":CORE270_SHA, "controller_sha256":sha(__file__),
        "cohort_binding_sha256":CONFIG_SHA, "base270_adapter_sha256":BASE270_ADAPTER_SHA,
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
            "Original completion12 artifact size/hash differs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work/"prepare_status.json", {"status":"INCOMPLETE", "proof_execution":False})
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted278_parser")
    root = work/"lean"
    root.mkdir()
    with zipfile.ZipFile(archive_path) as archive:
        base270.validate_zip(archive)
        copy_prior_history(archive, work)
        base270.copy_cohort_history(archive, work, COHORT)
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
    atomic_json(work/"accepted278.json", rows)
    intake = intake_fields()
    intake.update({"created_utc":timestamp(), "accepted_manifest_sha256":sha(work/"accepted278.json")})
    atomic_json(work/"intake.json", intake)
    atomic_json(work/"prepare_status.json", {"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted278.json"), "exact_reused_pairs":278,
        "source_compilations":0, "object_replays":0, "endpoint_audits_executed":0,
        "new_target_cohort":None})
    print((work/"prepare_status.json").read_text(), end="")

def read_intake(work, intake_sha256):
    work = Path(work).resolve()
    intake = json_pin(work/"intake.json", intake_sha256)
    expected = intake_fields()
    require(set(intake) == set(expected) | {"created_utc", "accepted_manifest_sha256"}
            and all(intake[k] == value for k, value in expected.items()),
            "Accepted278 intake/control differs")
    rows = accepted_rows(work)
    require(json_pin(work/"accepted278.json", intake["accepted_manifest_sha256"]) == rows,
            "Accepted278 output manifest changed")
    pinned(work/"trusted_build.py", BUILD_SHA)
    for relative, wanted in evidence_pins().items():
        pinned(work/"evidence"/relative, wanted)
    parser = prior.load_python(HERE/PARSER_RELATIVE, PARSER_SHA, "p196_accepted278_recheck_parser")
    check_context(work/"lean", rows, parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, help="Exact original completion12 terminal artifact")
    parser.add_argument("--work", required=True, help="Fresh output directory")
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
