#!/usr/bin/env python3
"""Recover exact255 accepted pairs and original evidence; no proof command exists."""
import argparse
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
PRIOR_RUNNER_SHA = "9a0b81ea2bf59f4b9aa36a7792427d058e6455fe0751ad5d197e3b52298917ac"
ARTIFACT_ID = 17792915569
ARTIFACT_SHA = "1332b6d10116870aed0956a1807f9b6c0bed61e7fca88688f9e667a7ad93baf3"
ARTIFACT_BYTES = 112376781
PLAN_SHA = "de1c8620200305bf52b96b3f117b13073c3d607601c6b5409a50da1f292a6a93"
INTAKE_SHA = "01d0a76c49e1590263482d056fb3785ee1572ca66c6ce5793c8455757c58f40c"
GATE_SHA = "f3a7e8a6bd62c4c119072cdccd33eb9844b5bce8de8b1aea900f86a2e01c3d24"
PREPARE_SHA = "4357122348d57f561f67b9d6d4cedc38752919426e838ab801eb57071595bb2d"
CORE255_SHA = "e23d0ddfa22939f76b47dfca3192bc2d0e9e733742abe20bf0236311d2308606"
WORKFLOW_SHA = "48288d2f1e35a85e85444f30807ca6a59e5a83345f989f367bc0afedb987c356"
PREFIX = "P196.UniformCapLeftTailDynamics."
EXPECTED_PASSED = [PREFIX+x for x in [
    "RootEightPhaseFourSeven", "RootEightFifthOnePhaseFourRestriction",
    "RootEightPhaseFourSixArithmeticLateCases", "RootEightPhaseFourSixArithmeticFrontCases",
    "RootEightPhaseFourSixArithmetic", "RootEightPhaseFourSixFront", "PhaseThreeTwelveFifth"]]
EXPECTED_FAILED = [PREFIX+x for x in [
    "RootEightFifthTwoOpening", "RootEightFifthSixHighZeroArithmetic", "RootEightPhaseNineLate"]]
EXPECTED_BLOCKED = [PREFIX+x for x in [
    "RootEightFifthTwoIntersection", "RootEightFifthTwoSixthExclusion",
    "RootEightFifthSixHighZeroOpening", "RootEightFifthSixSixthDomain",
    "RootEightPhaseFourSixFifthDomain", "RootEightPhaseThreeTwelveFifthDomain"]]

def load_prior():
    path = HERE/"repaired16_runner.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != PRIOR_RUNNER_SHA:
        raise ValueError("Exact prior controller differs")
    spec = importlib.util.spec_from_file_location("p196_accepted255_prior16",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

prior = load_prior()
helpers = prior.helpers
sha,digest,require,pinned = prior.sha,prior.digest,prior.require,prior.pinned
put,atomic_json,timestamp = prior.put,prior.atomic_json,prior.timestamp
exact_zip_bytes = prior.exact_zip_bytes
validate_imports = prior.validate_imports
parse_axioms,ALLOWED_AXIOMS = prior.parse_axioms,prior.ALLOWED_AXIOMS
LEAN_SHA,CHECKER_SHA = prior.LEAN_SHA,prior.CHECKER_SHA
CURRENT_FILES = {
    "plan.json":("plan.json",PLAN_SHA),
    "prepare_status.json":("prepare_status.json",PREPARE_SHA),
    "intake.json":("intake.json",INTAKE_SHA),
    "gate_receipt.json":("new_target_gate/receipt.json",GATE_SHA),
    "target_manifest.json":("evidence/target_manifest.json",prior.MANIFEST_SHA),
    "registry.json":("evidence/registry.json",prior.REGISTRY_SHA),
    "accepted248_core.json":("evidence/accepted248_core.json",prior.CORE_SHA),
    "original_controller.py":("published_controls/repaired16_runner.py",PRIOR_RUNNER_SHA),
    "original_workflow.yml":("published_controls/workflow.yml.txt",WORKFLOW_SHA)
}

def copy248_history(archive,work):
    prior.copy_retained235_history(archive,work)
    for name,(_,wanted) in prior.CURRENT_FILES.items():
        put(work/"prior_new25"/name,
            exact_zip_bytes(archive,"prior_new25/"+name,wanted))
    plan = json.loads(pinned(work/"prior_new25/plan.json",prior.PRIOR_PLAN_SHA))
    gate = json.loads(pinned(work/"prior_new25/gate_receipt.json",prior.PRIOR_GATE_SHA))
    require(len(plan["new_targets"]) == len(gate["targets"]) == 25,
            "Preserved original25 record count differs")
    for row,record in zip(plan["new_targets"],gate["targets"]):
        require(record["module"] == row["module"],"Preserved original25 order differs")
        if "builder_receipt" not in record:
            require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                    "Preserved original25 record is incomplete")
            continue
        rel = "prior_new25/records/"+row["module"].replace(".","_")
        directory = work/rel
        raw = exact_zip_bytes(archive,rel+"/receipt.json",record["builder_receipt_sha256"])
        put(directory/"receipt.json",raw)
        built = json.loads(raw)
        put(directory/"source.lean",
            exact_zip_bytes(archive,rel+"/source.lean",row["source_sha256"]))
        for step in built["steps"]:
            put(directory/(step["name"]+".log"),
                exact_zip_bytes(archive,rel+"/"+step["name"]+".log",step["log_sha256"]))
        if record["status"] == "PASSED":
            audit = record["imported_endpoint_audit"]
            expected = ("import "+row["module"]+"\n"+
                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            put(directory/"imported_audit.lean",
                exact_zip_bytes(archive,rel+"/imported_audit.lean",digest(expected)))
            put(directory/"imported_audit.log",
                exact_zip_bytes(archive,rel+"/imported_audit.log",audit["log_sha256"]))
    return prior.accepted_rows(work)

def copy16_history(archive,work):
    for name,(member,wanted) in CURRENT_FILES.items():
        put(work/"prior_repaired16"/name,exact_zip_bytes(archive,member,wanted))
    plan = json.loads(pinned(work/"prior_repaired16/plan.json",PLAN_SHA))
    gate = json.loads(pinned(work/"prior_repaired16/gate_receipt.json",GATE_SHA))
    require(len(plan["new_targets"]) == len(gate["targets"]) == 16,
            "Repaired16 record count differs")
    for row,record in zip(plan["new_targets"],gate["targets"]):
        require(record["module"] == row["module"],"Repaired16 order differs")
        directory = work/"prior_repaired16/records"/row["module"].replace(".","_")
        source_member = "lean/"+row["target_source_path"]
        source = exact_zip_bytes(archive,source_member,row["source_sha256"])
        require(len(source) == row["source_utf8_bytes"],"Original16 source size differs")
        put(directory/"source.lean",source)
        if "builder_receipt" not in record:
            require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                    "Repaired16 attempted target lacks its receipt")
            continue
        member = "lean/"+helpers.relative_to_prior(record["builder_receipt"],plan["root"])
        raw = exact_zip_bytes(archive,member,record["builder_receipt_sha256"])
        put(directory/"receipt.json",raw)
        built = json.loads(raw)
        snapshot_member = "lean/"+helpers.relative_to_prior(built["source_snapshot"],plan["root"])
        require(exact_zip_bytes(archive,snapshot_member,row["source_sha256"]) == source,
                "Original16 source snapshot differs")
        for step in built["steps"]:
            member = "lean/"+helpers.relative_to_prior(step["log"],plan["root"])
            put(directory/(step["name"]+".log"),exact_zip_bytes(archive,member,step["log_sha256"]))
        if record["status"] == "PASSED":
            audit = record["imported_endpoint_audit"]
            expected = ("import "+row["module"]+"\n"+
                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            member = helpers.relative_to_prior(audit["command"][-1],plan["work"])
            put(directory/"imported_audit.lean",exact_zip_bytes(archive,member,digest(expected)))
            member = helpers.relative_to_prior(audit["log"],plan["work"])
            put(directory/"imported_audit.log",exact_zip_bytes(archive,member,audit["log_sha256"]))
        elif record.get("quarantined_object"):
            quarantined = record["quarantined_object"]
            member = helpers.relative_to_prior(quarantined["path"],plan["work"])
            put(directory/"failed_object_NOT_ACCEPTED.olean",
                exact_zip_bytes(archive,member,quarantined["sha256"]))

def load16_controls(work,accepted248):
    data = {name:json.loads(pinned(work/"prior_repaired16"/name,wanted))
            for name,(_,wanted) in CURRENT_FILES.items() if name.endswith(".json")}
    plan,intake,gate = data["plan.json"],data["intake.json"],data["gate_receipt.json"]
    target,registry = data["target_manifest.json"],data["registry.json"]
    expected = prior.target_rows(target,registry,accepted248)
    require(plan["schema"] == "p196-exact248-repaired16-plan/v1"
            and plan["controller_sha256"] == PRIOR_RUNNER_SHA
            and plan["helper_sha256"] == prior.HELPER_SHA
            and plan["prior_plan_sha256"] == prior.PRIOR_PLAN_SHA
            and plan["prior_gate_receipt_sha256"] == prior.PRIOR_GATE_SHA
            and plan["observed_core_sha256"] == prior.CORE_SHA
            and plan["target_manifest_sha256"] == prior.MANIFEST_SHA
            and plan["registry_sha256"] == prior.REGISTRY_SHA
            and plan["trusted_build_sha256"] == prior.BUILD_SHA
            and plan["limits"] == prior.LIMITS
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == 16 and plan["new_endpoints"] == 26
            and plan["accepted"] == accepted248 and plan["new_targets"] == expected
            and plan["intake_receipt_sha256"] == INTAKE_SHA,
            "Original16 plan/control binding differs")
    core248 = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]}
               for r in accepted248]
    require(intake["status"] == "EXACT248_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["prior_plan_sha256"] == prior.PRIOR_PLAN_SHA
            and intake["prior_gate_receipt_sha256"] == prior.PRIOR_GATE_SHA
            and intake["prior_intake_sha256"] == prior.PRIOR_INTAKE_SHA
            and intake["artifact_sha256"] == prior.ARTIFACT_SHA
            and intake["artifact_bytes"] == prior.ARTIFACT_BYTES
            and intake["accepted_source_compilations"] == intake["accepted_object_replays"] == 0
            and intake["new_mathematical_credit"] is False
            and intake["reused_pair_count"] == 248
            and intake["previously_accepted_pair_count"] == 235
            and intake["individual_passes_reused"] == 13
            and intake["individual_imported_endpoint_audits_preserved"] == 22
            and intake["original_failed_targets_preserved"] == 4
            and intake["original_blocked_targets_preserved"] == 8
            and intake["native_json_bytes_reproduced"] is False
            and intake["native_manifest_reference_sha256"] == prior.NATIVE_MANIFEST_REF
            and intake["native_audit_reference_sha256"] == prior.NATIVE_AUDIT_REF
            and intake["observed_core_sha256"] == prior.CORE_SHA
            and intake["pairs"] == core248,
            "Original248 intake differs")
    prepare = data["prepare_status.json"]
    require(prepare["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and prepare["plan_sha256"] == PLAN_SHA
            and prepare["intake_receipt_sha256"] == INTAKE_SHA
            and prepare["exact_reused_pairs"] == 248
            and prepare["accepted_to_compile"] == prepare["accepted_replays"] == 0
            and prepare["new_modules"] == 16 and prepare["new_endpoints"] == 26,
            "Original16 preparation differs")
    require(gate["schema"] == "p196-new-cohort-independent-target-gate/v1"
            and gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == PLAN_SHA
            and gate["intake_receipt_sha256"] == INTAKE_SHA
            and gate["prior_gate_receipt_sha256"] == prior.PRIOR_GATE_SHA
            and gate["accepted_object_pairs_unchanged"] == 248
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 7 and gate["endpoint_audits_checked"] == 10
            and gate["requested_endpoint_audits"] == 26
            and gate["requested_new_modules"] == [r["module"] for r in expected]
            and len(gate["targets"]) == 16 and gate["p196_decided"] is False,
            "Original16 terminal scope differs")
    passed,failed,blocked = [],[],[]
    available = {r["module"] for r in accepted248}
    for row,record in zip(expected,gate["targets"]):
        require(all(record[k] == row[k] for k in ["module","source_sha256","endpoints"]),
                "Original16 target binding differs")
        missing = [d for d in row["imports"] if d.startswith("P196.") and d not in available]
        if record["status"] == "PASSED":
            require(not missing,"Original pass lacks an accepted dependency")
            passed.append((row,record))
            available.add(row["module"])
        elif record["status"] == "FAILED_NOT_ACCEPTED":
            require(not missing,"Original failure should have been blocked")
            failed.append(row["module"])
        elif record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
            require(missing and record["missing_imports"] == missing,
                    "Original blocked import list differs")
            blocked.append(row["module"])
        else:
            raise ValueError("Original16 terminal target is incomplete")
    require([r["module"] for r,_ in passed] == EXPECTED_PASSED
            and failed == gate["failed_modules"] == EXPECTED_FAILED
            and blocked == gate["blocked_modules"] == EXPECTED_BLOCKED
            and sum(len(r["endpoints"]) for r,_ in passed) == 10,
            "Original16 independent acceptance partition differs")
    return plan,expected,passed,gate

def validate_repaired16_pass(work,row,record):
    directory = work/"prior_repaired16"/"records"/row["module"].replace(".","_")
    built = json.loads(pinned(directory/"receipt.json",record["builder_receipt_sha256"]))
    require(built["module"] == row["module"] and built["passed"] is True
            and built["source_unchanged"] is True and built["axiom_audit_passed"] is True
            and built["source_sha256"] == row["source_sha256"]
            and built["olean_sha256"] == record["object_sha256"]
            and built["lean_sha256"] == LEAN_SHA and built["checker_sha256"] == CHECKER_SHA
            and set(built["axioms"]) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in built["axioms"].values()),
            "Original accepted7 build/replay receipt differs")
    require([s["name"] for s in built["steps"]] == ["compile","official_kernel_replay"]
            and all(s["exit_code"] == 0 for s in built["steps"]),
            "Original accepted7 compile/replay is incomplete")
    pinned(directory/"source.lean",row["source_sha256"])
    for step in built["steps"]:
        pinned(directory/(step["name"]+".log"),step["log_sha256"])
    require(parse_axioms((directory/"compile.log").read_text(encoding="utf-8")) == built["axioms"],
            "Original accepted7 compile audit/log differs")
    audit = record["imported_endpoint_audit"]
    expected = ("import "+row["module"]+"\n"+
        "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
    pinned(directory/"imported_audit.lean",digest(expected))
    observed = parse_axioms(pinned(directory/"imported_audit.log",audit["log_sha256"]).decode())
    require(audit["exit_code"] == 0 and audit["error_class"] is None
            and observed == record["imported_endpoint_axioms"]
            and set(observed) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in observed.values()),
            "Original accepted7 imported endpoint audit differs")


def accepted_rows(work):
    accepted248 = prior.accepted_rows(work)
    _,targets,passed,gate = load16_controls(work,accepted248)
    rows = copy.deepcopy(accepted248)
    for row,record in passed:
        validate_repaired16_pass(work,row,record)
        name = row["module"]
        rows.append({"module":name,"source_sha256":row["source_sha256"],
            "object_sha256":record["object_sha256"],"imports":row["imports"],
            "source_relative":name.replace(".","/")+".lean",
            "object_relative":name.replace(".","/")+".olean",
            "endpoints":row["endpoints"],
            "acceptance_receipt_sha256":record["builder_receipt_sha256"],
            "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"],
            "prior_gate_receipt_sha256":GATE_SHA,
            "recovery_action":"EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"})
    for row,record in zip(targets,gate["targets"]):
        directory = work/"prior_repaired16/records"/row["module"].replace(".","_")
        pinned(directory/"source.lean",row["source_sha256"])
        if record["status"] != "FAILED_NOT_ACCEPTED":
            continue
        built = json.loads(pinned(directory/"receipt.json",record["builder_receipt_sha256"]))
        require(built["module"] == row["module"] and built["passed"] is False
                and built["source_unchanged"] is True
                and built["source_sha256"] == row["source_sha256"]
                and built["lean_sha256"] == LEAN_SHA and built["checker_sha256"] == CHECKER_SHA,
                "Original failed16 receipt differs")
        for step in built["steps"]:
            pinned(directory/(step["name"]+".log"),step["log_sha256"])
    seen = set()
    for row in rows:
        require(prior.original.MODULE_RE.fullmatch(row["module"])
                and row["module"] not in seen
                and all(not d.startswith("P196.") or d in seen for d in row["imports"]),
                "Accepted255 duplicate/order/import mismatch")
        seen.add(row["module"])
    require(len(rows) == len(seen) == 255,"Accepted255 count differs")
    core = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]} for r in rows]
    observed = json.loads(pinned(HERE/"accepted255_core.json",CORE255_SHA))
    require(observed["schema"] == "p196-accepted255-source-object-core/v1"
            and observed["original_artifact"] == {"id":ARTIFACT_ID,"bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA}
            and observed["original_gate_receipt_sha256"] == GATE_SHA
            and observed["previous_accepted_count"] == 248
            and observed["individual_passes"] == 7 and observed["individual_endpoint_audits"] == 10
            and observed["whole_original_gate_passed"] is False
            and observed["pairs"] == core,"Derived255 core differs from original receipts")
    return rows

def check_context(root,rows,parser):
    names = {r["module"] for r in rows}
    for row in rows:
        raw = pinned(root/row["source_relative"],row["source_sha256"])
        validate_imports(parser,raw,row["imports"])
        pinned(root/row["object_relative"],row["object_sha256"])
    for name in EXPECTED_FAILED+EXPECTED_BLOCKED:
        require(name not in names and not (root/(name.replace(".","/")+".olean")).exists(),
                "An unaccepted object entered the accepted255 context")
    actual_objects = {p.relative_to(root).as_posix() for p in root.rglob("*.olean")}
    require(actual_objects == {r["object_relative"] for r in rows},
            "Unexpected accepted-context object")

def prepare(args):
    work = Path(args.work).resolve()
    archive_path = Path(args.artifact).resolve()
    require(work != HERE and work not in HERE.parents and HERE not in work.parents,
            "Fresh work overlaps frozen controls")
    require(work != archive_path and work not in archive_path.parents,
            "Fresh work overlaps the original artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            "Original repaired16 artifact differs")
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE","proof_execution":False})
    parser = prior.load_python(HERE/"lean_source.py",prior.PARSER_SHA,"p196_accepted255_parser")
    with zipfile.ZipFile(archive_path) as archive:
        copy248_history(archive,work)
        copy16_history(archive,work)
        rows = accepted_rows(work)
        root = work/"lean"
        root.mkdir()
        for row in rows:
            raw = exact_zip_bytes(archive,"lean/"+row["source_relative"],row["source_sha256"])
            validate_imports(parser,raw,row["imports"])
            put(root/row["source_relative"],raw)
            put(root/row["object_relative"],
                exact_zip_bytes(archive,"lean/"+row["object_relative"],row["object_sha256"]))
    check_context(root,rows,parser)
    put(work/"trusted_build.py",pinned(HERE/"build.py",prior.BUILD_SHA))
    put(work/"evidence/lean_source.py",pinned(HERE/"lean_source.py",prior.PARSER_SHA))
    put(work/"evidence/accepted255_core.json",pinned(HERE/"accepted255_core.json",CORE255_SHA))
    put(work/"evidence/intake_reuse255.py",Path(__file__).read_bytes())
    atomic_json(work/"accepted255.json",rows)
    intake = {"schema":"p196-exact255-artifact-reuse-intake/v1",
        "status":"EXACT255_REUSED_ZERO_PROOF_EXECUTION","created_utc":timestamp(),
        "artifact_id":ARTIFACT_ID,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_run":51642724107,"prior_job":159629108329,
        "prior_plan_sha256":PLAN_SHA,"prior_intake_sha256":INTAKE_SHA,
        "prior_gate_receipt_sha256":GATE_SHA,"prior_whole_gate_passed":False,
        "previously_accepted_pair_count":248,"individual_passes_reused":7,
        "individual_endpoint_audits_preserved":10,"original_failed_targets_preserved":3,
        "original_blocked_targets_preserved":6,"accepted_source_compilations":0,
        "accepted_object_replays":0,"new_source_compilations":0,"new_object_replays":0,
        "endpoint_audits_executed":0,"new_mathematical_credit":False,
        "reused_pair_count":255,"accepted_manifest_sha256":sha(work/"accepted255.json"),
        "observed_core_sha256":CORE255_SHA,"controller_sha256":sha(__file__),
        "original_controller_sha256":PRIOR_RUNNER_SHA,"target_cohort":None,
        "trusted_build_sha256":prior.BUILD_SHA,"parser_sha256":prior.PARSER_SHA,
        "limits":prior.LIMITS,"lean_sha256":LEAN_SHA,"checker_sha256":CHECKER_SHA,
        "unknown75487":"HISTORICAL_UNKNOWN_NOT_RESUMED"}
    atomic_json(work/"intake.json",intake)
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "intake_receipt_sha256":sha(work/"intake.json"),
        "accepted_manifest_sha256":sha(work/"accepted255.json"),
        "exact_reused_pairs":255,"source_compilations":0,"object_replays":0,
        "endpoint_audits_executed":0,"new_target_cohort":None})
    print((work/"prepare_status.json").read_text(),end="")

def read_intake(work,intake_sha256):
    work = Path(work).resolve()
    intake = json.loads(pinned(work/"intake.json",intake_sha256))
    require(intake["schema"] == "p196-exact255-artifact-reuse-intake/v1"
            and intake["status"] == "EXACT255_REUSED_ZERO_PROOF_EXECUTION"
            and intake["artifact_id"] == ARTIFACT_ID and intake["artifact_sha256"] == ARTIFACT_SHA
            and intake["artifact_bytes"] == ARTIFACT_BYTES
            and intake["prior_gate_receipt_sha256"] == GATE_SHA
            and intake["controller_sha256"] == sha(__file__)
            and intake["observed_core_sha256"] == CORE255_SHA
            and intake["trusted_build_sha256"] == prior.BUILD_SHA
            and intake["parser_sha256"] == prior.PARSER_SHA
            and intake["limits"] == prior.LIMITS
            and intake["lean_sha256"] == LEAN_SHA and intake["checker_sha256"] == CHECKER_SHA
            and intake["reused_pair_count"] == 255 and intake["target_cohort"] is None
            and intake["new_mathematical_credit"] is False
            and all(intake[k] == 0 for k in ["accepted_source_compilations","accepted_object_replays",
                "new_source_compilations","new_object_replays","endpoint_audits_executed"]),
            "Accepted255 intake/control differs")
    rows = accepted_rows(work)
    require(json.loads(pinned(work/"accepted255.json",intake["accepted_manifest_sha256"])) == rows,
            "Accepted255 output manifest changed")
    pinned(work/"trusted_build.py",prior.BUILD_SHA)
    pinned(work/"evidence/lean_source.py",prior.PARSER_SHA)
    pinned(work/"evidence/accepted255_core.json",CORE255_SHA)
    pinned(work/"evidence/intake_reuse255.py",sha(__file__))
    parser = prior.load_python(HERE/"lean_source.py",prior.PARSER_SHA,"p196_accepted255_recheck_parser")
    check_context(work/"lean",rows,parser)
    return rows

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact",required=True)
    parser.add_argument("--work",required=True)
    prepare(parser.parse_args())

if __name__ == "__main__":
    main()
