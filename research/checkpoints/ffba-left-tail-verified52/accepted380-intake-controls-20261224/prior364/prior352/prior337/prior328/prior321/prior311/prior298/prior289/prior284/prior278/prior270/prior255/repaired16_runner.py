#!/usr/bin/env python3
"""Reuse exact248 accepted pairs; verify only the frozen repaired16/26 cohort."""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import zipfile

HERE = Path(__file__).resolve().parent
HELPER_SHA = "e039b05a13438662a131a970459dbde8d1fb7ccade10645a81d668c8f64f09c4"
ARTIFACT_SHA = "7045ac287b5b5d2c3cd2babf53f32f9b443a538735a1952e6ba93ce5074238bb"
ARTIFACT_BYTES = 107376769
PRIOR_PLAN_SHA = "782ce717088b6b657d923cc0ab099573aaa4ca7864f43fcf9a76295bfac35981"
PRIOR_INTAKE_SHA = "ee072125ef8e07e7fee6315204bf520e020214f89f86686408386320230cfb2b"
PRIOR_GATE_SHA = "87949e810efc8a57a72e4bf198dd89683529eeb828d7b3bb1d6a8b781a49af23"
PRIOR_PREPARE_SHA = "6d3dc344d79d9c8ee470fa1cf3a67f41f1dacf024afa749b1685eeb2f5eaa440"
MANIFEST_SHA = "5cc105b0829a25ee515c4c66dda6312a0a82d933efebc2c45585642e8f5c3b88"
REGISTRY_SHA = "3437c584c99a5669581736f566c7b19dffed929064d22375fd94455762943371"
CORE_SHA = "0005a25644e6aaa630f8bf25cd22c7cd01fe0f6474dbe1f60371ea4a2b00b905"
NATIVE_MANIFEST_REF = "eeb9d662594e96df68dc22b65c960933f8448bc174aec154c27d315d42733784"
NATIVE_AUDIT_REF = "63050da51022c2cdd31f8120c21dae6f20dc92769ce9e598f4e1a69ccc4032fb"
NEW_MODULES,NEW_ENDPOINTS,ACCEPTED_COUNT = 16,26,248

def load_helpers():
    path = HERE/"reuse235_runner.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != HELPER_SHA:
        raise ValueError("Exact reviewed helper differs")
    spec = importlib.util.spec_from_file_location("p196_repaired16_helpers",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

helpers = load_helpers()
original = helpers.original
sha,digest,require,pinned = helpers.sha,helpers.digest,helpers.require,helpers.pinned
put,atomic_json,timestamp = helpers.put,helpers.atomic_json,helpers.timestamp
exact_zip_bytes,load_python = helpers.exact_zip_bytes,helpers.load_python
validate_imports,check_sources,check_objects = helpers.validate_imports,helpers.check_sources,helpers.check_objects
run_process,parse_axioms,ALLOWED_AXIOMS = helpers.run_process,helpers.parse_axioms,helpers.ALLOWED_AXIOMS
BUILD_SHA,PARSER_SHA = helpers.BUILD_SHA,helpers.PARSER_SHA
LEAN_SHA,CHECKER_SHA,LIMITS = helpers.LEAN_SHA,helpers.CHECKER_SHA,helpers.LIMITS
retain_builder_record,quarantine_target = helpers.retain_builder_record,helpers.quarantine_target
CURRENT_FILES = {
    "plan.json":("plan.json",PRIOR_PLAN_SHA),
    "prepare_status.json":("prepare_status.json",PRIOR_PREPARE_SHA),
    "intake.json":("intake.json",PRIOR_INTAKE_SHA),
    "gate_receipt.json":("new_target_gate/receipt.json",PRIOR_GATE_SHA),
    "target_manifest.json":("evidence/target_manifest.json",helpers.NEW_MANIFEST_SHA),
    "registry.json":("evidence/registry.json",helpers.NEW_REGISTRY_SHA)
}

def copy_retained235_history(archive,work):
    """Preserve original restored224/accepted11 records without execution."""
    for name,(_,wanted) in helpers.previous.PRIOR_FILES.items():
        put(work/"prior_restore_history"/name,
            exact_zip_bytes(archive,"prior_restore_history/"+name,wanted))
    for name,(_,wanted) in helpers.CURRENT_PRIOR_FILES.items():
        put(work/"prior_run"/name,exact_zip_bytes(archive,"prior_run/"+name,wanted))
    old,base224,passed,gate = helpers.load_prior_controls(work)
    for row,record in passed:
        rel = "prior_run/accepted11/"+row["module"].replace(".","_")
        directory = helpers.pass_directory(work,row["module"])
        raw = exact_zip_bytes(archive,rel+"/receipt.json",record["builder_receipt_sha256"])
        put(directory/"receipt.json",raw)
        built = json.loads(raw)
        put(directory/"source.lean",exact_zip_bytes(archive,rel+"/source.lean",row["source_sha256"]))
        for step in built["steps"]:
            put(directory/(step["name"]+".log"),
                exact_zip_bytes(archive,rel+"/"+step["name"]+".log",step["log_sha256"]))
        expected = ("import "+row["module"]+"\n"+
            "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
        put(directory/"imported_audit.lean",
            exact_zip_bytes(archive,rel+"/imported_audit.lean",digest(expected)))
        put(directory/"imported_audit.log",
            exact_zip_bytes(archive,rel+"/imported_audit.log",
                            record["imported_endpoint_audit"]["log_sha256"]))
    for record in gate["targets"]:
        if record["status"] != "FAILED_NOT_ACCEPTED":
            continue
        rel = "prior_run/failed/"+record["module"].replace(".","_")
        raw = exact_zip_bytes(archive,rel+"/receipt.json",record["builder_receipt_sha256"])
        put(work/rel/"receipt.json",raw)
        built = json.loads(raw)
        put(work/rel/"source.lean",exact_zip_bytes(archive,rel+"/source.lean",record["source_sha256"]))
        for step in built["steps"]:
            put(work/rel/(step["name"]+".log"),
                exact_zip_bytes(archive,rel+"/"+step["name"]+".log",step["log_sha256"]))
    return helpers.accepted_rows(work,base224,passed)

def copy_new25_history(archive,work):
    for name,(member,wanted) in CURRENT_FILES.items():
        put(work/"prior_new25"/name,exact_zip_bytes(archive,member,wanted))
    plan = json.loads(pinned(work/"prior_new25/plan.json",PRIOR_PLAN_SHA))
    gate = json.loads(pinned(work/"prior_new25/gate_receipt.json",PRIOR_GATE_SHA))
    for row,record in zip(plan["new_targets"],gate["targets"]):
        require(record["module"] == row["module"],"Original25 record order differs")
        if "builder_receipt" not in record:
            require(record["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS",
                    "Original terminal target lacks its receipt")
            continue
        directory = work/"prior_new25"/"records"/row["module"].replace(".","_")
        member = "lean/"+helpers.relative_to_prior(record["builder_receipt"],plan["root"])
        raw = exact_zip_bytes(archive,member,record["builder_receipt_sha256"])
        put(directory/"receipt.json",raw)
        built = json.loads(raw)
        member = "lean/"+helpers.relative_to_prior(built["source_snapshot"],plan["root"])
        put(directory/"source.lean",exact_zip_bytes(archive,member,row["source_sha256"]))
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

def load_new25_controls(work,accepted235):
    data = {name:json.loads(pinned(work/"prior_new25"/name,wanted))
            for name,(_,wanted) in CURRENT_FILES.items()}
    plan,intake,gate = data["plan.json"],data["intake.json"],data["gate_receipt.json"]
    target,registry = data["target_manifest.json"],data["registry.json"]
    expected_targets = helpers.target_rows(target,registry,accepted235)
    require(plan["schema"] == "p196-exact235-new-cohort-plan/v1"
            and plan["controller_sha256"] == HELPER_SHA
            and plan["previous_controller_sha256"] == helpers.PREVIOUS_CONTROLLER_SHA
            and plan["accepted"] == accepted235 and plan["new_targets"] == expected_targets
            and plan["intake_receipt_sha256"] == PRIOR_INTAKE_SHA
            and plan["target_manifest_sha256"] == helpers.NEW_MANIFEST_SHA
            and plan["registry_sha256"] == helpers.NEW_REGISTRY_SHA
            and plan["limits"] == LIMITS and plan["trusted_build_sha256"] == BUILD_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0,
            "Original25 plan/control differs")
    core235 = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]}
               for r in accepted235]
    require(intake["status"] == "EXACT235_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["reused_pair_count"] == 235 and intake["pairs"] == core235
            and intake["prior_gate_receipt_sha256"] == helpers.PRIOR_GATE_SHA
            and intake["accepted_source_compilations"] == intake["accepted_object_replays"] == 0,
            "Original235 intake differs")
    prepare = data["prepare_status.json"]
    require(prepare["status"] == "PREPARED_NO_PROOF_EXECUTION"
            and prepare["plan_sha256"] == PRIOR_PLAN_SHA
            and prepare["intake_receipt_sha256"] == PRIOR_INTAKE_SHA,
            "Original25 preparation differs")
    require(gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == PRIOR_PLAN_SHA
            and gate["intake_receipt_sha256"] == PRIOR_INTAKE_SHA
            and gate["accepted_object_pairs_unchanged"] == 235
            and gate["new_objects_checked"] == 13 and gate["endpoint_audits_checked"] == 22
            and gate["accepted_dependency_compilations_in_this_gate"] == gate["accepted_dependency_replays"] == 0
            and len(gate["targets"]) == len(expected_targets) == 25,
            "Original25 terminal scope differs")
    passed,failed,blocked = [],[],[]
    for row,record in zip(expected_targets,gate["targets"]):
        require(all(record[k] == row[k] for k in ["module","source_sha256","endpoints"]),
                "Original25 target binding differs")
        status = record["status"]
        if status == "PASSED":
            passed.append((row,record))
        elif status == "FAILED_NOT_ACCEPTED":
            failed.append(row["module"])
        elif status == "BLOCKED_MISSING_ACCEPTED_IMPORTS":
            blocked.append(row["module"])
        else:
            raise ValueError("Original25 has an incomplete status")
    require(len(passed) == 13 and len(failed) == 4 and len(blocked) == 8
            and failed == gate["failed_modules"] and blocked == gate["blocked_modules"],
            "Original25 independent acceptance partition differs")
    return plan,passed,gate

def validate_new25_pass(work,row,record):
    directory = work/"prior_new25"/"records"/row["module"].replace(".","_")
    built = json.loads(pinned(directory/"receipt.json",record["builder_receipt_sha256"]))
    require(built["module"] == row["module"] and built["passed"] is True
            and built["source_unchanged"] is True and built["axiom_audit_passed"] is True
            and built["source_sha256"] == row["source_sha256"]
            and built["olean_sha256"] == record["object_sha256"]
            and built["lean_sha256"] == LEAN_SHA and built["checker_sha256"] == CHECKER_SHA
            and set(built["axioms"]) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in built["axioms"].values()),
            "Original accepted13 build/replay receipt differs")
    require([s["name"] for s in built["steps"]] == ["compile","official_kernel_replay"]
            and all(s["exit_code"] == 0 for s in built["steps"]),
            "Original accepted13 compile/replay is incomplete")
    pinned(directory/"source.lean",row["source_sha256"])
    for step in built["steps"]:
        pinned(directory/(step["name"]+".log"),step["log_sha256"])
    require(parse_axioms((directory/"compile.log").read_text(encoding="utf-8")) == built["axioms"],
            "Original accepted13 compile audit/log differs")
    audit = record["imported_endpoint_audit"]
    expected = ("import "+row["module"]+"\n"+
        "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
    pinned(directory/"imported_audit.lean",digest(expected))
    observed = parse_axioms(pinned(directory/"imported_audit.log",audit["log_sha256"]).decode())
    require(audit["exit_code"] == 0 and audit["error_class"] is None
            and observed == record["imported_endpoint_axioms"]
            and set(observed) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in observed.values()),
            "Original accepted13 imported endpoint audit differs")

def accepted_rows(work):
    old,base224,old_passed,old_gate = helpers.load_prior_controls(work)
    accepted235 = helpers.accepted_rows(work,base224,old_passed)
    old_plan,passed,gate = load_new25_controls(work,accepted235)
    rows = copy.deepcopy(accepted235)
    for row,record in passed:
        validate_new25_pass(work,row,record)
        name = row["module"]
        rows.append({"module":name,"source_sha256":row["source_sha256"],
            "object_sha256":record["object_sha256"],"imports":row["imports"],
            "source_relative":name.replace(".","/")+".lean",
            "object_relative":name.replace(".","/")+".olean",
            "endpoints":row["endpoints"],
            "acceptance_receipt_sha256":record["builder_receipt_sha256"],
            "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"],
            "prior_gate_receipt_sha256":PRIOR_GATE_SHA,
            "recovery_action":"EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"})
    for record in gate["targets"]:
        if record["status"] != "FAILED_NOT_ACCEPTED":
            continue
        directory = work/"prior_new25"/"records"/record["module"].replace(".","_")
        built = json.loads(pinned(directory/"receipt.json",record["builder_receipt_sha256"]))
        require(built["module"] == record["module"] and built["source_sha256"] == record["source_sha256"]
                and built["passed"] is False,"Original failed receipt changed")
        pinned(directory/"source.lean",record["source_sha256"])
        for step in built["steps"]:
            pinned(directory/(step["name"]+".log"),step["log_sha256"])
    emitted = set()
    for row in rows:
        require(original.MODULE_RE.fullmatch(row["module"]) and row["module"] not in emitted
                and all(not d.startswith("P196.") or d in emitted for d in row["imports"]),
                "Accepted248 duplicate/order/import mismatch")
        emitted.add(row["module"])
    require(len(rows) == len(emitted) == ACCEPTED_COUNT,"Accepted248 count differs")
    expected = json.loads(pinned(HERE/"accepted248_core.json",CORE_SHA))
    core = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]} for r in rows]
    require(expected["schema"] == "p196-exact248-source-object-core/v1"
            and expected["original_gate_sha256"] == PRIOR_GATE_SHA
            and expected["native_json_bytes_reproduced"] is False
            and expected["native_manifest_reference_sha256"] == NATIVE_MANIFEST_REF
            and expected["native_audit_reference_sha256"] == NATIVE_AUDIT_REF
            and expected["pairs"] == core,"Derived248 core differs from frozen observations")
    return rows

def target_rows(target,registry,accepted):
    require(target["schema"] == "p196-native-new16-after-accepted248/v1"
            and target["accepted_count"] == ACCEPTED_COUNT
            and target["new_module_count"] == len(target["targets"]) == NEW_MODULES
            and target["endpoint_audit_count"] == NEW_ENDPOINTS
            and target["total_module_count"] == ACCEPTED_COUNT+NEW_MODULES,
            "Frozen16/26 source scope differs")
    context = target["accepted_context"]
    require(context["accepted_manifest_sha256"] == NATIVE_MANIFEST_REF
            and context["acceptance_audit_sha256"] == NATIVE_AUDIT_REF
            and context["artifact_id"] == 17789191191
            and context["artifact_sha256"] == ARTIFACT_SHA
            and context["artifact_bytes"] == ARTIFACT_BYTES
            and context["original_gate_sha256"] == PRIOR_GATE_SHA
            and context["new13_build_replay_imported_audits_preserved"] == 22,
            "Frozen source provenance differs")
    scope = target["scope"]
    require(scope["old_accepted_compilations"] == scope["old_accepted_replays"] == 0
            and scope["old_failures_retained"] is True
            and scope["failed_outputs_not_reused"] is True
            and scope["separate_closing_sixteen_pair_excluded"] is True
            and scope["width8_block_gate_excluded"] is True
            and scope["unknown75487"] == "HISTORICAL_UNKNOWN_NOT_RESUMED",
            "Frozen source boundary differs")
    names = {r["module"] for r in accepted}
    rows,endpoints = copy.deepcopy(target["targets"]),[]
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in names
                and row["target_source_path"] == name.replace(".","/")+".lean",
                "New module duplicates accepted input or has invalid path")
        require(all(not d.startswith("P196.") or d in names for d in row["imports"]),
                "New target dependency order differs")
        names.add(name)
        require(all(original.MODULE_RE.fullmatch(e) for e in row["endpoints"]),
                "Invalid registered endpoint")
        endpoints.extend(row["endpoints"])
    require(set(registry) == {"RepairedSixteen"},"Unexpected endpoint registry group")
    entry = registry["RepairedSixteen"]
    require(entry["modules"] == [r["module"] for r in rows]
            and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,
            "Exact26 endpoint registry differs")
    return rows

def prepare(args):
    work,package = Path(args.work).resolve(),Path(args.target_package).resolve()
    archive_path = Path(args.prior_artifact).resolve()
    for frozen in [HERE,package]:
        require(work != frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen controller/source inputs")
    require(work not in archive_path.parents and work != archive_path,"Work overlaps artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            "Exact actual248 artifact differs")
    target_raw = pinned(package/"manifest.json",MANIFEST_SHA)
    registry_raw = pinned(package/"registry.json",REGISTRY_SHA)
    target,registry = json.loads(target_raw),json.loads(registry_raw)
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE","proof_execution":False})
    parser = load_python(HERE/"lean_source.py",PARSER_SHA,"p196_repaired16_parser")
    with zipfile.ZipFile(archive_path) as archive:
        copy_retained235_history(archive,work)
        copy_new25_history(archive,work)
        accepted = accepted_rows(work)
        rows = target_rows(target,registry,accepted)
        root = work/"lean"
        root.mkdir()
        for row in accepted:
            raw = exact_zip_bytes(archive,"lean/"+row["source_relative"],row["source_sha256"])
            validate_imports(parser,raw,row["imports"])
            put(root/row["source_relative"],raw)
            put(root/row["object_relative"],exact_zip_bytes(archive,
                "lean/"+row["object_relative"],row["object_sha256"]))
    for row in rows:
        raw = pinned(original.safe_path(package,row["source_path"]),row["source_sha256"])
        require(len(raw) == row["source_utf8_bytes"],"Target source byte count differs")
        validate_imports(parser,raw,row["imports"],new=True)
        put(root/row["target_source_path"],raw)
    put(work/"evidence/target_manifest.json",target_raw)
    put(work/"evidence/registry.json",registry_raw)
    put(work/"evidence/accepted248_core.json",pinned(HERE/"accepted248_core.json",CORE_SHA))
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA,"Pinned proof tools differ")
    put(work/"trusted_build.py",pinned(HERE/"build.py",BUILD_SHA))
    pairs = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]} for r in accepted]
    intake = {"schema":"p196-exact248-artifact-reuse-intake/v1",
        "status":"EXACT248_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION","created_utc":timestamp(),
        "artifact_id":17789191191,"artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
        "prior_run":51632419262,"prior_job":159594739912,
        "prior_plan_sha256":PRIOR_PLAN_SHA,"prior_intake_sha256":PRIOR_INTAKE_SHA,
        "prior_gate_receipt_sha256":PRIOR_GATE_SHA,"prior_whole_gate_status":"FAILED_INDIVIDUAL_RESULTS_PRESERVED",
        "previously_accepted_pair_count":235,"individual_passes_reused":13,
        "individual_imported_endpoint_audits_preserved":22,"original_failed_targets_preserved":4,
        "original_blocked_targets_preserved":8,"accepted_source_compilations":0,
        "accepted_object_replays":0,"new_mathematical_credit":False,
        "reused_pair_count":ACCEPTED_COUNT,"pairs":pairs,"observed_core_sha256":CORE_SHA,
        "native_manifest_reference_sha256":NATIVE_MANIFEST_REF,
        "native_audit_reference_sha256":NATIVE_AUDIT_REF,"native_json_bytes_reproduced":False}
    atomic_json(work/"intake.json",intake)
    plan = {"schema":"p196-exact248-repaired16-plan/v1","created_utc":timestamp(),
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(root),
        "controller_sha256":sha(__file__),"helper_sha256":HELPER_SHA,
        "intake_receipt_sha256":sha(work/"intake.json"),"observed_core_sha256":CORE_SHA,
        "prior_plan_sha256":PRIOR_PLAN_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "target_manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "trusted_build_sha256":BUILD_SHA,"accepted":accepted,"new_targets":rows,
        "accepted_to_restore":[],"accepted_source_compilations":0,"accepted_object_replays":0,
        "tools":{"lean":str(lean),"lean_sha256":LEAN_SHA,
                 "checker":str(checker),"checker_sha256":CHECKER_SHA},
        "limits":LIMITS,"new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS}
    atomic_json(work/"plan.json",plan)
    check_sources(root,plan)
    check_objects(root,{r["module"]:r["object_sha256"] for r in accepted})
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":sha(work/"plan.json"),"intake_receipt_sha256":sha(work/"intake.json"),
        "exact_reused_pairs":ACCEPTED_COUNT,"accepted_to_compile":0,"accepted_replays":0,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work = Path(args.work).resolve()
    plan = json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(plan["schema"] == "p196-exact248-repaired16-plan/v1"
            and plan["work"] == str(work) and plan["root"] == str(work/"lean")
            and plan["controller_sha256"] == sha(__file__) and plan["helper_sha256"] == HELPER_SHA
            and plan["prior_plan_sha256"] == PRIOR_PLAN_SHA
            and plan["prior_gate_receipt_sha256"] == PRIOR_GATE_SHA
            and plan["observed_core_sha256"] == CORE_SHA
            and plan["target_manifest_sha256"] == MANIFEST_SHA
            and plan["registry_sha256"] == REGISTRY_SHA
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == NEW_MODULES and plan["new_endpoints"] == NEW_ENDPOINTS,
            "Repaired16 plan/control binding differs")
    accepted = accepted_rows(work)
    pinned(work/"evidence/accepted248_core.json",CORE_SHA)
    target = json.loads(pinned(work/"evidence/target_manifest.json",MANIFEST_SHA))
    registry = json.loads(pinned(work/"evidence/registry.json",REGISTRY_SHA))
    rows = target_rows(target,registry,accepted)
    require(plan["accepted"] == accepted and plan["new_targets"] == rows,
            "Accepted248/new target pins changed")
    intake = json.loads(pinned(work/"intake.json",plan["intake_receipt_sha256"]))
    pairs = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]} for r in accepted]
    require(intake["status"] == "EXACT248_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["prior_plan_sha256"] == PRIOR_PLAN_SHA
            and intake["prior_gate_receipt_sha256"] == PRIOR_GATE_SHA
            and intake["prior_intake_sha256"] == PRIOR_INTAKE_SHA
            and intake["artifact_sha256"] == ARTIFACT_SHA and intake["artifact_bytes"] == ARTIFACT_BYTES
            and intake["accepted_source_compilations"] == intake["accepted_object_replays"] == 0
            and intake["new_mathematical_credit"] is False and intake["reused_pair_count"] == ACCEPTED_COUNT
            and intake["previously_accepted_pair_count"] == 235
            and intake["individual_passes_reused"] == 13
            and intake["individual_imported_endpoint_audits_preserved"] == 22
            and intake["original_failed_targets_preserved"] == 4 and intake["original_blocked_targets_preserved"] == 8
            and intake["native_json_bytes_reproduced"] is False
            and intake["native_manifest_reference_sha256"] == NATIVE_MANIFEST_REF
            and intake["native_audit_reference_sha256"] == NATIVE_AUDIT_REF
            and intake["observed_core_sha256"] == CORE_SHA and intake["pairs"] == pairs,
            "Fresh248 reuse intake differs")
    require(sha(plan["tools"]["lean"]) == LEAN_SHA
            and sha(plan["tools"]["checker"]) == CHECKER_SHA,"Proof tools changed")
    builder = load_python(work/"trusted_build.py",BUILD_SHA,"p196_exact_original_builder")
    builder.ROOT = work/"lean"
    builder.LEAN = Path(plan["tools"]["lean"])
    builder.CHECKER = Path(plan["tools"]["checker"])
    builder.ENV = dict(os.environ,LEAN_PATH=str(builder.ROOT),
        LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1")
    return work,plan,builder

def gate_targets(args):
    work,plan,builder = read_plan(args)
    directory = work/"new_target_gate"
    directory.mkdir(exist_ok=False)
    receipt = {"schema":"p196-new-cohort-independent-target-gate/v1","status":"INCOMPLETE",
               "plan_sha256":args.plan_sha256,"started_utc":timestamp(),
               "intake_receipt_sha256":plan["intake_receipt_sha256"],
               "prior_gate_receipt_sha256":PRIOR_GATE_SHA,
               "accepted_dependency_compilations_in_this_gate":0,"accepted_dependency_replays":0,
               "requested_new_modules":[r["module"] for r in plan["new_targets"]],
               "requested_endpoint_audits":NEW_ENDPOINTS,"targets":[],"p196_decided":False}
    atomic_json(directory/"receipt.json",receipt)
    objects = {r["module"]:r["object_sha256"] for r in plan["accepted"]}
    try:
        check_sources(builder.ROOT,plan)
        check_objects(builder.ROOT,objects)
        for row in plan["new_targets"]:
            name = row["module"]
            target = builder.ROOT/(name.replace(".","/")+".olean")
            require(not target.exists(),"New target already has an object; no silent restart")
            record = {"module":name,"source_sha256":row["source_sha256"],
                      "endpoints":row["endpoints"],"status":"INCOMPLETE"}
            receipt["targets"].append(record)
            missing = [d for d in row["imports"] if d.startswith("P196.") and d not in objects]
            if missing:
                record.update({"status":"BLOCKED_MISSING_ACCEPTED_IMPORTS","missing_imports":missing})
                atomic_json(directory/"receipt.json",receipt)
                print(json.dumps({"module":name,"status":record["status"],
                                  "missing_imports":missing}),flush=True)
                continue
            atomic_json(directory/"receipt.json",receipt)
            try:
                builder.build(name)
                built = retain_builder_record(builder,row,record)
                require(built is not None and built["passed"] is True
                        and built["source_unchanged"] is True
                        and built["olean_sha256"] == sha(target)
                        and set(built["axioms"]) == set(row["endpoints"]),
                        "Strict build/replay or registered compile audit differs")
                require([s["name"] for s in built["steps"]] == ["compile","official_kernel_replay"]
                        and all(s["exit_code"] == 0 for s in built["steps"]),
                        "Build/replay steps are incomplete")
                object_sha = sha(target)
                audit_source = directory/(name.replace(".","_")+"_audit.lean")
                audit_source.write_text("import "+name+"\n"+
                    "".join("#print axioms "+endpoint+"\n" for endpoint in row["endpoints"]),
                    encoding="utf-8")
                audit_log = audit_source.with_suffix(".log")
                audit_step = run_process(builder,[str(builder.LEAN),"-j1",str(audit_source)],audit_log)
                observed = parse_axioms(audit_log.read_text(encoding="utf-8"))
                record.update({"object_sha256":object_sha,"imported_endpoint_audit":audit_step,
                               "imported_endpoint_axioms":observed})
                atomic_json(directory/"receipt.json",receipt)
                require(audit_step["exit_code"] == 0 and set(observed) == set(row["endpoints"])
                        and all(set(values) <= ALLOWED_AXIOMS for values in observed.values()),
                        "Imported endpoint axiom audit failed")
                require(sha(target) == object_sha,"New object changed during imported audit")
                check_sources(builder.ROOT,plan)
                check_objects(builder.ROOT,objects)
                target.chmod(0o444)
                objects[name] = object_sha
                record["status"] = "PASSED"
            except (Exception,SystemExit) as exc:
                record.update({"status":"FAILED_NOT_ACCEPTED","error_class":type(exc).__name__,
                               "error":str(exc)[:500]})
                retain_builder_record(builder,row,record)
                quarantine_target(target,directory,name,record)
                require(name not in objects,"Failed object entered the accepted dependency set")
                check_sources(builder.ROOT,plan)
                check_objects(builder.ROOT,objects)
            atomic_json(directory/"receipt.json",receipt)
            print(json.dumps({"module":name,"status":record["status"],
                              "builder_receipt_sha256":record.get("builder_receipt_sha256"),
                              "object_sha256":record.get("object_sha256")}),flush=True)
        check_sources(builder.ROOT,plan)
        check_objects(builder.ROOT,objects)
        passed = [r for r in receipt["targets"] if r["status"] == "PASSED"]
        failed = [r["module"] for r in receipt["targets"] if r["status"] == "FAILED_NOT_ACCEPTED"]
        blocked = [r["module"] for r in receipt["targets"] if r["status"] == "BLOCKED_MISSING_ACCEPTED_IMPORTS"]
        audits = sum(len(r["imported_endpoint_axioms"]) for r in passed)
        complete = len(receipt["targets"]) == len(passed) == NEW_MODULES and audits == NEW_ENDPOINTS
        receipt.update({"status":"PASSED" if complete else "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
                        "accepted_object_pairs_unchanged":248,"new_objects_checked":len(passed),
                        "endpoint_audits_checked":audits,"failed_modules":failed,
                        "blocked_modules":blocked,"finished_utc":timestamp()})
        atomic_json(directory/"receipt.json",receipt)
        print(json.dumps({"status":receipt["status"],"new_targets_passed":len(passed),
                          "endpoint_audits":audits,"failed":failed,"blocked":blocked,
                          "receipt_sha256":sha(directory/"receipt.json")}),flush=True)
    except BaseException as exc:
        receipt.update({"status":"ABORTED_NOT_WHOLE_GATE_ACCEPTED",
                        "error_class":type(exc).__name__,"error":str(exc)[:500]})
        atomic_json(directory/"receipt.json",receipt)
        raise
    if receipt["status"] != "PASSED":
        raise SystemExit(1)
def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="mode",required=True)
    prepare_parser = sub.add_parser("prepare")
    for key in ["prior-artifact","target-package","work","lean","checker"]:
        prepare_parser.add_argument("--"+key,required=True)
    gate = sub.add_parser("targets")
    gate.add_argument("--work",required=True)
    gate.add_argument("--plan-sha256",required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args)
    else:
        gate_targets(args)

if __name__ == "__main__":
    main()
