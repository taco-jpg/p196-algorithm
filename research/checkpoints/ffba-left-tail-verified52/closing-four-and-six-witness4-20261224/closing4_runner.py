#!/usr/bin/env python3
"""Reuse235 accepted pairs; verify only the frozen new target cohort."""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys
import zipfile

HERE = Path(__file__).resolve().parent
PREVIOUS_CONTROLLER_SHA = "5fe991dc7b51ce5e379c4f08fd063677e1e25ebd908dc55f57966f4faffc1d97"
ARTIFACT_SHA = "7ac8dfd9874b62bcf77d2a5cf23866f928a3710162938e1ab7e7e0b8f6bf21da"
ARTIFACT_BYTES = 98142467
PRIOR_PLAN_SHA = "1e1fddf39bcad4eedc32c7fa0d50e0cd465dac85da71abe32db473f32c52ff98"
PRIOR_INTAKE_SHA = "a6499a2678be3a8c85eacb1d9df4dc3f748ff98795cdeed9d7ef7e74ca5e4289"
PRIOR_GATE_SHA = "76648613dbccc08b70db10ff56a17de904908482782828d4c9e7ce747ae435c0"
PRIOR_PREPARE_SHA = "3d3d1b12a812466613ebf3f66b5afcb8cfe36a6ba9e8bfe0bf3198b9cb885234"
NEW_MANIFEST_SHA = "69cae663e097ae5162b1ce8a23f13982aee6298686feced12b9538c574232cad"
NEW_REGISTRY_SHA = "f1162333f0754cfb6851e3629c9f6c44314a73011c4fd43bbeeee9f903f3d581"
NEW_MODULES = 4
NEW_ENDPOINTS = 7
REVIEW_SHA = "4ccc9f132d724a60703104d1bd9a84f7fc99be4497db3f56104483af10d439f1"
EXPECTED_FAILURES = [
 "P196.UniformCapLeftTailDynamics.RootEightSevenArithmetic",
 "P196.UniformCapLeftTailDynamics.RootEightFifthSixHighOneArithmetic"]
EXPECTED_BLOCKED = [
 "P196.UniformCapLeftTailDynamics.RootEightPhaseFourSeven",
 "P196.UniformCapLeftTailDynamics.RootEightFifthTwoOpening",
 "P196.UniformCapLeftTailDynamics.RootEightFifthTwoIntersection",
 "P196.UniformCapLeftTailDynamics.RootEightFifthSixHighOneOpening"]

def load_previous():
    path = HERE/"previous_reuse224.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != PREVIOUS_CONTROLLER_SHA:
        raise ValueError("Previous controller hash differs")
    spec = importlib.util.spec_from_file_location("p196_previous_reuse224",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

previous = load_previous()
original = previous.original
sha,digest,require,pinned = original.sha,original.digest,original.require,original.pinned
atomic_json,put,timestamp = original.atomic_json,original.put,original.timestamp
exact_zip_bytes,load_python = original.exact_zip_bytes,original.load_python
validate_imports,check_sources = original.validate_imports,original.check_sources
check_objects,run_process = original.check_objects,original.run_process
parse_axioms,ALLOWED_AXIOMS = original.parse_axioms,original.ALLOWED_AXIOMS
BUILD_SHA,PARSER_SHA = original.BUILD_SHA,original.PARSER_SHA
LEAN_SHA,CHECKER_SHA = original.LEAN_SHA,original.CHECKER_SHA
LIMITS = previous.LIMITS
CURRENT_PRIOR_FILES = {
 "plan.json":("plan.json",PRIOR_PLAN_SHA),
 "prepare_status.json":("prepare_status.json",PRIOR_PREPARE_SHA),
 "intake.json":("intake.json",PRIOR_INTAKE_SHA),
 "gate_receipt.json":("new_target_gate/receipt.json",PRIOR_GATE_SHA)
}

def relative_to_prior(value,root):
    path = Path(value)
    base = Path(root)
    require(path.is_absolute() and base in path.parents,"Prior record escapes original root")
    rel = path.relative_to(base).as_posix()
    require(".." not in Path(rel).parts,"Invalid prior relative path")
    return rel

def load_prior_controls(work):
    old,base,target,registry = previous.prior_controls(work/"prior_restore_history")
    expected224,old_targets = previous.planned_rows(old,base,target,registry)
    data = {name:json.loads(pinned(work/"prior_run"/name,wanted))
            for name,(_,wanted) in CURRENT_PRIOR_FILES.items()}
    plan,intake,gate = data["plan.json"],data["intake.json"],data["gate_receipt.json"]
    require(plan["schema"] == "p196-exact224-reuse-new17-plan/v1"
            and plan["controller_sha256"] == PREVIOUS_CONTROLLER_SHA
            and plan["accepted"] == expected224 and plan["new_targets"] == old_targets
            and plan["intake_receipt_sha256"] == PRIOR_INTAKE_SHA
            and plan["limits"] == LIMITS and plan["trusted_build_sha256"] == BUILD_SHA
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0,
            "Prior224 plan binding differs")
    pairs224 = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]}
                for r in expected224]
    require(intake["status"] == "EXACT224_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["reused_pair_count"] == 224 and intake["pairs"] == pairs224
            and intake["prior_restoration_receipt_sha256"] == previous.OLD_RESTORATION_SHA
            and intake["accepted_source_compilations"] == intake["accepted_object_replays"] == 0,
            "Prior224 intake binding differs")
    require(gate["status"] == "FAILED_INDIVIDUAL_RESULTS_PRESERVED"
            and gate["plan_sha256"] == PRIOR_PLAN_SHA
            and gate["intake_receipt_sha256"] == PRIOR_INTAKE_SHA
            and gate["accepted_object_pairs_unchanged"] == 224
            and gate["accepted_dependency_compilations_in_this_gate"] == 0
            and gate["accepted_dependency_replays"] == 0
            and gate["new_objects_checked"] == 11 and gate["endpoint_audits_checked"] == 24
            and gate["failed_modules"] == EXPECTED_FAILURES
            and gate["blocked_modules"] == EXPECTED_BLOCKED
            and len(gate["targets"]) == 17,"Prior independent gate scope differs")
    passed = []
    for row,record in zip(old_targets,gate["targets"]):
        require(all(record[k] == row[k] for k in ["module","source_sha256","endpoints"]),
                "Prior target/source/endpoint binding differs")
        if record["status"] == "PASSED":
            passed.append((row,record))
    require(len(passed) == 11 and sum(len(r["endpoints"]) for _,r in passed) == 24,
            "Prior individual acceptance set differs")
    return plan,expected224,passed,gate

def pass_directory(work,module):
    return work/"prior_run"/"accepted11"/module.replace(".","_")

def validate_prior_pass(work,row,record):
    directory = pass_directory(work,row["module"])
    raw = pinned(directory/"receipt.json",record["builder_receipt_sha256"])
    built = json.loads(raw)
    require(built["module"] == row["module"] and built["passed"] is True
            and built["source_unchanged"] is True
            and built["source_sha256"] == row["source_sha256"]
            and built["olean_sha256"] == record["object_sha256"]
            and built["lean_sha256"] == LEAN_SHA and built["checker_sha256"] == CHECKER_SHA
            and set(built["axioms"]) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in built["axioms"].values()),
            "Prior accepted build/replay receipt differs")
    require([s["name"] for s in built["steps"]] == ["compile","official_kernel_replay"]
            and all(s["exit_code"] == 0 for s in built["steps"]),
            "Prior accepted build/replay is incomplete")
    pinned(directory/"source.lean",row["source_sha256"])
    for step in built["steps"]:
        pinned(directory/(step["name"]+".log"),step["log_sha256"])
    observed_compile = parse_axioms((directory/"compile.log").read_text(encoding="utf-8"))
    require(observed_compile == built["axioms"],"Prior compile audit/log binding differs")
    audit = record["imported_endpoint_audit"]
    expected_source = ("import "+row["module"]+"\n"+
        "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
    require((directory/"imported_audit.lean").read_bytes() == expected_source,
            "Prior imported audit source differs")
    log = pinned(directory/"imported_audit.log",audit["log_sha256"])
    observed = parse_axioms(log.decode("utf-8"))
    require(audit["exit_code"] == 0 and audit["error_class"] is None
            and observed == record["imported_endpoint_axioms"]
            and set(observed) == set(row["endpoints"])
            and all(set(xs) <= ALLOWED_AXIOMS for xs in observed.values()),
            "Prior separate imported endpoint audit did not pass")
    return built

def accepted_rows(work,base224,passed):
    rows = copy.deepcopy(base224)
    for row in rows:
        row["recovery_action"] = "EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"
    for source,record in passed:
        validate_prior_pass(work,source,record)
        module = source["module"]
        relative = module.replace(".","/")
        rows.append({"module":module,"source_sha256":source["source_sha256"],
                     "object_sha256":record["object_sha256"],"imports":source["imports"],
                     "source_relative":relative+".lean","object_relative":relative+".olean",
                     "endpoints":source["endpoints"],
                     "acceptance_receipt_sha256":record["builder_receipt_sha256"],
                     "imported_audit_log_sha256":record["imported_endpoint_audit"]["log_sha256"],
                     "prior_gate_receipt_sha256":PRIOR_GATE_SHA,
                     "recovery_action":"EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"})
    emitted = set()
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in emitted,
                "Invalid/duplicate accepted235 module")
        require(all(not d.startswith("P196.") or d in emitted for d in row["imports"]),
                "Accepted235 dependency order differs")
        require(row["source_relative"] == name.replace(".","/")+".lean"
                and row["object_relative"] == name.replace(".","/")+".olean",
                "Accepted235 relative path differs")
        emitted.add(name)
    require(len(rows) == len(emitted) == 235,"Expected exactly235 accepted pairs")
    return rows

def target_rows(target,registry,accepted):
    require(len(accepted) == 235 and target["new_module_count"] == NEW_MODULES
            and len(target["targets"]) == NEW_MODULES
            and target["endpoint_audit_count"] == NEW_ENDPOINTS,
            "Closing4 cohort target/endpoint count differs")
    review = json.loads(pinned(HERE/"source_review.json",REVIEW_SHA))
    require(review["status"] == "PASS_STATIC_SOURCE_REVIEW_BINDING_ONLY"
            and review["manifest_sha256"] == NEW_MANIFEST_SHA
            and review["binding_author"] == "/root"
            and review["new_independent_review_performed_by_binding_author"] is False,
            "Exact independent source-review binding differs")
    expected_reviews = [
  {
    "path": "review_raw_pair.json",
    "sha256": "c0f483a973bfa4635c31dcfb8e23998b9be4fab16fb82dfd0f0553abb7cf4186",
    "reviewer": "/root/left_tail_research",
    "status": "STATIC_REVIEW_PASS_NOT_COMPILE_OR_REPLAY"
  },
  {
    "path": "review_consumer.json",
    "sha256": "37a86f5875135e9c178735060bfa6a8ec5e85c40df2039963dfcb3857a13f7da",
    "reviewer": "/root/left_cap_formalization",
    "status": "PASS_STATIC_SOURCE_REVIEW_ONLY"
  },
  {
    "path": "review_witness.json",
    "sha256": "5064006ad36b6923e153fa52382865ea06fbff08933179d187631e39cb51e80a",
    "reviewer": "/root/left_cap_formalization",
    "status": "PASS_STATIC_SOURCE_AND_PHYSICAL_SCOPE_REVIEW_ONLY"
  }
]
    require(review["independent_reviews"] == expected_reviews,
            "Exact independent review roster differs")
    covered = {}
    for item in expected_reviews:
        record = json.loads(pinned(HERE/item["path"],item["sha256"]))
        require(record["reviewer"] == item["reviewer"] and record["status"] == item["status"],
                "Independent reviewer/status differs")
        if item["path"] == "review_raw_pair.json":
            entries = [{"module":r["module"],"source_sha256":r["source_sha256"],
                        "source_utf8_bytes":r["utf8_bytes"],"endpoints":[r["endpoint"]]}
                       for r in record["sources"]]
            require(len(entries) == 2,"Raw review scope differs")
        else:
            source = record["source"]
            entries = [{"module":source["module"],"source_sha256":source["sha256"],
                        "source_utf8_bytes":source["bytes"],"endpoints":record["endpoints"]}]
        for entry in entries:
            require(entry["module"] not in covered,"Duplicate independently reviewed source")
            covered[entry["module"]] = entry
    names = {r["module"]:r for r in accepted}
    for dependency in target["accepted_direct_dependencies"]:
        name = dependency["module"]
        require(name in names and all(names[name][k] == dependency[k]
                for k in ["source_sha256","object_sha256","imports"]),
                "Established direct dependency differs")
    rows = copy.deepcopy(target["targets"])
    require(set(covered) == {r["module"] for r in rows}
            and review["source_map"] == {r["module"]:r["source_sha256"] for r in rows},
            "Reviewed source coverage differs")
    endpoints = []
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in names,
                "Closing target duplicates accepted235 or an earlier target")
        require(row["target_source_path"] == name.replace(".","/")+".lean"
                and row["source_path"] == "source_text/"+row["target_source_path"]+".txt"
                and all(not d.startswith("P196.") or d in names for d in row["imports"]),
                "Closing source path or dependency order differs")
        require(all(covered[name][k] == row[k]
                    for k in ["source_sha256","source_utf8_bytes","endpoints"]),
                "Independently reviewed exact source or endpoints differ")
        names[name] = row
        endpoints.extend(row["endpoints"])
    require(len(registry) == 1,"Closing registry scope differs")
    entry = registry["ClosingFourAndSixWitness"]
    require(entry["modules"] == [r["module"] for r in rows]
            and entry["roots"] == [rows[2]["module"],rows[3]["module"]]
            and entry["endpoints"] == endpoints
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(set(endpoints)) == len(endpoints) == NEW_ENDPOINTS
            and all(original.MODULE_RE.fullmatch(e) for e in endpoints)
            and len(names) == 235+NEW_MODULES,
            "Exact closing4 seven-endpoint registry differs")
    return rows

def prepare(args):
    work = Path(args.work).resolve()
    package = Path(args.target_package).resolve()
    archive_path = Path(args.prior_artifact).resolve()
    for frozen in [HERE,package]:
        require(work != frozen and work not in frozen.parents and frozen not in work.parents,
                "Work overlaps frozen controller/source inputs")
    require(work not in archive_path.parents and work != archive_path,"Work overlaps artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            "Actual prior235 artifact differs")
    target_raw = pinned(package/"manifest.json",NEW_MANIFEST_SHA)
    registry_raw = pinned(package/"registry.json",NEW_REGISTRY_SHA)
    target,registry = json.loads(target_raw),json.loads(registry_raw)
    work.mkdir(parents=True,exist_ok=False)
    atomic_json(work/"prepare_status.json",{"status":"INCOMPLETE","proof_execution":False})
    parser = load_python(HERE/"lean_source.py",PARSER_SHA,"p196_reuse235_parser")
    with zipfile.ZipFile(archive_path) as archive:
        for name,(_,wanted) in previous.PRIOR_FILES.items():
            put(work/"prior_restore_history"/name,
                exact_zip_bytes(archive,"prior/"+name,wanted))
        for name,(member,wanted) in CURRENT_PRIOR_FILES.items():
            put(work/"prior_run"/name,exact_zip_bytes(archive,member,wanted))
        old,base224,passed,gate = load_prior_controls(work)
        for row,record in passed:
            history = pass_directory(work,row["module"])
            receipt_member = "lean/"+relative_to_prior(record["builder_receipt"],old["root"])
            receipt_raw = exact_zip_bytes(archive,receipt_member,record["builder_receipt_sha256"])
            put(history/"receipt.json",receipt_raw)
            built = json.loads(receipt_raw)
            source_member = "lean/"+relative_to_prior(built["source_snapshot"],old["root"])
            put(history/"source.lean",exact_zip_bytes(archive,source_member,row["source_sha256"]))
            for step in built["steps"]:
                member = "lean/"+relative_to_prior(step["log"],old["root"])
                put(history/(step["name"]+".log"),exact_zip_bytes(archive,member,step["log_sha256"]))
            audit = record["imported_endpoint_audit"]
            source_member = relative_to_prior(audit["command"][-1],old["work"])
            expected_audit = ("import "+row["module"]+"\n"+
                "".join("#print axioms "+e+"\n" for e in row["endpoints"])).encode()
            put(history/"imported_audit.lean",exact_zip_bytes(archive,source_member,digest(expected_audit)))
            log_member = relative_to_prior(audit["log"],old["work"])
            put(history/"imported_audit.log",exact_zip_bytes(archive,log_member,audit["log_sha256"]))
        for record in gate["targets"]:
            if record["status"] != "FAILED_NOT_ACCEPTED":
                continue
            history = work/"prior_run"/"failed"/record["module"].replace(".","_")
            member = "lean/"+relative_to_prior(record["builder_receipt"],old["root"])
            raw = exact_zip_bytes(archive,member,record["builder_receipt_sha256"])
            put(history/"receipt.json",raw)
            built = json.loads(raw)
            put(history/"source.lean",exact_zip_bytes(archive,
                "lean/"+relative_to_prior(built["source_snapshot"],old["root"]),
                record["source_sha256"]))
            for step in built["steps"]:
                member = "lean/"+relative_to_prior(step["log"],old["root"])
                put(history/(step["name"]+".log"),exact_zip_bytes(archive,member,step["log_sha256"]))
        accepted = accepted_rows(work,base224,passed)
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
        validate_imports(parser,raw,row["imports"],new=True)
        put(root/row["target_source_path"],raw)
    put(work/"evidence/target_manifest.json",target_raw)
    put(work/"evidence/registry.json",registry_raw)
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA,"Pinned proof tools differ")
    put(work/"trusted_build.py",pinned(HERE/"build.py",BUILD_SHA))
    pairs = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]}
             for r in accepted]
    intake = {"schema":"p196-exact235-artifact-reuse-intake/v1",
              "status":"EXACT235_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION",
              "created_utc":timestamp(),"artifact_id":17785722002,
              "artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
              "prior_run":51628629922,"prior_job":159582110685,
              "prior_plan_sha256":PRIOR_PLAN_SHA,"prior_intake_sha256":PRIOR_INTAKE_SHA,
              "prior_gate_receipt_sha256":PRIOR_GATE_SHA,
              "original_restoration_sha256":previous.OLD_RESTORATION_SHA,
              "previously_accepted_pair_count":224,"individual_passes_reused":11,
              "individual_imported_endpoint_audits_preserved":24,
              "accepted_source_compilations":0,"accepted_object_replays":0,
              "new_mathematical_credit":False,"reused_pair_count":235,"pairs":pairs}
    atomic_json(work/"intake.json",intake)

    plan = {"schema":"p196-exact235-new-cohort-plan/v1","created_utc":timestamp(),
            "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(root),
            "controller_sha256":sha(__file__),"previous_controller_sha256":PREVIOUS_CONTROLLER_SHA,
            "intake_receipt_sha256":sha(work/"intake.json"),
            "prior_plan_sha256":PRIOR_PLAN_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
            "target_manifest_sha256":NEW_MANIFEST_SHA,"registry_sha256":NEW_REGISTRY_SHA,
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
        "exact_reused_pairs":235,"accepted_to_compile":0,"accepted_replays":0,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work = Path(args.work).resolve()
    plan = json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(plan["schema"] == "p196-exact235-new-cohort-plan/v1"
            and plan["work"] == str(work) and plan["root"] == str(work/"lean")
            and plan["controller_sha256"] == sha(__file__)
            and plan["previous_controller_sha256"] == PREVIOUS_CONTROLLER_SHA
            and plan["prior_plan_sha256"] == PRIOR_PLAN_SHA
            and plan["prior_gate_receipt_sha256"] == PRIOR_GATE_SHA
            and plan["target_manifest_sha256"] == NEW_MANIFEST_SHA
            and plan["registry_sha256"] == NEW_REGISTRY_SHA
            and plan["trusted_build_sha256"] == BUILD_SHA and plan["limits"] == LIMITS
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0
            and plan["new_modules"] == NEW_MODULES and plan["new_endpoints"] == NEW_ENDPOINTS,
            "New cohort plan/control binding differs")
    old,base224,passed,gate = load_prior_controls(work)
    accepted = accepted_rows(work,base224,passed)
    target = json.loads(pinned(work/"evidence/target_manifest.json",NEW_MANIFEST_SHA))
    registry = json.loads(pinned(work/"evidence/registry.json",NEW_REGISTRY_SHA))
    rows = target_rows(target,registry,accepted)
    require(plan["accepted"] == accepted and plan["new_targets"] == rows,
            "Accepted235/new target pins changed")
    intake = json.loads(pinned(work/"intake.json",plan["intake_receipt_sha256"]))
    expected_pairs = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]}
                      for r in accepted]
    require(intake["status"] == "EXACT235_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["prior_plan_sha256"] == PRIOR_PLAN_SHA
            and intake["prior_gate_receipt_sha256"] == PRIOR_GATE_SHA
            and intake["prior_intake_sha256"] == PRIOR_INTAKE_SHA
            and intake["artifact_sha256"] == ARTIFACT_SHA and intake["artifact_bytes"] == ARTIFACT_BYTES
            and intake["accepted_source_compilations"] == intake["accepted_object_replays"] == 0
            and intake["new_mathematical_credit"] is False and intake["reused_pair_count"] == 235
            and intake["previously_accepted_pair_count"] == 224
            and intake["individual_passes_reused"] == 11
            and intake["individual_imported_endpoint_audits_preserved"] == 24
            and intake["pairs"] == expected_pairs,"Fresh235 reuse intake differs")
    require(sha(plan["tools"]["lean"]) == LEAN_SHA
            and sha(plan["tools"]["checker"]) == CHECKER_SHA,"Proof tools changed")
    builder = load_python(work/"trusted_build.py",BUILD_SHA,"p196_exact_original_builder")
    builder.ROOT = work/"lean"
    builder.LEAN = Path(plan["tools"]["lean"])
    builder.CHECKER = Path(plan["tools"]["checker"])
    builder.ENV = dict(os.environ,LEAN_PATH=str(builder.ROOT),
        LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1")
    return work,plan,builder

retain_builder_record = previous.retain_builder_record
quarantine_target = previous.quarantine_target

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
                        "accepted_object_pairs_unchanged":235,"new_objects_checked":len(passed),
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
