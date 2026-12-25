#!/usr/bin/env python3
"""Reuse exact224 accepted objects; gate17 targets with one reviewed proof-only overlay."""
import argparse
import copy
import importlib.util
import json
import os
from pathlib import Path
import sys
import zipfile

HERE = Path(__file__).resolve().parent
ORIGINAL_RUNNER_SHA = "09f1e888ebbe9944a0f15f5961e22e12b5bcad1da23cf5fd097fd32d100e5221"
ARTIFACT_SHA = "32304551eeb8ccd1c2060a6db7987ba1dd2ebef165312850a1b3d530e897b2d8"
ARTIFACT_BYTES = 92349481
OLD_PLAN_SHA = "ab6717ca26320195b65e7ac7c102f92ac0007681bb5c4fe00405839de28f1876"
OLD_RESTORATION_SHA = "7cbfa56623501b06c8f963e1b6ea9d28f90cef5a8afcea6c23026993af0d2381"
OLD_GATE_SHA = "2eda1109ca8d9eb20a5862d085c00ac8fea8351b297c691bdc95eff53b6f6d73"
OLD_FAILURE_SHA = "66b29f393f233856dfcfe38041d2a1cfadb25857147c41dcb04e30b67b7b171d"
OLD_LOG_SHA = "549fb205c2fb102c05483d7bc8345eff2f11dbd525171f66358013a4765c4353"
OLD_PREPARE_SHA = "89f5bfaabc3681410b17b0fafeeb48f583c215accf4367ed0f13191dc799bfc4"
OVERLAY_MODULE = "P196.UniformCapLeftTailDynamics.RootEightClosingOneEdges"
OLD_SOURCE_SHA = "7185cd921077666d3a48ced4254d8f4ec7a59d4cfbb46f8cea308dd44b76ca0d"
OVERLAY_SHA = "58c768e7fd1b146a4c8c0ae29421585a60db93e356134838d3f8e4777785ca58"
OVERLAY_COMMIT = "6ed558c09c68bb81c293030e1c17b25523f2c891"
OLD_SITE = b"    rw [hsame]\n    simp\n  have hB"
NEW_SITE = b"    rw [hsame]\n    exact List.take_left\n  have hB"
LIMITS = {"address_space_bytes":8589934592,"cpu_seconds":1200,
          "wall_seconds":1200,"lean_threads":1}

def original_module():
    import hashlib
    path = HERE / "original_runner.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != ORIGINAL_RUNNER_SHA:
        raise ValueError("Original controller hash differs")
    spec = importlib.util.spec_from_file_location("p196_original_runner", path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

original = original_module()
sha, digest, require, pinned = original.sha, original.digest, original.require, original.pinned
atomic_json, put, timestamp = original.atomic_json, original.put, original.timestamp
exact_zip_bytes, load_python = original.exact_zip_bytes, original.load_python
validate_imports, check_sources = original.validate_imports, original.check_sources
check_objects, run_process = original.check_objects, original.run_process
parse_axioms, ALLOWED_AXIOMS = original.parse_axioms, original.ALLOWED_AXIOMS
BUILD_SHA, PARSER_SHA = original.BUILD_SHA, original.PARSER_SHA
LEAN_SHA, CHECKER_SHA = original.LEAN_SHA, original.CHECKER_SHA

PRIOR_FILES = {
 "plan.json":("plan.json",OLD_PLAN_SHA),
 "prepare_status.json":("prepare_status.json",OLD_PREPARE_SHA),
 "restoration_receipt.json":("restoration/receipt.json",OLD_RESTORATION_SHA),
 "new_target_gate_receipt.json":("new_target_gate/receipt.json",OLD_GATE_SHA),
 "failed_receipt.json":("lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingOneEdges/20261224T163300396229Z/receipt.json",OLD_FAILURE_SHA),
 "failed_compile.log":("lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingOneEdges/20261224T163300396229Z/compile.log",OLD_LOG_SHA),
 "accepted_manifest.json":("evidence/accepted_manifest.json",original.BASE_SHA),
 "target_manifest.json":("evidence/target_manifest.json",original.TARGET_SHA),
 "registry.json":("evidence/registry.json",original.REGISTRY_SHA)
}

def prior_controls(prior):
    data = {}
    for name, (_, wanted) in PRIOR_FILES.items():
        raw = pinned(prior / name, wanted)
        if name.endswith(".json"):
            data[name] = json.loads(raw)
    old, base, target = data["plan.json"], data["accepted_manifest.json"], data["target_manifest.json"]
    restoration, failed = data["restoration_receipt.json"], data["failed_receipt.json"]
    require(old["controller_sha256"] == ORIGINAL_RUNNER_SHA
            and old["accepted_manifest_sha256"] == original.BASE_SHA
            and old["target_manifest_sha256"] == original.TARGET_SHA
            and old["registry_sha256"] == original.REGISTRY_SHA
            and old["trusted_build_sha256"] == BUILD_SHA
            and old["limits"] == LIMITS, "Prior control bindings differ")
    require(len(old["accepted"]) == 224 and len(base["modules"]) == 222
            and len(target["additional_accepted_support"]) == 2
            and old["new_targets"] == target["targets"]
            and len(target["targets"]) == 17, "Prior accepted/new scope differs")
    require(restoration["status"] == "EXACT224_OBJECT_BYTES_READY_ZERO_NEW_MATHEMATICS"
            and restoration["plan_sha256"] == OLD_PLAN_SHA
            and restoration["restored_modules"] == old["accepted_to_restore"]
            and len(restoration["restored_modules"]) == 85
            and restoration["available_accepted_pairs"] == 224
            and restoration["new_mathematical_credit"] is False
            and restoration["official_replays"] == 0, "Prior restoration is not exact")
    pins = {r["module"]:r for r in old["accepted"]}
    require(len(pins) == 224 and len(restoration["steps"]) == 85,
            "Prior restoration module set differs")
    require([r["module"] for r in restoration["steps"]] == old["accepted_to_restore"],
            "Prior restoration order differs")
    for step in restoration["steps"]:
        row = pins[step["module"]]
        require(step["exit_code"] == 0 and step["source_sha256"] == row["source_sha256"]
                and step["expected_object_sha256"] == step["observed_object_sha256"] == row["object_sha256"],
                "Prior restored object/source pin differs")
    require(failed["module"] == OVERLAY_MODULE and failed["source_sha256"] == OLD_SOURCE_SHA
            and failed["passed"] is False and failed["source_unchanged"] is True
            and len(failed["steps"]) == 1 and failed["steps"][0]["name"] == "compile"
            and failed["steps"][0]["exit_code"] == 1
            and failed["steps"][0]["log_sha256"] == OLD_LOG_SHA,
            "Prior first-target failure differs")
    gate = data["new_target_gate_receipt.json"]
    require(gate["status"] == "FAILED_OR_INTERRUPTED_NOT_ACCEPTED"
            and gate["plan_sha256"] == OLD_PLAN_SHA
            and gate["restoration_receipt_sha256"] == OLD_RESTORATION_SHA
            and gate["targets"] == [{"module":OVERLAY_MODULE,
                "source_sha256":OLD_SOURCE_SHA,"endpoints":target["targets"][0]["endpoints"],
                "status":"INCOMPLETE"}], "Prior gate scope differs")
    return old, base, target, data["registry.json"]

def planned_rows(old, base, target, registry):
    emitted = set()
    accepted = copy.deepcopy(old["accepted"])
    for index, row in enumerate(accepted):
        expected = (base["modules"][index] if index < 222
                    else target["additional_accepted_support"][index-222])
        keys = ["module","source_sha256","object_sha256"] + (["imports"] if index < 222 else [])
        require(all(row[k] == expected[k] for k in keys), "Accepted pin differs")
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in original.EXCLUDED
                and name not in emitted, "Invalid/duplicate/unknown accepted module")
        relative = name.replace(".","/")
        require(row["source_relative"] == relative+".lean"
                and row["object_relative"] == relative+".olean", "Accepted relative path differs")
        if index >= 222:
            expected_imports = (["P196.UniformCapAccounting.AutomaticWidth"] if index == 222
                               else ["P196.UniformCapLeftTailDynamics.LeftForwardCheck"])
            require(row["imports"] == expected_imports, "Accepted support imports differ")
        require(all(not d.startswith("P196.") or d in emitted for d in row["imports"]),
                "Accepted dependency order differs")
        row["recovery_action"] = "EXACT_PRIOR_ARTIFACT_BYTES_REUSED_NO_PROOF_EXECUTION"
        emitted.add(name)
    rows = copy.deepcopy(target["targets"])
    require(len(registry) == 17 and rows[0]["module"] == OVERLAY_MODULE
            and rows[0]["source_sha256"] == OLD_SOURCE_SHA, "Overlay target differs")
    rows[0]["source_sha256"] = OVERLAY_SHA
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in original.EXCLUDED
                and name not in emitted, "Invalid/duplicate/unknown target")
        require(row["target_source_path"] == name.replace(".","/")+".lean",
                "Target path differs")
        require(all(not d.startswith("P196.") or d in emitted for d in row["imports"]),
                "Target dependency order differs")
        entry = registry[name.rsplit(".",1)[-1]]
        require(entry["modules"] == entry["roots"] == [name]
                and entry["endpoints"] == row["endpoints"]
                and entry["endpoint_modules"] == {e:name for e in row["endpoints"]}
                and all(original.MODULE_RE.fullmatch(e) for e in row["endpoints"]),
                "Target endpoint registry differs")
        emitted.add(name)
    require(len(emitted) == 241 and sum(len(r["endpoints"]) for r in rows) == 33,
            "Exact241/33 scope differs")
    return accepted, rows

def prepare(args):
    work = Path(args.work).resolve()
    archive_path = Path(args.prior_artifact).resolve()
    require(work != HERE and work not in HERE.parents and HERE not in work.parents,
            "Work overlaps immutable controller")
    require(work not in archive_path.parents and work != archive_path,
            "Work overlaps prior artifact")
    require(archive_path.stat().st_size == ARTIFACT_BYTES and sha(archive_path) == ARTIFACT_SHA,
            "Prior run artifact differs")
    work.mkdir(parents=True, exist_ok=False)
    atomic_json(work / "prepare_status.json", {"status":"INCOMPLETE","proof_execution":False})
    prior = work / "prior"
    prior.mkdir()
    root = work / "lean"
    root.mkdir()
    parser = load_python(HERE / "lean_source.py",PARSER_SHA,"p196_reuse_parser")
    overlay_raw = pinned(args.overlay,OVERLAY_SHA)
    with zipfile.ZipFile(archive_path) as archive:
        for name, (member,wanted) in PRIOR_FILES.items():
            put(prior/name,exact_zip_bytes(archive,member,wanted))
        old,base,target,registry = prior_controls(prior)
        accepted,rows = planned_rows(old,base,target,registry)
        pairs = []
        for row in accepted:
            source_raw = exact_zip_bytes(archive,"lean/"+row["source_relative"],row["source_sha256"])
            validate_imports(parser,source_raw,row["imports"])
            object_raw = exact_zip_bytes(archive,"lean/"+row["object_relative"],row["object_sha256"])
            put(root/row["source_relative"],source_raw)
            put(root/row["object_relative"],object_raw)
            pairs.append({"module":row["module"],"source_sha256":digest(source_raw),
                          "object_sha256":digest(object_raw),"imports":row["imports"]})
        for original_row,row in zip(target["targets"],rows):
            raw = exact_zip_bytes(archive,"lean/"+original_row["target_source_path"],
                                  original_row["source_sha256"])
            if row["module"] == OVERLAY_MODULE:
                require(raw.count(OLD_SITE) == 1 and raw.replace(OLD_SITE,NEW_SITE,1) == overlay_raw,
                        "Overlay is not the unique reviewed one-line proof repair")
                put(prior/"RootEightClosingOneEdges_7185.lean",raw)
                raw = overlay_raw
            require(digest(raw) == row["source_sha256"],"New target bytes differ")
            validate_imports(parser,raw,row["imports"],new=True)
            put(root/row["target_source_path"],raw)
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA,"Pinned proof tools differ")
    put(work/"trusted_build.py",pinned(HERE/"build.py",BUILD_SHA))
    intake = {"schema":"p196-exact224-artifact-reuse-intake/v1",
              "status":"EXACT224_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION",
              "created_utc":timestamp(),"artifact_id":17784667000,
              "artifact_sha256":ARTIFACT_SHA,"artifact_bytes":ARTIFACT_BYTES,
              "prior_run":51625073483,"prior_job":159570240989,
              "prior_plan_sha256":OLD_PLAN_SHA,
              "prior_restoration_receipt_sha256":OLD_RESTORATION_SHA,
              "prior_failed_gate_receipt_sha256":OLD_GATE_SHA,
              "prior_first_target_receipt_sha256":OLD_FAILURE_SHA,
              "accepted_source_compilations":0,"accepted_object_replays":0,
              "new_mathematical_credit":False,"reused_pair_count":len(pairs),"pairs":pairs}
    atomic_json(work/"intake.json",intake)
    plan = {"schema":"p196-exact224-reuse-new17-plan/v1","created_utc":timestamp(),
            "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(root),
            "controller_sha256":sha(__file__),"original_controller_sha256":ORIGINAL_RUNNER_SHA,
            "intake_receipt_sha256":sha(work/"intake.json"),
            "original_plan_sha256":OLD_PLAN_SHA,"original_restoration_sha256":OLD_RESTORATION_SHA,
            "accepted_manifest_sha256":original.BASE_SHA,"target_manifest_sha256":original.TARGET_SHA,
            "registry_sha256":original.REGISTRY_SHA,"trusted_build_sha256":BUILD_SHA,
            "first_source_overlay":{"module":OVERLAY_MODULE,"original_source_sha256":OLD_SOURCE_SHA,
                                    "source_sha256":OVERLAY_SHA,"commit":OVERLAY_COMMIT},
            "accepted":accepted,"new_targets":rows,"accepted_to_restore":[],
            "accepted_source_compilations":0,"accepted_object_replays":0,
            "tools":{"lean":str(lean),"lean_sha256":LEAN_SHA,
                     "checker":str(checker),"checker_sha256":CHECKER_SHA},
            "limits":LIMITS,"excluded_unknown_modules":sorted(original.EXCLUDED)}
    atomic_json(work/"plan.json",plan)
    check_sources(root,plan)
    check_objects(root,{r["module"]:r["object_sha256"] for r in accepted})
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
                "plan_sha256":sha(work/"plan.json"),"intake_receipt_sha256":sha(work/"intake.json"),
                "exact_reused_pairs":224,"accepted_to_compile":0,"accepted_replays":0,
                "new_modules":17,"new_endpoints":33})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work = Path(args.work).resolve()
    plan = json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(plan["schema"] == "p196-exact224-reuse-new17-plan/v1"
            and plan["work"] == str(work) and plan["root"] == str(work/"lean")
            and plan["controller_sha256"] == sha(__file__)
            and plan["original_controller_sha256"] == ORIGINAL_RUNNER_SHA
            and plan["original_plan_sha256"] == OLD_PLAN_SHA
            and plan["original_restoration_sha256"] == OLD_RESTORATION_SHA
            and plan["accepted_manifest_sha256"] == original.BASE_SHA
            and plan["target_manifest_sha256"] == original.TARGET_SHA
            and plan["registry_sha256"] == original.REGISTRY_SHA
            and plan["trusted_build_sha256"] == BUILD_SHA
            and plan["limits"] == LIMITS
            and plan["accepted_to_restore"] == []
            and plan["accepted_source_compilations"] == plan["accepted_object_replays"] == 0,
            "Reuse plan/control binding differs")
    require(plan["first_source_overlay"] == {
        "module":OVERLAY_MODULE,"original_source_sha256":OLD_SOURCE_SHA,
        "source_sha256":OVERLAY_SHA,"commit":OVERLAY_COMMIT},
        "Proof-only source overlay changed")
    old,base,target,registry = prior_controls(work/"prior")
    accepted,rows = planned_rows(old,base,target,registry)
    require(plan["accepted"] == accepted and plan["new_targets"] == rows,
            "Plan accepted/target pins changed")
    intake = json.loads(pinned(work/"intake.json",plan["intake_receipt_sha256"]))
    expected_pairs = [{k:r[k] for k in ["module","source_sha256","object_sha256","imports"]}
                      for r in accepted]
    require(intake["status"] == "EXACT224_REUSED_ZERO_ACCEPTED_PROOF_EXECUTION"
            and intake["prior_plan_sha256"] == OLD_PLAN_SHA
            and intake["prior_restoration_receipt_sha256"] == OLD_RESTORATION_SHA
            and intake["artifact_sha256"] == ARTIFACT_SHA and intake["artifact_bytes"] == ARTIFACT_BYTES
            and intake["accepted_source_compilations"] == intake["accepted_object_replays"] == 0
            and intake["new_mathematical_credit"] is False
            and intake["reused_pair_count"] == 224 and intake["pairs"] == expected_pairs,
            "Fresh reuse intake differs")
    require(sha(plan["tools"]["lean"]) == LEAN_SHA
            and sha(plan["tools"]["checker"]) == CHECKER_SHA,"Proof tools changed")
    builder = load_python(work/"trusted_build.py",BUILD_SHA,"p196_exact_original_builder")
    builder.ROOT = work/"lean"
    builder.LEAN = Path(plan["tools"]["lean"])
    builder.CHECKER = Path(plan["tools"]["checker"])
    builder.ENV = dict(os.environ,LEAN_PATH=str(builder.ROOT),
                       LEAN_SYSROOT=str(builder.LEAN.parent.parent),LEAN_NUM_THREADS="1")
    return work,plan,builder

def retain_builder_record(builder,row,record):
    directory = builder.ROOT/"verification"/row["module"].replace(".","_")
    receipts = sorted(directory.glob("*/receipt.json")) if directory.is_dir() else []
    require(len(receipts) <= 1,"Unexpected prior target attempt; refusing silent retry")
    if not receipts:
        return None
    path = receipts[0].resolve()
    require(builder.ROOT in path.parents,"Builder receipt escapes isolated closure")
    receipt = json.loads(path.read_text())
    require(receipt["module"] == row["module"] and receipt["source_sha256"] == row["source_sha256"],
            "Builder receipt source/module binding differs")
    snapshot = Path(receipt["source_snapshot"]).resolve()
    require(builder.ROOT in snapshot.parents and sha(snapshot) == row["source_sha256"],
            "Builder source snapshot differs")
    record.update({"builder_receipt":str(path),"builder_receipt_sha256":sha(path)})
    return receipt

def quarantine_target(target,directory,name,record):
    if target.exists():
        require(target.is_file() and not target.is_symlink(),"Invalid failed target object")
        destination = directory/"quarantine"/(name.replace(".","_")+".olean")
        destination.parent.mkdir(parents=True,exist_ok=True)
        require(not destination.exists(),"Quarantine object already exists")
        wanted = sha(target)
        target.rename(destination)
        require(sha(destination) == wanted and not target.exists(),"Quarantine preservation failed")
        record["quarantined_object"] = {"path":str(destination),"sha256":wanted,
                                        "bytes":destination.stat().st_size,"accepted":False}

def gate_targets(args):
    work,plan,builder = read_plan(args)
    directory = work/"new_target_gate"
    directory.mkdir(exist_ok=False)
    receipt = {"schema":"p196-new17-independent-target-gate/v1","status":"INCOMPLETE",
               "plan_sha256":args.plan_sha256,"started_utc":timestamp(),
               "intake_receipt_sha256":plan["intake_receipt_sha256"],
               "prior_restoration_receipt_sha256":OLD_RESTORATION_SHA,
               "accepted_dependency_compilations_in_this_gate":0,"accepted_dependency_replays":0,
               "requested_new_modules":[r["module"] for r in plan["new_targets"]],
               "requested_endpoint_audits":33,"targets":[],"p196_decided":False}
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
        complete = len(receipt["targets"]) == len(passed) == 17 and audits == 33
        receipt.update({"status":"PASSED" if complete else "FAILED_INDIVIDUAL_RESULTS_PRESERVED",
                        "accepted_object_pairs_unchanged":224,"new_objects_checked":len(passed),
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
    prep = sub.add_parser("prepare")
    for key in ["prior-artifact","overlay","work","lean","checker"]:
        prep.add_argument("--"+key,required=True)
    targets = sub.add_parser("targets")
    targets.add_argument("--work",required=True)
    targets.add_argument("--plan-sha256",required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args)
    else:
        gate_targets(args)

if __name__ == "__main__":
    main()
