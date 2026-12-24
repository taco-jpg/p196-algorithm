#!/usr/bin/env python3
"""Reuse exact270; check twelve pending sources and24 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted270-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "70d6fa0e166e324c13b8ef84429f8ee8bfbd8b53fae706cf75a7b1ded01062b9"
INTAKE_REVIEW_SHA = "e70daab03c02917086f46ee8f13e279af11f038ce2d08de6a0b51a878c498c2a"
SOURCE_REVIEW_SHA = "bd84fc3a1cc7ff956a62e74f86722b4760c0db78e56e1011786f25d1ce54e2e7"
MANIFEST_SHA = "a83e80eb203ec80fb52b2dc0db58de6675632281955bfd61ccfe1dce1141781e"
REGISTRY_SHA = "33bcd90ebd46e480a8c2de855cfd15972d6c5b6329d3d92c0f335de813c5ff45"
SOURCE_TREE_BINDING_SHA = "3bb5304c0d9d9ecb4d2e671e66296da3654579be3bdb2ac1a1be5aeac8968340"
SOURCE_COMMIT = "3f6d89f06acd2cc1c286a4f903fbec5f5abb586d"
SOURCE_TREE = "341cc233be965bac4dbd4869a24048dac528c8e6"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion12-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 270,12,24
ACCEPTED_CONTEXT = json.loads("{\"original_accepted_count\":255,\"original_accepted255_core_sha256\":\"e23d0ddfa22939f76b47dfca3192bc2d0e9e733742abe20bf0236311d2308606\",\"accepted270_core_sha256\":\"d1559374bf2c7ba33851ef100a13a1eb7dce2626d50b5715175216c89543ebcf\",\"accepted_core_path\":\"accepted270_core.json\",\"whole_prior_gates_passed\":false,\"reused_new_successes\":15,\"reused_new_endpoint_audits\":34,\"cohorts\":[{\"label\":\"completion16\",\"run\":51649747803,\"job\":159652486107,\"artifact\":{\"bytes\":118186420,\"id\":17793178484,\"sha256\":\"5edefd8a41d0f6b20dfa53614a43c4774304f3bf2983fff4606d59faa8e91e70\"},\"passed\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthTwoOpening\",\"P196.UniformCapLeftTailDynamics.RootEightFifthTwoIntersection\",\"P196.UniformCapLeftTailDynamics.RootEightFifthTwoSixthExclusion\",\"P196.UniformCapLeftTailDynamics.RootEightFifthSixHighZeroArithmetic\",\"P196.UniformCapLeftTailDynamics.RootEightFifthSixHighZeroOpening\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourArithmetic\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourEarly\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourMiddle\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourLate\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFour\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveWitness\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixPrecedingWitnesses\"],\"passed_endpoints\":30,\"failed\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain\",\"P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFifthDomain\"],\"blocked\":[\"P196.UniformCapLeftTailDynamics.RootEightPhaseThreeTwelveFifthDomain\"],\"gate_sha256\":\"bba55aa2fd79a6ed3752f3c046c88842bc26899b970496f821078e89eb3d6dd0\"},{\"label\":\"coupling3\",\"run\":51651540049,\"job\":159658538970,\"artifact\":{\"bytes\":114588559,\"id\":17795185617,\"sha256\":\"e77a75edb6be91df145679017af783c6057b13a816c347a63f832075032993ee\"},\"passed\":[\"P196.UniformCapLeftTailDynamics.RootEightFifthFourSixthDomain\",\"P196.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges\"],\"passed_endpoints\":4,\"failed\":[\"P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling\"],\"blocked\":[],\"gate_sha256\":\"56d424d7d7e8fb265369832fe65e70d12e686ce67049d05ce5a1619889b32af4\"}],\"object_intake_review\":\"Separate parent-owned accepted270 adapter; this packet neither copies nor runs an accepted object.\"}")
TARGET_SCOPE = json.loads("{\"repaired_failed\":3,\"previously_blocked\":1,\"new_fifth_one_phase3\":4,\"new_fifth_six_seventh\":2,\"new_fifth_one_seventh\":2,\"accepted_compiler_calls\":0,\"accepted_checker_calls\":0,\"new_finite_queries\":0,\"p196_decided\":false}")

def load_intake():
    path = INTAKE_DIR/"intake_reuse270.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed270 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion12_intake",path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

intake_adapter = load_intake()
helpers = intake_adapter.helpers
original = helpers.original
sha,digest,require,pinned = helpers.sha,helpers.digest,helpers.require,helpers.pinned
put,atomic_json,timestamp = helpers.put,helpers.atomic_json,helpers.timestamp
load_python,validate_imports = helpers.load_python,helpers.validate_imports
check_sources,check_objects = helpers.check_sources,helpers.check_objects
run_process,parse_axioms,ALLOWED_AXIOMS = helpers.run_process,helpers.parse_axioms,helpers.ALLOWED_AXIOMS
BUILD_SHA,PARSER_SHA = helpers.BUILD_SHA,helpers.PARSER_SHA
LEAN_SHA,CHECKER_SHA,LIMITS = helpers.LEAN_SHA,helpers.CHECKER_SHA,helpers.LIMITS
PRIOR_GATE_SHA = intake_adapter.COHORTS[1]["files"]["gate_receipt.json"]["sha256"]
retain_builder_record,quarantine_target = helpers.retain_builder_record,helpers.quarantine_target

def reviews():
    s = json.loads(pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA))
    r = json.loads(pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA))
    require(s["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and s["manifest_sha256"] == MANIFEST_SHA and s["registry_sha256"] == REGISTRY_SHA
            and s["accepted270_core_sha256"] == intake_adapter.CORE270_SHA
            and s["scope"]["accepted_pairs"] == ACCEPTED_COUNT
            and s["scope"]["new_modules"] == NEW_MODULES
            and s["scope"]["new_endpoint_audits"] == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_CODE_AND_ORIGINAL_RECEIPT_BINDING_ONLY"
            and r["adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["core270_sha256"] == intake_adapter.CORE270_SHA
            and r["original_gate_sha256"] == PRIOR_GATE_SHA
            and r["cohort_bindings_sha256"] == intake_adapter.CONFIG_SHA
            and r["original_completion16_gate_sha256"] == intake_adapter.COHORTS[0]["files"]["gate_receipt.json"]["sha256"],"Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "PASS_IMMUTABLE_TREE_BINDING_SOURCE_ONLY"
            and b["commit"] == SOURCE_COMMIT and b["tree"] == SOURCE_TREE
            and b["prefix"] == SOURCE_PREFIX
            and b["parent"] == "0502d6aacb04afe6cbe880a647624f938a543123"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["local_source_interface_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted270_core_sha256"] == intake_adapter.CORE270_SHA
            and b["scope"]["accepted_core"] == ACCEPTED_COUNT
            and b["scope"]["new_sources"] == NEW_MODULES
            and b["scope"]["endpoints"] == NEW_ENDPOINTS
            and b["scope"]["published_files"] == len(b["files"]) == 49
            and sum(f["bytes"] for f in b["files"]) == b["scope"]["total_bytes"] == 419876
            and len({f["path"] for f in b["files"]}) == 49
            and all(f["exact"] is True for f in b["files"])
            and all(value is True for value in b["checks"].values())
            and all(value == 0 for value in b["limits"].values())
            and b["p196_decided"] is False,"Immutable source tree binding differs")
    return s,r

def target_rows(target,registry,accepted):
    review,_ = reviews()
    require(target["schema"] == "p196-source-only-completion12-v1"
            and target["status"] == "SOURCE_ONLY_ALL_NEW_PROOF_CHECKS_PENDING"
            and target["accepted_count"] == ACCEPTED_COUNT
            and target["new_module_count"] == len(target["targets"]) == NEW_MODULES
            and target["endpoint_audit_count"] == NEW_ENDPOINTS
            and target["total_module_count"] == ACCEPTED_COUNT+NEW_MODULES,"Cohort scope differs")
    require(target["accepted_context"] == ACCEPTED_CONTEXT,"Original acceptance lineage differs")
    require(target["scope"] == TARGET_SCOPE,"Mathematical boundary differs")
    by_name = {r["module"]:r for r in accepted}
    require(len(accepted) == len(by_name) == ACCEPTED_COUNT,"Accepted count differs")
    direct = target["accepted_direct_dependencies"]
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 13,
            "Reviewed direct boundary differs")
    for row in direct:
        require(row["module"] in by_name and all(row[k] == by_name[row["module"]][k]
            for k in ["module","source_sha256","object_sha256","imports"]),
            "Accepted dependency tuple differs")
    names = set(by_name)
    rows,endpoints = copy.deepcopy(target["targets"]),[]
    for row in rows:
        name = row["module"]
        require(original.MODULE_RE.fullmatch(name) and name not in names
                and row["target_source_path"] == name.replace(".","/")+".lean"
                and row["source_path"] == "source_text/"+row["target_source_path"]+".txt",
                "New target path/name differs")
        require(all(not d.startswith("P196.") or d in names for d in row["imports"]),
                "New source dependency order differs")
        require(row["endpoints"] and all(original.MODULE_RE.fullmatch(e)
                for e in row["endpoints"]),"Invalid registered endpoint")
        names.add(name)
        endpoints.extend(row["endpoints"])
    require(rows == review["source_bindings"],"Reviewed sources differ")
    needed = {d for row in rows for d in row["imports"] if d in by_name}
    require(needed == {r["module"] for r in direct},"Direct dependency set differs")
    require(set(registry) == {"Completion12"},"Unexpected registry group")
    entry = registry["Completion12"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact24 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact270-completion12-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core270_sha256":intake_adapter.CORE270_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_bindings_sha256":intake_adapter.CONFIG_SHA,
        "prior_completion16_gate_receipt_sha256":intake_adapter.COHORTS[0]["files"]["gate_receipt.json"]["sha256"],
        "target_manifest_sha256":MANIFEST_SHA,"registry_sha256":REGISTRY_SHA,
        "source_interface_review_sha256":SOURCE_REVIEW_SHA,"intake_review_sha256":INTAKE_REVIEW_SHA,
        "source_tree_binding_sha256":SOURCE_TREE_BINDING_SHA,
        "source_commit":SOURCE_COMMIT,"source_tree":SOURCE_TREE,
        "trusted_build_sha256":BUILD_SHA,"accepted_to_restore":[],
        "accepted_source_compilations":0,"accepted_object_replays":0,"limits":LIMITS,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS}

def prepare(args):
    work,package = Path(args.work).resolve(),Path(args.target_package).resolve()
    for frozen in [HERE,INTAKE_DIR,package]:
        require(work != frozen and work not in frozen.parents and frozen not in work.parents,
                "Fresh work overlaps frozen inputs")
    target_raw = pinned(package/"manifest.json",MANIFEST_SHA)
    registry_raw = pinned(package/"registry.json",REGISTRY_SHA)
    target,registry = json.loads(target_raw),json.loads(registry_raw)
    reviews()
    lean,checker = Path(args.lean).resolve(),Path(args.checker).resolve()
    require(sha(lean) == LEAN_SHA and sha(checker) == CHECKER_SHA,"Pinned tools differ")
    intake_adapter.prepare(SimpleNamespace(artifact=args.prior_artifact,
        coupling_artifact=args.coupling_artifact,work=str(work)))
    put(work/"reuse_prepare_status.json",(work/"prepare_status.json").read_bytes())
    intake_sha = sha(work/"intake.json")
    accepted = intake_adapter.read_intake(work,intake_sha)
    rows = target_rows(target,registry,accepted)
    root = work/"lean"
    parser = load_python(work/"evidence/prior255/lean_source.py",PARSER_SHA,"p196_completion12_parser")
    for row in rows:
        raw = pinned(original.safe_path(package,row["source_path"]),row["source_sha256"])
        require(len(raw) == row["source_utf8_bytes"],"New source byte count differs")
        validate_imports(parser,raw,row["imports"],new=True)
        put(root/row["target_source_path"],raw)
    for name,raw in [("target_manifest.json",target_raw),("registry.json",registry_raw),
            ("source_interface_review.json",pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA)),
            ("intake_independent_review.json",pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA)),
            ("source_tree_binding.json",pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))]:
        put(work/"evidence"/name,raw)
    plan = dict(plan_binding(work),created_utc=timestamp(),intake_receipt_sha256=intake_sha,
        accepted=accepted,new_targets=rows,
        tools={"lean":str(lean),"lean_sha256":LEAN_SHA,"checker":str(checker),"checker_sha256":CHECKER_SHA})
    atomic_json(work/"plan.json",plan)
    check_sources(root,plan)
    check_objects(root,{r["module"]:r["object_sha256"] for r in accepted})
    atomic_json(work/"prepare_status.json",{"status":"PREPARED_NO_PROOF_EXECUTION",
        "plan_sha256":sha(work/"plan.json"),"intake_receipt_sha256":intake_sha,
        "exact_reused_pairs":ACCEPTED_COUNT,"accepted_to_compile":0,"accepted_replays":0,
        "new_modules":NEW_MODULES,"new_endpoints":NEW_ENDPOINTS})
    print((work/"prepare_status.json").read_text(),end="")

def read_plan(args):
    work = Path(args.work).resolve()
    plan = json.loads(pinned(work/"plan.json",args.plan_sha256))
    require(all(plan[k] == v for k,v in plan_binding(work).items()),"Plan/control binding differs")
    accepted = intake_adapter.read_intake(work,plan["intake_receipt_sha256"])
    target = json.loads(pinned(work/"evidence/target_manifest.json",MANIFEST_SHA))
    registry = json.loads(pinned(work/"evidence/registry.json",REGISTRY_SHA))
    pinned(work/"evidence/source_interface_review.json",SOURCE_REVIEW_SHA)
    pinned(work/"evidence/intake_independent_review.json",INTAKE_REVIEW_SHA)
    pinned(work/"evidence/source_tree_binding.json",SOURCE_TREE_BINDING_SHA)
    rows = target_rows(target,registry,accepted)
    require(plan["accepted"] == accepted and plan["new_targets"] == rows,"Target plan differs")
    require(plan["tools"]["lean_sha256"] == LEAN_SHA and plan["tools"]["checker_sha256"] == CHECKER_SHA
            and sha(plan["tools"]["lean"]) == LEAN_SHA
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
                        "accepted_object_pairs_unchanged":ACCEPTED_COUNT,"new_objects_checked":len(passed),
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
    p = sub.add_parser("prepare")
    for key in ["prior-artifact","coupling-artifact","target-package","work","lean","checker"]:
        p.add_argument("--"+key,required=True)
    p = sub.add_parser("targets")
    p.add_argument("--work",required=True)
    p.add_argument("--plan-sha256",required=True)
    args = parser.parse_args()
    if args.mode == "prepare":
        prepare(args)
    else:
        gate_targets(args)

if __name__ == "__main__":
    main()
