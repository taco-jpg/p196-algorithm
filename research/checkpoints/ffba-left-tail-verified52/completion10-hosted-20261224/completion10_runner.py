#!/usr/bin/env python3
"""Reuse exact278; check ten pending sources and17 endpoints."""
import argparse,copy,hashlib,importlib.util,json,os
from pathlib import Path
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
INTAKE_DIR = HERE.parent/"accepted278-intake-controls-20261224"
INTAKE_ADAPTER_SHA = "5c37a2ce2e4bd0a6dacc65d9d92f58de5184528a6568e5bac357e125a14c503c"
INTAKE_REVIEW_SHA = "deb574b5f9011e120a500550b340c01801b2a3595c15a55b3017463ca160a8a6"
SOURCE_REVIEW_SHA = "bdc8011e7b582f0f5284e1e2c2f429143e2d1f62989aeb21119807d408c80e53"
MANIFEST_SHA = "8fc202864907c4195e2ec65e606028104b95952becde3b9c6e666eb755b5fb01"
REGISTRY_SHA = "23939a9e402e046673a1949d62d7beb28dec30bae543b393efc9f7c69b43b34c"
SOURCE_TREE_BINDING_SHA = "d58e08f1037e98651fc71f7391b7831740dee40e0b2927271a57fe3923512856"
SOURCE_COMMIT = "4b3ed8991f1cbda25f7881ea7de063fa45e34595"
SOURCE_TREE = "527d0ab5da186bf991d29502bbae9ad7ec339abb"
SOURCE_PREFIX = "research/checkpoints/ffba-left-tail-verified52/completion10-source-20261224"
ACCEPTED_COUNT,NEW_MODULES,NEW_ENDPOINTS = 278,10,17
ACCEPTED_CONTEXT = json.loads('{"accepted278_core_sha256":"5dc2cfc0c18d81afe8786cf9e05f586f31aa67061f9e600b054451c33899f246","accepted_core_path":"accepted278_core.json","previous_accepted_count":270,"accepted270_core_sha256":"d1559374bf2c7ba33851ef100a13a1eb7dce2626d50b5715175216c89543ebcf","original_accepted270_lineage":{"original_accepted_count":255,"original_accepted255_core_sha256":"e23d0ddfa22939f76b47dfca3192bc2d0e9e733742abe20bf0236311d2308606","accepted270_core_sha256":"d1559374bf2c7ba33851ef100a13a1eb7dce2626d50b5715175216c89543ebcf","accepted_core_path":"accepted270_core.json","whole_prior_gates_passed":false,"reused_new_successes":15,"reused_new_endpoint_audits":34,"cohorts":[{"label":"completion16","run":51649747803,"job":159652486107,"artifact":{"bytes":118186420,"id":17793178484,"sha256":"5edefd8a41d0f6b20dfa53614a43c4774304f3bf2983fff4606d59faa8e91e70"},"passed":["P196.UniformCapLeftTailDynamics.RootEightFifthTwoOpening","P196.UniformCapLeftTailDynamics.RootEightFifthTwoIntersection","P196.UniformCapLeftTailDynamics.RootEightFifthTwoSixthExclusion","P196.UniformCapLeftTailDynamics.RootEightFifthSixHighZeroArithmetic","P196.UniformCapLeftTailDynamics.RootEightFifthSixHighZeroOpening","P196.UniformCapLeftTailDynamics.RootEightPhaseNineLate","P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourArithmetic","P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourEarly","P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourMiddle","P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFourLate","P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFour","P196.UniformCapLeftTailDynamics.RootEightClosingSixTwelveWitness","P196.UniformCapLeftTailDynamics.RootEightClosingSixPrecedingWitnesses"],"passed_endpoints":30,"failed":["P196.UniformCapLeftTailDynamics.RootEightFifthSixSixthDomain","P196.UniformCapLeftTailDynamics.RootEightPhaseFourSixFifthDomain"],"blocked":["P196.UniformCapLeftTailDynamics.RootEightPhaseThreeTwelveFifthDomain"],"gate_sha256":"bba55aa2fd79a6ed3752f3c046c88842bc26899b970496f821078e89eb3d6dd0"},{"label":"coupling3","run":51651540049,"job":159658538970,"artifact":{"bytes":114588559,"id":17795185617,"sha256":"e77a75edb6be91df145679017af783c6057b13a816c347a63f832075032993ee"},"passed":["P196.UniformCapLeftTailDynamics.RootEightFifthFourSixthDomain","P196.UniformCapLeftTailDynamics.RootEightClosingSixPrefixEdges"],"passed_endpoints":4,"failed":["P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling"],"blocked":[],"gate_sha256":"56d424d7d7e8fb265369832fe65e70d12e686ce67049d05ce5a1619889b32af4"}],"object_intake_review":"Separate parent-owned accepted270 adapter; this packet neither copies nor runs an accepted object."},"completion12":{"run":51655579941,"job":159671996133,"artifact_id":17797076364,"artifact_sha256":"9d43a496e471ee9a240041f3de2cad7d26856b31b002782e00ce4c28e66e049b","artifact_bytes":126447082,"source_commit":"fe39bd10cd80d475190c0f8b5090a8ec4c1913a3","original_gate_sha256":"7a31ff2eccb79ddebcc73e748e33d97f1e2433275cebd479b4997ebbc8ebf32d","individual_passes":8,"individual_endpoint_audits":17,"failed_modules":[{"module":"P196.UniformCapLeftTailDynamics.RootEightPhaseThreeTwelveFifthDomain","receipt_member":"lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThreeTwelveFifthDomain/20261224T194703933188Z/receipt.json","receipt_sha256":"a1549c97d4e77707531f3a1622909aa03a1f40bd9ee8679f539892a6d66db715","steps":[{"command":["/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean","-j1","-o","/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseThreeTwelveFifthDomain.olean","/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightPhaseThreeTwelveFifthDomain.lean"],"exit_code":1,"log":"/home/runner/work/_temp/p196_exact270_completion12/lean/verification/P196_UniformCapLeftTailDynamics_RootEightPhaseThreeTwelveFifthDomain/20261224T194703933188Z/compile.log","log_sha256":"35a0a874d409346a2532968a2b9c3f1023731f8c8056a24a131478f9629e1508","maxrss_kib":495720,"name":"compile","seconds":0.41780004299999973}]},{"module":"P196.UniformCapLeftTailDynamics.RootEightClosingSixCoupling","receipt_member":"lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixCoupling/20261224T194712633938Z/receipt.json","receipt_sha256":"59ddb898e9d84d3f1b4690130b7e4459b273579c8f8ff304aff7aa3c21d73735","steps":[{"command":["/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean","-j1","-o","/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixCoupling.olean","/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixCoupling.lean"],"exit_code":1,"log":"/home/runner/work/_temp/p196_exact270_completion12/lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixCoupling/20261224T194712633938Z/compile.log","log_sha256":"25632cab905bfc5301bf114612d3cd8694b8096f719f2bf83deef4c2ff4daf04","maxrss_kib":578632,"name":"compile","seconds":0.7182408279999919}]},{"module":"P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventhEdges","receipt_member":"lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixSeventhEdges/20261224T194713586837Z/receipt.json","receipt_sha256":"c359816d1d0a7451ec7b86e1862e47da122630d9008e29a95ffcb540165028d9","steps":[{"command":["/home/runner/.elan/toolchains/leanprover--lean4---v4.19.0/bin/lean","-j1","-o","/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.olean","/home/runner/work/_temp/p196_exact270_completion12/lean/P196/UniformCapLeftTailDynamics/RootEightClosingSixSeventhEdges.lean"],"exit_code":1,"log":"/home/runner/work/_temp/p196_exact270_completion12/lean/verification/P196_UniformCapLeftTailDynamics_RootEightClosingSixSeventhEdges/20261224T194713586837Z/compile.log","log_sha256":"11c3f2432d620b88f7a1bd232201a5deaf1db13aa550289d4739be6d841dba24","maxrss_kib":578632,"name":"compile","seconds":0.5179746190000003}]}],"blocked_modules":["P196.UniformCapLeftTailDynamics.RootEightClosingSixSeventh"],"whole_original_gate_passed":false},"accepted8_increment_sha256":"34c0516a4e329220ba35b90e6e36cca4b2261d15301f354bfe915d1be4a768f5","object_intake_review":"Separate parent/environment-owned accepted278 adapter. This source packet neither installs nor runs any accepted object."}')
TARGET_SCOPE = json.loads('{"repaired_failed":3,"previously_blocked_unchanged":1,"new_closing_six_next_prefix":2,"new_closing_one_prefix":2,"new_fifth_one_low_prefix":2,"unfinished_or_late_double_high_excluded":true,"source_selection_frozen":true,"accepted_proof_compilations":0,"accepted_proof_replays":0,"queries":0,"p196_decided":false}')

def load_intake():
    path = INTAKE_DIR/"intake_reuse278.py"
    if hashlib.sha256(path.read_bytes()).hexdigest() != INTAKE_ADAPTER_SHA:
        raise ValueError("Reviewed278 adapter differs")
    spec = importlib.util.spec_from_file_location("p196_completion10_intake",path)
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
PRIOR_GATE_SHA = intake_adapter.GATE_SHA
retain_builder_record,quarantine_target = helpers.retain_builder_record,helpers.quarantine_target

def reviews():
    s = json.loads(pinned(HERE/"source_interface_review.json",SOURCE_REVIEW_SHA))
    r = json.loads(pinned(HERE/"intake_independent_review.json",INTAKE_REVIEW_SHA))
    require(s["status"] == "PASS_LOCAL_SOURCE_TRANSPORT_AND_INTERFACE_PENDING_IMMUTABLE_TREE_BINDING"
            and s["manifest_sha256"] == MANIFEST_SHA and s["registry_sha256"] == REGISTRY_SHA
            and s["accepted278_core_sha256"] == intake_adapter.CORE278_SHA
            and s["scope"]["accepted_pairs"] == ACCEPTED_COUNT
            and s["scope"]["new_modules"] == NEW_MODULES
            and s["scope"]["new_endpoint_audits"] == NEW_ENDPOINTS,"Source review differs")
    require(r["status"] == "PASS_STATIC_CODE_AND_ORIGINAL_RECEIPT_BINDING_ONLY"
            and r["adapter_sha256"] == INTAKE_ADAPTER_SHA
            and r["core278_sha256"] == intake_adapter.CORE278_SHA
            and r["original_gate_sha256"] == PRIOR_GATE_SHA
            and r["cohort_binding_sha256"] == intake_adapter.CONFIG_SHA
            and r["original_bindings_sha256"] == "81aa237f2a3aac585bcc1f8c35ecd2215808473b5b6f0e3fd9871044468957b6",
            "Reuse review differs")
    b = json.loads(pinned(HERE/"source_tree_binding.json",SOURCE_TREE_BINDING_SHA))
    require(b["status"] == "ALL64_EXACT_REMOTE_READBACKS_PASS"
            and b["source_commit"] == SOURCE_COMMIT and b["actual_tree"] == SOURCE_TREE
            and b["source_prefix"] == SOURCE_PREFIX
            and b["sole_parent"] == "b2f59541604ce06bdd4694af0595c71566c05f77"
            and b["base_tree"] == "ead959b1ab347a6437bfb4c74b5d342a1c0a4810"
            and b["manifest_sha256"] == MANIFEST_SHA and b["registry_sha256"] == REGISTRY_SHA
            and b["aggregate_review_sha256"] == SOURCE_REVIEW_SHA
            and b["accepted278_core_sha256"] == intake_adapter.CORE278_SHA
            and b["accepted_pairs"] == ACCEPTED_COUNT
            and b["new_module_count"] == NEW_MODULES
            and b["new_endpoint_audit_count"] == NEW_ENDPOINTS
            and b["new_registry_roots"] == 4 and b["accepted_direct_dependencies"] == 9
            and b["frozen_file_count"] == len(b["actual_tree_file_readbacks"]) == 64
            and sum(f["utf8_bytes"] for f in b["actual_tree_file_readbacks"]) == b["frozen_utf8_bytes"] == 455991
            and len({f["path"] for f in b["actual_tree_file_readbacks"]}) == 64
            and all(f["exact"] is True for f in b["actual_tree_file_readbacks"])
            and b["commit_parent_and_tree_fetched_exactly"] is True
            and b["branch_or_ref_updated"] is False
            and all(b[key] == 0 for key in ["accepted_modules_selected","compiler_calls",
                "official_checker_calls","numeric_or_cap_queries","object_files_written"])
            and b["all_new_proof_checks"] == "PENDING"
            and b["p196_decided"] is False,"Immutable source tree binding differs")
    return s,r

def target_rows(target,registry,accepted):
    review,_ = reviews()
    require(target["schema"] == "p196-source-only-completion10-v1"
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
    require(direct == review["accepted_direct_dependencies"] and len(direct) == 9,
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
    require(set(registry) == {"Completion10"},"Unexpected registry group")
    entry = registry["Completion10"]
    require(entry["modules"] == [r["module"] for r in rows] and entry["endpoints"] == endpoints
            and len(endpoints) == len(set(endpoints)) == NEW_ENDPOINTS
            and entry["endpoint_modules"] == {e:r["module"] for r in rows for e in r["endpoints"]}
            and len(names) == ACCEPTED_COUNT+NEW_MODULES,"Exact17 registry differs")
    return rows

def plan_binding(work):
    return {"schema":"p196-exact278-completion10-plan/v1",
        "status":"PREPARED_NO_PROOF_EXECUTION","work":str(work),"root":str(work/"lean"),
        "controller_sha256":sha(__file__),"intake_adapter_sha256":INTAKE_ADAPTER_SHA,
        "core278_sha256":intake_adapter.CORE278_SHA,"prior_gate_receipt_sha256":PRIOR_GATE_SHA,
        "reuse_cohort_binding_sha256":intake_adapter.CONFIG_SHA,
        "completion12_original_bindings_sha256":"81aa237f2a3aac585bcc1f8c35ecd2215808473b5b6f0e3fd9871044468957b6",
        "prior_artifact_id":intake_adapter.ARTIFACT_ID,"prior_artifact_sha256":intake_adapter.ARTIFACT_SHA,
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
    intake_adapter.prepare(SimpleNamespace(artifact=args.prior_artifact,work=str(work)))
    put(work/"reuse_prepare_status.json",(work/"prepare_status.json").read_bytes())
    intake_sha = sha(work/"intake.json")
    accepted = intake_adapter.read_intake(work,intake_sha)
    rows = target_rows(target,registry,accepted)
    root = work/"lean"
    parser = load_python(work/"evidence"/intake_adapter.PARSER_RELATIVE,PARSER_SHA,"p196_completion10_parser")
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
    for key in ["prior-artifact","target-package","work","lean","checker"]:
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

