#!/usr/bin/env python3
"""Require eight actual four-phase contracts with distinct theorem and definition credit."""
import argparse, hashlib, importlib.util, json, os, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/finite8_stage1"
ACCEPTED_INPUTS_SHA256 = "269345daa373df0b879556495cf468167dc09395a69096a64cddea66c60b76a4"

def main():
    ap=argparse.ArgumentParser()
    for name in ("policy","out","rules"):
        ap.add_argument("--"+name,required=True)
    args=ap.parse_args()
    root,out,policy_path=Path.cwd().resolve(),Path(args.out).resolve(),Path(args.policy).resolve()
    digest=lambda path:hashlib.sha256(path.read_bytes()).hexdigest()
    p=json.loads(policy_path.read_bytes())
    source=root/CONTROL/"common.py"
    if digest(source)!=p["program_sha256"][CONTROL+"/common.py"]:
        raise ValueError("pinned finite controls")
    spec=importlib.util.spec_from_file_location("finite8_final_common",source)
    common=importlib.util.module_from_spec(spec);spec.loader.exec_module(common)
    common.verify(root,out,policy_path,p)
    need=common.need
    def fields(actual,expected,label):
        need(all(k in actual and common.exact_json(actual[k],v)
                 for k,v in expected.items()),label)
    r=common.jread(out/"execution.json")
    intake=common.jread(out/"intake.json")
    inputs=common.jread(out/"accepted_inputs.json")
    runtime=common.jread(out/"runtime.json")
    order=p["target_order"]
    resumer=common.load(root,CONTROL+"/resume_four.py",p["program_sha256"][CONTROL+"/resume_four.py"],
                        "finite8_original_four_accept")
    utility=common.load(root,p["utility_path"],p["utility_sha256"],"finite8_accept_unchanged_utility")
    descriptor=resumer.load_descriptor(root,common,p)
    original_leaves,original_objects,original_origins=resumer.validate_restored(
        root,out,common,p,descriptor,utility)
    resumer.fixed_inputs(out,descriptor)
    fields(r,{"schema":"p196.finite8-isolated-execution.v1","status":"ISOLATED_ACCEPTANCE",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":1,"policy_sha256":os.environ["PINS_SHA256"],
        "completed_targets":order,"completed_full_type_audits":order,
        "fresh_native_modules":order[4:],"reused_native_modules":order[:4],
        "fresh_native_targets":4,"reused_native_targets":4,
        "fresh_full_type_audit_count":4,"reused_full_type_audit_count":4,
        "fresh_mathematical_module_count":4,"fresh_mathematical_endpoint_count":10,
        "reused_mathematical_module_count":3,"reused_mathematical_endpoint_count":9,
        "reused_definition_signature_check_count":2,
        "new_mathematical_targets":order[1:],"new_definition_targets":order[:1],
        "new_mathematical_module_count":7,"new_mathematical_endpoint_count":19,
        "new_definition_support_module_count":1,"definition_signature_check_count":2,
        "endpoint_count":21,"cumulative_source_successors":[],"context_revalidation_targets":[],
        "cumulative_source_successor_count":0,"retained_previous_endpoint_count":0,
        "context_revalidation_module_count":0,"context_revalidation_endpoint_count":0,
        "full_type_audit_count":8,"nonempty_full_type_audit_count":8,
        "zero_endpoint_support_import_audit_count":0,"definition_support_audit_count":1,
        "preserved_stage1":p["retained_stage1"],"stage1_target_objects_restored":0,
        "original_completed_actions_reused":16,"original_actions_repeated":0,
        "reused_contract_origins":original_origins,"reused_mixed_phase_origins":{},
        "original_four_restoration_sha256":digest(out/"original_four/restoration.json"),
        "accepted_inputs":323,"accepted_provenance_counts":p["expected_provenance_counts"],
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,
        "native_ledger_entries_created":False,"fresh_action_count":16},
        "complete finite scope, original boundaries and current native identity")
    need(set(r["targets"])==set(order) and len(r["targets"])==8,"exact eight target records")
    need(all(common.exact_json(r["targets"][n],original_leaves[n]) for n in order[:4]),
         "all four original complete leaves remain byte-bound to their original receipts")
    need(digest(out/"accepted_inputs.json")==ACCEPTED_INPUTS_SHA256 and len(inputs)==323 and
         all(b["new_compilation"] is False and b["new_replay"] is False
             for b in inputs.values()),"byte-exact original323 bindings without proof actions")
    fields(intake,{"schema":"p196.finite8-original-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"policy_sha256":os.environ["PINS_SHA256"],
        "accepted_inputs":323,"parsed_closure_count":331,"fresh_source_targets":8,
        "full_type_assertions":19,"definition_signature_checks":2,"new_mathematical_modules":7,
        "new_definition_support_modules":1,"stage1_target_objects_restored":0,
        "preserved_stage1":p["retained_stage1"],"authenticated_completed36_original_contracts":36,
        "authenticated_completed36_original_actions":144,"earlier_nine_original_actions":68,
        "external_original_fullhigh_actions":3,"external_original_scope":"TARGET_ONLY",
        "Lean_invocations":0,"accepted_sources_recompiled":False,"accepted_objects_replayed":False,
        "ledger_writes":False,"traces_created":False},"exact original-input interfaces and prepared graph")
    need(runtime["status"]=="passed","pinned runtime prepared")
    compiler,checker=Path(runtime["compiler"]).resolve(),Path(runtime["checker"]).resolve()
    need(digest(compiler)==p["runtime"]["compiler_sha256"] and
         digest(checker)==p["runtime"]["checker_sha256"],"same actual runtime bytes")
    payload=out/"payload"
    expected_objects={b["object"]:b["object_sha256"] for b in inputs.values()}
    for name,b in inputs.items():
        need(digest(payload/b["source"])==b["source_sha256"],"unchanged original source: "+name)
    actions_seen=0
    for index,name in enumerate(order):
        b,leaf=p["targets"][name],r["targets"][name]
        short=name.rsplit(".",1)[1]
        node=out/"targets"/(str(index).zfill(2)+"_"+short)
        expected_receipt=(node/"execution.json").relative_to(out).as_posix()
        need(leaf["receipt"]==expected_receipt and
             digest(node/"execution.json")==leaf["receipt_sha256"],"exact original or fresh execution receipt")
        local=common.jread(node/"execution.json")
        target=local["targets"][name]
        need(local["status"]=="ISOLATED_ACCEPTANCE" and local["completed_targets"]==[name] and
             target["status"]=="passed" and common.jread(node/"target-0.json")==target,
             "original three-phase record plus successful full audit")
        fields(leaf,{"status":"ISOLATED_ACCEPTANCE","verification_role":b["verification_role"],
            "source_sha256":b["source_sha256"],"full_type_audit_sha256":b["audit_sha256"],
            "new_mathematical_credit":bool(b["new_endpoints"]),"new_module_name":True,
            "definition_support_credit":bool(b["definition_endpoints"]),
            "new_endpoints":b["new_endpoints"],"definition_endpoints":b["definition_endpoints"],
            "retained_endpoints":[],"endpoints":b["endpoints"],"axioms":target["axioms"]},
            "separate exact theorem and definition credit")
        need(leaf["source_sha256"]==target["source_sha256"]==digest(payload/b["source"]) and
             leaf["object_sha256"]==target["object_sha256"]==digest(payload/b["object"]) and
             b["audit_sha256"]==digest(out/"audits"/(short+".lean")),
             "unchanged source, object and full audit")
        fields(target,{"object_unchanged_after_replay":True,
            "strict_object_and_replayed_object_identical":True,
            "source_unchanged":True,"object_unchanged":True},"same-object replay")
        names=["strict-build-0","official-same-object-replay-0","audit-imported-endpoints-0",
               "explicit-full-type-and-axiom-audit"]
        commands=[
            [str(compiler),"-j1","-DwarningAsError=true","-o",str(payload/b["object"]),str(payload/b["source"])],
            [str(checker),name],
            [str(compiler),"-j1","-DwarningAsError=true",str(node/"AuditTarget0.lean")],
            [str(compiler),"-j1","-DwarningAsError=true",str(out/"audits"/(short+".lean"))]]
        actions=local["actions"]+[local["full_type_audit"]]
        need(len(actions)==4 and local["actions"]==
             [target["build"],target["replay"],target["endpoint_audit"]],
             "three original phases and one full audit")
        for action,action_name,command in zip(actions,names,commands):
            log=node/(action_name+".log")
            fields(action,{"name":action_name,"command":command,"status":"passed","exit_code":0,
                "wall_timeout":False,"cwd":str(payload/"sources"),"log":str(log),
                "LEAN_NUM_THREADS":"1","LEAN_PATH":str(payload/"lib"),
                "cpu_limit_seconds":1200,"wall_limit_seconds":1200,
                "address_space_limit_bytes":8589934592},"actual successful fixed proof action")
            need(log.is_file() and not log.is_symlink() and digest(log)==action["log_sha256"] and
                 len(action["cpu_affinity"])==1,"original log identity and one CPU")
            actions_seen+=1
        expected_objects[b["object"]]=leaf["object_sha256"]
    actual_objects={}
    for path in (payload/"lib").rglob("*"):
        need(not path.is_symlink(),"no symlink in complete object root")
        if path.is_file():
            need(path.suffix==".olean","only declared Lean objects")
            actual_objects[path.relative_to(payload).as_posix()]=digest(path)
    need(actual_objects==expected_objects and len(actual_objects)==331,
         "complete original323 plus eight exact new objects")
    need(actions_seen==32,"sixteen original and sixteen fresh successful proof actions")
    rules=common.jread(Path(args.rules).resolve())
    need(rules["phases"]["rules"]["status"]=="passed" and
         all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),
         "unchanged protected rules-only result")
    need(not (root/"lean/.lake/kernel-replay-ok.json").exists() and
         not (root/"lean/.lake/build/lib/lean/P196").exists(),"no canonical verification state")
    result={"schema":"p196.finite8-isolated-acceptance.v1","status":"ISOLATED_ACCEPTANCE",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "policy_sha256":os.environ["PINS_SHA256"],"execution_sha256":digest(out/"execution.json"),
        "accepted_inputs":323,"native_targets":8,"fresh_actions":16,"reused_actions":16,
        "fresh_native_targets":4,"reused_native_targets":4,
        "fresh_mathematical_modules":4,"fresh_mathematical_endpoints":10,
        "reused_mathematical_modules":3,"reused_mathematical_endpoints":9,
        "reused_definition_signature_checks":2,"reused_contract_origins":original_origins,
        "new_mathematical_modules":7,"new_mathematical_endpoints":19,
        "new_definition_support_modules":1,"definition_signature_checks":2,
        "full_type_audits":8,"canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "original_input_actions_repeated":0,"stage1_original_actions_repeated":0,
        "stage1_complete_originals_preserved":23,"stage1_status":"FAILED_INCOMPLETE"}
    need(not (out/"acceptance.json").exists(),"never replace an acceptance result")
    common.atomic(out/"acceptance.json",result)
    print(json.dumps(result,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()
