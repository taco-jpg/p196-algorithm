#!/usr/bin/env python3
"""Require three unchanged original J contracts and28 fresh contracts over335 base inputs."""
import argparse, hashlib, importlib.util, json, os, sys
from pathlib import Path
sys.dont_write_bytecode = True
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"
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
        raise ValueError("pinned G controls")
    spec=importlib.util.spec_from_file_location("b_odd_gap_eleven_final_common",source)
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
    utility=common.load(root,p["utility_path"],p["utility_sha256"],"b_odd_gap_eleven_accept_unchanged_utility")
    restorer=common.load(root,CONTROL+"/restore_j_three.py",p["program_sha256"][CONTROL+"/restore_j_three.py"],
                         "b_odd_gap_eleven_original_j_three_accept")
    descriptor=restorer.load_descriptor(root,common,p)
    finite8,finite_locations,three,three_locations,original_i,i_locations,original323,original335=restorer.validate_restored(
        root,out,common,p,descriptor,utility)
    original_origins={name:binding["original_origin"] for name,binding in finite8.items()}
    original_three_origins={name:binding["original_origin"] for name,binding in three.items()}
    original_i_origins=descriptor["prior_i"]["original_contract_origins"]
    original_j_origins=descriptor["original_contract_origins"]
    original_modules=p["reuse_j_three"]["completed_modules"]
    need(original_modules==order[:3] and len(original_modules)==3,
         "exact original J prefix3")
    all_origins=dict(original_origins,**original_three_origins,**original_i_origins,**original_j_origins)
    provenance=common.load(root,CONTROL+"/prepare.py",p["program_sha256"][CONTROL+"/prepare.py"],
                           "b_odd_gap_eleven_accept_original_provenance")
    verified_inputs,verified_counts=provenance.validate_prepared_inputs(root,out,p)
    fields(r,{"schema":"p196.b-odd-gap-eleven-isolated-execution.v1","status":"ISOLATED_ACCEPTANCE",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "run_attempt":1,"policy_sha256":os.environ["PINS_SHA256"],"target_order":order,
        "completed_targets":order,"completed_full_type_audits":order,
        "fresh_native_modules":order[3:],"reused_native_modules":order[:3],
        "reused_input_native_modules":list(finite8)+list(three)+list(original_i),
        "fresh_native_targets":28,"reused_native_targets":3,
        "fresh_full_type_audit_count":28,"reused_full_type_audit_count":3,
        "fresh_mathematical_module_count":27,"fresh_mathematical_endpoint_count":92,
        "fresh_definition_support_module_count":1,"fresh_definition_signature_check_count":3,
        "reused_mathematical_module_count":3,"reused_mathematical_endpoint_count":6,
        "reused_definition_signature_check_count":0,
        "original_finite8_input_contracts":8,"original_finite8_mathematical_assertions":19,
        "original_finite8_definition_signatures":2,"original_finite8_definition_theorem_credit":0,
        "original_b_finite3_input_contracts":3,"original_b_finite3_mathematical_assertions":15,
        "original_i_input_contracts":1,"original_i_mathematical_assertions":2,
        "original_j_target_contracts":3,"original_j_mathematical_assertions":6,
        "new_mathematical_targets":p["new_mathematical_modules"],
        "new_definition_targets":p["new_definition_support_modules"],
        "new_mathematical_module_count":30,"new_mathematical_endpoint_count":98,
        "new_definition_support_module_count":1,"definition_signature_check_count":3,
        "definition_theorem_credit":0,
        "endpoint_count":98,"cumulative_source_successors":[],"context_revalidation_targets":[],
        "cumulative_source_successor_count":0,"retained_previous_endpoint_count":0,
        "context_revalidation_module_count":0,"context_revalidation_endpoint_count":0,
        "full_type_audit_count":31,"nonempty_full_type_audit_count":31,
        "zero_endpoint_support_import_audit_count":1,"definition_support_audit_count":1,
        "preserved_stage1":p["retained_stage1"],"stage1_target_objects_restored":0,
        "preserved_finite8":p["retained_finite8"],"preserved_b_finite3":p["retained_b_finite3"],
        "preserved_i":p["retained_i"],"preserved_j":p["retained_j"],
        "original_completed_actions_reused":60,"original_actions_repeated":0,
        "original_j_actions_reused":12,"original_j_actions_repeated":0,
        "original_finite8_actions_reused":32,"original_b_finite3_actions_reused":12,
        "original_b_finite3_actions_repeated":0,"original_i_actions_reused":4,
        "original_i_actions_repeated":0,"reused_contract_origins":all_origins,
        "reused_mixed_phase_origins":{},
        "original_three_restoration_sha256":digest(out/"original_three/restoration.json"),
        "original_i_restoration_sha256":digest(out/"original_i/restoration.json"),
        "original_j_three_restoration_sha256":digest(out/"original_j_three/restoration.json"),
        "accepted_inputs":335,"ready_inputs":338,"accepted_provenance_counts":p["expected_provenance_counts"],
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,
        "native_ledger_entries_created":False,"fresh_action_count":112,"reused_action_count":12,
        "reused_input_action_count":48}, "complete31 scope and current native identity")
    need(set(r["targets"])==set(order) and len(r["targets"])==31,"exact31 cumulative target records")
    need(all(common.exact_json(r["targets"][name],descriptor["original_global_bindings"][name])
             for name in original_modules), "whole original J target bindings remain unchanged")
    need(digest(out/"accepted323_inputs.json")==ACCEPTED_INPUTS_SHA256 and len(original323)==323 and
         inputs==original335==verified_inputs and len(inputs)==335 and
         verified_counts==p["expected_provenance_counts"] and
         all(b["new_compilation"] is False and b["new_replay"] is False for b in inputs.values()),
         "exact335 original inputs with no repeated proof actions")
    need(common.exact_json(intake,provenance.intake_record(p,inputs,verified_counts)),
         "exact authenticated original-input preparation and366 source graph")
    need(runtime["status"]=="passed","pinned runtime prepared")
    compiler,checker=Path(runtime["compiler"]).resolve(),Path(runtime["checker"]).resolve()
    need(digest(compiler)==p["runtime"]["compiler_sha256"] and
         digest(checker)==p["runtime"]["checker_sha256"],"same actual runtime bytes")
    payload=out/"payload"
    expected_objects={b["object"]:b["object_sha256"] for b in inputs.values()}
    for name,b in inputs.items():
        need(digest(payload/b["source"])==b["source_sha256"],"unchanged original source: "+name)
    actions_seen=fresh_actions_seen=reused_actions_seen=0
    for index,name in enumerate(order):
        b,leaf=p["targets"][name],r["targets"][name]
        short=name.rsplit(".",1)[1]
        node=out/"targets"/(str(index).zfill(2)+"_"+short)
        expected_receipt=(node/"execution.json").relative_to(out).as_posix()
        need(leaf["receipt"]==expected_receipt and
             digest(node/"execution.json")==leaf["receipt_sha256"],"exact new execution receipt")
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
            if name in original_modules:
                reused_actions_seen+=1
            else:
                fresh_actions_seen+=1
        expected_audit=("import "+name+"\n"+"".join("#print axioms "+e+"\n" for e in b["endpoints"])).encode()
        need((node/"AuditTarget0.lean").read_bytes()==expected_audit and
             target["audit_source_sha256"]==hashlib.sha256(expected_audit).hexdigest(),
             "exact imported full endpoint audit")
        for audit_name in ("strict-build-0","audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"):
            need(common.exact_json(utility.audit_axioms((node/(audit_name+".log")).read_text(),b["endpoints"]),
                                   target["axioms"]), "all strict, imported and full audits agree")
        need(target["completed_predecessors"]==[] and target["predecessor_objects"]=={},
             "each unchanged utility invocation selects exactly one target")
        expected_objects[b["object"]]=leaf["object_sha256"]
    actual_objects={}
    for path in (payload/"lib").rglob("*"):
        need(not path.is_symlink(),"no symlink in complete object root")
        if path.is_file():
            need(path.suffix==".olean","only declared Lean objects")
            actual_objects[path.relative_to(payload).as_posix()]=digest(path)
    need(actual_objects==expected_objects and len(actual_objects)==366,
         "complete335 original inputs plus exactly31 new objects")
    need(actions_seen==124 and fresh_actions_seen==112 and reused_actions_seen==12,
         "112 fresh actions plus12 unchanged original J actions; zero original proof replay")
    rules=common.jread(Path(args.rules).resolve())
    need(rules["phases"]["rules"]["status"]=="passed" and
         all(rules["phases"][k]["status"]=="not-run" for k in ("build","kernel_replay","axioms")),
         "unchanged protected rules-only result")
    need(not (root/"lean/.lake/kernel-replay-ok.json").exists() and
         not (root/"lean/.lake/build/lib/lean/P196").exists(),"no canonical verification state")
    result={"schema":"p196.b-odd-gap-eleven-isolated-acceptance.v1","status":"ISOLATED_ACCEPTANCE",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
        "policy_sha256":os.environ["PINS_SHA256"],"execution_sha256":digest(out/"execution.json"),
        "accepted_inputs":335,"ready_inputs":338,"complete_object_context":366,"native_targets":31,
        "fresh_actions":112,"reused_actions":12,"reused_input_actions":48,
        "fresh_native_targets":28,"reused_native_targets":3,
        "fresh_mathematical_modules":27,"fresh_mathematical_endpoints":92,
        "reused_mathematical_modules":3,"reused_mathematical_endpoints":6,
        "fresh_full_type_audits":28,"reused_full_type_audits":3,
        "fresh_definition_support_modules":1,"fresh_definition_signature_checks":3,
        "new_mathematical_modules":30,"new_mathematical_endpoints":98,
        "new_definition_support_modules":1,"definition_signature_checks":3,
        "definition_theorem_credit":0,"full_type_audits":31,
        "nonempty_full_type_audits":31,"zero_endpoint_support_import_audits":1,
        "original_finite8_contracts_reused":8,"original_finite8_actions_reused":32,
        "original_finite8_mathematical_assertions":19,"original_finite8_definition_signatures":2,
        "original_finite8_definition_theorem_credit":0,"original_finite8_origins":original_origins,
        "original_b_finite3_contracts_reused":3,"original_b_finite3_actions_reused":12,
        "original_b_finite3_mathematical_assertions":15,
        "original_b_finite3_origins":original_three_origins,
        "original_i_contracts_reused":1,"original_i_actions_reused":4,
        "original_i_mathematical_assertions":2,"original_i_origins":original_i_origins,
        "original_j_contracts_reused":3,"original_j_actions_reused":12,
        "original_j_mathematical_assertions":6,"original_j_origins":original_j_origins,
        "original_j_global_status":"FAILED_INCOMPLETE",
        "original_three_restoration_sha256":digest(out/"original_three/restoration.json"),
        "original_i_restoration_sha256":digest(out/"original_i/restoration.json"),
        "original_j_three_restoration_sha256":digest(out/"original_j_three/restoration.json"),
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "original_input_actions_repeated":0,"stage1_original_actions_repeated":0,
        "stage1_complete_originals_preserved":23,"stage1_status":"FAILED_INCOMPLETE",
        "prior_finite8_status":"ISOLATED_ACCEPTANCE","prior_b_finite3_status":"ISOLATED_ACCEPTANCE",
        "prior_i_status":"ISOLATED_ACCEPTANCE","original_j_actions_repeated":0}
    need(not (out/"acceptance.json").exists(),"never replace an acceptance result")
    common.atomic(out/"acceptance.json",result)
    print(json.dumps(result,sort_keys=True),flush=True)

if __name__ == "__main__":
    main()
