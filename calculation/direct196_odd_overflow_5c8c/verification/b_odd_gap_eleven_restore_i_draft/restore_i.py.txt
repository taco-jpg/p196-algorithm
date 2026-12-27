#!/usr/bin/env python3
"""Draft: authenticate original I plus all nested334 contracts before any payload copy."""
import hashlib, json, os
from pathlib import Path
CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_odd_gap_eleven_stage1"
HISTORICAL_CONTROL = "calculation/direct196_odd_overflow_5c8c/isolated/b_five_m4_upper_cut_stage1"
HISTORICAL_SOURCE = "226bd1d086c1b954cf9b4d6538ab0dd351860a93"
HISTORICAL_POLICY_SHA = "ccdc83d729f7e6149dcf948ba1af0953354db94c19a09d8213a239b0bce9b4f7"
HISTORICAL_COMMON_SHA = "f807176e568f163726cf82fdddbe8b9208e96a333c4d7462aff49d5960d2358d"
HISTORICAL_THREE_SHA = "64492f7c5334b2323089f1a2d3ae1f8dbc3e01473026685a1dd34f54783e88bf"
CACHE = "original_i"
ORIGINAL_OUT = Path("/home/runner/work/_temp/b-five-m4-upper-cut-stage-isolated")
NAME = "P196.Direct196Overflow.BFiveMFourReturnUpperCut"
COMPLETED = [NAME]
NODE = "targets/00_BFiveMFourReturnUpperCut"
AUDIT = "audits/BFiveMFourReturnUpperCut.lean"
ACTION_NAMES = ["strict-build-0","official-same-object-replay-0",
                "audit-imported-endpoints-0","explicit-full-type-and-axiom-audit"]

def need(ok, message):
    if not ok:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def same(left, right):
    return json.dumps(left,sort_keys=True,separators=(",",":")) == json.dumps(right,sort_keys=True,separators=(",",":"))


def fields(actual, expected, label):
    need(isinstance(actual,dict) and all(k in actual and same(actual[k],v)
         for k,v in expected.items()),label)


def archive_view(descriptor):
    return {"transport":descriptor["transport"],"text_pins":descriptor["text_pins"],
            "object_pins":descriptor["binary_pins"]}

def historical_helpers(root, common, policy):
    retained = policy["retained_i"]
    fields(retained,{"policy_file":HISTORICAL_CONTROL+"/policy.json",
        "policy_sha256":HISTORICAL_POLICY_SHA,"common_file":HISTORICAL_CONTROL+"/common.py",
        "common_sha256":HISTORICAL_COMMON_SHA}, "exact installed historical I views")
    i_common,i_policy = common.historical_i_context(root,policy)
    i_common.scope(i_policy)
    need(i_policy["target_order"] == COMPLETED and
         i_policy["program_sha256"][HISTORICAL_CONTROL+"/restore_three.py"] == HISTORICAL_THREE_SHA,
         "unchanged original I scope and child-three validator")
    three = common.load(root,HISTORICAL_CONTROL+"/restore_three.py",HISTORICAL_THREE_SHA,
                        "b_odd_gap_eleven_historical_i_restore_three")
    d3 = three.load_descriptor(root,i_common,i_policy)
    historical = three.historical_helpers(root,i_common,i_policy)
    return (i_common,i_policy,three,d3)+historical

def load_descriptor(root, common, policy):
    common.scope(policy)
    cfg = policy["reuse_i"]
    descriptor = common.jread(common.pinned(root,cfg["descriptor_file"],cfg["descriptor_sha256"]))
    i_common,i_policy,three,d3,f_common,f_policy,eight,one,two,d8,d1,d2,previous = historical_helpers(
        root,common,policy)
    fields(descriptor,{"schema":"p196.b-five-m4-upper-cut.original-one-custody.v1",
        "repository":policy["repository"],"status":"AUTHENTICATED_ORIGINAL_I_FULL2_ISOLATED_ACCEPTANCE",
        "completed_modules":COMPLETED,"outer_completed_modules":COMPLETED,
        "outer_object_modules":COMPLETED}, "complete original I custody descriptor")
    need(same(descriptor["source_targets"],i_policy["targets"]) and
         descriptor["source_policy_sha256"] == HISTORICAL_POLICY_SHA and
         len(descriptor["text_pins"]) == 29 and len(descriptor["binary_pins"]) == 2 and
         set(descriptor["object_pins"]) == {NAME}, "original full2 source and fixed compact members")
    fields(descriptor["transport"],{"source_commit":cfg["transport_source_commit"],
        "run_id":cfg["transport_run_id"],"job_id":cfg["transport_job_id"],"run_attempt":1,
        "status":"completed","conclusion":"success","artifact_id":cfg["artifact_id"],
        "artifact_name":cfg["artifact_name"],"artifact_bytes":cfg["artifact_bytes"],
        "artifact_sha256":cfg["artifact_sha256"],"artifact_expired":False},
        "exact compact original I carrier")
    fields(descriptor["original_native"],{"source_commit":HISTORICAL_SOURCE,
        "run_id":cfg["original_run_id"],"execution_run_id":str(cfg["original_run_id"]),
        "job_id":cfg["original_job_id"],"run_attempt":1,"status":"completed",
        "conclusion":"success","global_status":"ISOLATED_ACCEPTANCE"},
        "original successful one-target native gate")
    need(cfg["original_source_commit"] == HISTORICAL_SOURCE and
         cfg["completed_modules"] == COMPLETED and cfg["original_actions"] == 4 and
         cfg["original_mathematical_assertions"] == 2 and
         cfg["fresh_modules"] == policy["target_order"] and len(policy["target_order"]) == 31 and
         cfg["fresh_actions"] == 124 and cfg["fresh_mathematical_assertions"] == 98 and
         cfg["fresh_definition_signatures"] == 3 and
         cfg["accepted_original_context"] == 335 and cfg["complete_context"] == 366 and
         cfg["nested_archive_acquisitions"] == 0, "335 original inputs and31 genuinely fresh targets")
    targets = policy["targets"]
    need(set(targets) == set(policy["target_order"]) and len(policy["new_mathematical_modules"]) == 30 and
         len(policy["new_definition_support_modules"]) == 1 and
         sum(len(targets[n]["new_endpoints"]) for n in policy["target_order"]) == 98 and
         sum(len(targets[n]["definition_endpoints"]) for n in policy["target_order"]) == 3,
         "30 mathematical modules/full98 and one definition-only module/full3")
    prior = descriptor["prior_three"]
    need(prior["descriptor_pin"]["sha256"] == i_policy["reuse_three"]["descriptor_sha256"] and
         prior["installed_descriptor_file"] == i_policy["reuse_three"]["descriptor_file"] and
         prior["installed_descriptor_source_commit"] == HISTORICAL_SOURCE and
         prior["materialization"] == {"member":"original_three/original.zip"} and
         same(prior["transport"],d3["transport"]) and
         same(prior["original_contract_origins"],d3["original_contract_origins"]) and
         same(prior["current_restoration_records"],d3["current_restoration_records"]),
         "exact unchanged nested three authority and historical receipts")
    need(descriptor["binary_pins"]["original_three/original.zip"] ==
         {"bytes":d3["transport"]["artifact_bytes"],"sha256":d3["transport"]["artifact_sha256"]},
         "exact opaque completed-three container")
    base = descriptor["accepted334"]
    need(same(base["original323"],d3["accepted331"]["original323"]) and
         same(base["original_eight_bindings"],d3["accepted331"]["original_eight_bindings"]) and
         same(base["original_three_bindings"],d3["accepted334"]["original_three_bindings"]) and
         same(base["provenance_counts"],d3["accepted334"]["provenance_counts"]) and
         base["total"] == 334 and descriptor["accepted335"]["base334"] == 334 and
         descriptor["accepted335"]["total"] == 335,
         "raw323 plus eight plus three plus I authority")
    fields(descriptor["counts"],{"completed_modules":1,"mathematical_modules":1,
        "mathematical_assertions":2,"definition_modules":0,"definition_signatures":0,
        "definition_theorem_credit":0,"full_audits":1,"original_actions":4,
        "original_input_modules":334,"complete_input_context":335,
        "prior_finite8_contracts":8,"prior_finite8_actions":32,
        "prior_finite8_mathematical_assertions":19,"prior_finite8_definition_signatures":2,
        "prior_finite8_definition_theorem_credit":0,"prior_b_finite3_contracts":3,
        "prior_b_finite3_actions":12,"prior_b_finite3_mathematical_assertions":15,
        "prior_input_actions_reused":44,"original_texts":29,"original_binary_members":2,
        "original_members":31,"compact_regular_files":35}, "original I accounting")
    return descriptor

def validate_texts(texts, descriptor):
    need(set(texts) == set(descriptor["text_pins"]) and len(texts) == 29,
         "exact twenty-nine original I completion texts")
    for path,pin in descriptor["text_pins"].items():
        raw = texts[path]
        need(isinstance(raw,bytes) and len(raw) == pin["bytes"] <= 1048576 and
             sha(raw) == pin["sha256"], "exact original-I text: "+path)

def validate_i_contract(texts, records, descriptor, i_policy, audit_axioms):
    """Pure original I local0/global0 contract; i_policy is the authenticated226bd policy."""
    original,old = records["execution.json"],records["policy.json"]
    native = descriptor["original_native"]
    binding = descriptor["source_targets"][NAME]
    need(same({k:v for k,v in original.items() if k != "targets"},descriptor["original_global_fields"]) and
         same(original["targets"],descriptor["original_global_bindings"]) and
         same(old,i_policy) and sha(texts["policy.json"]) == descriptor["source_policy_sha256"],
         "whole original final execution and exact historical I policy")
    fields(original,{"schema":"p196.b-five-m4-upper-cut-isolated-execution.v1",
        "status":"ISOLATED_ACCEPTANCE","source_commit":native["source_commit"],
        "run_id":native["execution_run_id"],"run_attempt":1,
        "policy_sha256":descriptor["source_policy_sha256"],"accepted_inputs":334,
        "target_order":COMPLETED,"completed_targets":COMPLETED,"completed_full_type_audits":COMPLETED,
        "fresh_native_modules":COMPLETED,"reused_native_modules":[],"fresh_action_count":4,
        "reused_action_count":0,"endpoint_count":2,"new_mathematical_endpoint_count":2,
        "full_type_audit_count":1,"fresh_full_type_audit_count":1,"nonempty_full_type_audit_count":1,
        "fresh_mathematical_endpoint_count":2,"reused_mathematical_endpoint_count":0,
        "new_mathematical_module_count":1,"fresh_mathematical_module_count":1,
        "reused_mathematical_module_count":0,"new_mathematical_targets":COMPLETED,
        "new_definition_support_module_count":0,"new_definition_targets":[],
        "definition_signature_check_count":0,"definition_support_audit_count":0,
        "zero_endpoint_support_import_audit_count":0,"reused_definition_signature_check_count":0,
        "context_revalidation_module_count":0,"context_revalidation_targets":[],
        "context_revalidation_endpoint_count":0,"cumulative_source_successor_count":0,
        "cumulative_source_successors":[],"retained_previous_endpoint_count":0,
        "fresh_native_targets":1,"reused_native_targets":0,"reused_full_type_audit_count":0,
        "reused_mixed_phase_origins":{},"original_actions_repeated":0,
        "original_completed_actions_reused":44,"reused_input_action_count":44,
        "original_finite8_input_contracts":8,"original_finite8_actions_reused":32,
        "original_finite8_mathematical_assertions":19,"original_finite8_definition_signatures":2,
        "original_finite8_definition_theorem_credit":0,"original_b_finite3_input_contracts":3,
        "original_b_finite3_actions_reused":12,"original_b_finite3_actions_repeated":0,
        "original_b_finite3_mathematical_assertions":15,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "accepted_dependency_compilation":False,"accepted_dependency_replay":False,
        "native_ledger_entries_created":False,"stage1_target_objects_restored":0},
        "original isolated335 boundary and exactly four successful I actions")
    need(set(original["targets"]) == {NAME} and
         same(descriptor["source_targets"],i_policy["targets"]),
         "one complete original I target")
    policy = i_policy
    local,target,leaf = records[NODE+"/execution.json"],records[NODE+"/target-0.json"],original["targets"][NAME]
    fields(local,{"status":"ISOLATED_ACCEPTANCE","completed_targets":[NAME]},
        "complete original local acceptance")
    need(set(local["targets"]) == {NAME} and same(local["targets"][NAME],target),
         "one-target record is exact")
    fields(target,{"status":"passed","stage":"complete","module":NAME,
        "source":str(ORIGINAL_OUT/"payload"/binding["source"]),
        "object":str(ORIGINAL_OUT/"payload"/binding["object"]),
        "source_sha256":binding["source_sha256"],"endpoints":binding["endpoints"],
        "completed_predecessors":[],"predecessor_objects":{},
        "object_unchanged_after_replay":True,"strict_object_and_replayed_object_identical":True,
        "source_unchanged":True,"object_unchanged":True}, "same-object original target record")
    object_pin = descriptor["object_pins"][NAME]
    object_path = "payload/"+binding["object"]
    need(descriptor["contract_locations"][NAME]["object_member"] == object_path and
         0 < object_pin["bytes"] <= 16*1048576 and
         target["object_sha256"] == object_pin["sha256"] == leaf["object_sha256"] and
         same(descriptor["binary_pins"][object_path],
              {"bytes":object_pin["bytes"],"sha256":object_pin["sha256"]}),
         "original object identity")
    fields(leaf,{"status":"ISOLATED_ACCEPTANCE","verification_role":binding["verification_role"],
        "new_mathematical_credit":True,"new_module_name":True,"definition_support_credit":False,
        "definition_endpoints":[],"new_endpoints":binding["new_endpoints"],"retained_endpoints":[],
        "endpoints":binding["endpoints"],"source_sha256":binding["source_sha256"],
        "full_type_audit_sha256":binding["audit_sha256"],"receipt":NODE+"/execution.json",
        "receipt_sha256":sha(texts[NODE+"/execution.json"]),"axioms":target["axioms"]},
        "original full2 leaf retains original meanings")
    need(len(binding["endpoints"]) == 2 and binding["new_endpoints"] == binding["endpoints"] and
         sha(texts["payload/"+binding["source"]]) == binding["source_sha256"] and
         sha(texts[AUDIT]) == binding["audit_sha256"],
         "complete original source and full2 audit")
    expected_audit = ("import "+NAME+"\n"+"".join("#print axioms "+e+"\n" for e in binding["endpoints"])).encode()
    need(texts[NODE+"/AuditTarget0.lean"] == expected_audit and
         target["audit_source_sha256"] == sha(expected_audit), "original imported audit source")
    runtime = records["runtime.json"]
    fields(runtime,{"status":"passed","checker_build_required":True,
        "compiler_sha256":old["runtime"]["compiler_sha256"],
        "checker_sha256":old["runtime"]["checker_sha256"]}, "original runtime binding")
    need(same(old["runtime"],policy["runtime"]) and same(old["limits"],policy["limits"]),
         "unchanged runtime and resource policy")
    compiler,checker = runtime["compiler"],runtime["checker"]
    commands = [
        [compiler,"-j1","-DwarningAsError=true","-o",str(ORIGINAL_OUT/"payload"/binding["object"]),
         str(ORIGINAL_OUT/"payload"/binding["source"])],
        [checker,NAME],
        [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/NODE/"AuditTarget0.lean")],
        [compiler,"-j1","-DwarningAsError=true",str(ORIGINAL_OUT/AUDIT)]]
    actions = local["actions"]+[local["full_type_audit"]]
    need(len(actions) == 4 and same(local["actions"],
         [target["build"],target["replay"],target["endpoint_audit"]]),
         "three original actions and a separate full audit")
    for action,name,command in zip(actions,ACTION_NAMES,commands):
        fields(action,{"name":name,"command":command,"status":"passed","exit_code":0,
            "wall_timeout":False,"cwd":str(ORIGINAL_OUT/"payload/sources"),
            "log":str(ORIGINAL_OUT/NODE/(name+".log")),"LEAN_NUM_THREADS":"1",
            "LEAN_PATH":str(ORIGINAL_OUT/"payload/lib"),"cpu_limit_seconds":1200,
            "wall_limit_seconds":1200,"address_space_limit_bytes":8589934592},
            "original successful fixed action")
        need(isinstance(action["cpu_affinity"],list) and len(action["cpu_affinity"]) == 1 and
             sha(texts[NODE+"/"+name+".log"]) == action["log_sha256"],
             "original log bytes and singleton CPU affinity")
    for name in (ACTION_NAMES[0],ACTION_NAMES[2],ACTION_NAMES[3]):
        need(same(audit_axioms(texts[NODE+"/"+name+".log"].decode(),binding["endpoints"]),
                  target["axioms"]), "all complete original endpoint audits agree")
    need(same(target["build_axioms"],target["axioms"]) and
         texts[NODE+"/official-same-object-replay-0.log"] == b"",
         "original strict audit and empty official replay log")
    origin = descriptor["original_contract_origins"][NAME]
    fields(origin,{"source_commit":native["source_commit"],"run_id":native["execution_run_id"],
        "job_id":native["job_id"],"run_attempt":1,"policy_sha256":descriptor["source_policy_sha256"],
        "receipt":NODE+"/execution.json","receipt_sha256":leaf["receipt_sha256"],
        "source_sha256":binding["source_sha256"],"audit_sha256":binding["audit_sha256"],
        "object":{"bytes":object_pin["bytes"],"sha256":object_pin["sha256"]},
        "transport_source_commit":descriptor["transport"]["source_commit"],
        "transport_run_id":descriptor["transport"]["run_id"],
        "transport_job_id":descriptor["transport"]["job_id"],
        "transport_artifact_id":descriptor["transport"]["artifact_id"],
        "materialization":{"member":NODE+"/execution.json"},
        "source_materialization":{"member":"payload/"+binding["source"]},
        "audit_materialization":{"member":AUDIT},
        "object_materialization":{"member":object_path}}, "whole original contract origin")
    need(descriptor["contract_locations"][NAME] == {"carrier_members":[],"receipt_member":NODE+"/execution.json",
        "source_member":"payload/"+binding["source"],"audit_member":AUDIT,
        "object_member":object_path}, "exact outer I materialization")
    need(set(descriptor["original_contract_origins"]) == set(COMPLETED),
         "exact single original contract origin")
    acceptance = records["acceptance.json"]
    need(same(acceptance,descriptor["original_acceptance"]) and
         acceptance["execution_sha256"] == sha(texts["execution.json"]),
         "whole original acceptance bound to exact final execution bytes")
    fields(acceptance,{"schema":"p196.b-five-m4-upper-cut-isolated-acceptance.v1",
        "status":"ISOLATED_ACCEPTANCE","source_commit":native["source_commit"],
        "run_id":native["execution_run_id"],"policy_sha256":descriptor["source_policy_sha256"],
        "accepted_inputs":334,"complete_object_context":335,"native_targets":1,
        "fresh_actions":4,"reused_actions":0,"fresh_native_targets":1,"reused_native_targets":0,
        "new_mathematical_modules":1,"new_mathematical_endpoints":2,"full_type_audits":1,
        "fresh_mathematical_modules":1,"fresh_mathematical_endpoints":2,
        "new_definition_support_modules":0,"definition_signature_checks":0,
        "original_input_actions_repeated":0,"stage1_original_actions_repeated":0,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED",
        "stage1_status":"FAILED_INCOMPLETE","stage1_complete_originals_preserved":23,
        "prior_finite8_status":"ISOLATED_ACCEPTANCE","prior_b_finite3_status":"ISOLATED_ACCEPTANCE",
        "original_finite8_contracts_reused":8,"original_finite8_actions_reused":32,
        "original_finite8_mathematical_assertions":19,"original_finite8_definition_signatures":2,
        "original_finite8_definition_theorem_credit":0,"original_b_finite3_contracts_reused":3,
        "original_b_finite3_actions_reused":12,"original_b_finite3_mathematical_assertions":15,
        "reused_input_actions":44}, "complete original335 acceptance and unchanged334 authority")
    intake = records["intake.json"]
    fields(intake,{"schema":"p196.b-five-m4-upper-cut-original-intake.v1",
        "status":"EXACT_ORIGINAL_INPUTS_PREPARED_NO_LEAN","source_commit":native["source_commit"],
        "policy_sha256":descriptor["source_policy_sha256"],"accepted_inputs":334,
        "parsed_closure_count":335,"fresh_source_targets":1,"fresh_full_type_assertions":2,
        "full_type_assertions":2,"fresh_actions":4,"new_mathematical_modules":1,
        "new_definition_support_modules":0,"definition_signature_checks":0,
        "original_finite8_actions_repeated":0,"original_finite8_actions_reused":32,
        "original_finite8_mathematical_assertions":19,"original_finite8_definition_signatures":2,
        "original_finite8_definition_theorem_credit":0,"original_b_finite3_actions_repeated":0,
        "original_b_finite3_actions_reused":12,"original_b_finite3_mathematical_assertions":15,
        "selected_original314_modules":311,"selected_completed36_modules":11,
        "selected_external_original_modules":1,"selected_original_finite8_modules":8,
        "selected_original_b_finite3_modules":3,"authenticated_completed36_original_contracts":36,
        "authenticated_completed36_original_actions":144,"earlier_nine_original_actions":68,
        "external_original_fullhigh_actions":3,"external_original_scope":"TARGET_ONLY",
        "Lean_invocations":0,"accepted_sources_recompiled":False,"accepted_objects_replayed":False,
        "ledger_writes":False,"traces_created":False,"new_proof_acceptance_claimed":False,
        "canonical_full_gate_pass":False,"p196_status":"UNDECIDED","stage1_target_objects_restored":0},
        "original334 intake retains all historical scopes")
    need(same(intake["source_inventory"],i_policy["source_inventory"]) and
         original["utility_sha256"] == i_policy["utility_sha256"],
         "original source inventory and utility identity")
    for key in ("stage1","finite8","b_finite3"):
        need(same(original["preserved_"+key],i_policy["retained_"+key]) and
             same(intake["preserved_"+key],i_policy["retained_"+key]),
             "unchanged original retained historical scopes")
    return leaf,object_pin,origin

def validate_original_context(texts, records, descriptor, i_policy, d3, d8,
                              original334, finite8, three_bindings):
    """Pure original334 reconstruction, historical child-three envelope and original I provenance."""
    original,acceptance,intake = records["execution.json"],records["acceptance.json"],records["intake.json"]
    base = descriptor["accepted334"]
    groups = i_policy["input_modules"]
    names = [n for group in groups.values() for n in group]
    need(len(original334) == len(names) == len(set(names)) == 334 and
         set(original334) == set(names) and
         same(base["original_eight_bindings"],finite8) and
         same(base["original_three_bindings"],three_bindings),
         "complete supplied334 map and both exact original binding groups")
    counts = {}
    for binding in original334.values():
        key = binding["acceptance_source"]
        counts[key] = counts.get(key,0)+1
        need(binding["new_compilation"] is False and binding["new_replay"] is False,
             "zero replay or compilation in all original334 bindings")
    need(counts == base["provenance_counts"] == i_policy["expected_provenance_counts"] ==
         original["accepted_provenance_counts"] == intake["accepted_provenance_counts"],
         "exact original334 provenance accounting")
    graph = records["parsed_imports.json"]
    need(len(graph) == 335 and set(graph) == set(original334)|{NAME} and
         all(graph[n] == b["imports"] for n,b in original334.items()) and
         graph[NAME] == descriptor["source_targets"][NAME]["imports"],
         "original335 import graph equals unchanged334 plus original I")
    origin = records["accepted_input_origin_receipt.json"]
    pin = base["original_origin_receipt"]
    need(len(texts["accepted_input_origin_receipt.json"]) == pin["bytes"] and
         sha(texts["accepted_input_origin_receipt.json"]) == pin["sha256"],
         "exact original origin receipt bytes; no invented raw334 hash")
    fields(origin,{"status":"EXACT334_ORIGINAL_BINDINGS_REUSED","new_compilations":0,
        "new_replays":0,"ledger_writes":False,"traces_created":False,
        "original323_sha256":base["original323"]["sha256"],
        "original314_selected":groups["original314"],"completed36_selected":groups["completed36"],
        "external_selected":groups["fullhigh"],"original_finite8_selected":groups["finite8"],
        "original_b_finite3_selected":groups["original_b_finite3"]}, "same original selected inputs")
    need(same(origin["original_finite8_bindings"],finite8) and
         same(origin["original_b_finite3_bindings"],three_bindings) and
         same(origin["original_three_origins"],d3["original_contract_origins"]),
         "original I origin receipt retains exact finite8 and three bindings")
    need(original["reused_input_native_modules"] == groups["finite8"]+groups["original_b_finite3"] and
         same(original["reused_contract_origins"],
              dict(d8["original_contract_origins"],**d3["original_contract_origins"])) and
         same(acceptance["original_finite8_origins"],d8["original_contract_origins"]) and
         same(acceptance["original_b_finite3_origins"],d3["original_contract_origins"]),
         "all eleven original contract origins retain their original execution identities")
    need(set(descriptor["current_restoration_records"]) == {"original_three"},
         "exact original I current restoration envelope")
    pin = descriptor["current_restoration_records"]["original_three"]
    path = "original_three/restoration.json"
    restored = records[path]
    native = descriptor["original_native"]
    need(pin["path"] == path and len(texts[path]) == pin["bytes"] and
         sha(texts[path]) == pin["sha256"] and same(restored,pin["fields"]) and
         original["original_three_restoration_sha256"] == pin["sha256"] ==
         acceptance["original_three_restoration_sha256"] == origin["original_three_restoration_sha256"],
         "whole original current-child envelope and all three original hash bindings")
    fields(restored,{"schema":"p196.b-five-m4-upper-cut.original-three-restoration.v1",
        "status":"ORIGINAL334_CONTEXT_AUTHENTICATED_NO_LEAN",
        "source_commit":native["source_commit"],"run_id":native["execution_run_id"],"run_attempt":1,
        "policy_sha256":descriptor["source_policy_sha256"],
        "descriptor_sha256":i_policy["reuse_three"]["descriptor_sha256"],
        "completed_modules":d3["completed_modules"],"original_actions_reused":12,
        "original_actions_repeated":0,"original_mathematical_modules":3,
        "original_mathematical_assertions":15,"prior_finite8_actions_reused":32,
        "prior_finite8_actions_repeated":0,"prior_finite8_mathematical_assertions":19,
        "prior_finite8_definition_signatures":2,"definition_theorem_credit":0,
        "accepted_inputs":334,"fresh_modules":COMPLETED,"fresh_actions":4,
        "fresh_mathematical_assertions":2,"complete_context":335,
        "historical_F_policy_sha256":i_policy["retained_b_finite3"]["policy_sha256"],
        "original_global_status":"ISOLATED_ACCEPTANCE","historical_child_plans_retained":True,
        "new_acceptance_claimed":False,"Lean_invocations":0,"ledger_writes":0,
        "nested_archive_acquisitions":0}, "historical one/full2/four plan with original I identity")
    need(same(restored["origins"],d3["original_contract_origins"]) and
         same(restored["historical_current_restoration_records"],d3["current_restoration_records"]),
         "all complete historical nested envelopes stay byte-authenticated and semantically unchanged")

def validate_context_api(texts, records, descriptor, d3, d2, d1, d8, transport_api_metadata):
    contexts = {"original_three":d3,"original_two":d2,"original_one":d1,"original_eight":d8}
    expected = {context+"/"+key+".current.json" for context in contexts for key in ("artifact","run","job")}
    need(set(descriptor["current_api_records"]) == expected, "all twelve original I current API snapshots")
    for path,pin in descriptor["current_api_records"].items():
        need(pin["path"] == path and len(texts[path]) == pin["bytes"] <= 1048576 and
             sha(texts[path]) == pin["sha256"] and same(records[path],pin["fields"]),
             "exact original nested API bytes and parsed fields")
    for context,prior in contexts.items():
        transport_api_metadata({key:records[context+"/"+key+".current.json"]
                                for key in ("artifact","run","job")},prior)

def bindings_and_locations(out, descriptor):
    bindings,locations = {},{}
    for name in COMPLETED:
        source,origin = descriptor["source_targets"][name],descriptor["original_contract_origins"][name]
        route = descriptor["contract_locations"][name]
        need(route == {"carrier_members":[],
            "receipt_member":origin["receipt"],"source_member":"payload/"+source["source"],
            "audit_member":"audits/"+name.rsplit(".",1)[1]+".lean",
            "object_member":"payload/"+source["object"]}, "exact original contract materialization route")
        bindings[name] = {"source":source["source"],"object":source["object"],
            "source_sha256":source["source_sha256"],"object_sha256":origin["object"]["sha256"],
            "imports":source["imports"],"endpoints":source["endpoints"],
            "acceptance_source":"original_b_five_m4_upper_cut_isolated_contract",
            "new_compilation":False,"new_replay":False,
            "original_source_commit":origin["source_commit"],"original_run_id":origin["run_id"],
            "original_job_id":origin["job_id"],"original_policy_sha256":origin["policy_sha256"],
            "original_receipt_sha256":origin["receipt_sha256"],
            "original_full_type_audit_sha256":source["audit_sha256"],
            "original_verification_role":source["verification_role"],
            "original_mathematical_endpoints":source["new_endpoints"],
            "original_definition_endpoints":source["definition_endpoints"],
            "original_definition_theorem_credit":0,"original_origin":origin}
        locations[name] = {kind:out/CACHE/"original/payload"/source[kind] for kind in ("source","object")}
    need(same(bindings,descriptor["accepted335"]["original_i_bindings"]),
         "complete original I reuse binding preserves its original identity")
    return bindings,locations

def original_success_metadata(meta, descriptor):
    native = descriptor["original_native"]
    fields(meta["artifact"],{"id":native["artifact_id"],
        "name":"direct196-b-five-m4-upper-cut-stage-isolated-"+str(native["run_id"])+"-1",
        "size_in_bytes":native["artifact_bytes"],"digest":"sha256:"+native["artifact_sha256"]},
        "original successful native artifact identity")
    fields(meta["artifact"]["workflow_run"],{"id":native["run_id"],"head_sha":native["source_commit"]},
           "original successful artifact producer")
    fields(meta["run"],{"id":native["run_id"],"head_sha":native["source_commit"],"run_attempt":1,
        "status":"completed","conclusion":"success"}, "original successful native run")
    fields(meta["job"],{"id":native["job_id"],"run_id":native["run_id"],
        "status":"completed","conclusion":"success"}, "original successful native job")

def validate_current_metadata(out, common, descriptor, d3, d2, d1, d8, previous):
    for context,prior in ((CACHE,descriptor),("original_three",d3),("original_two",d2),
                          ("original_one",d1),("original_eight",d8)):
        meta = {}
        for key in ("artifact","run","job"):
            path = out/context/(key+".current.json")
            need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 1048576,
                 "all fifteen bounded current API snapshots")
            meta[key] = common.jread(path)
        previous.transport_api_metadata(meta,prior)

def validate_all(root, out, common, policy, descriptor, utility):
    i_common,i_policy,three,d3,f_common,f_policy,eight,one,two,d8,d1,d2,previous = historical_helpers(
        root,common,policy)
    cache,outer = out/CACHE,out/CACHE/"original"
    texts = {}
    for path in descriptor["text_pins"]:
        source = outer/path
        need(source.is_file() and not source.is_symlink() and source.stat().st_size <= 1048576,
             "bounded original I text file")
        texts[path] = source.read_bytes()
    validate_texts(texts,descriptor)
    records = {path:json.loads(raw) for path,raw in texts.items() if path.endswith(".json")}
    # This calls only pure validators under the original I policy, never historical restore or verify.
    finite8,finite_locations,three_bindings,three_locations,original323,original334 = three.validate_all(
        root,out,i_common,i_policy,d3,utility)
    raw323 = out/eight.CACHE/"prior_four/accepted_inputs.json"
    need(raw323.is_file() and not raw323.is_symlink() and len(original323) == 323 and
         raw323.stat().st_size == descriptor["accepted334"]["original323"]["bytes"] and
         common.digest(raw323) == descriptor["accepted334"]["original323"]["sha256"],
         "exact raw323 custody is separate from reconstructed334 metadata")
    validate_i_contract(texts,records,descriptor,i_policy,utility.audit_axioms)
    validate_original_context(texts,records,descriptor,i_policy,d3,d8,
                              original334,finite8,three_bindings)
    validate_context_api(texts,records,descriptor,d3,d2,d1,d8,previous.transport_api_metadata)
    for path,pin in descriptor["binary_pins"].items():
        source = outer/path
        need(source.is_file() and not source.is_symlink() and
             source.stat().st_size == pin["bytes"] <= 16*1048576 and
             common.digest(source) == pin["sha256"], "exact original I object or opaque three member")
    need(descriptor["metadata_members"]["paths"] ==
         ["artifact.original.json","run.original.json","job.original.json"],
         "separate original producer metadata members")
    original_success_metadata({key:common.jread(outer/(key+".original.json"))
                               for key in ("artifact","run","job")},descriptor)
    validate_current_metadata(out,common,descriptor,d3,d2,d1,d8,previous)
    need(same(common.jread(outer/"receipt.json"),descriptor["original_transport_receipt"]) and
         (outer/"receipt.json").stat().st_size == descriptor["receipt_writer"]["bytes"] and
         common.digest(outer/"receipt.json") == descriptor["receipt_writer"]["sha256"],
         "original stdout receipt and distinct exact selected writer bytes")
    actual = set()
    for path in outer.rglob("*"):
        need(not path.is_symlink(), "no original I cache symlink")
        if path.is_file():
            actual.add(path.relative_to(outer).as_posix())
    need(actual == previous.expected_archive_files(archive_view(descriptor)),
         "complete35-member compact I carrier inventory")
    archive = cache/"original.zip"
    need(archive.is_file() and not archive.is_symlink() and
         archive.stat().st_size == descriptor["transport"]["artifact_bytes"] <= 2*1048576 and
         common.digest(archive) == descriptor["transport"]["artifact_sha256"],
         "whole original I compact carrier remains exact")
    original_i,i_locations = bindings_and_locations(out,descriptor)
    need(not set(original_i).intersection(original334), "distinct original I input module")
    original335 = dict(original334,**original_i)
    need(len(original335) == 335 and
         all(b["new_compilation"] is False and b["new_replay"] is False for b in original335.values()),
         "all335 original inputs with zero repeated proof actions")
    counts = {}
    for binding in original335.values():
        key = binding["acceptance_source"]
        counts[key] = counts.get(key,0)+1
    need(counts == descriptor["accepted335"]["provenance_counts"] == policy["expected_provenance_counts"],
         "exact current335 input provenance")
    input_names = [n for group in policy["input_modules"].values() for n in group]
    need(len(input_names) == len(set(input_names)) == 335 and set(input_names) == set(original335) and
         not set(input_names).intersection(policy["target_order"]),
         "335 current inputs precede the disjoint31 fresh modules")
    all_locations = dict(finite_locations,**three_locations,**i_locations)
    for name in list(finite8)+list(three_bindings)+COMPLETED:
        binding = original335[name]
        for kind in ("source","object"):
            source = all_locations[name][kind]
            need(source.is_file() and not source.is_symlink() and
                 common.digest(source) == binding[kind+"_sha256"],
                 "all twelve restored original source/object pairs pass before payload copies")
    return (finite8,finite_locations,three_bindings,three_locations,
            original_i,i_locations,original323,original335)

def child_three_fields(descriptor):
    """Expected new child writer fields: preserve its historical plan and update only current identity."""
    result = dict(descriptor["current_restoration_records"]["original_three"]["fields"])
    result.update({"source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],
                   "policy_sha256":os.environ["PINS_SHA256"]})
    return result

def restoration_fields(policy, descriptor):
    child = child_three_fields(descriptor)
    child_raw = (json.dumps(child,indent=2,sort_keys=True)+"\n").encode()
    return {"schema":"p196.b-odd-gap-eleven.original-i-restoration.v1",
        "status":"ORIGINAL335_CONTEXT_AUTHENTICATED_NO_LEAN",
        "source_commit":os.environ["GITHUB_SHA"],"run_id":os.environ["GITHUB_RUN_ID"],"run_attempt":1,
        "policy_sha256":os.environ["PINS_SHA256"],"descriptor_sha256":policy["reuse_i"]["descriptor_sha256"],
        "completed_modules":COMPLETED,"original_actions_reused":4,"original_actions_repeated":0,
        "original_mathematical_modules":1,"original_mathematical_assertions":2,
        "original_definition_signatures":0,"definition_theorem_credit":0,
        "prior_finite8_actions_reused":32,"prior_finite8_actions_repeated":0,
        "prior_finite8_mathematical_assertions":19,"prior_finite8_definition_signatures":2,
        "prior_b_finite3_actions_reused":12,"prior_b_finite3_actions_repeated":0,
        "prior_b_finite3_mathematical_assertions":15,"all_original_input_actions_reused":48,
        "accepted_inputs":335,"fresh_modules":policy["target_order"],"fresh_actions":124,
        "fresh_mathematical_modules":30,"fresh_mathematical_assertions":98,
        "fresh_definition_modules":1,"fresh_definition_signatures":3,"complete_context":366,
        "historical_I_policy_sha256":HISTORICAL_POLICY_SHA,
        "original_global_status":"ISOLATED_ACCEPTANCE","origins":descriptor["original_contract_origins"],
        "historical_current_restoration_records":descriptor["current_restoration_records"],
        "child_original_three_context":{"kind":"UNCHANGED_LEGACY_RESTORE_PROTOCOL",
            "current_execution_plan_owner":"restore_i","planned_fresh_modules":COMPLETED,
            "planned_fresh_actions":4,"planned_fresh_mathematical_assertions":2,
            "accepted_inputs":334,"complete_context":335},
        "current_original_three_restoration_sha256":sha(child_raw),
        "current_api_snapshot_count":15,"historical_child_plans_retained":True,
        "new_acceptance_claimed":False,"Lean_invocations":0,"ledger_writes":0,
        "nested_archive_acquisitions":0}

def validate_restored(root, out, common, policy, descriptor, utility):
    result = validate_all(root,out,common,policy,descriptor,utility)
    i_common,i_policy,three,d3,f_common,f_policy,eight,one,two,d8,d1,d2,previous = historical_helpers(
        root,common,policy)
    child = three.restoration_fields(i_policy,d3)
    need(same(child,child_three_fields(descriptor)),
         "only the three current identity fields change in the retained child writer")
    child_path = out/three.CACHE/"restoration.json"
    need(child_path.is_file() and not child_path.is_symlink() and same(common.jread(child_path),child),
         "exact original I child-three writer with current identity and historical one/full2/four plan")
    fields_now = restoration_fields(policy,descriptor)
    need(common.digest(child_path) == fields_now["current_original_three_restoration_sha256"],
         "outer I envelope binds the actual current child-three writer bytes")
    path = out/CACHE/"restoration.json"
    need(path.is_file() and not path.is_symlink() and same(common.jread(path),fields_now),
         "current31/full98/definitions3 plan is owned only by outer I")
    return result

def restore(root, out, common, policy, descriptor, reader, utility):
    common.verify(root,out,root/CONTROL/"policy.json",policy)
    need(same(descriptor,load_descriptor(root,common,policy)), "current admitted exact I descriptor")
    need(all(not (out/name).exists() and not (out/name).is_symlink()
             for name in ("payload","execution.json","acceptance.json")),
         "all original contracts precede any payload copy")
    i_common,i_policy,three,d3,f_common,f_policy,eight,one,two,d8,d1,d2,previous = historical_helpers(
        root,common,policy)
    cache_names = (CACHE,three.CACHE,two.CACHE,one.CACHE,eight.CACHE)
    need(len(set(cache_names)) == 5 and
         all(not (out/name).exists() and not (out/name).is_symlink() for name in cache_names),
         "all five custody caches are fresh before any request")
    cache = out/CACHE
    cache.mkdir()
    three.fetch_current_metadata(cache,descriptor,reader,previous,policy["repository"])
    transport = descriptor["transport"]
    raw = reader.get("https://api.github.com/repos/"+policy["repository"]+
                     "/actions/artifacts/"+str(transport["artifact_id"])+"/zip")
    need(len(raw) == transport["artifact_bytes"] <= 2*1048576 and
         sha(raw) == transport["artifact_sha256"], "one exact bounded original I ZIP acquisition")
    with (cache/"original.zip").open("xb") as stream:
        stream.write(raw)
    (cache/"original.zip").chmod(0o444)
    del raw
    previous.unpack(cache/"original.zip",cache/"original",archive_view(descriptor))
    # These helpers request only current API metadata; each nested ZIP comes from the authenticated parent.
    three.seed_nested(out,cache/"original/original_three/original.zip",three.CACHE,d3,
                      common,policy,reader,previous)
    three.seed_nested(out,out/three.CACHE/"original/original_two/original.zip",two.CACHE,d2,
                      common,policy,reader,previous)
    three.seed_nested(out,out/two.CACHE/"original/original_one/original.zip",one.CACHE,d1,
                      common,policy,reader,previous)
    three.seed_nested(out,out/one.CACHE/"original/original_eight/original.zip",eight.CACHE,d8,
                      common,policy,reader,previous)
    previous.unpack(out/eight.CACHE/"original/original_four/original.zip",
                    out/eight.CACHE/"prior_four",d8["prior_four"])
    result = validate_all(root,out,common,policy,descriptor,utility)
    child = three.restoration_fields(i_policy,d3)
    need(same(child,child_three_fields(descriptor)),
         "retained child writer has only current identity changes, no policy or environment substitution")
    common.atomic(out/three.CACHE/"restoration.json",child)
    outer = restoration_fields(policy,descriptor)
    need(common.digest(out/three.CACHE/"restoration.json") ==
         outer["current_original_three_restoration_sha256"], "fresh child writer exact bytes")
    common.atomic(cache/"restoration.json",outer)
    return result

def fixed_inputs(out):
    result = {}
    for name in (CACHE,"original_three","original_two","original_one","original_eight"):
        folder = out/name
        need(folder.is_dir() and not folder.is_symlink(), "all retained original caches")
        for path in folder.rglob("*"):
            need(not path.is_symlink(), "no mutable original-cache symlink")
            if path.is_file():
                result[path] = sha(path.read_bytes())
    return result
