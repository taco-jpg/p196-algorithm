#!/usr/bin/env python3
"""Prepare distinct36 reverse collectors with five inherited proof groups and separate1/4.

Only frozen source/evidence bytes and new metadata are checked.
No solver, Lean invocation, native query, trajectory probe, or old control is run.
"""
import argparse, ast, copy, datetime, hashlib, importlib.util, json, os
from pathlib import Path
import sys

PARENT_MANIFEST='d9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'
PARENT_PREPARATION='418527304e736c837f89c4e53a667ec109c06c4c342fe17a8c62d2e81700a2a8'
PARENT_REVIEW='c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2'
PREDECESSOR_READBACK='7255d14db5ce41a4395ef47a16e0dd9566e10925edbdf4823461faed608634fb'
ENCODER="0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0"
CAPTURE="a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea"
OLD_GUARD="b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
REPRESENTATION="shared-native-incoming-profile-source-sets-before-output"
CLOSURE=1+310*36**3+605*36**2
SAFETY=75*36**2+12*36+1
ANCHOR_CLAUSES=23956
ANCHOR_VARIABLES=6096
ORDER="anchor20-symbol19-source-major-first-occurrence"
ANCHOR_GUARD="d8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b"
ANCHOR_ADAPTER="5f81521a2eb3f7b79a9a461b29a193afd97857f7423cc5850d3b60298b00d7ee"

REACHABLE_ORDER='anchor20-symbol19-reachable-prefix-first-occurrence'
REACHABLE_GUARD='dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325'
REACHABLE_ADAPTER='0e2f956ae6d87209153718dd79996bb477f2d2a771ed89a0c19199b8fee405b4'
REACHABLE_IDENTITY_SHA='642cc71b8334578abbe436e42c42c48bed1885d73718237d54e24293f4debab1'

INACTIVE_ORDER='anchor20-symbol19-slot11-inactive-tail-reset-start0'
INACTIVE_GUARD='3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4'
INACTIVE_ADAPTER='d07ccce00a604868d498fed1dcb8329560d6a81189b1b4405cb7943a64ba6db9'
INACTIVE_IDENTITY_SHA='5ba2e4111effad84affab727dbdc6eb828910243f1a9d5fb1802e006305aca01'
INACTIVE_CONTROLS='ca5738384612861ff0c0068ff9a28c3597adaa8513c4aa1717d764629f150739'


PROFILE_ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
PROFILE_GUARD = '73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'
PROFILE_ADAPTER = 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
COLLECTOR_ADAPTER = '4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'
PROFILE_PIN = '63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'
PROFILE_PIN_CANONICAL_SHA = 'a8e1635d07413bcccddf06299b6c17c9bd4d08e4644156f2db9d44f1ade0a51e'
PROFILE_IDENTITY_SHA = 'e4227f4465c318cff481f4eb67a004d9c5e6c400e2a4da27c6fb02314c0db192'
PROFILE_READBACK = '7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1'
PROFILE_CONTROLS = '756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'
SOURCE_FILES = 263
PROFILE_FILES = 27


REVERSE_ORDER = 'source-set-major-a-b-then-target-input-major-a-b-output-order'
REVERSE_GUARD = '1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec'
REVERSE_ADAPTER = '5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b'
REVERSE_PIN = '0b235c24b63305b138fd30fc170aadbb025ed15833de75e8ac4ce278dbec44b6'
REVERSE_PIN_CANONICAL_SHA = '9ff2aee6305fcae2f032f69ba3a2704a3e1e75f42b806c72f33fdfd7e0a7cb0d'
REVERSE_IDENTITY_SHA = '95fd8f9228a32f3f67ec6e762f2ba2cfc7af3d9b9fb0efba1fb7b8132864c273'
REVERSE_IDENTITY_STATUS = 'PASS_BOUND_PROFILE_COLLECTOR_REVERSE'
REVERSE_READBACK = '06fbd36f55f782a12dd93ec26da2ea8229d899c6acaf61909874e313a48a5e71'
REVERSE_READBACK_STATUS = 'PASS_ACTUAL_REVERSE_PROFILE_COPY_READBACK'
REVERSE_CONTROLS = '3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4'
REVERSE_FILES = 29
COMBINED_PROOF_FILES = 211

def sha(raw):return hashlib.sha256(raw).hexdigest()
def same_json(a,b):
    return json.dumps(a,sort_keys=True,separators=(",",":"),allow_nan=False)==json.dumps(b,sort_keys=True,separators=(",",":"),allow_nan=False)
def need(ok,message):
    if not ok:raise ValueError(message)
def bound(path,digest):
    raw=Path(path).read_bytes()
    need(sha(raw)==digest,"Pinned bytes differ: "+str(path))
    return raw
def safe_path(root,name):
    relative=Path(name)
    need(not relative.is_absolute() and ".." not in relative.parts,"Unsafe packet path")
    path=root/relative
    need(path.resolve().is_relative_to(root.resolve()),"Packet path leaves root")
    return path

def verify_packet(package):
    manifest_raw=(package/"manifest.json").read_bytes()
    manifest=json.loads(manifest_raw)
    need(manifest["status"]=="SOURCE_READY_FOR_RUNTIME_PREPARATION" and
         manifest["states"]==36 and manifest["parent_states"]==36 and
         manifest["closure_clauses"]==CLOSURE and manifest["global_safety_clauses"]==SAFETY and
         manifest["four_case_constraints"] is False and
         manifest["retained_completed_refinements"]==6805 and
         manifest["full_original_closure_condition"] is True and
         manifest["native_proof_capture_changed"] is False and
         manifest["closure_representation"]==REPRESENTATION and
         manifest["lean_equivalence_status"]=="CANONICAL_PASS_9_SOURCE_62_ENDPOINTS" and
         manifest["anchored_successor_order"] is True and
         manifest["anchored_order_lean_status"]=="FULL_PASS_4_SOURCE_16_ENDPOINTS" and
         manifest["anchored_clauses"]==ANCHOR_CLAUSES and
         manifest["anchored_new_variables"]==ANCHOR_VARIABLES and
         manifest["reachable_cutoff_order"] is True and
         manifest["reachable_cutoff_lean_status"]=="FULL_PASS_4_SOURCE_10_ENDPOINTS" and
         manifest["reachable_clauses"]==12951 and manifest["reachable_new_variables"]==16 and
         manifest["reachable_literals"]==2460166 and manifest["reachable_maximum_clause_length"]==685 and
         manifest["inactive_tail_order"] is True and
         manifest["inactive_tail_lean_status"]=="FULL_PASS_2_SOURCE_19_ENDPOINTS" and
         manifest["inactive_tail_clauses"]==480 and manifest["inactive_tail_new_variables"]==0 and
         manifest["inactive_tail_literals"]==960 and manifest["inactive_tail_maximum_clause_length"]==2 and
         manifest['inactive_profile_order'] == True and
         manifest['inactive_collector_order'] == True and
         manifest['inactive_profile_lean_status'] == 'FULL_PASS_1_SOURCE_9_ENDPOINTS' and
         manifest['inactive_profile_clauses'] == 30736 and
         manifest['inactive_profile_new_variables'] == 0 and
         manifest['inactive_profile_literals'] == 61472 and
         manifest['inactive_profile_maximum_clause_length'] == 2 and
         manifest['inactive_collector_clauses'] == 361552 and
         manifest['inactive_collector_new_variables'] == 0 and
         manifest['inactive_collector_literals'] == 723104 and
         manifest['inactive_collector_maximum_clause_length'] == 2 and
         manifest['profile_support_added_clauses'] == 392288 and
         manifest['profile_support_added_variables'] == 0 and
         manifest["inactive_profile_proof_pin_sha256"]==PROFILE_PIN and
         manifest["inactive_profile_proof_readback_sha256"]==PROFILE_READBACK and
         manifest["inactive_profile_controls_sha256"]==PROFILE_CONTROLS and
         manifest['reverse_profile_order'] == True and
         manifest['reverse_profile_lean_status'] == 'FULL_PASS_1_SOURCE_4_ENDPOINTS' and
         manifest['reverse_profile_clauses'] == 90720 and
         manifest['reverse_profile_new_variables'] == 0 and
         manifest['reverse_profile_literals'] == 524880 and
         manifest['reverse_profile_maximum_clause_length'] == 12 and
         manifest["reverse_profile_proof_pin_sha256"]==REVERSE_PIN and
         manifest["reverse_profile_proof_readback_sha256"]==REVERSE_READBACK and
         manifest["reverse_profile_controls_sha256"]==REVERSE_CONTROLS and
         manifest["cutoff_fixed_in_advance"] is False,
         "Wrong full original construction scope or incomplete new proof gate")
    need(manifest["prepare_source_sha256"]==sha(Path(__file__).read_bytes()),
         "Preparation script differs")
    parent=package.parent/"actual196_direct36_profile_41ada"
    old_manifest=json.loads(bound(parent/"manifest.json",PARENT_MANIFEST))
    old_gate=json.loads(bound(parent/"preparation_pass.json",PARENT_PREPARATION))
    old_review=json.loads(bound(parent/"source_review.json",PARENT_REVIEW))
    need(old_gate["status"]=="PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION" and
         old_gate["manifest_sha256"]==PARENT_MANIFEST and
         old_gate["source_sha256"]==old_manifest["files"] and
         old_gate["p196_native_queries"]==old_gate["solver_calls"]==0 and
         old_gate["controls_repeated"] is False and old_gate["lean_started"] is False,
         "Accepted36 preparation identity differs")
    need(old_review["status"]=="PASS_DIRECT36_PROFILE_CONSTRUCTION_SOURCE_REVIEW" and
         old_review["source_sha256"]=={x["path"]:x["sha256"] for x in old_manifest["files"]},
         "Independent predecessor source review differs")
    prior=json.loads(bound(package/"predecessor_readback.json",PREDECESSOR_READBACK))
    need(prior["status"]=="PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS" and
         prior["run_id"]==51716457918 and prior["run_attempt"]==1 and
         prior["source_commit"]=="743d8932ba21192f39e7b144edfb29d93678dea9" and
         prior["outcome"]==prior["run"]["outcome"]=="UNKNOWN" and
         prior["duplicate_native_query_forbidden"] is True and
         prior["candidate_ready_for_existing_intake"] is False and
         prior["candidate_exported"] is False and prior["lean_theorem"] is False and
         prior["query"]["query_sha256"]=="c1e753d7d17058065bd802906110f6e0f220d2d2749a82a7b12700bd167c412c" and
         all(type(prior["execution"][k]) is int and prior["execution"][k]==0 for k in
             ("solver_calls","native_queries","Lean_calls","proof_replays","query_emissions")),
         "Completed36 original-query audit is not preserved")
    old={}
    for entry in old_manifest["files"]:
        raw=bound(safe_path(parent/"source",entry["path"]),entry["sha256"])
        need(len(raw)==entry["bytes"],"Original overlay size differs")
        old[entry["path"]]=raw
    new={}
    need(len(manifest["files"])==SOURCE_FILES and
         len({x["path"] for x in manifest["files"]})==len(manifest["files"]),
         "Duplicate packet paths")
    for entry in manifest["files"]:
        raw=bound(safe_path(package/"source",entry["path"]),entry["sha256"])
        need(len(raw)==entry["bytes"],"New overlay size differs")
        new[entry["path"]]=raw
        if entry["path"].endswith(".py"):ast.parse(raw,filename=entry["path"])
    required={"dfa196_search/"+name for name in
        ("direct36_reverse_profile_binding.json","prefix_exclusion_direct36_reverse_profile.py","direct36_reverse_profile_records.py",
         "run_actual196_direct36_reverse_profile.py","incoming_profile_adapter.py","incoming_profile_gate.py",
         "source_union_gate.py","native_proof_capture.py",
         "anchored_successor_gate.py","anchored_successor_adapter.py",
         "reachable_cutoff_gate.py","reachable_cutoff_adapter.py",
         "inactive_tail_gate.py","inactive_tail_adapter.py",
         "inactive_profile_gate.py","inactive_profile_adapter.py","inactive_collector_adapter.py",
         "reverse_profile_gate.py","reverse_profile_collector_adapter.py")}
    need(required<=set(new),"Incomplete constructor overlay")
    need(sha(new["dfa196_search/incoming_profile_adapter.py"])==ENCODER,
         "Independently reviewed normalized encoder changed")
    need(new["dfa196_search/native_proof_capture.py"]==old["dfa196_search/native_proof_capture.py"] and
         sha(new["dfa196_search/native_proof_capture.py"])==CAPTURE,
         "Original native proof capture changed")
    need(new["dfa196_search/source_union_gate.py"]==old["dfa196_search/source_union_gate.py"] and
         sha(new["dfa196_search/source_union_gate.py"])==OLD_GUARD,
         "Inherited proof guard changed")
    derivation=json.loads(bound(package/"source_derivation.json",manifest["source_derivation_sha256"]))
    need(derivation["schema"]=="p196-direct36-reverse-profile-exact-source-delta-v1" and
         derivation["states"]==36 and derivation["predecessor_states"]==36 and
         derivation["inverse_recovery"]=="EXACT" and derivation["native_queries"]==0 and
         derivation["controls_repeated"] is False and set(derivation["deltas"])=={"prefix","records","driver"},
         "Exact new source derivation is absent")
    mapping={"prefix":("prefix_exclusion_direct36_reverse_profile.py","prefix_exclusion_direct36_profile.py"),
             "records":("direct36_reverse_profile_records.py","direct36_profile_records.py"),
             "driver":("run_actual196_direct36_reverse_profile.py","run_actual196_direct36_profile.py")}
    for key,(new_name,old_name) in mapping.items():
        recovered=new["dfa196_search/"+new_name].decode()
        for change in reversed(derivation["deltas"][key]):
            need(recovered.count(change["after"])==change["occurrences"],
                 "Ambiguous inverse delta")
            recovered=recovered.replace(change["after"],change["before"])
        need(recovered.encode()==old["dfa196_search/"+old_name],
             "Undeclared original source change: "+key)
    binding=json.loads(new["dfa196_search/direct36_reverse_profile_binding.json"])
    expected=json.loads(old["dfa196_search/direct36_profile_binding.json"])
    inherited=copy.deepcopy(expected["incoming_profile_gate"])
    old_predecessor=copy.deepcopy(expected["predecessor_construction"])
    expected.update(reverse_profile_order=REVERSE_ORDER,
                    reverse_profile_gate=binding["reverse_profile_gate"],
                    predecessor_construction=binding["predecessor_construction"])
    need(same_json(binding,expected) and
         binding["incoming_profile_gate"]["status"]=="CANONICAL_PASS" and
         same_json(binding["incoming_profile_gate"],inherited) and
         binding["anchored_successor_gate"]["status"]=="FULL_KERNEL_PASS" and
         binding["anchored_successor_gate"]["module_count"]==4 and
         binding["anchored_successor_gate"]["endpoint_count"]==16 and
         binding["reachable_cutoff_gate"]["status"]=="FULL_KERNEL_PASS" and
         binding["reachable_cutoff_gate"]["project"]=="AnchoredReachableOrder" and
         binding["reachable_cutoff_gate"]["module_count"]==4 and
         binding["reachable_cutoff_gate"]["endpoint_count"]==10 and
         binding["inactive_tail_gate"]["schema"]=="p196-inactive-tail-proof-pin-v1" and
         binding["inactive_tail_gate"]["status"]=="FULL_KERNEL_PASS" and
         type(binding["inactive_tail_gate"]["module_count"]) is int and
         binding["inactive_tail_gate"]["module_count"]==2 and
         type(binding["inactive_tail_gate"]["endpoint_count"]) is int and
         binding["inactive_tail_gate"]["endpoint_count"]==19 and
         binding["inactive_profile_gate"]["schema"]=="p196-inactive-profile-proof-pin-v1" and
         binding["inactive_profile_gate"]["status"]=="FULL_KERNEL_PASS" and
         type(binding["inactive_profile_gate"]["module_count"]) is int and
         binding["inactive_profile_gate"]["module_count"]==1 and
         type(binding["inactive_profile_gate"]["endpoint_count"]) is int and
         binding["inactive_profile_gate"]["endpoint_count"]==9 and
         sha(json.dumps(binding["inactive_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode())==PROFILE_PIN_CANONICAL_SHA and
         binding["reverse_profile_gate"]["schema"]=="p196-reverse-profile-proof-pin-v1" and
         binding["reverse_profile_gate"]["status"]=="FULL_KERNEL_PASS" and
         type(binding["reverse_profile_gate"]["module_count"]) is int and
         binding["reverse_profile_gate"]["module_count"]==1 and
         type(binding["reverse_profile_gate"]["endpoint_count"]) is int and
         binding["reverse_profile_gate"]["endpoint_count"]==4 and
         sha(json.dumps(binding["reverse_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REVERSE_PIN_CANONICAL_SHA,
         "Saved constraints or accepted old proof pin changed")
    predecessor=binding["predecessor_construction"]
    need(predecessor["run"]==51716457918 and
         predecessor["source_commit"]==prior["source_commit"] and
         predecessor["outcome"]=="UNKNOWN" and predecessor["repeated"] is False and
         predecessor["artifact"]==prior["artifact_id"] and
         predecessor["artifact_sha256"]==prior["artifact_sha256"] and
         predecessor["original_query_sha256"]==prior["query"]["query_sha256"] and
         predecessor["independent_readback_sha256"]==PREDECESSOR_READBACK and
         predecessor["native_search_state_reused"] is False and
         predecessor["new_refinements"]==0 and
         predecessor["structural_predecessor_only"] is True and
         predecessor["result_commit"]=='6d45f5632b63da5b23c742340c41149969bc393e' and
         same_json(predecessor["preceding_constructor"],old_predecessor),
         "Wrong distinct predecessor query")
    replaced={"dfa196_search/"+name for name in
        ("prefix_exclusion_direct36_profile.py","direct36_profile_records.py",
         "run_actual196_direct36_profile.py","direct36_profile_binding.json")}
    for name,raw in old.items():
        if name not in replaced:need(new.get(name)==raw,"Inherited source/evidence changed: "+name)
    pins={}
    def collect(value):
        if isinstance(value,dict):
            if {"path","bytes","sha256"}<=set(value):
                name=value["path"]
                row={k:value[k] for k in ("path","bytes","sha256")}
                need(name not in pins or same_json(pins[name],row),"Conflicting proof payload")
                pins[name]=row
            else:
                for child in value.values():collect(child)
        elif isinstance(value,list):
            for child in value:collect(child)
    collect(binding["anchored_successor_gate"])
    need(len(pins)==60,"Incomplete separate4/16 proof payload")
    for name,row in pins.items():
        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],
             "Bound4/16 payload differs: "+name)
    collect(binding["reachable_cutoff_gate"])
    need(len(pins)==117,"Incomplete combined old4/16 and new4/10 proof payload")
    for name,row in pins.items():
        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],
             "Bound combined proof payload differs: "+name)
    collect(binding["inactive_tail_gate"])
    need(len(pins)==155,"Incomplete combined inherited and inactive-tail proof payload")
    for name,row in pins.items():
        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],
             "Bound combined proof payload differs: "+name)
    collect(binding["inactive_profile_gate"])
    need(len(pins)==182,"Incomplete inherited and separate1/9 proof payload")
    for name,row in pins.items():
        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],
             "Bound complete profile-support proof payload differs: "+name)
    collect(binding["reverse_profile_gate"])
    need(len(pins)==COMBINED_PROOF_FILES,"Incomplete inherited and separate1/4 proof payload")
    for name,row in pins.items():
        need(name in new and len(new[name])==row["bytes"] and sha(new[name])==row["sha256"],
             "Bound complete reverse proof payload differs: "+name)
    changed=derivation["files"]
    need(len(changed)==6 and len({row["path"] for row in changed})==6,"Wrong six-source delta")
    for row in changed:
        need(row["path"] in new and len(new[row["path"]])==row["bytes"] and
             sha(new[row["path"]])==row["sha256"],"Declared36-reverse-profile source differs")
    need(set(new)==(set(old)-replaced)|{row["path"] for row in changed}|set(pins),
         "Undeclared or missing overlay source")
    need(sha(new["dfa196_search/anchored_successor_gate.py"])==ANCHOR_GUARD and
         sha(new["dfa196_search/anchored_successor_adapter.py"])==ANCHOR_ADAPTER,
         "Reviewed anchored guard/adapter changed")
    need(sha(new["dfa196_search/reachable_cutoff_gate.py"])==REACHABLE_GUARD and
         sha(new["dfa196_search/reachable_cutoff_adapter.py"])==REACHABLE_ADAPTER,
         "Reviewed reachable guard/adapter changed")
    need(sha(new["dfa196_search/inactive_tail_gate.py"])==INACTIVE_GUARD and
         sha(new["dfa196_search/inactive_tail_adapter.py"])==INACTIVE_ADAPTER,
         "Reviewed inactive-tail guard/adapter changed")
    controls=json.loads(bound(package/"inactive_tail_controls/result.json",INACTIVE_CONTROLS))
    need(controls["status"]=="PASS_NEW_ADAPTER_FUNCTIONAL_CONTROLS" and
         controls["adapter_sha256"]==INACTIVE_ADAPTER and
         controls["solver_calls"]==controls["native_queries"]==controls["Lean_calls"]==0 and
         controls["old_controls_repeated"]==0, "Original sole inactive-tail control receipt differs")
    need(sha(new["dfa196_search/inactive_profile_gate.py"])==PROFILE_GUARD and
         sha(new["dfa196_search/inactive_profile_adapter.py"])==PROFILE_ADAPTER and
         sha(new["dfa196_search/inactive_collector_adapter.py"])==COLLECTOR_ADAPTER,
         "Reviewed new support guard/adapters changed")
    profile_controls=json.loads(bound(package/"inactive_profile_controls/result.json",PROFILE_CONTROLS))
    need(profile_controls["status"]=="PASS_NEW_PROFILE_AND_COLLECTOR_CONTROLS" and
         profile_controls["input_files_unchanged"] is True and
         all(type(profile_controls[k]) is int and profile_controls[k]==0 for k in
             ("old_controls_repeated","solver_calls","native_queries","Lean_calls","checker_calls",
              "old_encoding_blocks_executed","allocation_attempts")),
         "Actual new support controls differ")
    expected_support={'collector_record': {'all_states_reachable_requirement': False, 'allocated_inventory': {'FcFinal': 684, 'SuGroup': 15552, 'SuY': 75168, 'SuZ': 321408}, 'anchor_labels': 20, 'automatic_collector_zero_propagation_claimed': False, 'clause_families': {'FcFinal': 304, 'SuGroup': 13632, 'SuY': 65888, 'SuZ': 281728}, 'clauses': 361552, 'concrete_CNF_completeness_claimed': False, 'cutoff_fixed_in_advance': False, 'cutoff_interval': [20, 36], 'diagonal_duplicates_omitted': 5088, 'guard_form': 'active(coordinate) OR NOT existing_collector', 'lean_theorem_asserted_by_this_program': False, 'literals': 723104, 'maximum_clause_length': 2, 'native_query_calls': 0, 'new_variables': 0, 'order': 'existing-pool-collector-support-left-before-right-diagonal-once', 'original_candidate_checks_still_required': True, 'original_constraints_replaced': False, 'parent_clauses_reemitted': 0, 'route_singleton_aliases_retained': 4, 'same_profile_witness_1_9_gate_required_before_dispatch': True, 'schema': 'p196-original-inactive-profile-collector-support-v1', 'simultaneous_supported_witness_required': True, 'singleton_keys_allocated': 0, 'solver_calls': 0, 'source_singleton_aliases_retained': 26, 'states': 36}, 'inactive_truth_refusals': [{'case': 'left', 'guard_count': 1, 'rejected': True, 'tag': 'Rc'}, {'case': 'right', 'guard_count': 1, 'rejected': True, 'tag': 'Rc'}, {'case': 'diagonal', 'guard_count': 1, 'rejected': True, 'tag': 'Rc'}, {'case': 'both_distinct', 'guard_count': 2, 'rejected': True, 'tag': 'Rc'}, {'case': 'left', 'guard_count': 1, 'rejected': True, 'tag': 'SuGroup'}, {'case': 'right', 'guard_count': 1, 'rejected': True, 'tag': 'SuGroup'}, {'case': 'diagonal', 'guard_count': 1, 'rejected': True, 'tag': 'SuGroup'}, {'case': 'both_distinct', 'guard_count': 2, 'rejected': True, 'tag': 'SuGroup'}, {'case': 'left', 'guard_count': 1, 'rejected': True, 'tag': 'SuY'}, {'case': 'right', 'guard_count': 1, 'rejected': True, 'tag': 'SuY'}, {'case': 'diagonal', 'guard_count': 1, 'rejected': True, 'tag': 'SuY'}, {'case': 'both_distinct', 'guard_count': 2, 'rejected': True, 'tag': 'SuY'}, {'case': 'left', 'guard_count': 1, 'rejected': True, 'tag': 'SuZ'}, {'case': 'right', 'guard_count': 1, 'rejected': True, 'tag': 'SuZ'}, {'case': 'diagonal', 'guard_count': 1, 'rejected': True, 'tag': 'SuZ'}, {'case': 'both_distinct', 'guard_count': 2, 'rejected': True, 'tag': 'SuZ'}, {'case': 'inactive', 'guard_count': 1, 'rejected': True, 'tag': 'FcFinal'}, {'case': 'inactive', 'guard_count': 1, 'rejected': True, 'tag': 'canonical_safety_raw'}], 'narrow_record': {'actual_profile_witness_gate_required_before_dispatch': True, 'all_states_reachable_requirement': False, 'anchor_labels': 20, 'clause_families': {'rc_left': 15552, 'rc_right_off_diagonal': 15120, 'safety_raw': 64}, 'clauses': 30736, 'collector_zero_propagation_claimed': False, 'concrete_CNF_completeness_claimed': False, 'cutoff_fixed_in_advance': False, 'cutoff_interval': [20, 36], 'cutoff_membership_tag': 'P196AnchoredReachableCutoffV1', 'diagonal_duplicate_clauses_omitted': 432, 'guard_form': 'active(coordinate) OR NOT existing_witness', 'lean_theorem_asserted_by_this_program': False, 'literals': 61472, 'maximum_clause_length': 2, 'monitor_states': 4, 'native_profile_states': 27, 'native_query_calls': 0, 'native_states': 45, 'new_collector_variables': 0, 'new_cutoff_variables': 0, 'new_transition_variables': 0, 'new_variables': 0, 'order': 'anchor20-profile27-rc-both-coordinates-raw4-active-support', 'original_candidate_checks_still_required': True, 'original_closure_safety_seed_constraints_replaced': False, 'parent_clauses_reemitted': 0, 'raw_coordinates': ['a'], 'rc_coordinates': ['a', 'b'], 'schema': 'p196-original-anchor20-profile27-inactive-rc-raw-v1', 'solver_solve_calls': 0, 'states': 36}, 'new_ID_allocations': 0, 'original_ID_map_unchanged': True, 'original_prefix_unchanged': True, 'repeat_refusals': ['narrow', 'collectors'], 'singleton_aliases': {'group_alias_pairs': 33696, 'route_alias_pairs': 5184}, 'states': 36, 'valuations': [{'case': 'supported_witnesses_true', 'cutoff': 20, 'satisfied': True}, {'case': 'all_witnesses_false', 'cutoff': 20, 'satisfied': True}, {'case': 'supported_witnesses_true', 'cutoff': 21, 'satisfied': True}, {'case': 'all_witnesses_false', 'cutoff': 21, 'satisfied': True}, {'case': 'supported_witnesses_true', 'cutoff': 35, 'satisfied': True}, {'case': 'all_witnesses_false', 'cutoff': 35, 'satisfied': True}, {'case': 'supported_witnesses_true', 'cutoff': 36, 'satisfied': True}, {'case': 'all_witnesses_false', 'cutoff': 36, 'satisfied': True}]}
    selected=[x for x in profile_controls["sizes"] if type(x["states"]) is int and x["states"]==36]
    need(len(selected)==1 and same_json(selected[0],expected_support),
         "Actual complete support/control records differ")
    need(sha(new["dfa196_search/reverse_profile_gate.py"])==REVERSE_GUARD and
         sha(new["dfa196_search/reverse_profile_collector_adapter.py"])==REVERSE_ADAPTER,
         "Reviewed reverse guard/adapter changed")
    reverse_controls=json.loads(bound(package/"reverse_profile_controls/result.json",REVERSE_CONTROLS))
    need(reverse_controls["status"]=="PASS_NEW_REVERSE_PROFILE_COLLECTOR_CONTROLS" and
         reverse_controls["input_files_unchanged"] is True and
         reverse_controls["adapter_sha256"]==REVERSE_ADAPTER and
         all(type(reverse_controls[k]) is int and reverse_controls[k]==0 for k in
             ("old_controls_repeated","old_census_calls","solver_calls","native_queries",
              "Lean_calls","checker_calls","old_encoding_blocks_executed")),
         "Actual sole new reverse controls differ")
    expected_reverse={'canonical_cases': [{'cutoff': 20, 'new_clauses_checked': 90720}, {'cutoff': 35, 'new_clauses_checked': 90720}, {'cutoff': 36, 'new_clauses_checked': 90720}], 'collector_templates': 70, 'finite_OR_assignments': 0, 'oracle_clause_multiset': 'PASS', 'prior_prefix_and_ID_map_unchanged': True, 'record': {'all_states_reachable_requirement': False, 'clause_families': {'route_reverse': 75168, 'source_reverse': 15552}, 'clauses': 90720, 'concrete_CNF_completeness_claimed': False, 'existing_forward_collector_clauses_retained': True, 'existing_profile_inventory': {'Rc': 34992, 'SuGroup': 15552, 'SuY': 75168, 'SuZ': 321408}, 'lean_theorem_asserted_by_this_program': False, 'literal_families': {'route_reverse': 476928, 'source_reverse': 47952}, 'literals': 524880, 'maximum_clause_length': 12, 'native_query_calls': 0, 'new_lean_clause_correspondence_gate_required_before_dispatch': True, 'new_variables': 0, 'order': 'source-set-major-a-b-then-target-input-major-a-b-output-order', 'original_candidate_checks_still_required': True, 'original_constraints_replaced': False, 'parent_clauses_reemitted': 0, 'retained_quotient_table_sha256': '5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86', 'route_singleton_aliases_retained': 4, 'same_profile_witness_1_9_gate_required_before_dispatch': True, 'schema': 'p196-original-canonical-reverse-profile-collectors-v1', 'simultaneous_canonical_supported_witness_required': True, 'singleton_keys_allocated': 0, 'singleton_tautologies_emitted': 0, 'solver_calls': 0, 'source_singleton_aliases_retained': 26, 'states': 36}, 'repeat_refused_before_emission': True, 'spurious_collectors_rejected': 70, 'states': 36}
    selected_reverse=[x for x in reverse_controls["sizes"] if type(x["states"]) is int and x["states"]==36]
    need(len(selected_reverse)==1 and same_json(selected_reverse[0],expected_reverse),
         "Actual complete reverse-control record differs")
    return manifest,manifest_raw,old,new

def install_exact(root,name,raw):
    path=safe_path(root,name);path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists():need(path.read_bytes()==raw,"Existing different source: "+name)
    else:
        with path.open("xb") as handle:
            handle.write(raw);handle.flush();os.fsync(handle.fileno())

def materialize(package,root):
    manifest,manifest_raw,old,new=verify_packet(package)
    need(str(root)==manifest["required_workspace_root"]=="/workspace/scratch/41adaf5a294f",
         "Different inherited workspace root")
    for name,raw in old.items():install_exact(root,name,raw)
    for name,raw in new.items():install_exact(root,name,raw)
    sys.path.insert(0,str(root/"dfa196_search"));sys.path.insert(0,str(root/"dfa196_search/runtime"))
    import prefix_exclusion_direct36_reverse_profile as prefix
    prefix.check_binding()
    spec=importlib.util.spec_from_file_location("direct36_reverse_profile_preparation_driver",
        root/"dfa196_search/run_actual196_direct36_reverse_profile.py")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    groups=module.source_manifest();proof=groups["incoming_profile_lean_gate"]
    anchored=groups["anchored_successor_lean_gate"]
    reachable=groups["reachable_cutoff_lean_gate"]
    inactive=groups["inactive_tail_lean_gate"]
    profile=groups["inactive_profile_lean_gate"]
    reverse=groups["reverse_profile_lean_gate"]
    old_gate=json.loads(bound(package.parent/"actual196_direct36_profile_41ada"/"preparation_pass.json",PARENT_PREPARATION))
    need(len(groups)==44 and proof["modules"]==9 and proof["endpoints"]==62 and
         same_json(proof,old_gate["incoming_profile_gate"]) and
         anchored["status"]=="PASS_BOUND_ANCHORED_SUCCESSOR_NORMALIZATION" and
         anchored["modules"]==4 and anchored["endpoints"]==16 and
         anchored["lean_replayed_here"] is False and
         type(anchored["constructor_queries"]) is int and anchored["constructor_queries"]==0 and
         anchored["whole_repository_verification"] is False and
         same_json(anchored,old_gate["anchored_successor_gate"]) and
         reachable["modules"]==4 and reachable["endpoints"]==10 and
         sha(json.dumps(reachable,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REACHABLE_IDENTITY_SHA and
         same_json(reachable,old_gate["reachable_cutoff_gate"]) and
         type(inactive["modules"]) is int and inactive["modules"]==2 and
         type(inactive["endpoints"]) is int and inactive["endpoints"]==19 and
         sha(json.dumps(inactive,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==INACTIVE_IDENTITY_SHA and
         same_json(inactive,old_gate["inactive_tail_gate"]) and
         type(profile["modules"]) is int and profile["modules"]==1 and
         type(profile["endpoints"]) is int and profile["endpoints"]==9 and
         profile["status"]=="PASS_BOUND_INACTIVE_PROFILE_SUPPORT" and
         profile["lean_replayed_here"] is False and
         profile["whole_repository_verification"] is False and
         type(profile["constructor_queries"]) is int and profile["constructor_queries"]==0 and
         sha(json.dumps(profile,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==PROFILE_IDENTITY_SHA and
         same_json(profile,old_gate["inactive_profile_gate"]) and
         type(reverse["modules"]) is int and reverse["modules"]==1 and
         type(reverse["endpoints"]) is int and reverse["endpoints"]==4 and
         reverse["status"]==REVERSE_IDENTITY_STATUS and
         reverse["lean_replayed_here"] is False and reverse["whole_repository_verification"] is False and
         type(reverse["constructor_queries"]) is int and reverse["constructor_queries"]==0 and
         sha(json.dumps(reverse,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REVERSE_IDENTITY_SHA,
         "Unexpected complete source/proof scope")
    need(not any(n.startswith(("pysat","pysolvers","z3")) for n in sys.modules),
         "Preparation imported a solver")
    return {"schema":"p196-direct36-reverse-profile-runtime-preparation-v1",
      "status":"PASS_DIRECT36_REVERSE_PROFILE_RUNTIME_PREPARATION",
      "utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
      "source_commit":os.environ.get("GITHUB_SHA"),"manifest_sha256":sha(manifest_raw),
      "prepare_source_sha256":sha(Path(__file__).read_bytes()),
      "source_sha256":manifest["files"],"states":36,"parent_states":36,
      "source_groups":len(groups),"closure_clauses":CLOSURE,"global_safety_clauses":SAFETY,
      "inherited_refinements":6805,"inherited_inputs_unchanged":True,
      "four_case_constraints":False,"proof_capture_source_sha256":CAPTURE,
      "incoming_profile_gate":proof,"anchored_successor_gate":anchored,
      "anchored_successor_order":ORDER,"anchored_clauses":ANCHOR_CLAUSES,
      "anchored_new_variables":ANCHOR_VARIABLES,
      "anchored_order_lean_status":"FULL_PASS_4_SOURCE_16_ENDPOINTS",
      "reachable_cutoff_gate":reachable,"reachable_cutoff_order":REACHABLE_ORDER,
      "reachable_cutoff_lean_status":"FULL_PASS_4_SOURCE_10_ENDPOINTS",
      "reachable_clauses":12951,"reachable_new_variables":16,
      "reachable_literals":2460166,"reachable_maximum_clause_length":685,
      "inactive_tail_gate":inactive,"inactive_tail_order":INACTIVE_ORDER,
      "inactive_tail_lean_status":"FULL_PASS_2_SOURCE_19_ENDPOINTS",
      "inactive_tail_clauses":480,"inactive_tail_new_variables":0,
      "inactive_tail_literals":960,"inactive_tail_maximum_clause_length":2,
      "inactive_profile_gate":profile,
      'inactive_profile_order': 'anchor20-profile27-rc-both-coordinates-raw4-active-support',
      'inactive_collector_order': 'existing-pool-collector-support-left-before-right-diagonal-once',
      'inactive_profile_lean_status': 'FULL_PASS_1_SOURCE_9_ENDPOINTS',
      'inactive_profile_clauses': 30736,
      'inactive_profile_new_variables': 0,
      'inactive_profile_literals': 61472,
      'inactive_profile_maximum_clause_length': 2,
      'inactive_collector_clauses': 361552,
      'inactive_collector_new_variables': 0,
      'inactive_collector_literals': 723104,
      'inactive_collector_maximum_clause_length': 2,
      'profile_support_added_clauses': 392288,
      'profile_support_added_variables': 0,
      "inactive_profile_controls_sha256":PROFILE_CONTROLS,
      "reverse_profile_gate":reverse,
      'reverse_profile_order': 'source-set-major-a-b-then-target-input-major-a-b-output-order',
      'reverse_profile_lean_status': 'FULL_PASS_1_SOURCE_4_ENDPOINTS',
      'reverse_profile_clauses': 90720,
      'reverse_profile_new_variables': 0,
      'reverse_profile_literals': 524880,
      'reverse_profile_maximum_clause_length': 12,
      "reverse_profile_controls_sha256":REVERSE_CONTROLS,
      "cutoff_fixed_in_advance":False,
      "reused_preparation_receipt_sha256":PARENT_PREPARATION,
      "controls_repeated":False,"solver_calls":0,"p196_native_queries":0,
      "lean_started":False,"p196_status":"UNRESOLVED"}

def main():
    need(__debug__,"Optimized Python is unsupported")
    parser=argparse.ArgumentParser();parser.add_argument("--root",type=Path,required=True)
    args=parser.parse_args();receipt=materialize(Path(__file__).resolve().parent,args.root)
    with(args.root/"direct36_reverse_profile_preparation_receipt.json").open("x") as handle:
        json.dump(receipt,handle,indent=2);handle.write("\n");handle.flush();os.fsync(handle.fileno())
    print(json.dumps(receipt,separators=(",",":")),flush=True)

if __name__=="__main__":main()
