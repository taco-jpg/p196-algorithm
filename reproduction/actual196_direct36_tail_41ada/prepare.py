#!/usr/bin/env python3
"""Prepare same-size36 tail reset with inherited9/62,4/16,4/10 and separate2/19.

Only frozen source/evidence bytes and new metadata are checked.
No solver, Lean invocation, native query, trajectory probe, or old control is run.
"""
import argparse, ast, copy, datetime, hashlib, importlib.util, json, os
from pathlib import Path
import sys

PARENT_MANIFEST="0d253896ddfdc4992c07b608e0967794cf70fac4904b1dc758dc3d73b439088c"
PARENT_PREPARATION="c99dc88e8f36c31268e988c92a62f2c9c6f83e257570260618350b3e0c720a08"
PARENT_REVIEW="d6132c9bec7d28e8cfb507f9f050b6029aa4c7c056c009d3aa9082790146f0c5"
PREDECESSOR_READBACK="76f0c8ce22bc674bd188ceac920e2dd8420f98a677d49ba80cb72a84de0d085f"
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
         manifest["cutoff_fixed_in_advance"] is False,
         "Wrong full original construction scope or incomplete new proof gate")
    need(manifest["prepare_source_sha256"]==sha(Path(__file__).read_bytes()),
         "Preparation script differs")
    parent=package.parent/"actual196_direct36_41ada"
    old_manifest=json.loads(bound(parent/"manifest.json",PARENT_MANIFEST))
    old_gate=json.loads(bound(parent/"preparation_pass.json",PARENT_PREPARATION))
    old_review=json.loads(bound(parent/"source_review.json",PARENT_REVIEW))
    need(old_gate["status"]=="PASS_DIRECT36_REACHABLE_CUTOFF_RUNTIME_PREPARATION" and
         old_gate["manifest_sha256"]==PARENT_MANIFEST and
         old_gate["source_sha256"]==old_manifest["files"] and
         old_gate["p196_native_queries"]==old_gate["solver_calls"]==0 and
         old_gate["controls_repeated"] is False and old_gate["lean_started"] is False,
         "Accepted36 preparation identity differs")
    need(old_review["status"]=="PASS_DIRECT36_CONSTRUCTION_SOURCE_REVIEW" and
         old_review["source_sha256"]=={x["path"]:x["sha256"] for x in old_manifest["files"]},
         "Independent predecessor source review differs")
    prior=json.loads(bound(package/"predecessor_readback.json",PREDECESSOR_READBACK))
    need(prior["status"]=="PASS_ORIGINAL_ARTIFACT_AND_COMPLETE_QUERY_RECORDS" and
         prior["run_id"]==51697895953 and prior["run_attempt"]==1 and
         prior["source_commit"]=="bb2fb5349218c4476f2b090e7eac25bdb41f401b" and
         prior["outcome"]==prior["run"]["outcome"]=="UNKNOWN" and
         prior["duplicate_native_query_forbidden"] is True and
         prior["candidate_ready_for_existing_intake"] is False and
         prior["candidate_exported"] is False and prior["lean_theorem"] is False and
         prior["query"]["query_sha256"]=="4818d8d439afdc67220e76a725f47fc1ce8e68c4970ffe24c0c01acc492acca2" and
         all(type(prior["execution"][k]) is int and prior["execution"][k]==0 for k in
             ("solver_calls","native_queries","Lean_calls","proof_replays","query_emissions")),
         "Completed36 original-query audit is not preserved")
    old={}
    for entry in old_manifest["files"]:
        raw=bound(safe_path(parent/"source",entry["path"]),entry["sha256"])
        need(len(raw)==entry["bytes"],"Original overlay size differs")
        old[entry["path"]]=raw
    new={}
    need(len(manifest["files"])==204 and
         len({x["path"] for x in manifest["files"]})==len(manifest["files"]),
         "Duplicate packet paths")
    for entry in manifest["files"]:
        raw=bound(safe_path(package/"source",entry["path"]),entry["sha256"])
        need(len(raw)==entry["bytes"],"New overlay size differs")
        new[entry["path"]]=raw
        if entry["path"].endswith(".py"):ast.parse(raw,filename=entry["path"])
    required={"dfa196_search/"+name for name in
        ("direct36_tail_binding.json","prefix_exclusion_direct36_tail.py","direct36_tail_records.py",
         "run_actual196_direct36_tail.py","incoming_profile_adapter.py","incoming_profile_gate.py",
         "source_union_gate.py","native_proof_capture.py",
         "anchored_successor_gate.py","anchored_successor_adapter.py",
         "reachable_cutoff_gate.py","reachable_cutoff_adapter.py",
         "inactive_tail_gate.py","inactive_tail_adapter.py")}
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
    need(derivation["schema"]=="p196-direct36-tail-exact-source-delta-v1" and
         derivation["states"]==36 and derivation["predecessor_states"]==36 and
         derivation["inverse_recovery"]=="EXACT" and derivation["native_queries"]==0 and
         derivation["controls_repeated"] is False and set(derivation["deltas"])=={"prefix","records","driver"},
         "Exact new source derivation is absent")
    mapping={"prefix":("prefix_exclusion_direct36_tail.py","prefix_exclusion_direct36.py"),
             "records":("direct36_tail_records.py","direct36_records.py"),
             "driver":("run_actual196_direct36_tail.py","run_actual196_direct36.py")}
    for key,(new_name,old_name) in mapping.items():
        recovered=new["dfa196_search/"+new_name].decode()
        for change in reversed(derivation["deltas"][key]):
            need(recovered.count(change["after"])==change["occurrences"],
                 "Ambiguous inverse delta")
            recovered=recovered.replace(change["after"],change["before"])
        need(recovered.encode()==old["dfa196_search/"+old_name],
             "Undeclared original source change: "+key)
    binding=json.loads(new["dfa196_search/direct36_tail_binding.json"])
    expected=json.loads(old["dfa196_search/direct36_binding.json"])
    inherited=copy.deepcopy(expected["incoming_profile_gate"])
    old_predecessor=copy.deepcopy(expected["predecessor_construction"])
    expected.update(inactive_tail_order=INACTIVE_ORDER,
                    inactive_tail_gate=binding["inactive_tail_gate"],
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
         binding["inactive_tail_gate"]["endpoint_count"]==19,
         "Saved constraints or accepted old proof pin changed")
    predecessor=binding["predecessor_construction"]
    need(predecessor["run"]==51697895953 and
         predecessor["source_commit"]==prior["source_commit"] and
         predecessor["outcome"]=="UNKNOWN" and predecessor["repeated"] is False and
         predecessor["artifact"]==prior["artifact_id"] and
         predecessor["artifact_sha256"]==prior["artifact_sha256"] and
         predecessor["original_query_sha256"]==prior["query"]["query_sha256"] and
         predecessor["independent_readback_sha256"]==PREDECESSOR_READBACK and
         predecessor["native_search_state_reused"] is False and
         predecessor["new_refinements"]==0 and
         predecessor["structural_predecessor_only"] is True and
         predecessor["result_commit"]=="a91570104cb3329ddc9214723996f745bd10fc13" and
         same_json(predecessor["preceding_constructor"],old_predecessor),
         "Wrong distinct predecessor query")
    replaced={"dfa196_search/"+name for name in
        ("prefix_exclusion_direct36.py","direct36_records.py",
         "run_actual196_direct36.py","direct36_binding.json")}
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
    changed=derivation["files"]
    need(len(changed)==6 and len({row["path"] for row in changed})==6,"Wrong six-source delta")
    for row in changed:
        need(row["path"] in new and len(new[row["path"]])==row["bytes"] and
             sha(new[row["path"]])==row["sha256"],"Declared36-tail source differs")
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
    import prefix_exclusion_direct36_tail as prefix
    prefix.check_binding()
    spec=importlib.util.spec_from_file_location("direct36_tail_preparation_driver",
        root/"dfa196_search/run_actual196_direct36_tail.py")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    groups=module.source_manifest();proof=groups["incoming_profile_lean_gate"]
    anchored=groups["anchored_successor_lean_gate"]
    reachable=groups["reachable_cutoff_lean_gate"]
    inactive=groups["inactive_tail_lean_gate"]
    old_gate=json.loads(bound(package.parent/"actual196_direct36_41ada"/"preparation_pass.json",PARENT_PREPARATION))
    need(len(groups)==36 and proof["modules"]==9 and proof["endpoints"]==62 and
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
         sha(json.dumps(inactive,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==INACTIVE_IDENTITY_SHA,
         "Unexpected complete source/proof scope")
    need(not any(n.startswith(("pysat","pysolvers","z3")) for n in sys.modules),
         "Preparation imported a solver")
    return {"schema":"p196-direct36-tail-runtime-preparation-v1",
      "status":"PASS_DIRECT36_TAIL_RUNTIME_PREPARATION",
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
      "cutoff_fixed_in_advance":False,
      "reused_preparation_receipt_sha256":PARENT_PREPARATION,
      "controls_repeated":False,"solver_calls":0,"p196_native_queries":0,
      "lean_started":False,"p196_status":"UNRESOLVED"}

def main():
    need(__debug__,"Optimized Python is unsupported")
    parser=argparse.ArgumentParser();parser.add_argument("--root",type=Path,required=True)
    args=parser.parse_args();receipt=materialize(Path(__file__).resolve().parent,args.root)
    with(args.root/"direct36_tail_preparation_receipt.json").open("x") as handle:
        json.dump(receipt,handle,indent=2);handle.write("\n");handle.flush();os.fsync(handle.fileno())
    print(json.dumps(receipt,separators=(",",":")),flush=True)

if __name__=="__main__":main()
