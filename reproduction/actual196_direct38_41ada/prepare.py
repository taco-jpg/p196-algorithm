#!/usr/bin/env python3
"""Prepare distinct38 after its exact9-module62-endpoint closure proof gate.

Only frozen source/evidence bytes and new metadata are checked.
No solver, Lean invocation, native query, trajectory probe, or old control is run.
"""
import argparse, ast, copy, datetime, hashlib, importlib.util, json, os
from pathlib import Path
import sys

PARENT_MANIFEST="ffaa011ee90917bdac75e5ab3b1f997c09d9e902c7ac4070d76cf15f0e23e1c7"
PARENT_PREPARATION="a67e06ba620ecccf2d33476486c60e21cb97b4449b4c5745ac88c5ab6634976d"
PARENT_REVIEW="3706180b1a25190480032cd3b7163f607f12157eff069940d0eed0fbafc656c5"
PREDECESSOR_READBACK="34a9c817645a1b76f0035efa26077407441ffb3594e82787e014eabfe8262d64"
ENCODER="0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0"
CAPTURE="a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea"
OLD_GUARD="b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
REPRESENTATION="shared-native-incoming-profile-source-sets-before-output"
CLOSURE=1+310*38**3+605*38**2
SAFETY=75*38**2+12*38+1

def sha(raw):return hashlib.sha256(raw).hexdigest()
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
         manifest["states"]==38 and manifest["parent_states"]==35 and
         manifest["closure_clauses"]==CLOSURE and manifest["global_safety_clauses"]==SAFETY and
         manifest["four_case_constraints"] is False and
         manifest["retained_completed_refinements"]==6805 and
         manifest["full_original_closure_condition"] is True and
         manifest["native_proof_capture_changed"] is False and
         manifest["closure_representation"]==REPRESENTATION and
         manifest["lean_equivalence_status"]=="CANONICAL_PASS_9_SOURCE_62_ENDPOINTS",
         "Wrong full original construction scope or incomplete new proof gate")
    need(manifest["prepare_source_sha256"]==sha(Path(__file__).read_bytes()),
         "Preparation script differs")
    parent=package.parent/"actual196_direct35_41ada"
    old_manifest=json.loads(bound(parent/"manifest.json",PARENT_MANIFEST))
    old_gate=json.loads(bound(parent/"preparation_pass.json",PARENT_PREPARATION))
    old_review=json.loads(bound(parent/"source_review.json",PARENT_REVIEW))
    need(old_gate["status"]=="PASS_DIRECT35_SOURCE_UNION_RUNTIME_PREPARATION" and
         old_gate["manifest_sha256"]==PARENT_MANIFEST and
         old_gate["source_sha256"]==old_manifest["files"] and
         old_gate["p196_native_queries"]==old_gate["solver_calls"]==0 and
         old_gate["controls_repeated"] is False and old_gate["lean_started"] is False,
         "Accepted35 preparation identity differs")
    need(old_review["status"]=="PASS_DIRECT35_CONSTRUCTION_SOURCE_REVIEW" and
         old_review["source_sha256"]=={x["path"]:x["sha256"] for x in old_manifest["files"]},
         "Independent predecessor source review differs")
    prior=json.loads(bound(package/"predecessor_readback.json",PREDECESSOR_READBACK))
    need(prior["status"]=="PASS_COMPLETE_QUERY_IDENTITY_UNKNOWN_OUTCOME" and
         prior["run_id"]==51657295574 and
         prior["source_commit"]=="83a9f09b44732669a4998fbc30ef1dad5b590277" and
         prior["run"]["outcome"]=="UNKNOWN" and prior["duplicate_query_forbidden"] is True and
         prior["candidate_count"]==0 and prior["saved_native_proof"] is False and
         prior["query"]["query_sha256"]=="7e68308874166fe95010e11956f02cf4c50857a33e116da9e5767b6a6cf99a2f" and
         prior["solver_calls"]==prior["proof_checker_calls"]==prior["lean_calls"]==0,
         "Completed35 original-query audit is not preserved")
    old={}
    for entry in old_manifest["files"]:
        raw=bound(safe_path(parent/"source",entry["path"]),entry["sha256"])
        need(len(raw)==entry["bytes"],"Original overlay size differs")
        old[entry["path"]]=raw
    new={}
    need(len({x["path"] for x in manifest["files"]})==len(manifest["files"]),
         "Duplicate packet paths")
    for entry in manifest["files"]:
        raw=bound(safe_path(package/"source",entry["path"]),entry["sha256"])
        need(len(raw)==entry["bytes"],"New overlay size differs")
        new[entry["path"]]=raw
        if entry["path"].endswith(".py"):ast.parse(raw,filename=entry["path"])
    required={"dfa196_search/"+name for name in
        ("direct38_binding.json","prefix_exclusion_direct38.py","direct38_records.py",
         "run_actual196_direct38.py","incoming_profile_adapter.py","incoming_profile_gate.py",
         "source_union_gate.py","native_proof_capture.py")}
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
    need(derivation["schema"]=="p196-direct38-exact-source-delta-v1" and
         derivation["states"]==38 and derivation["predecessor_states"]==35 and
         derivation["inverse_recovery"]=="EXACT" and derivation["native_queries"]==0 and
         derivation["controls_repeated"] is False and set(derivation["deltas"])=={"prefix","records","driver"},
         "Exact new source derivation is absent")
    mapping={"prefix":("prefix_exclusion_direct38.py","prefix_exclusion_direct35.py"),
             "records":("direct38_records.py","direct35_records.py"),
             "driver":("run_actual196_direct38.py","run_actual196_direct35.py")}
    for key,(new_name,old_name) in mapping.items():
        recovered=new["dfa196_search/"+new_name].decode()
        for change in reversed(derivation["deltas"][key]):
            need(recovered.count(change["after"])==change["occurrences"],
                 "Ambiguous inverse delta")
            recovered=recovered.replace(change["after"],change["before"])
        need(recovered.encode()==old["dfa196_search/"+old_name],
             "Undeclared original source change: "+key)
    binding=json.loads(new["dfa196_search/direct38_binding.json"])
    expected=json.loads(old["dfa196_search/direct35_binding.json"])
    inherited=copy.deepcopy(expected["source_union_gate"])
    expected.update(states=38,closure_representation=REPRESENTATION,
                    incoming_profile_gate=binding["incoming_profile_gate"],
                    predecessor_construction=binding["predecessor_construction"])
    need(binding==expected and
         binding["incoming_profile_gate"]["status"]=="CANONICAL_PASS" and
         binding["incoming_profile_gate"]["source_union_gate"]==inherited,
         "Saved constraints or accepted old proof pin changed")
    predecessor=binding["predecessor_construction"]
    need(predecessor["run"]==51657295574 and
         predecessor["source_commit"]==prior["source_commit"] and
         predecessor["outcome"]=="UNKNOWN" and predecessor["repeated"] is False and
         predecessor["artifact"]==prior["artifact_id"] and
         predecessor["artifact_sha256"]==prior["artifact_sha256"] and
         predecessor["original_query_sha256"]==prior["query"]["query_sha256"] and
         predecessor["independent_readback_sha256"]==PREDECESSOR_READBACK and
         predecessor["native_search_state_reused"] is False,
         "Wrong distinct predecessor query")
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
    import prefix_exclusion_direct38 as prefix
    prefix.check_binding()
    spec=importlib.util.spec_from_file_location("direct38_preparation_driver",
        root/"dfa196_search/run_actual196_direct38.py")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    groups=module.source_manifest();proof=groups["incoming_profile_lean_gate"]
    need(len(groups)==27 and proof["modules"]==9 and proof["endpoints"]==62,
         "Unexpected complete source/proof scope")
    need(not any(n.startswith(("pysat","pysolvers","z3")) for n in sys.modules),
         "Preparation imported a solver")
    return {"schema":"p196-direct38-runtime-preparation-v1",
      "status":"PASS_DIRECT38_INCOMING_PROFILE_RUNTIME_PREPARATION",
      "utc":datetime.datetime.now(datetime.timezone.utc).isoformat(),
      "source_commit":os.environ.get("GITHUB_SHA"),"manifest_sha256":sha(manifest_raw),
      "prepare_source_sha256":sha(Path(__file__).read_bytes()),
      "source_sha256":manifest["files"],"states":38,"parent_states":35,
      "source_groups":len(groups),"closure_clauses":CLOSURE,"global_safety_clauses":SAFETY,
      "inherited_refinements":6805,"inherited_inputs_unchanged":True,
      "four_case_constraints":False,"proof_capture_source_sha256":CAPTURE,
      "incoming_profile_gate":proof,"reused_preparation_receipt_sha256":PARENT_PREPARATION,
      "controls_repeated":False,"solver_calls":0,"p196_native_queries":0,
      "lean_started":False,"p196_status":"UNRESOLVED"}

def main():
    need(__debug__,"Optimized Python is unsupported")
    parser=argparse.ArgumentParser();parser.add_argument("--root",type=Path,required=True)
    args=parser.parse_args();receipt=materialize(Path(__file__).resolve().parent,args.root)
    with(args.root/"direct38_preparation_receipt.json").open("x") as handle:
        json.dump(receipt,handle,indent=2);handle.write("\n");handle.flush();os.fsync(handle.fileno())
    print(json.dumps(receipt,separators=(",",":")),flush=True)

if __name__=="__main__":main()
