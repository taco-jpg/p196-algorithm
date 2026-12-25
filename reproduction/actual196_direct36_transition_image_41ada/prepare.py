#!/usr/bin/env python3
"""Prepare distinct36 transition-image families with seven inherited gates and the new Image1/4.

Only frozen source/evidence bytes and new metadata are checked.
No solver, Lean invocation, native query, trajectory probe, or old control is run.
"""
import argparse, ast, copy, datetime, hashlib, importlib.util, json, os
from pathlib import Path
import sys

PARENT_MANIFEST='c201fd3de357eb70cc1ce1fd69bf346a40bcbf0008f92a92ce0205c0f7fcac44'
PARENT_PREPARATION='91ae4f15791457b67568bb03db9d6d2810991adfe68d4796dcbef384b873a19b'
PARENT_REVIEW='137d6416575c9f17963809b7cffb73cd0efcbbb82e53e975b244994e011bac01'
PREDECESSOR_READBACK='73b4b2d3394dc35c12d3cc95f821881a3178622016c1fb31cb94c009583145ce'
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
SOURCE_FILES = None  # Actual complete inventory comes only from the bound context.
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


OPERATIONS_SUPPORT_SHA256 = "f15398e1e77c3a9a3b445373b0f3aaec59ae15b5e0b46c216c41c5baf7f50bd9"

def _ops(package):
    helper = Path(package) / "operations_support.py"
    helper_raw = helper.read_bytes()
    need(hashlib.sha256(helper_raw).hexdigest() == OPERATIONS_SUPPORT_SHA256,
         "Frozen transition-image operations helper differs")
    spec = importlib.util.spec_from_file_location("transition_image_operations_metadata", helper)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def verify_packet(package):
    return _ops(package).verify_packet(package, Path(__file__))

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
    import prefix_exclusion_direct36_strengthened_profile as prefix
    prefix.check_binding()
    spec=importlib.util.spec_from_file_location("direct36_transition_image_preparation_driver",
        root/"dfa196_search/run_actual196_direct36_transition_image.py")
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    groups=module.source_manifest();proof=groups["incoming_profile_lean_gate"]
    anchored=groups["anchored_successor_lean_gate"]
    reachable=groups["reachable_cutoff_lean_gate"]
    inactive=groups["inactive_tail_lean_gate"]
    profile=groups["inactive_profile_lean_gate"]
    reverse=groups["reverse_profile_lean_gate"]
    strengthened=groups["profile_strengthened_lean_gate"]
    image=groups["transition_image_lean_gate"]
    operations=_ops(package)
    operations.check_identity(package,strengthened)
    operations.check_image_identity(package,image)
    actual_context=operations.context(package)
    strengthened_context=operations.parent_context(package)
    old_gate=json.loads(bound(package.parent/"actual196_direct36_strengthened_profile_41ada"/"preparation_pass.json",PARENT_PREPARATION))
    need(len(groups)==55 and proof["modules"]==9 and proof["endpoints"]==62 and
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
         sha(json.dumps(reverse,sort_keys=True,separators=(",",":"),allow_nan=False).encode())==REVERSE_IDENTITY_SHA and
          same_json(reverse,old_gate["reverse_profile_gate"]) and
          same_json(strengthened,old_gate["profile_strengthened_gate"]),
         "Unexpected complete source/proof scope")
    need(not any(n.startswith(("pysat","pysolvers","z3")) for n in sys.modules),
         "Preparation imported a solver")
    return {"schema":"p196-direct36-transition-image-runtime-preparation-v1",
      "status":"PASS_DIRECT36_TRANSITION_IMAGE_RUNTIME_PREPARATION",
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
      "profile_strengthened_gate":strengthened,
      "profile_strengthened_order":operations.ORDER,
      "profile_strengthened_lean_status":"FULL_PASS_5_SOURCE_29_ENDPOINTS",
      "operations_context_sha256":operations.CONTEXT_SHA256,
      "profile_strengthened_copy_readback_sha256":strengthened_context["copy_readback"]["sha256"],
      "strengthened_predicted_accounting":strengthened["predicted_accounting"],
      "transition_image_gate":image,
      "transition_image_order":operations.IMAGE_ORDER,
      "transition_image_lean_status":"FULL_PASS_1_SOURCE_4_ENDPOINTS",
      "transition_image_copy_readback_sha256":actual_context["copy_readback"]["sha256"],
      "transition_image_fixture_delta_N36":image["observed_fixture_delta_N36"],
      'reverse_profile_order': 'source-set-major-a-b-then-target-input-major-a-b-output-order',
      'reverse_profile_lean_status': 'FULL_PASS_1_SOURCE_4_ENDPOINTS',
      'reverse_profile_clauses': 90720,
      'reverse_profile_new_variables': 0,
      'reverse_profile_literals': 524880,
      'reverse_profile_maximum_clause_length': 12,
      "reverse_profile_controls_sha256":REVERSE_CONTROLS,
      "cutoff_fixed_in_advance":False,
      "reused_preparation_receipt_sha256":operations.PINS["parent_preparation_sha256"],
      "controls_repeated":False,"solver_calls":0,"p196_native_queries":0,
      "lean_started":False,"p196_status":"UNRESOLVED"}

def main():
    need(__debug__,"Optimized Python is unsupported")
    parser=argparse.ArgumentParser();parser.add_argument("--root",type=Path,required=True)
    args=parser.parse_args();receipt=materialize(Path(__file__).resolve().parent,args.root)
    with(args.root/"direct36_transition_image_preparation_receipt.json").open("x") as handle:
        json.dump(receipt,handle,indent=2);handle.write("\n");handle.flush();os.fsync(handle.fileno())
    print(json.dumps(receipt,separators=(",",":")),flush=True)

if __name__=="__main__":main()
