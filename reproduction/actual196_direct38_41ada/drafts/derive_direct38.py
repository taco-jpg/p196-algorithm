#!/usr/bin/env python3
"""Derive one distinct 38-state constructor only from frozen35 source and an accepted new proof pin."""
from pathlib import Path
import argparse, ast, copy, hashlib, json

HERE = Path(__file__).resolve().parent
ORIGINAL = HERE / "original"
ENCODER = HERE.parent / "root_profile_quotient_encoder/incoming_profile_adapter.py"
ENCODER_SHA = "0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0"
REPRESENTATION = "shared-native-incoming-profile-source-sets-before-output"
CLOSURE = 1 + 310*38**3 + 605*38**2
SAFETY = 75*38**2 + 12*38 + 1

def sha(raw): return hashlib.sha256(raw).hexdigest()
def need(ok, message):
    if not ok: raise ValueError(message)
def encode(value): return (json.dumps(value, indent=2) + "\n").encode()
def frozen(name, digest=None):
    raw = (ORIGINAL/name).read_bytes()
    if digest is not None: need(sha(raw) == digest, "Original bytes differ: " + name)
    return raw.decode()
def replace_checked(text, before, after, log, label, count=None):
    actual = text.count(before)
    need(actual > 0 and (count is None or actual == count), "Delta mismatch: " + label)
    log.append({"label":label,"before":before,"after":after,"occurrences":actual})
    return text.replace(before, after)

def derive(pin):
    need(isinstance(pin,dict) and pin.get("status") == "CANONICAL_PASS",
         "The complete normalization/quotient/finite proof pin is required")
    old_binding_raw=frozen("direct35_binding.exact.json",
        "226d5c3ffc9cdf7c5e20d4abb4decdc8614a31102a39acc16e7fac44c31ca3b3")
    old_binding=json.loads(old_binding_raw)
    need(pin.get("source_union_gate") == old_binding["source_union_gate"],
         "Inherited5/35 proof pin changed")
    guard=(HERE/"incoming_profile_gate.py").read_bytes()
    ast.parse(guard)
    encoder=ENCODER.read_bytes()
    need(sha(encoder)==ENCODER_SHA,"Reviewed quotient encoder changed")
    binding=copy.deepcopy(old_binding)
    binding.update(states=38,closure_representation=REPRESENTATION,
        incoming_profile_gate=pin,predecessor_construction={
          "run":51657295574,
          "source_commit":"83a9f09b44732669a4998fbc30ef1dad5b590277",
          "outcome":"UNKNOWN","repeated":False,"artifact":17798779065,
          "artifact_sha256":"e462f906eb8988b523f525eb4334ed7f2ecd83e8eec6df09571b04360c5a61e3",
          "original_query_sha256":"7e68308874166fe95010e11956f02cf4c50857a33e116da9e5767b6a6cf99a2f",
          "independent_readback_blob":"c29fa07be32fb8da932c71714b13d14bb99c1217",
          "independent_readback_sha256":"34a9c817645a1b76f0035efa26077407441ffb3594e82787e014eabfe8262d64",
          "independent_proof_check":"NOT_APPLICABLE_UNKNOWN",
          "native_search_state_reused":False})
    files={"dfa196_search/direct38_binding.json":encode(binding),
           "dfa196_search/incoming_profile_adapter.py":encoder,
           "dfa196_search/incoming_profile_gate.py":guard,
           "dfa196_search/source_union_gate.py":frozen("source_union_gate.original.py",
             "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726").encode(),
           "dfa196_search/native_proof_capture.py":frozen("native_proof_capture.original.py",
             "a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea").encode()}
    deltas={}
    prefix=frozen("prefix_exclusion_direct35.original.py",
        "f067cf481fc7fa66efb308de61cb6d8e0064acbb868d42921327a134f1192bf4")
    log=[]
    prefix=replace_checked(prefix,"direct35","direct38",log,"prefix_filename")
    prefix=replace_checked(prefix,"BINDING['states']==35","BINDING['states']==38",log,"prefix_state",1)
    files["dfa196_search/prefix_exclusion_direct38.py"]=prefix.encode();deltas["prefix"]=log
    records=frozen("direct35_records.original.py",
        "1328e710e44ca83421e6ad049536973b80cc5932fb61ee96f14f1401e1c5b1e2")
    log=[]
    for a,b,label in [
        ("from source_union_gate import check_run_gate","from incoming_profile_gate import check_run_gate","new_guard_import"),
        ("cfg['source_union_gate']","cfg['incoming_profile_gate']","new_config_guard"),
        ("cfg['sources']['source_union_lean_gate']","cfg['sources']['incoming_profile_lean_gate']","new_guard_identity"),
        ("cfg['states'] == 35","cfg['states'] == 38","state"),
        ("Direct35","Direct38","label"),
        ("closure.get('states') == 35","closure.get('states') == 38","closure_state"),
        ("17810276",str(CLOSURE),"closure_count"),
        ("shared-native-source-sets-before-output",REPRESENTATION,"representation"),
        ("closure.get('source_singleton_aliases') == 43","closure.get('source_singleton_aliases') == 26","source_singletons"),
        ("75*35**2+12*35+1","75*38**2+12*38+1","safety_count"),
        ("at35","at38","inapplicable_cut_label")]:
        records=replace_checked(records,a,b,log,label)
    before="            and closure.get('route_singleton_aliases') == 4\n"
    after=before+(
        "            and closure.get('native_states') == 45 and closure.get('native_profile_states') == 27\n"
        "            and closure.get('transducer_arcs') == 872 and closure.get('quotient_arcs') == 503\n"
        "            and closure.get('native_transition_triples') == 314\n"
        "            and closure.get('canonical_quotient_rows_sha256') == '51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4'\n"
        "            and closure.get('source_groups') == 38 and closure.get('source_collect_links') == 25\n"
        "            and closure.get('source_set_output_applications') == 248\n"
        "            and closure.get('target_input_pairs') == 62 and closure.get('route_collect_links') == 310\n"
        "            and closure.get('long_finish_targets') == 19\n")
    records=replace_checked(records,before,after,log,"additional_exact_quotient_shape",1)
    files["dfa196_search/direct38_records.py"]=records.encode();deltas["records"]=log
    driver=frozen("run_actual196_direct35.original.py",
        "3f59b7108691da4840627099cd9c55a144f5524cfac34ef049c5a8379563201d")
    log=[]
    for a,b,label in [
        ("direct35","direct38","owned_paths"),
        ("at35","at38","inapplicable_cut_label"),
        ("parser.add_argument('--states', type=int, default=35)",
         "parser.add_argument('--states', type=int, default=38)","default_state"),
        ("args.states == 35","args.states == 38","exact_state_guard"),
        ("17810276",str(CLOSURE),"closure_count"),
        ("source_union_adapter","incoming_profile_adapter","encoder_module"),
        ("import source_union_gate\n","import incoming_profile_gate\n","proof_guard_import"),
        ("source_union_gate.check_gate","incoming_profile_gate.check_gate","proof_guard_check"),
        ("source_union_gate.copy_gate_receipts","incoming_profile_gate.copy_gate_receipts","proof_guard_copy"),
        ("BINDING['source_union_gate']","BINDING['incoming_profile_gate']","binding_guard"),
        ("cfg['source_union_gate']","cfg['incoming_profile_gate']","config_guard"),
        ("out['source_union_lean_gate']","out['incoming_profile_lean_gate']","guard_result_key"),
        ("source_union_gate=prefix_exclusion.BINDING['incoming_profile_gate']",
         "incoming_profile_gate=prefix_exclusion.BINDING['incoming_profile_gate']","config_keyword"),
        ("shared-native-source-sets-before-output",REPRESENTATION,"representation"),
        ("6ef2e1453d4e4bbc6eb651d506782861c9e46bbe0017608ec832cc17f47b8ea9",ENCODER_SHA,"encoder_pin")]:
        driver=replace_checked(driver,a,b,log,label)
    driver=replace_checked(driver,"SOURCES = {\n","SOURCES = {\n    'incoming_profile_gate_guard': ('dfa196_search/incoming_profile_gate.py', '"+sha(guard)+"'),\n",log,"new_guard_source_pin",1)
    for old,new,label in [
       ("f067cf481fc7fa66efb308de61cb6d8e0064acbb868d42921327a134f1192bf4",sha(prefix.encode()),"prefix_pin"),
       ("1328e710e44ca83421e6ad049536973b80cc5932fb61ee96f14f1401e1c5b1e2",sha(records.encode()),"records_pin"),
       ("226d5c3ffc9cdf7c5e20d4abb4decdc8614a31102a39acc16e7fac44c31ca3b3",sha(files["dfa196_search/direct38_binding.json"]),"binding_pin")]:
        driver=replace_checked(driver,old,new,log,label)
    files["dfa196_search/run_actual196_direct38.py"]=driver.encode();deltas["driver"]=log
    for path,raw in files.items():
        if path.endswith(".py"):ast.parse(raw,filename=path)
    originals={"prefix":frozen("prefix_exclusion_direct35.original.py"),
        "records":frozen("direct35_records.original.py"),
        "driver":frozen("run_actual196_direct35.original.py")}
    results={"prefix":prefix,"records":records,"driver":driver}
    for key in originals:
        recovered=results[key]
        for change in reversed(deltas[key]):
            need(recovered.count(change["after"]) == change["occurrences"],
                 "Inverse delta is ambiguous: "+key+"/"+change["label"])
            recovered=recovered.replace(change["after"],change["before"])
        need(recovered==originals[key],"Inverse delta does not recover frozen source: "+key)
    return files,{"schema":"p196-direct38-exact-source-delta-v1","states":38,
        "predecessor_states":35,"closure_clauses":CLOSURE,"global_safety_clauses":SAFETY,
        "deltas":deltas,"inverse_recovery":"EXACT","original_driver_unchanged_outside_declared_delta":True,
        "samples_cache_seed_safety_candidate_checks_retained":True,
        "native_proof_capture_unchanged":True,"native_queries":0,
        "controls_repeated":False,"p196_status":"UNRESOLVED"}

def main():
    parser=argparse.ArgumentParser();parser.add_argument("--pin",type=Path,required=True)
    args=parser.parse_args()
    pin=json.loads(args.pin.read_text())
    files,receipt=derive(pin)
    target=HERE/"packet/source"
    for path,raw in files.items():
        out=target/path;out.parent.mkdir(parents=True,exist_ok=True)
        need(not out.exists() or out.read_bytes()==raw,"Existing different source: "+path)
        out.write_bytes(raw)
    receipt["files"]=[{"path":p,"bytes":len(b),"sha256":sha(b)} for p,b in sorted(files.items())]
    (HERE/"packet/source_derivation.json").write_bytes(encode(receipt))
    print(json.dumps({"status":"DERIVED_PENDING_INDEPENDENT_REVIEW","files":len(files),
        "states":38,"closure_clauses":CLOSURE,"global_safety_clauses":SAFETY,
        "source_derivation_sha256":sha(encode(receipt)),"native_queries":0}))

if __name__=="__main__":main()
