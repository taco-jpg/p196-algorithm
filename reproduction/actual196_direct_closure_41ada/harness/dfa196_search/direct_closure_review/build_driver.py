"""Derive the next constructor from the pinned ended native21 driver."""
from pathlib import Path
import ast,hashlib,json,difflib

ROOT=Path(__file__).resolve().parents[2]
OLD=ROOT/'dfa196_search/run_warm_ice_monitor_continuation.py'
source=OLD.read_text()
assert hashlib.sha256(OLD.read_bytes()).hexdigest()=='a3b19afa5539a30a0423c612dec39643eff1726bb228d07820ade87e68b7fab0'
original=source
changes=[]
def once(old,new):
    global source
    assert source.count(old)==1,repr(old[:150])
    source=source.replace(old,new)
    changes.append({'old':old,'new':new})

once('from warm_ice_records_sparse import PROTOCOL, checked_terminal, validate_config',
     'from direct_closure_records import PROTOCOL, checked_terminal, validate_config')
once('import prefix_exclusion_continuation as prefix_exclusion',
     'import prefix_exclusion_direct as prefix_exclusion\nimport direct_closure_adapter\nimport four_case_adapter')
once("DATASET = WORK / 'native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json'\nDATASET_SHA = '2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8'",
     "DATASET = WORK / prefix_exclusion.BINDING['samples']['path']\nDATASET_SHA = prefix_exclusion.DATASET_SHA")
source=source.replace("sha((ROOT / 'warm_ice_records_sparse.py').read_bytes())", "sha((ROOT / 'direct_closure_records.py').read_bytes())")
source=source.replace("'new_process_from_saved_constraints_with_implied_units'", "'new_process_from_saved_constraints_with_full_original_closure'")
assert source.count('== 4935')==1 and source.count('retained_completed_refinements=4935')==2
source=source.replace('== 4935','== 6805').replace('retained_completed_refinements=4935','retained_completed_refinements=6805')
once("    prefix_exclusion.check_core_gate(WORK)\n    # Preload", "    prefix_exclusion.check_core_gate(WORK)\n    four_gate = prefix_exclusion.check_four_case_gate()\n    require(cfg.get('full_original_closure') is True and cfg.get('four_case_constraints') is True\n            and cfg.get('four_case_gate') == four_gate, 'Full closure or four-case proof pin differs')\n    # Preload")
once("    put(rd / 'encoding_extensions.json', dict(config_sha256=sha(enc(cfg)),\n        global_safety=extension, prefix_exclusions=prefix_extension))",
     "    four_extension = four_case_adapter.apply_four_cases(learner, cfg, four_gate)\n    status('ENCODING_FULL_CLOSURE', clauses_before=len(learner.cnf), variables_before=learner.ids.top)\n    closure_extension = direct_closure_adapter.add_direct_closure(learner, ROOT/'vendor')\n    require(closure_extension['closure_clauses'] == 14235922, 'Original closure block is incomplete')\n    put(rd / 'encoding_extensions.json', dict(config_sha256=sha(enc(cfg)),\n        global_safety=extension, prefix_exclusions=prefix_extension, four_cases=four_extension,\n        full_closure=closure_extension, encoding_complete=True))")
once('        while True:\n            save_query()',
     "        while True:\n            require(iteration == 0, 'Full-closure constructor must not refine or restart')\n            status('SAVING_QUERY', iteration=iteration, total_clauses=len(learner.cnf), total_variables=learner.ids.top)\n            save_query()")
once('            safety_stats, closure_stats = {}, {}',
     '            four_case_adapter.validate_four_case_model(model)\n            safety_stats, closure_stats = {}, {}')
once("            if bad is None and edge is None:\n", "            require(edge is None, 'Full original closure encoding disagrees with the exact checker; inspect saved candidate')\n            if bad is None and edge is None:\n")
start=source.index('            record = dict(iteration=iteration, model_sha256=')
end=source.index('    finally:\n        learner.solver.delete()',start)
removed=source[start:end]
source=source[:start]+"            raise AssertionError('Complete safety and closure checks did not return a verdict')\n"+source[end:]
changes.append({'removed_refinement_block':removed})
once("        prefix_proof = prefix_exclusion.check_core_gate(WORK)\n", "        prefix_proof = prefix_exclusion.check_core_gate(WORK)\n        prefix_exclusion.check_binding()\n        four_gate = prefix_exclusion.check_four_case_gate()\n")
once('            global_safety_monitor=True, compressed_datasets=True,',
     "            global_safety_monitor=True, compressed_datasets=True,\n            full_original_closure=True, four_case_constraints=True, four_case_gate=four_gate,\n            direct_closure_binding_sha256=sha(prefix_exclusion.BINDING_PATH.read_bytes()),")
once("    parser.add_argument('--states', type=int, default=20)", "    parser.add_argument('--states', type=int, default=21)")
once('args.states >= 20 and', 'args.states == 21 and')

paths=['dfa196_search/direct_closure_adapter.py','dfa196_search/four_case_adapter.py',
       'dfa196_search/prefix_exclusion_direct.py','dfa196_search/direct_closure_records.py',
       'dfa196_search/direct_query_stream.py','dfa196_search/direct_closure_binding.json',
       'dfa196_search/vendor/synth.py',
       'native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json']
pins={}
for p in paths:
    f=ROOT/p
    pins[p]=hashlib.sha256(f.read_bytes()).hexdigest() if f.is_file() else 'UNBOUND_NO_NATIVE_DISPATCH'
addition='\n'.join(f"    'direct_bound_{i}': ({p!r}, {h!r})," for i,(p,h) in enumerate(pins.items()))
once('SOURCES = {\n','SOURCES = {\n'+addition+'\n')
once('"""Warm ICE construction with the original four-state global safety rows.',
     '"""Single-query construction using the original full closure and safety rows.')
ast.parse(source)
out=ROOT/'dfa196_search/run_actual196_direct_closure.py'
out.write_text(source)
review=ROOT/'dfa196_search/direct_closure_review'
(review/'driver_derivation.diff').write_text(''.join(difflib.unified_diff(original.splitlines(True),source.splitlines(True),fromfile=OLD.name,tofile=out.name)))
receipt={'schema':'p196-direct-driver-derivation-v1','original_driver_sha256':hashlib.sha256(original.encode()).hexdigest(),
 'derived_driver_sha256':hashlib.sha256(source.encode()).hexdigest(),'bound_sources':pins,
 'fully_bound':all(v!='UNBOUND_NO_NATIVE_DISPATCH' for v in pins.values()),
 'retained_seed_and_anchor_loop':"for label, prefix in enumerate(cfg['prefix_labels']):\n        learner.prefix(prefix)\n        learner.clause([learner.s(prefix, label)])" in source,
 'native_queries_started':0,'probes_started':0,'p196_status':'UNRESOLVED'}
(review/'driver_derivation.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps(receipt))
