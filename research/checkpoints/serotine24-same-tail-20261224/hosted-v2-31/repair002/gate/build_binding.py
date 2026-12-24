#!/usr/bin/env python3
"""Bind source repair002 without changing any of the43 reviewed gate functions."""
import ast, copy, difflib, hashlib, json, re
from pathlib import Path
ROOT=Path('/workspace/scratch/ee28969dc423')
OUT=Path(__file__).resolve().parent
OLD=ROOT/'evidence/hosted_v2_run_51667654234/snapshot/gate'
REPAIR=ROOT/'completewidth/revisions/v2_compile_repair002'
SOURCE=REPAIR/'P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean'
CHECKPOINT='b0bb953f38afa989c0f021d3da674029c9c4381d'
PREFIX='research/checkpoints/serotine24-same-tail-20261224'
def digest(data): return hashlib.sha256(data).hexdigest()
def read(path): return json.loads(Path(path).read_text())
def save(path,data):
    path=Path(path); path.parent.mkdir(parents=True,exist_ok=True)
    if path.exists(): assert path.read_bytes()==data, 'Frozen bytes differ: '+str(path)
    else: path.write_bytes(data)
    return digest(data)
def save_json(path,value): return save(path,(json.dumps(value,indent=2,sort_keys=True)+'\n').encode())
def functions(source):
    return {n.name:ast.get_source_segment(source,n) for n in ast.parse(source).body if isinstance(n,(ast.FunctionDef,ast.AsyncFunctionDef))}
original_controller=(OLD/'gate.py').read_text()
assert digest(original_controller.encode())=='f2a4d91b7c097c9188c38da5f87effc5d802e84e7a17509a79e09feca3843222'
source=SOURCE.read_bytes()
assert digest(source)=='8626d8b0e7a87785c296d6db490a3744e2234644b5ba4a5e6853efe4d90b14e5'
assembly=copy.deepcopy(read(OLD/'assembly.json'))
manifest=copy.deepcopy(read(OLD/'input_manifest.json'))
base_history=copy.deepcopy(assembly['preserved_history'])
history=copy.deepcopy(base_history)
def preserve(path,label=None):
    path=Path(path); data=path.read_bytes(); sha=digest(data); name=label or path.name
    if name.endswith('.lean'): name+='.txt'
    snapshot=OUT/'history'/(sha[:12]+'-'+name); save(snapshot,data)
    row={'original':str(path),'snapshot':str(snapshot),'sha256':sha}
    if row not in history: history.append(row)
    return {'path':str(path),'snapshot':str(snapshot),'sha256':sha,'bytes':len(data)}
previous_binding={name:preserve(OLD/name,'repair001-'+name) for name in ['gate.py','assembly.json','input_manifest.json','endpoints.json','delta_review.json']}
previous_source=preserve(REPAIR/'failed_source_da454.lean.txt')
latest_receipt=preserve(OLD/'attempts/compile/attempt001/final.json','run51667654234-final.json')
latest_log=preserve(OLD/'attempts/compile/attempt001/native.log','run51667654234-native.log')
for name in ['root_source_repair_review.json','source_repair.patch','source_repair.json','cumulative_source_repair.patch','composite_review_inputs.json','root_cumulative_review.py']: preserve(REPAIR/name)
patch=preserve(REPAIR/'cumulative_source_repair_compat.patch')
record=preserve(REPAIR/'source_repair_compat.json')
review=preserve(REPAIR/'root_cumulative_source_repair_review.json')
assert patch['sha256']=='6df40f6b477612ec1097f1d940c482ee4b5844675a5c53f122d0fea298f9cb64'
assert review['sha256']=='45183374aac47239268a7cae13bdd4171681b057d7497d42df8ca2b85073d360'
assembly.update(source=str(SOURCE),source_sha256=digest(source),source_bytes=len(source),
 source_checkpoint={'repository':'taco-jpg/p196-algorithm','commit':CHECKPOINT,'path':PREFIX+'/hosted-v2-31/repair002/source/P196/NeutralNineCap/EightBulkCompleteWidthContinuationV2.lean.txt'},
 repair_patch=patch,source_repair_record=record,source_review=review,preserved_history=history,
 latest_actual_failed_compile={'run':51667654234,'receipt':latest_receipt,'log':latest_log,'preservation_commit':CHECKPOINT,'accepted_stages':0,'accepted_endpoints':0},
 previous_repair_binding=previous_binding,previous_repair_source=previous_source,
 binding_revision='repair002',all43_controller_functions_unchanged=True,status='SOURCE_REPAIR002_ONLY_PENDING_NATIVE')
assert assembly['actual_failed_compile']['run']==51660725300
assert assembly['preserved_history'][:len(base_history)]==base_history
assembly_sha=save_json(OUT/'assembly.json',assembly)
endpoints={'module':assembly['module'],'source_sha256':digest(source),'assembly_sha256':assembly_sha,'endpoints':assembly['endpoints']}
endpoints_sha=save_json(OUT/'endpoints.json',endpoints)
overlay=OUT/'overlay'
for row in manifest['imports']:
    path=Path(*row['module'].split('.')); row['source']=str(overlay/path.with_suffix('.lean')); row['object']=str(overlay/path.with_suffix('.olean'))
target=manifest['target']; path=Path(*target['module'].split('.'))
target.update(source=str(SOURCE),source_sha256=digest(source),compile_source=str(overlay/path.with_suffix('.lean')),object=str(overlay/path.with_suffix('.olean')))
manifest.update(overlay=str(overlay),assembly_manifest={'path':str(OUT/'assembly.json'),'sha256':assembly_sha},endpoint_manifest={'path':str(OUT/'endpoints.json'),'sha256':endpoints_sha},preserved_history=history,binding_revision='repair002')
input_sha=save_json(OUT/'input_manifest.json',manifest)
substitutions={'OUT':"ROOT / 'evidence/continuation_v2_repair002_gate'",'INPUT_SHA':repr(input_sha),'ENDPOINTS_SHA':repr(endpoints_sha),'SOURCE_SHA':repr(digest(source)),'ASSEMBLY_SHA':repr(assembly_sha),'REPAIR_PATCH_SHA':repr(patch['sha256']),'SOURCE_REVIEW_SHA':repr(review['sha256'])}
controller=original_controller
for name,value in substitutions.items():
    controller,count=re.subn(r'^'+name+r' = .*$',name+' = '+value,controller,flags=re.M); assert count==1,name
old_functions,new_functions=functions(original_controller),functions(controller)
assert old_functions==new_functions and len(old_functions)==43
controller_sha=save(OUT/'gate.py',controller.encode())
delta=''.join(difflib.unified_diff(original_controller.splitlines(keepends=True),controller.splitlines(keepends=True),fromfile='failed-repair001/f2a4-gate.py',tofile='repair002/gate.py'))
delta_sha=save(OUT/'binding_delta.diff',delta.encode())
for before,after in zip(read(OLD/'input_manifest.json')['imports'],manifest['imports']):
    assert {k:v for k,v in before.items() if k not in ['source','object']}=={k:v for k,v in after.items() if k not in ['source','object']}
result={'schema':'p196-v2-repair002-source-binding-v1','status':'SOURCE_BINDING_ONLY_PENDING_INDEPENDENT_REVIEW','module':assembly['module'],'controller_sha256':controller_sha,'source_sha256':digest(source),'input_manifest_sha256':input_sha,'assembly_sha256':assembly_sha,'endpoint_manifest_sha256':endpoints_sha,'limits':manifest['limits'],'all43_functions_byte_identical':True,'unchanged_functions':sorted(old_functions),'changed_global_bindings':sorted(substitutions),'unchanged_accepted_import_pairs':155,'unchanged_endpoint_count':31,'unchanged_existing_history_rows':len(base_history),'total_history_rows':len(history),'cumulative_source_patch_sha256':patch['sha256'],'independent_source_review_sha256':review['sha256'],'previous_controller_sha256':digest(original_controller.encode()),'binding_delta_sha256':delta_sha,'source_and_failure_checkpoint':CHECKPOINT,'native_processes_launched':0,'new_mathematical_credit':0,'original_failed_run':51660725300,'latest_failed_run':51667654234,'historical_compatibility_diff_labels_do_not_reclassify_failed_source':True}
save_json(OUT/'binding_preflight.json',result)
print(json.dumps(result,indent=2))
