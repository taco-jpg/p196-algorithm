#!/usr/bin/env python3
"""Bind one inert whole009 target to existing original accepted metadata."""
from pathlib import Path
import ast, copy, hashlib, json

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / 'certificate009_leaf136'
PKG = 'research/ci/d13_query13_certificate009_assembly'
SLUG = 'd13-query13-certificate009-assembly'
BRANCH = 'research/' + SLUG + '-ci'
MODULE = 'P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009'
PARENT = 'd23bb2f4aee19b6cf53994750bab854b469d1e3e'

def raw(v): return json.dumps(v, ensure_ascii=False, indent=2) + '\n'
def ident(text):
    b = text.encode()
    return {'blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}
def read(name): return json.loads((HERE / name).read_text())
def save(name, text):
    p = HERE / name; p.parent.mkdir(parents=True, exist_ok=True); p.write_text(text)
    return ident(text)
def pin(name): return ident((HERE / name).read_text())

ids = read('INPUT_IDENTITIES.json')
ctx = read('CONTEXT534.json')
closure = read('ACCEPTED_CLOSURE.json')
cp = read('COPY_PLAN.json')
complete = json.loads((HERE.parent / 'remaining13-COMPLETE_INDEX.json').read_text())
base_raw = (BASE / 'source_pins_coverage.json').read_text()
base = json.loads(base_raw)
assert ident(base_raw) == {k: cp['base296_caller'][k] for k in ['blob', 'sha256', 'bytes']}
assert pin('CONTEXT534.json') == ids['context']
assert pin('ACCEPTED_CLOSURE.json') == ids['closure']
source = (HERE / 'Certificate009.lean').read_text()
audit = (HERE / 'Certificate009.audit.txt').read_text()
endpoints = audit.strip().splitlines()
assert len(endpoints) == 16 and pin('Certificate009.lean') == ids['source']

leaf_bindings = []
for i, m in enumerate(closure['direct_imports']):
    row = ctx['modules'][m]
    endpoint = 'UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf' + str(134+i) + '.row_block_' + str(134+i)
    assert endpoint in row['provenance']['axioms']
    binding = {'leaf': 134+i, 'module': m, 'source_sha256': row['source_sha256'], 'object_sha256': row['object_sha256']}
    for key in ['source_bytes', 'object_bytes']:
        if key in row: binding[key] = row[key]
    binding.update(endpoint=endpoint, original_receipt=row['provenance']['receipt_commit'], original_run=row['provenance']['run_id'], original_axioms=row['provenance']['axioms'][endpoint])
    leaf_bindings.append(binding)
manifest = {'schema': 'p196-whole-certificate009-source-binding-v1', 'status': 'EXACT_FROZEN_SOURCE02_PENDING_FIRST_WHOLE_ASSEMBLER_NATIVE',
    'module': MODULE, 'source': ids['source'], 'audit': ids['audit'],
    'source_path': PKG + '/sources/' + MODULE.replace('.', '/') + '.lean', 'audit_path': PKG + '/audits/Certificate009.txt',
    'namespace': 'UniformSixRelaxationProbe.SavedQuery13ProductCoverage', 'endpoints': endpoints,
    'accepted_leaf_bindings': leaf_bindings, 'accepted_context': ids['context'], 'accepted_project_closure': ids['closure'],
    'original_source_index': pin('PRESERVED_SOURCE_INDEX.json'), 'original_source_plan': pin('PRESERVED_PLAN.json'),
    'source_reconstruction_or_generation': False, 'proof_body': 'Each public RowBlock theorem is exactly the imported accepted leaf theorem constant.',
    'scope': 'One preserved whole Certificate009 compatibility module with sixteen public RowBlock endpoints. Full Query13 RowsCertified/CanonicalSeeds assembly is a later obligation.',
    'original_failures_preserved': True, 'accepted_leaf_recompilation': False, 'compiler_calls': 0, 'helper_calls': 0, 'query_calls': 0,
    'formatter_calls': 0, 'future_run': None, 'future_receipt': None, 'future_object': None}
manifest_id = save('SOURCE_MANIFEST.json', raw(manifest))

ft = json.loads((BASE / 'FILE_TABLE.json').read_text())
materials = {r['path']: dict(r) for r in ft['files']}
def add(path, identity, role):
    row = {'path': path, 'blob': identity['blob'], 'sha256': identity['sha256'], 'bytes': identity['bytes'], 'mode': '100644', 'role': role}
    if path in materials:
        prior = materials[path]
        assert all(prior[k] == row[k] for k in ['blob', 'sha256', 'bytes', 'mode']), ('path conflict', path)
    materials[path] = row
    return {k: row[k] for k in ['path', 'blob', 'sha256', 'bytes']}
for entry in cp['groups']:
    for r in entry['group']['records'].values(): add(r['path'], r, 'unchanged_original_leaf_record')
    for r in entry['group']['evidence']: add(r['path'], r, 'original_leaf_acceptance_evidence')
    add(entry['group_pin']['path'], entry['group_pin'], 'unchanged_original_leaf_copy_group')

c = copy.deepcopy(base)
c.update(branch=BRANCH, parent_commit=PARENT, verified_dependency_count=534, modules=ctx['modules'], files=dict(ctx['files']), controller_sha256=pin('gate.py')['sha256'])
c['base296_context'] = base['accepted_context']
c['base296_restoration_helper'] = base['restoration_helper']
c['base296_original_caller'] = add(PKG + '/accepted/base296_original_caller.json', ident(base_raw), 'unchanged_original_leaf136_caller')
c['accepted_context'] = add(PKG + '/CONTEXT534.json', ids['context'], 'actual_copy_only_union')
c['restoration_helper'] = add(PKG + '/restore_accepted534.py', pin('restore_accepted534.py'), 'new_copy_only_wrapper')
c['copy_plan'] = add(PKG + '/COPY_PLAN.json', pin('COPY_PLAN.json'), 'fourteen_original_groups')
new_metadata = [
    ('gate.py', pin('gate.py')), ('make_report.py', pin('make_report.py')), ('publish_lane.py', pin('publish_lane.py')),
    ('CONTROLLER_DELTA.json', pin('CONTROLLER_DELTA.json')), ('SOURCE_MANIFEST.json', manifest_id),
    ('ACCEPTED_CLOSURE.json', ids['closure']), ('UNION_EVIDENCE.json', ids['union_evidence']),
    ('history/remaining_source02_INDEX.json', pin('PRESERVED_SOURCE_INDEX.json')),
    ('history/remaining_source02_PLAN.json', pin('PRESERVED_PLAN.json')),
    ('history/COMPLETE13_INDEX.json', complete['index']), ('history/COMPLETE13_HANDOFF.json', complete['handoff'])]
for name, identity in new_metadata: add(PKG + '/' + name, identity, 'preserved_source_or_acceptance_history' if name.startswith('history/') else 'current_binding')
sp = add(manifest['source_path'], ids['source'], 'sole_new_target_source')
add(manifest['audit_path'], ids['audit'], 'sixteen_imported_endpoint_audits')
c['target_order'] = [MODULE]
c['targets'] = {MODULE: {'source': 'sources/' + MODULE.replace('.', '/') + '.lean', 'object': 'lib/' + MODULE.replace('.', '/') + '.olean',
    'source_sha256': ids['source']['sha256'], 'source_bytes': ids['source']['bytes'], 'source_blob': ids['source']['blob'],
    'imports': closure['direct_imports'], 'endpoints': endpoints, 'public_source_path': sp['path']}}
c['files'][c['targets'][MODULE]['source']] = {k: ids['source'][k] for k in ['sha256', 'bytes']}
c['target_reachable_project_dependencies'] = sorted(closure['modules'])
c['target_reachable_project_dependency_count'] = 465
c['scope'] = 'Compile only the unchanged whole Certificate009 compatibility module and audit its sixteen original RowBlock endpoints. Restore all534 accepted modules from their exact original source/object records, including all accepted leaves134–149; never recompile or replay an accepted leaf. All original data, statements, failed-master qualifications and resource limits remain unchanged. This target does not assert the full Query13 certificate.'
c['historical_leaf136_source_split'] = c['source_split']
c['historical_leaf136_current_source_factoring'] = c['current_source_factoring']
c['source_split'] = {'version': 'preserved-whole009-source02', 'source_index': pin('PRESERVED_SOURCE_INDEX.json'), 'target_count': 1, 'audits': 16,
    'accepted_leaf_range': [134,149], 'all_arrays_unchanged': True, 'source_exact_frozen_source02': True, 'no_row_generation': True}
c['current_source_factoring'] = {'source_manifest': {'path': PKG + '/SOURCE_MANIFEST.json', **manifest_id},
    'controller_delta': {'path': PKG + '/CONTROLLER_DELTA.json', **pin('CONTROLLER_DELTA.json')},
    'accepted_closure': {'path': PKG + '/ACCEPTED_CLOSURE.json', **ids['closure']},
    'source_plan': {'path': PKG + '/history/remaining_source02_PLAN.json', **pin('PRESERVED_PLAN.json')},
    'native_status': 'NOT_STARTED', 'target_count': 1, 'imported_audits': 16, 'accepted_dependencies': 534}
for path, r in materials.items():
    p = {k: r[k] for k in ['sha256', 'bytes']}
    if path in c['public_files']: assert c['public_files'][path] == p
    else: c['public_files'][path] = p
assert all(c['public_files'][p] == v for p,v in base['public_files'].items())
assert len(c['modules']) == 534 and len(c['files']) == 1249
caller_id = save('source_pins_coverage.json', raw(c))

ops = []
def diff(a,b,path=()):
    if a == b: return
    if isinstance(a,dict) and isinstance(b,dict):
        for k in a:
            if k not in b: ops.append({'op':'remove','path':list(path+(k,)),'before':a[k]})
            else: diff(a[k],b[k],path+(k,))
        for k in b:
            if k not in a: ops.append({'op':'add','path':list(path+(k,)),'after':b[k]})
    else: ops.append({'op':'replace','path':list(path),'before':a,'after':b})
def apply(a, operations, reverse=False):
    a=copy.deepcopy(a)
    for e in reversed(operations) if reverse else operations:
        parent=a
        for k in e['path'][:-1]: parent=parent[k]
        k=e['path'][-1]; op=e['op']
        if reverse:
            if op=='add': assert parent.pop(k)==e['after']
            elif op=='remove': assert k not in parent; parent[k]=e['before']
            else: assert parent[k]==e['after'];parent[k]=e['before']
        else:
            if op=='remove': assert parent.pop(k)==e['before']
            elif op=='add': assert k not in parent;parent[k]=e['after']
            else: assert parent[k]==e['before'];parent[k]=e['after']
    return a
diff(base,c)
assert apply(base,ops)==c and apply(c,ops,True)==base
pins_delta = {'schema':'p196-exact-caller-json-delta-v1','baseline':ident(base_raw),'successor':caller_id,'operations':ops,
              'forward_structural_exact':True,'reverse_structural_exact':True,'original_public_pins_preserved':len(base['public_files']),
              'current_public_pins':len(c['public_files']),'original_module_rows_preserved':296,'accepted_additions':238}
pins_delta_id=save('PINS_DELTA.json',raw(pins_delta))

old_workflow=(BASE/'workflow.yml').read_text()
workflow=old_workflow; workflow_edits=[]
def wf(old,new):
    global workflow
    count=workflow.count(old); assert count>0
    workflow_edits.append({'old':old,'new':new,'count':count})
    workflow=workflow.replace(old,new)
wf('d13-query13-certificate009-leaf136',SLUG)
wf('d13_query13_certificate009_leaf136','d13_query13_certificate009_assembly')
wf('Verify only the sixteen Leaf136 rows and their assembler','Verify only the whole Certificate009 assembler')
wf('ddc695964a7e76175d795d6dd714652ebe3bb2e46fc3252a4b92bb9fcef10969',caller_id['sha256'])
wf('fd4a1a8cacd23c2350756e436a60a095999b1a52eaf9a49e2cd03a0d998e35a2',pin('make_report.py')['sha256'])
wf('967d959293c4c711160718bef5b11e790427687d4332e415f16f9e97f00778cf',pin('publish_lane.py')['sha256'])
wf('37715aef86667ec8665a96215ee8d8609ee11e6a11f15b754e59338590b99178',pin('CONTROLLER_DELTA.json')['sha256'])
back=workflow
for e in reversed(workflow_edits):
    assert back.count(e['new'])==e['count'];back=back.replace(e['new'],e['old'])
assert back==old_workflow
workflow_id=save('workflow.yml',workflow)
workflow_delta_id=save('WORKFLOW_DELTA.json',raw({'schema':'p196-exact-workflow-delta-v1','baseline':ident(old_workflow),'successor':workflow_id,
    'edits':workflow_edits,'forward_byte_exact':True,'reverse_byte_exact':True}))

add(PKG+'/source_pins_coverage.json',caller_id,'current_caller')
add(PKG+'/PINS_DELTA.json',pins_delta_id,'reversible_caller_delta')
add(PKG+'/WORKFLOW_DELTA.json',workflow_delta_id,'reversible_workflow_delta')
add('.github/workflows/research-'+SLUG+'-ci.yml',workflow_id,'new_inactive_native_workflow')
add(PKG+'/build_controls.py',pin('build_controls.py'),'control_preparation_source_not_runtime')
add(PKG+'/prepare_metadata.py',pin('prepare_metadata.py'),'metadata_preparation_source_not_runtime')
for name in ['gate.py','make_report.py','publish_lane.py','restore_accepted296.py']:
    local='baseline_'+name
    add(PKG+'/history/'+local,pin(local),'exact_control_baseline')

roots=set()
def output_roots(v):
    if isinstance(v,dict):
        for k,x in v.items():
            if k=='original_output' and isinstance(x,str): roots.add(x)
            output_roots(x)
    elif isinstance(v,list):
        for x in v: output_roots(x)
output_roots(base);output_roots(cp)
current_output='/home/runner/work/_temp/'+SLUG+'-coverage'
assert current_output not in roots
save('ORIGINAL_OUTPUT_ROOTS.json',raw({'current_output':current_output,'historical_roots':sorted(roots),'collision':False}))
add(PKG+'/ORIGINAL_OUTPUT_ROOTS.json',pin('ORIGINAL_OUTPUT_ROOTS.json'),'output_root_separation')

file_table={'schema':'p196-whole009-native-material-table-v1','status':'PREPARED_NO_ACTIVATION','package':PKG,'parent':PARENT,
            'parent_tree':read('COPY_PLAN_HEADER.json')['native_parent_tree'],'indexed_paths':len(materials),'public_pins':len(c['public_files']),
            'files':sorted(materials.values(),key=lambda r:r['path']),'self_and_later_tree_receipts_excluded':True}
save('FILE_TABLE.json',raw(file_table))
runtime_names=['restore_accepted534.py','gate.py','make_report.py','publish_lane.py','source_pins_coverage.json','workflow.yml','CONTROLLER_DELTA.json','PINS_DELTA.json','WORKFLOW_DELTA.json','CONTEXT534.json','COPY_PLAN.json','SOURCE_MANIFEST.json','ACCEPTED_CLOSURE.json','UNION_EVIDENCE.json','FILE_TABLE.json','ORIGINAL_OUTPUT_ROOTS.json','build_controls.py','prepare_metadata.py']
runtime={'schema':'p196-whole009-local-runtime-index-v1','status':'FROZEN_SOURCE_AND_CONTROLS_NATIVE_PENDING','local_directory':str(HERE),
    'package':PKG,'parent':PARENT,'files':[{'name':n,**pin(n)} for n in runtime_names],
    'counts':{'accepted_modules':534,'accepted_files':1248,'new_targets':1,'total_inputs':1249,'accepted_import_closure':465,'imported_audits':16,
              'new_source_bytes':4624,'old_public_pins_preserved':len(base['public_files']),'current_public_pins':len(c['public_files']),'indexed_paths':len(materials)}}
save('RUNTIME_INDEX.json',raw(runtime))
print(json.dumps({'status':'INERT_CALLER_AND_WORKFLOW_FROZEN','source_manifest':manifest_id,'caller':caller_id,'pins_delta':pins_delta_id,
    'workflow':workflow_id,'workflow_delta':workflow_delta_id,'runtime_index':pin('RUNTIME_INDEX.json'),'counts':runtime['counts'],
    'historical_output_roots':len(roots),'current_output':current_output,'helper_calls':0,'proof_calls':0,'query_calls':0}))
