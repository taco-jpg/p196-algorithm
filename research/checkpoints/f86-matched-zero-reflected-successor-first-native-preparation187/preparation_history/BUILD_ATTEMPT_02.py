from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os, re, stat, time

root = Path('/workspace/scratch/cap-matched-zero-first-native187')
baseline = Path('/workspace/scratch/root516-three-twelve24-native187/packet')
peer = Path('/workspace/scratch/cap-matched-zero-reflected-successor-independent-review187')
graph_path = Path('/workspace/scratch/uniform-fourteen-interior-generic-dependency183/FINAL_DEPENDENCY_INTAKE.json')
assert root.exists() and (root/'preparation_history/BUILD_ATTEMPT_01_FAILURE.json').is_file()
assert not (root/'objects').exists() and not (root/'source').exists()
assert not (root/'verify_three_stages.py').exists()
operational = Path('/workspace/scratch/uniform-three-twelve24-five-native-cache-retry184')

def pin(path):
    path = Path(path); n = path.stat().st_size
    s = hashlib.sha256(); g = hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576), b''):
            s.update(b); g.update(b)
    return dict(bytes=n, sha256=s.hexdigest(), git_blob_sha1=g.hexdigest(), mode='100644')

def dump(name, data):
    path = root/name; path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2)+'\n')
    return pin(path)

def exact_copy(src, name, permissions=0o444):
    src=Path(src); dest=root/name; dest.parent.mkdir(parents=True, exist_ok=True)
    data=src.read_bytes()
    if dest.exists(): assert dest.read_bytes()==data
    else: dest.write_bytes(data); dest.chmod(permissions)
    assert dest.read_bytes()==data
    return pin(dest)

old_runner=(baseline/'verify_three_stages.py').read_text()
old_inputs=json.loads((baseline/'INPUT_BINDINGS.json').read_text())
old_report=json.loads((baseline/'LEAN_VERIFICATION.json').read_text())
old_history=json.loads((baseline/'PRIOR_ATTEMPT_HISTORY.json').read_text())
graph=json.loads(graph_path.read_text())
nodes={n['module']:n for n in graph['nodes']}
registry_path=Path(graph['baseline_path'])
registry=json.loads(registry_path.read_text())
registry_by={r['module']:r for r in registry['objects']}
ordered=[]; visited=set()
def visit(module):
    if module in visited: return
    visited.add(module)
    for name in nodes[module]['source_imports']: visit(name)
    ordered.append(module)
visit('ActualAncestorPhaseClosure')
assert len(ordered)==33 and sum(registry_by[k]['binding']['bytes'] for k in ordered)==73411688
assert len(graph['nodes'])==41 and graph['unresolved']==[] and graph['unresolved_edges']==[]
assert old_report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert old_report['native_processes_started']==3 and old_report['accepted_parent_stages_rerun']==0
assert old_report['current_charge_seconds']=='34.380041981'
assert old_report['all_column50_seconds']=='1708.0352876629926'
assert Decimal(old_report['prior_consumed_seconds'])+Decimal(old_report['current_charge_seconds'])==Decimal(old_report['all_column50_seconds'])
assert sum((Decimal(x['seconds']) for x in old_report['stages']),Decimal(0))==Decimal(old_report['current_charge_seconds'])

copies={
 'baseline/verify_three_stages.py':baseline/'verify_three_stages.py',
 'baseline/INPUT_BINDINGS.json':baseline/'INPUT_BINDINGS.json',
 'baseline/PRIOR_ATTEMPT_HISTORY.json':baseline/'PRIOR_ATTEMPT_HISTORY.json',
 'baseline/PRELAUNCH_PUBLICATION.json':baseline/'PRELAUNCH_PUBLICATION.json',
 'reference/Supplier24/LEAN_VERIFICATION.json':baseline/'LEAN_VERIFICATION.json',
 'reference/Source/SOURCE_READBACK.json':peer/'author_readback/SOURCE_READBACK.json',
 'SOURCE_SCOPE.json':peer/'candidate/SOURCE_SCOPE.json',
 'SOURCE_REVIEW.json':peer/'INDEPENDENT_SOURCE_REVIEW.json',
 'reference/Peer/SOURCE_READBACK.json':peer/'review_readback/SOURCE_READBACK.json',
 'reference/Peer/PUBLICATION_COMPLETE.json':peer/'PUBLICATION_COMPLETE.json',
 'reference/Closure/ROOT_CLOSURE_REVIEW.json':peer/'external/ROOT_PARENT_CLOSURE_REVIEW.json',
 'reference/Closure/SOURCE_READBACK.json':peer/'external/PARENT_CLOSURE_READBACK.json',
 'reference/Closure/FINAL_DEPENDENCY_INTAKE.json':graph_path,
 'CACHE_MANIFEST.json':operational/'CACHE_MANIFEST.json',
 'ENVIRONMENT_PROFILE.json':operational/'ENVIRONMENT_PROFILE.json',
 'NATIVE_RUNTIME_MAP.json':operational/'NATIVE_RUNTIME_MAP.json',
 'RUNTIME_CACHE_BINDING.json':operational/'RUNTIME_CACHE_BINDING.json',
 'CURRENT_TASK_SNAPSHOT.json':operational/'CURRENT_TASK_SNAPSHOT.json',
 'CLAIM_RECOVERY.json':operational/'CLAIM_RECOVERY.json',
}
copied={name:exact_copy(src,name) for name,src in copies.items()}
source_names=['MatchedZeroReflectedSuccessor.lean','MatchedZeroReflectedSuccessorAudit.lean']
sources={}
for key,name in zip(['source','audit'],source_names):
    binding=exact_copy(peer/'candidate/source'/name,'source/'+name)
    sources[key]=dict(relative_path=name,path=str(root/'source'/name),binding=binding,permissions=0o444)

material=[]; object_rows=[]; started=time.monotonic_ns()
for name in ordered:
    inherited=registry_by[name]; src=Path(inherited['path'])
    assert src.is_file() and not src.is_symlink(), str(src)
    dest=root/'objects'/(name.replace('.','/')+'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
    os.link(src,dest)
    actual=pin(dest);permissions=stat.S_IMODE(dest.stat().st_mode)
    assert actual==inherited['binding']==nodes[name]['accepted_object'], name
    assert permissions==inherited['permissions'], name
    assert dest.stat().st_dev==src.stat().st_dev and dest.stat().st_ino==src.stat().st_ino
    object_rows.append(dict(module=name,path=str(dest),binding=actual,permissions=permissions,
                            baseline_path=str(src),receipt_origin='exact_subset_of_genuine_checked41_graph'))
    material.append(dict(module=name,source=str(src),destination=str(dest),binding=actual,
                         permissions=permissions,method='same_device_hardlink',same_inode=True))
runtime_rows=copy.deepcopy(old_inputs['runtime_and_standard'])
assert len(runtime_rows)==1476 and sum(x['kind']=='runtime' for x in runtime_rows)==5
runtime_pass=[]
for row in runtime_rows:
    p=Path(row['path'])
    assert p.is_file() and not p.is_symlink(),str(p)
    assert pin(p)=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']},str(p)
    assert stat.S_IMODE(p.stat().st_mode)==row['permissions'],str(p)
    runtime_pass.append(row['path'])
ended=time.monotonic_ns()
dump('PHYSICAL_MATERIALIZATION.json',dict(schema=187,status='PASS_DATA_ONLY_EXACT_MATERIALIZATION',
    objects=material,object_count=33,total_object_bytes=73411688,runtime_and_standard_count=1476,
    standard_count=1471,native_runtime_count=5,runtime_map_binding=copied['baseline/INPUT_BINDINGS.json'],
    complete_runtime_paths=runtime_pass,source_count=2,source_bindings=sources,
    monotonic_start_ns=started,monotonic_end_ns=ended,elapsed_seconds=(ended-started)/1e9,
    native_runs=0,accepted_stage_replays=0,source_edits=0,global_pool_changes=0))

subset_nodes=[]
for name in ordered:
    n=nodes[name]
    subset_nodes.append({k:n[k] for k in ['module','source_path','source_binding','source_imports','accepted_object']})
subset=dict(schema=187,status='EXACT_TRANSITIVE_SUBSET_OF_GENUINE_CHECKED41_CLOSURE',
    root_module='ActualAncestorPhaseClosure',module_order=ordered,object_count=33,object_bytes=73411688,
    nodes=subset_nodes,excluded_modules=sorted(set(nodes)-set(ordered)),
    whole_graph_file='reference/Closure/FINAL_DEPENDENCY_INTAKE.json',whole_graph_binding=pin(graph_path),
    whole_graph_original_path=str(graph_path),baseline_registry_path=str(registry_path),baseline_registry_binding=pin(registry_path),
    source_closure_authority=dict(commit='754c703b33f634f14540da9fc00eb5d3ebff35fa',readback='906d9c487303df61d194db75daecdf74d78bc4bb',
      root='research/checkpoints/f86-generic41-source-closure-review186',review_binding=copied['reference/Closure/ROOT_CLOSURE_REVIEW.json'],
      sidecar_binding=copied['reference/Closure/SOURCE_READBACK.json']),
    old_closure_checker_replays=0,accepted_native_replays=0,
    historical_resource_qualification=nodes['ActualAncestorPhaseClosure']['historical_resource_qualification'])
dump('SUBSET_DEPENDENCY_INTAKE.json',subset)

inputs=copy.deepcopy(old_inputs)
inputs.update(status='DISABLED_FIRST_NATIVE_EXACT33_SUBSET_LEDGER_PENDING',
    source_commit='051eb29373430413d3183714cafcac537fed90af',source_readback='d21b47b191f82568102a0062db557a705f180863',
    source_root='research/checkpoints/f86-matched-zero-reflected-successor-source187',module='MatchedZeroReflectedSuccessor',
    component_order=['MatchedZeroReflectedSuccessor'],sources=sources,objects=object_rows,
    explicit_imports=['ActualAncestorPhaseClosure'],explicit_project_imports=['ActualAncestorPhaseClosure'],
    component_imports={'MatchedZeroReflectedSuccessor':['ActualAncestorPhaseClosure']},
    runtime_map_reused_from=dict(enabled_commit='edde84aa215df4fc40a4e9b9d0311913687bb8f4',
      enabled_readback='21ab1cf3a368507aca98326b433783b40efe17dc',
      file='INPUT_BINDINGS.json',local_baseline=str(baseline/'INPUT_BINDINGS.json'),binding=copied['baseline/INPUT_BINDINGS.json'],
      runtime_rows_changed=0),
    input_object_custody='Exactly33 accepted ancestors selected from the already genuine41-node graph; same-device hardlinks, no accepted native replay.',
    accepted_generic_component=None)
inputs['search_path']=dict(old_inputs['search_path'])
inputs['search_path']['LEAN_PATH']=str(root/'objects')+':'+str(Path(inputs['standard_runtime_root'])/'lean4/lib/lean')
dump('INPUT_BINDINGS.json',inputs)
input_ops=[]
for key in sorted(set(old_inputs)|set(inputs)):
    if old_inputs.get(key)!=inputs.get(key):
        input_ops.append(dict(key=key,before=old_inputs.get(key),after=inputs.get(key)))
restored=copy.deepcopy(inputs)
for op in reversed(input_ops):restored[op['key']]=op['before']
assert restored==old_inputs
dump('INPUT_DELTA.json',dict(schema=187,baseline_file='baseline/INPUT_BINDINGS.json',baseline_binding=copied['baseline/INPUT_BINDINGS.json'],
    current_binding=pin(root/'INPUT_BINDINGS.json'),operations=input_ops,exact_json_inverse=True,
    runtime_and_standard_rows_identical=True,accepted_native_replays=0))

peer_descriptor=json.loads((peer/'PUBLICATION_COMPLETE.json').read_text())
dump('SOURCE_REVIEW_BINDING.json',dict(schema=187,review_commit=peer_descriptor['review']['commit'],
    review_readback=peer_descriptor['readback']['commit'],review_root=peer_descriptor['review']['root'],
    review_binding=copied['SOURCE_REVIEW.json'],readback_binding=copied['reference/Peer/SOURCE_READBACK.json'],
    source_commit=inputs['source_commit'],source_readback=inputs['source_readback'],
    source_binding=sources['source']['binding'],audit_binding=sources['audit']['binding'],
    status='COMPLETE_GENUINE_SOURCE_ONLY_PEER_NO_TARGET_NATIVE',prior_participation='Cap reviewed the kernel independently; Cap now authors only this disabled intake. Root authored the kernel.'))

history=dict(schema=187,status='FROZEN_KNOWN_COLUMN_HISTORY_LATE_BINDING_REQUIRED',
    known_prior_consumed_seconds='1708.0352876629926',new_component_prior_seconds='0',cost_reset=False,
    previous_history_file='baseline/PRIOR_ATTEMPT_HISTORY.json',previous_history_binding=copied['baseline/PRIOR_ATTEMPT_HISTORY.json'],
    known_closed_supplier=dict(session=6770,report_file='reference/Supplier24/LEAN_VERIFICATION.json',
      report_binding=copied['reference/Supplier24/LEAN_VERIFICATION.json'],enabled_commit='edde84aa215df4fc40a4e9b9d0311913687bb8f4',
      enabled_readback='21ab1cf3a368507aca98326b433783b40efe17dc',checked_result_locator='PENDING_ROOT_PUBLICATION',
      prior_seconds='1673.6552456819926',current_seconds='34.380041981',new_column_seconds='1708.0352876629926'),
    later_serialized_events='Root GenericInterior may execute before this target. Every later closed charge must be bound in LATE_COLUMN_LEDGER.json before activation.',
    separate_phase_b_seconds='191.541972642',ledgers_not_silently_combined=True,
    original153_budget_unchanged=True,original153_scope_not_reopened=True,
    new_native_processes=0,accepted_parent_replays=0,
    accounting_scope='The inherited stage engine charges each complete stage from precheck through postcheck. Its initial outer preflight and external publication costs are not newly asserted to be included.')
dump('PRIOR_ATTEMPT_HISTORY.json',history)
dump('LATE_COLUMN_LEDGER.json',dict(schema=187,status='PENDING_ROOT_SERIALIZED_CLOSED_COLUMN_LEDGER',
    base_report_file=history['known_closed_supplier']['report_file'],base_report_binding=history['known_closed_supplier']['report_binding'],
    base_seconds=history['known_prior_consumed_seconds'],additional_closed_events=[],prior_consumed_seconds=None,
    no_other_native_running=False,root_serialization_review_complete=False,cost_reset=False,
    separate_phase_b_seconds='191.541972642',component_prior_seconds='0'))

limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=120,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3)
snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
dump('PRELAUNCH_AUTHORITY.json',dict(schema=187,status='DISABLED_CURRENT_CONTROL_AND_LEDGER_GRANT_PENDING',native_enabled=False,
    agent=516,fence=7,task=snapshot['task'],task_snapshot_qualification='Exact earlier same516/f7 snapshot retained; a fresh Root snapshot and grant are required before activation.',
    source_commit=inputs['source_commit'],source_readback=inputs['source_readback'],
    source_review_commit=peer_descriptor['review']['commit'],source_review_readback=peer_descriptor['readback']['commit'],
    source_review_binding=copied['SOURCE_REVIEW.json'],source_review_readback_binding=copied['reference/Peer/SOURCE_READBACK.json'],
    new_processes_allowed=0,intended_maximum_stages=3,root_review_complete=False,
    column_ledger_serialization_review_complete=False,runtime_hosting_review_complete=False,wall120_cpu60_review_complete=False,
    column_ledger_binding=None,limits=limits,prior_consumed_seconds=None,separate_phase_b_seconds='191.541972642',
    component_prior_seconds='0',accepted_parent_stage_repeats=0,canonical_pool_admission=False,P196='UNDECIDED'))
dump('ROOT_CURRENT_CONTROL_REVIEW.json',dict(schema=187,status='PENDING_ROOT_CURRENT_CONTROL_REVIEW',
    approved_preparation_commit=None,approved_preparation_readback=None,source_review_commit=peer_descriptor['review']['commit'],
    source_review_readback=peer_descriptor['readback']['commit'],native_authorized=False))
dump('PRELAUNCH_PUBLICATION.json',dict(schema=187,status='DISABLED_PREPARATION_NOT_AN_ENABLED_PRELAUNCH',
    approved_preparation_commit=None,approved_preparation_readback=None,commit=None,readback=None,native_enabled=False))

new_preflight=r'''assert authority['native_enabled'] is True and authority['agent']==516 and authority['fence']==7
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==516 and authority['task']['fence']==7
assert authority['task']['owner']=='bowen' and authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='051eb29373430413d3183714cafcac537fed90af'
assert authority['source_readback']==inputs['source_readback']=='d21b47b191f82568102a0062db557a705f180863'
assert inputs['source_root']=='research/checkpoints/f86-matched-zero-reflected-successor-source187'
assert authority['source_review_commit']=='99c707fde1eec22c3a5890b5940ef38f74f232d4'
assert authority['source_review_readback']=='ff988ecbb1c81e3b653183b418cc2c8271b929df'
assert authority['source_review_binding']==pin(root/'SOURCE_REVIEW.json')
assert authority['source_review_readback_binding']==pin(root/'reference/Peer/SOURCE_READBACK.json')
assert authority['new_processes_allowed']==3 and authority['limits']==limits
assert authority['root_review_complete'] is True and authority['column_ledger_serialization_review_complete'] is True
assert authority['runtime_hosting_review_complete'] is True and authority['wall120_cpu60_review_complete'] is True
assert authority['accepted_parent_stage_repeats']==0 and authority['canonical_pool_admission'] is False
assert authority['component_prior_seconds']=='0' and authority['separate_phase_b_seconds']=='191.541972642'
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for key in ['commit','readback','approved_preparation_commit','approved_preparation_readback']:
    assert re.fullmatch(r'[0-9a-f]{40}',publication[key])
for field,name in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),
    ('history','PRIOR_ATTEMPT_HISTORY.json'),('late_ledger','LATE_COLUMN_LEDGER.json'),('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json'),
    ('source_review','SOURCE_REVIEW.json'),('source_review_binding','SOURCE_REVIEW_BINDING.json'),('source_scope','SOURCE_SCOPE.json'),
    ('source_readback','reference/Source/SOURCE_READBACK.json'),('peer_readback','reference/Peer/SOURCE_READBACK.json'),
    ('task_snapshot','CURRENT_TASK_SNAPSHOT.json'),('claim_recovery','CLAIM_RECOVERY.json'),
    ('subset','SUBSET_DEPENDENCY_INTAKE.json'),('closure_graph','reference/Closure/FINAL_DEPENDENCY_INTAKE.json'),
    ('closure_review','reference/Closure/ROOT_CLOSURE_REVIEW.json'),('closure_readback','reference/Closure/SOURCE_READBACK.json'),
    ('cache_manifest','CACHE_MANIFEST.json'),('cache_profile','ENVIRONMENT_PROFILE.json'),('cache_map','NATIVE_RUNTIME_MAP.json'),
    ('cache_binding','RUNTIME_CACHE_BINDING.json'),('baseline_inputs','baseline/INPUT_BINDINGS.json'),
    ('baseline_runner','baseline/verify_three_stages.py'),('baseline_history','baseline/PRIOR_ATTEMPT_HISTORY.json'),
    ('known_closed_report','reference/Supplier24/LEAN_VERIFICATION.json')]:
    assert pin(root/name)==publication[field],name
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert control_review['approved_preparation_commit']==publication['approved_preparation_commit']
assert control_review['approved_preparation_readback']==publication['approved_preparation_readback']
assert control_review['source_review_commit']==authority['source_review_commit']
assert control_review['source_review_readback']==authority['source_review_readback']
assert authority['root_control_review_binding']==pin(root/'ROOT_CURRENT_CONTROL_REVIEW.json')
snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
assert snapshot['task']==authority['task']
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
assert not (objects/'MatchedZeroReflectedSuccessor.olean').exists()
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert source_review['status']=='PASS_GENUINE_INDEPENDENT_SOURCE_ONLY_UNCOMPILED'
assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']
assert source_review['readback']['commit']==inputs['source_readback']
for key in ['source','audit']:
    assert {k:source_review[key][k] for k in ['bytes','sha256','git_blob_sha1','mode']}==inputs['sources'][key]['binding']
assert source_review['data']['passed']==80 and source_review['data']['failed']==0
assert source_review['coverage']['public_arities']==[13,21]
assert source_review['compiled'] is False and source_review['native_acceptance'] is False and source_review['new_object'] is None
assert review_binding['review_commit']==authority['source_review_commit'] and review_binding['review_readback']==authority['source_review_readback']
assert review_binding['review_binding']==pin(root/'SOURCE_REVIEW.json') and review_binding['readback_binding']==pin(root/'reference/Peer/SOURCE_READBACK.json')
source_text=Path(inputs['sources']['source']['path']).read_text();audit_text=Path(inputs['sources']['audit']['path']).read_text()
assert inputs['module']=='MatchedZeroReflectedSuccessor'
assert inputs['explicit_imports']==inputs['explicit_project_imports']==['ActualAncestorPhaseClosure']
assert re.findall(r'^import\s+(\S+)\s*$',source_text,re.M)==inputs['explicit_imports']
assert re.findall(r'^import\s+(\S+)\s*$',audit_text,re.M)==['MatchedZeroReflectedSuccessor']
assert re.findall(r'^#print axioms\s+(\S+)\s*$',source_text,re.M)==[
    'P196.Research.MatchedZeroReflectedSuccessor.same_matched_zero_reflected_zero_successor',
    'P196.Research.MatchedZeroReflectedSuccessor.same_matched_zero_low00_high100_upper_successor']
assert re.findall(r'^#print axioms\s+(\S+)\s*$',audit_text,re.M)==[
    'literal_same_matched_zero_reflected_zero_successor','literal_same_matched_zero_low00_high100_upper_successor']
for interface in source_review['interfaces']:
    assert interface['complete_source_header'] in source_text and interface['complete_literal_header'] in audit_text
subset=json.loads((root/'SUBSET_DEPENDENCY_INTAKE.json').read_text())
assert subset['root_module']=='ActualAncestorPhaseClosure' and subset['object_count']==33 and subset['object_bytes']==73411688
assert subset['source_closure_authority']['commit']=='754c703b33f634f14540da9fc00eb5d3ebff35fa'
assert subset['source_closure_authority']['readback']=='906d9c487303df61d194db75daecdf74d78bc4bb'
assert subset['whole_graph_binding']==pin(root/'reference/Closure/FINAL_DEPENDENCY_INTAKE.json')
assert subset['source_closure_authority']['review_binding']==pin(root/'reference/Closure/ROOT_CLOSURE_REVIEW.json')
assert subset['source_closure_authority']['sidecar_binding']==pin(root/'reference/Closure/SOURCE_READBACK.json')
nodes={x['module']:x for x in subset['nodes']};seen=set()
def visit(name):
    if name in seen:return
    seen.add(name)
    for dep in nodes[name]['source_imports']:visit(dep)
visit('ActualAncestorPhaseClosure')
assert seen==set(nodes)==set(subset['module_order'])=={x['module'] for x in inputs['objects']}
assert len(inputs['objects'])==len(seen)==33
for row in inputs['objects']:
    assert row['binding']==nodes[row['module']]['accepted_object']
    assert Path(row['path'])==objects/(row['module'].replace('.','/')+'.olean')
assert sum(x['binding']['bytes'] for x in inputs['objects'])==73411688
assert inputs['runtime_and_standard']==json.loads((root/'baseline/INPUT_BINDINGS.json').read_text())['runtime_and_standard']
assert inputs['search_path']=={'LEAN_PATH':str(objects)+':'+str(standard_runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin',
    'LEAN_SYSROOT':str(standard_runtime/'lean4')}
assert inputs['runtime_cache_binding']['manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert history['status']=='FROZEN_KNOWN_COLUMN_HISTORY_LATE_BINDING_REQUIRED'
assert history['cost_reset'] is False and history['new_component_prior_seconds']=='0'
assert history['previous_history_binding']==pin(root/history['previous_history_file'])
known=history['known_closed_supplier'];assert known['report_binding']==pin(root/known['report_file'])
known_report=json.loads((root/known['report_file']).read_text())
assert known_report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert known_report['native_processes_started']==3 and known_report['accepted_parent_stages_rerun']==0
assert known_report['prior_consumed_seconds']==known['prior_seconds']=='1673.6552456819926'
assert known_report['current_charge_seconds']==known['current_seconds']=='34.380041981'
assert known_report['all_column50_seconds']==known['new_column_seconds']==history['known_prior_consumed_seconds']=='1708.0352876629926'
assert Decimal(known['prior_seconds'])+Decimal(known['current_seconds'])==Decimal(known['new_column_seconds'])
assert sum((Decimal(x['seconds']) for x in known_report['stages']),Decimal(0))==Decimal(known['current_seconds'])
ledger=json.loads((root/'LATE_COLUMN_LEDGER.json').read_text())
assert ledger['status']=='ROOT_CLOSED_COLUMN_LEDGER_BOUND' and ledger['root_serialization_review_complete'] is True
assert ledger['no_other_native_running'] is True and ledger['cost_reset'] is False
assert ledger['base_report_file']==known['report_file'] and ledger['base_report_binding']==known['report_binding']
assert ledger['base_seconds']==history['known_prior_consumed_seconds'] and ledger['component_prior_seconds']=='0'
running_total=Decimal(ledger['base_seconds'])
for event in ledger['additional_closed_events']:
    assert event['closed'] is True and event['accepted_parent_replays']==0
    assert pin(root/event['report_file'])==event['report_binding']
    closed=json.loads((root/event['report_file']).read_text())
    assert closed['status']!='RUNNING' and closed.get('inflight') is None
    assert closed['prior_consumed_seconds']==event['prior_seconds'] and Decimal(event['prior_seconds'])==running_total
    assert closed['current_charge_seconds']==event['current_seconds'] and Decimal(event['current_seconds'])>=0
    running_total+=Decimal(event['current_seconds'])
    assert closed['all_column50_seconds']==event['new_column_seconds'] and Decimal(event['new_column_seconds'])==running_total
prior=Decimal(ledger['prior_consumed_seconds'])
assert prior==running_total and str(prior)==authority['prior_consumed_seconds']
assert authority['column_ledger_binding']==pin(root/'LATE_COLUMN_LEDGER.json')
assert ledger['separate_phase_b_seconds']==history['separate_phase_b_seconds']==authority['separate_phase_b_seconds']=='191.541972642'
'''
pre_start=old_runner.index("assert authority['native_enabled']")
pre_end=old_runner.index('precheck=check_static()\n',pre_start)
old_preflight=old_runner[pre_start:pre_end]
old_spec="component_specs=[['ThreeTwelveCarryBalanceReturn','source','audit',['same_three_twelve_low011_high000_return'],['literal_same_three_twelve_low011_high000_return']]]"
new_spec="component_specs=[['MatchedZeroReflectedSuccessor','source','audit',['same_matched_zero_reflected_zero_successor','same_matched_zero_low00_high100_upper_successor'],['literal_same_matched_zero_reflected_zero_successor','literal_same_matched_zero_low00_high100_upper_successor']]]"
operations=[
 dict(name='Exact accepted-subset count',before="assert len(inputs['objects'])==1 and len(inputs['runtime_and_standard'])==1476",after="assert len(inputs['objects'])==33 and len(inputs['runtime_and_standard'])==1476"),
 dict(name='Exact physical-check count report',before="return {'input_objects':1,'standard_objects':1471",after="return {'input_objects':33,'standard_objects':1471"),
 dict(name='Current target/peer/subset and blocked late-ledger preflight',before=old_preflight,after=new_preflight),
 dict(name='Retain resolved late-column ledger in actual report',before="'components':{},'canonical_pool_admission':False",after="'components':{},'late_bound_column_ledger':ledger,'canonical_pool_admission':False"),
 dict(name='Two exact source and literal query names',before=old_spec,after=new_spec),
]
runner=old_runner
for op in operations:
    assert runner.count(op['before'])==1,op['name']
    runner=runner.replace(op['before'],op['after'],1)
inverse=runner
for op in reversed(operations):
    assert inverse.count(op['after'])==1,op['name']
    inverse=inverse.replace(op['after'],op['before'],1)
assert inverse==old_runner
ast.parse(runner)
(root/'verify_three_stages.py').write_text(runner)
engine_anchor='current_charge=Decimal(0)\nactive=None\nprocess=None\ntry:\n'
assert runner[runner.index(engine_anchor):]==old_runner[old_runner.index(engine_anchor):]
dump('RUNNER_DELTA.json',dict(schema=187,baseline_file='baseline/verify_three_stages.py',baseline_binding=copied['baseline/verify_three_stages.py'],
    current_binding=pin(root/'verify_three_stages.py'),operations=operations,exact_forward_and_inverse=True,
    complete_stage_engine_and_cleanup_byte_identical=True,limits_unchanged=limits,
    existing_axiom_parser_unchanged=True,accepted_supplier_replays=0))
dump('PREPARATION_SCOPE.json',dict(schema=187,status='DISABLED_FIRST_NATIVE_CURRENT_CONTROL_AND_DYNAMIC_LEDGER_PENDING',
    target='MatchedZeroReflectedSuccessor',source_commit=inputs['source_commit'],source_readback=inputs['source_readback'],
    public_arities=[13,21],source=sources['source']['binding'],audit=sources['audit']['binding'],
    source_peer=peer_descriptor['review'],source_peer_readback=peer_descriptor['readback'],
    input_objects=33,input_bytes=73411688,excluded_from_whole41=subset['excluded_modules'],
    runtime_and_standard_entries=1476,standard_entries=1471,native_runtime_files=5,limits=limits,
    baseline=dict(local=str(baseline),runner=copied['baseline/verify_three_stages.py'],inputs=copied['baseline/INPUT_BINDINGS.json'],
      actual_report=copied['reference/Supplier24/LEAN_VERIFICATION.json'],enabled='edde84aa215df4fc40a4e9b9d0311913687bb8f4',
      enabled_readback='21ab1cf3a368507aca98326b433783b40efe17dc'),
    current_custody=dict(agent=516,fence=7,task='p196-f86-u26-one-sevenrows49-column50-continuation',fresh_grant_pending=True),
    known_prior_column_seconds='1708.0352876629926',operative_prior_column_seconds=None,
    late_ledger_required=True,next_root_generic_interior_event_must_not_be_omitted=True,
    separate_phase_b_seconds='191.541972642',new_component_prior_seconds='0',
    native_runs=0,controller_executions=0,author_suites_rerun=0,old_closure_checks_rerun=0,accepted_parent_stages_rerun=0,
    canonical_pool_admission=False,full_original196_endpoint=False,P196='UNDECIDED',
    qualifications=[subset['historical_resource_qualification'],
      'The earlier task snapshot is provenance, not a fresh native grant. All disabled control and ledger placeholders must be replaced only by Root-reviewed enabled publication.',
      'No actual50 or original17 adapter is compiled or claimed by this standalone generic kernel.',
      'The native engine is preserved exactly; wall120 is a child wait cap and CPU60 is the child CPU limit, not a guaranteed full-wrapper duration.']))
dump('BUILD_RESULT.json',dict(schema=187,status='PREPARED_DISABLED',root=str(root),runner=pin(root/'verify_three_stages.py'),
    inputs=pin(root/'INPUT_BINDINGS.json'),source=sources['source']['binding'],audit=sources['audit']['binding'],
    exact_runner_operations=len(operations),input_top_key_operations=len(input_ops),
    objects=33,runtime_and_standard=1476,native_runs=0,controller_executions=0,ledger_pending=True))
print(json.dumps(json.loads((root/'BUILD_RESULT.json').read_text()),indent=2))
