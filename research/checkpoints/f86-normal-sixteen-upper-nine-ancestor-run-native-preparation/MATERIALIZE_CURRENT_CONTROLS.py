from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,shutil,stat,time

root=Path(__file__).resolve().parent
cfg=json.loads((root/'PREPARATION_CONFIG.json').read_text())
baseline=Path(cfg['baseline']);source_packet=Path(cfg['source_packet'])
assert str(root)==cfg['local']
assert not (root/'INPUT_BINDINGS.json').exists(), 'Existing materialization must be inspected, not overwritten'
assert not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists()

def pin(path):
    path=Path(path);n=path.stat().st_size
    sha=hashlib.sha256();git=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as stream:
        for block in iter(lambda:stream.read(1048576),b''):
            sha.update(block);git.update(block)
    return dict(bytes=n,sha256=sha.hexdigest(),git_blob_sha1=git.hexdigest(),mode='100644')
def write(path,raw):
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('xb') as stream:stream.write(raw)
def save(path,value):write(path,(json.dumps(value,indent=2)+'\n').encode())
def raw_binding(raw):
    return dict(bytes=len(raw),sha256=hashlib.sha256(raw).hexdigest(),
        git_blob_sha1=hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),mode='100644')

start_ns=time.time_ns()
for name,expected in cfg['baseline_pins'].items():
    assert pin(baseline/name)==expected,name
assert pin(baseline/'verify_three_stages.py')==cfg['baseline_runner']
assert pin(root/'verify_three_stages.py')==cfg['runner']
ast.parse((root/'verify_three_stages.py').read_text())
old=json.loads((baseline/'INPUT_BINDINGS.json').read_text())
old_history=json.loads((baseline/'PRIOR_ATTEMPT_HISTORY.json').read_text())
native=json.loads((baseline/'LEAN_VERIFICATION.json').read_text())
assert len(old['objects'])==65 and len(old['runtime_and_standard'])==1476
assert sum(r['kind']=='standard' for r in old['runtime_and_standard'])==1471
assert sum(r['kind']!='standard' for r in old['runtime_and_standard'])==5
assert native['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert len(native['stages'])==3 and all(s['returncode']==0 and s['timed_out'] is False for s in native['stages'])
assert native['generated_objects'][cfg['parent_checked']['module']]==cfg['parent_checked']['object']
assert native['components'][cfg['parent_checked']['module']]['object']==cfg['parent_checked']['object']
assert sum(Decimal(s['seconds']) for s in native['stages'])==Decimal(cfg['parent_checked']['charge_seconds'])

objects=root/'objects';objects.mkdir()
source=root/'source';source.mkdir()
reference=root/'reference';reference.mkdir()
records=[];physical=[]
for item in old['objects']:
    old_path=Path(item['path']);relative=item['module'].replace('.','/')+'.olean'
    target=objects/relative;target.parent.mkdir(parents=True,exist_ok=True)
    assert stat.S_ISREG(old_path.stat().st_mode) and pin(old_path)==item['binding']
    assert old_path.stat().st_mode&0o777==item['permissions']
    os.link(old_path,target)
    assert target.stat().st_ino==old_path.stat().st_ino and target.stat().st_dev==old_path.stat().st_dev
    current=copy.deepcopy(item);current['path']=str(target);records.append(current)
    physical.append(dict(module=item['module'],old_path=str(old_path),path=str(target),binding=item['binding'],
        permissions=item['permissions'],method='same_device_hardlink',actual_inode_equal=True))
parent=cfg['parent_checked'];parent_path=baseline/'objects'/(parent['module']+'.olean')
assert parent['module'] not in {r['module'] for r in records}
assert pin(parent_path)==parent['object']
target=objects/(parent['module']+'.olean');os.link(parent_path,target)
new_record=dict(module=parent['module'],path=str(target),binding=parent['object'],
    permissions=target.stat().st_mode&0o777,provenance=dict(kind='new_sole_checked_parent_object',
        checked_commit=parent['commit'],checked_root=parent['root'],source_commit='b93f2d7225631ca0563f8681a513237b06a039b0',
        native_report=cfg['baseline_pins']['LEAN_VERIFICATION.json'],parent_charge_seconds_separate=parent['charge_seconds']))
records.append(new_record)
physical.append(dict(module=parent['module'],old_path=str(parent_path),path=str(target),binding=parent['object'],
    permissions=new_record['permissions'],method='same_device_hardlink',actual_inode_equal=True))
assert len(records)==66 and len({r['module'] for r in records})==66
assert all(target.stat().st_ino==parent_path.stat().st_ino for _ in [0])

sources={}
for kind,name in [('source',cfg['module']+'.lean'),('audit',cfg['module']+'Audit.lean')]:
    original=source_packet/name;destination=source/name
    assert pin(original)==cfg[kind],name
    write(destination,original.read_bytes());destination.chmod(0o444)
    assert pin(destination)==cfg[kind]
    sources[kind]=dict(path=str(destination),relative_path=name,binding=cfg[kind],permissions=0o444)
imports=[line[7:].strip() for line in (source/(cfg['module']+'.lean')).read_text().splitlines() if line.startswith('import ')]
assert imports==[parent['module']]
standard=old['runtime_and_standard']
for item in standard:
    path=Path(item['path']);assert stat.S_ISREG(path.stat().st_mode)
    assert pin(path)=={k:item[k] for k in ['bytes','sha256','git_blob_sha1','mode']},item['path']
    assert path.stat().st_mode&0o777==item['permissions'],item['path']
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
inputs=dict(schema=1,module=cfg['module'],source_commit=cfg['source_commit'],source_readback=cfg['source_readback'],
    objects=records,runtime_and_standard=standard,sources=sources,explicit_imports=imports,explicit_project_imports=imports,
    search_path=dict(LEAN_PATH=str(objects)+':'+str(runtime/'lean4/lib/lean'),
        LD_LIBRARY_PATH=old['search_path']['LD_LIBRARY_PATH'],PATH=old['search_path']['PATH']))
save(root/'INPUT_BINDINGS.json',inputs)

history=dict(schema=1,scope='First native attempt of the distinct upper-nine ancestor-run theorem',
    prior_consumed_seconds='0',cost_reset=False,prior_current_candidate_attempts=0,
    parent_checked=parent['commit'],parent_charge_seconds_separate=parent['charge_seconds'],
    retained_parent_history=old_history,accepted_parent_stages_rerun=0,
    old_failures_and_checked_components_retained=True)
save(root/'PRIOR_ATTEMPT_HISTORY.json',history)
authority=dict(schema=1,native_enabled=False,agent=468,fence=1,task=cfg['actual_native_claim'],
    source_commit=cfg['source_commit'],source_readback=cfg['source_readback'],runner=cfg['runner'],
    runner_file='verify_three_stages.py',new_processes_allowed=3,one_attempt_only=True,stop_on_first_failure=True,
    root_review_complete=False,root_review_file=None,limits=cfg['limits'],prior_consumed_seconds='0',
    accepted_parent_reruns_allowed=0,activation_blockers=['Current Root source/control review and explicit activation are pending'],
    P196='UNDECIDED')
save(root/'PRELAUNCH_AUTHORITY.json',authority)
save(root/'PRELAUNCH_PUBLICATION.json',dict(schema=1,status='BLOCKED_PENDING_ROOT_REVIEW_AND_ACTIVATION',
    commit=None,runner=pin(root/'verify_three_stages.py'),inputs=pin(root/'INPUT_BINDINGS.json'),
    authority=pin(root/'PRELAUNCH_AUTHORITY.json'),history=pin(root/'PRIOR_ATTEMPT_HISTORY.json'),
    native_enabled=False,actual_object=None,actual_stages=[]))

reference_map={
    'ROOT160_INPUT_BINDINGS.json':'INPUT_BINDINGS.json',
    'ROOT160_VERIFY_THREE_STAGES.py':'verify_three_stages.py',
    'ROOT160_PRIOR_ATTEMPT_HISTORY.json':'PRIOR_ATTEMPT_HISTORY.json',
    'ROOT160_PRELAUNCH_AUTHORITY.json':'PRELAUNCH_AUTHORITY.json',
    'ANCESTOR_TRANSITION_LEAN_VERIFICATION.json':'LEAN_VERIFICATION.json',
    'ANCESTOR_TRANSITION_CHECKED_PUBLICATION_VERIFIED.json':'CHECKED_PUBLICATION_VERIFIED.json'}
for name,original in reference_map.items():write(reference/name,(baseline/original).read_bytes())
for name in ['SOURCE_READBACK.json','CURRENT_PARENT_CHECKED_RESOLUTION.json','FINAL_HANDOFF.json']:
    write(reference/('SOURCE_'+name), (Path(cfg['source_readback_local'])/name).read_bytes())
write(reference/'SOURCE_PUBLIC_INTERFACES.json',(source_packet/'PUBLIC_INTERFACES.json').read_bytes())
source_publication=json.loads((reference/'SOURCE_FINAL_HANDOFF.json').read_text())
assert source_publication['source']['file']==cfg['module']+'.lean' and source_publication['audit']['file']==cfg['module']+'Audit.lean'
assert all({k:source_publication[key][k] for k in ['bytes','sha256','git_blob_sha1','mode']}==cfg[key] for key in ['source','audit'])
save(root/'INPUT_BINDING_DELTA.json',dict(schema=1,baseline=cfg['baseline_pins']['INPUT_BINDINGS.json'],
    current=pin(root/'INPUT_BINDINGS.json'),old65_objects_preserved_except_absolute_overlay_path=True,
    old65_module_order_preserved=True,sole_new_object=new_record,runtime_and_standard_rows_identical=True,
    runtime_standard_subtree=raw_binding((json.dumps(standard,indent=2)+'\n').encode()),
    source=cfg['source'],audit=cfg['audit'],explicit_imports=imports,
    source_commit=cfg['source_commit'],source_readback=cfg['source_readback'],native_enabled=False))
save(root/'ZERO_CURRENT_NATIVE_LEDGER.json',dict(schema=1,native_activated=False,native_processes_started=0,
    actual_object=None,actual_stages=[],provider_LOG_calls=0,provider_ART_calls=0,decoders=0,original_verifiers=0,
    accepted_parent_stages_rerun=0,canonical_pool_admission=False,P196='UNDECIDED'))
save(root/'CONTROL_SCOPE.json',dict(schema=1,status='DISABLED_CURRENT_NATIVE_PREPARATION',
    source_commit=cfg['source_commit'],source_readback=cfg['source_readback'],
    module=cfg['module'],api_arities=[29,30,30,51],whole_parent_conclusions_retained=True,
    same_APU_history=True,five_field_future_frame_and_low_C_one_retained=True,
    all_six_row_union_closed=False,unconditional_reflected_C_one_claimed=False,
    actual_source_task=cfg['source_task'],actual_native_claim=cfg['actual_native_claim'],
    input_objects=66,standard_objects=1471,runtime_components=5,
    whole5145_runtime_equivalence_claimed=False,canonical_pool_admission=False,
    parent_native_stages_reused_without_rerun=True,new_native_executions=0,
    limits=cfg['limits'],required_new_stages=['compile','official_replay','full_expanded_literal_audit'],
    current_native_authorization=False,P196='UNDECIDED'))
save(root/'PHYSICAL_OVERLAY_READBACK.json',dict(schema=1,status='PASS_STREAMED_EXACT66_OVERLAY_1471_STANDARD_5_RUNTIME_NO_NATIVE',
    input_binding=pin(root/'INPUT_BINDINGS.json'),source=cfg['source'],audit=cfg['audit'],
    source_permissions=0o444,objects=physical,object_count=66,
    runtime_and_standard_count=1476,standard_count=1471,runtime_count=5,
    all_runtime_and_standard_bindings_and_permissions_matched=True,
    exact_runtime_subtree=raw_binding((json.dumps(standard,indent=2)+'\n').encode()),
    allowed_affinity=sorted(os.sched_getaffinity(0)),cpu2_available=2 in os.sched_getaffinity(0),
    native_processes_started=0,existing_object_permissions_unchanged=True,hardlinked_objects=66,
    wall_ns=time.time_ns()-start_ns,whole5145_runtime_equivalence_claimed=False))
print(json.dumps(dict(status='PASS_DISABLED_MATERIALIZATION',objects=66,standard=1471,runtime=5,
    source=cfg['source'],audit=cfg['audit'],input_map=pin(root/'INPUT_BINDINGS.json'),
    physical=pin(root/'PHYSICAL_OVERLAY_READBACK.json'),native_processes_started=0),indent=2))
