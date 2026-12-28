from pathlib import Path
from decimal import Decimal
import copy, errno, hashlib, json, os, re, shutil

root = Path(__file__).resolve().parent
parent = Path('/workspace/scratch/audit-ten-nine50-redundant-simp-retry-native-0001')
first_history = Path('/workspace/scratch/audit-ten-nine50-mod-normalization-retry-native-0001')
source_root = Path('/workspace/scratch/audit-return40-next-ports51-source-0001')
peer_root = Path('/workspace/scratch/cap-return40-next-ports51-independent-review-0001')
packet = root / 'packet'
checks = []
aliases = []

def pin(path):
    path = Path(path); size = path.stat().st_size
    sha = hashlib.sha256(); git = hashlib.sha1(b'blob ' + str(size).encode() + b'\0')
    with path.open('rb') as stream:
        for part in iter(lambda: stream.read(1048576), b''):
            sha.update(part); git.update(part)
    return dict(bytes=size, sha256=sha.hexdigest(), git_blob_sha1=git.hexdigest(), mode='100644')

def check(name, passed):
    checks.append(dict(name=name, passed=bool(passed)))
    assert passed, name

def put(name, body):
    target = root / name; target.parent.mkdir(parents=True, exist_ok=True)
    assert not target.exists(), str(target)
    target.write_bytes(body if isinstance(body, bytes) else body.encode())
    return target

def put_json(name, value):
    return put(name, json.dumps(value, indent=2, ensure_ascii=False) + '\n')

def reuse(name, original, scope, scope_file):
    original = Path(original); target = put(name, original.read_bytes())
    assert pin(target) == pin(original)
    aliases.append(dict(path=name, binding=pin(target), original_local_path=str(original),
                        original_scope=scope, original_scope_file=scope_file))
    return target

check('fresh-unactivated-preparation', not packet.exists() and not (root/'objects').exists())
parent_descriptor = json.loads((parent/'CHECKED_PUBLICATION_COMPLETE.json').read_text())
source_descriptor = json.loads((source_root/'PUBLICATION_COMPLETE.json').read_text())
peer_descriptor = json.loads((peer_root/'PUBLICATION_COMPLETE.json').read_text())
parent_scope = parent_descriptor['candidate']
source_scope = source_descriptor['candidate']
peer_scope = peer_descriptor['review']
check('checked-parent-exact', parent_scope['commit']=='4170c3f0dd4dbac34fdb5022e1c7b8dd733e7aee' and parent_descriptor['readback']['commit']=='efbb87b0a97ae67b4d2b0b84ab125c5ba6c49023')
check('source-exact', source_scope['commit']=='d10687772227f66c83b50c2f30c48aa94bb62234')
check('peer-current-source-only', peer_scope['commit']=='77c6b00451461e3792011ad3801fc00f692c4aee' and all(peer_descriptor['candidate'][k]==source_scope[k] for k in ['commit','tree','root','packet_tree']) and peer_descriptor['status']=='PASS_UNCOMPILED' and not peer_descriptor['native_acceptance'] and not peer_descriptor['control_approval'])
check('peer-complete-main-and-sidecar',pin(peer_root/'packet/INDEPENDENT_SOURCE_REVIEW.json')==peer_descriptor['main'] and pin(peer_root/'readback/SOURCE_READBACK.json')==peer_descriptor['readback']['source_readback'])

reuse('reference/PARENT_RUNNER.py', parent/'verify_six_stages.py', parent_scope, 'verify_six_stages.py')
reuse('reference/PARENT_INPUT_BINDINGS.json', parent/'INPUT_BINDINGS.json', parent_scope, 'INPUT_BINDINGS.json')
reuse('reference/PARENT_LEAN_VERIFICATION.json', parent/'LEAN_VERIFICATION.json', parent_scope, 'LEAN_VERIFICATION.json')
reuse('reference/PARENT_OBJECT_ENCODING.json', parent/'OBJECT_ENCODING.json', parent_scope, 'OBJECT_ENCODING.json')
reuse('reference/PARENT_PUBLICATION_COMPLETE.json', parent/'CHECKED_PUBLICATION_COMPLETE.json', {'external_descriptor_for':parent_scope}, 'CHECKED_PUBLICATION_COMPLETE.json')
reuse('reference/PARENT_SOURCE_READBACK.json', parent/'checked_readback/SOURCE_READBACK.json', parent_descriptor['readback'], 'SOURCE_READBACK.json')
reuse('reference/PARENT_CLOSED_SESSION.json', parent/'CLOSED_SESSION.json', parent_scope, 'CLOSED_SESSION.json')
reuse('reference/PARENT_PRIOR_ATTEMPT_HISTORY.json', parent/'PRIOR_ATTEMPT_HISTORY.json', parent_scope, 'PRIOR_ATTEMPT_HISTORY.json')
reuse('history/THROUGH_FIRST_FAILURE.json', parent/'reference/BEFORE_PRIOR_ATTEMPT_HISTORY.json', parent_scope, 'reference/BEFORE_PRIOR_ATTEMPT_HISTORY.json')
reuse('history/BEFORE_BOTH_FAILURES.json', first_history/'reference/BEFORE_PRIOR_ATTEMPT_HISTORY.json', {'commit':'6ca8f6c783a7bce2859efdf49a1cb5c8839ea009','root':'research/checkpoints/f86-ten-nine50-mod-normalization-retry-native-preparation-20261225'}, 'reference/BEFORE_PRIOR_ATTEMPT_HISTORY.json')
for prefix, directory, scope in [('FIRST_FAILED',first_history,{'commit':'5129a23e1f7653e011e135ef0645324e2097d397','root':'research/checkpoints/f86-ten-nine50-mod-normalization-native-failure-20261225'}),('SECOND_FAILED',parent,parent_scope)]:
    for p in sorted((directory/'history').glob(prefix+'*')):
        reuse('history/'+p.name, p, scope, 'history/'+p.name)
for p in sorted((source_root/'packet').rglob('*')):
    if p.is_file():
        relative = p.relative_to(source_root/'packet').as_posix()
        reuse('source_packet/'+relative,p,source_scope,relative)
reuse('source_packet/PUBLICATION_COMPLETE.json',source_root/'PUBLICATION_COMPLETE.json',{'external_descriptor_for':source_scope},'PUBLICATION_COMPLETE.json')
reuse('source_packet/SOURCE_READBACK.json',source_root/'readback/SOURCE_READBACK.json',source_descriptor['readback'],'SOURCE_READBACK.json')
for name in ['INDEPENDENT_SOURCE_REVIEW.json','CANDIDATE_DESCRIPTOR.json']:
    reuse('source_review/'+name,peer_root/'packet'/name,peer_scope,name)
reuse('source_review/PUBLICATION_COMPLETE.json',peer_root/'PUBLICATION_COMPLETE.json',{'external_descriptor_for':peer_scope},'PUBLICATION_COMPLETE.json')
reuse('source_review/SOURCE_READBACK.json',peer_root/'readback/SOURCE_READBACK.json',peer_descriptor['readback'],'SOURCE_READBACK.json')

old = json.loads((root/'reference/PARENT_INPUT_BINDINGS.json').read_text())
receipt = json.loads((root/'reference/PARENT_LEAN_VERIFICATION.json').read_text())
check('parent-saved-six-stage-success', receipt['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(receipt['stages'])==6 and receipt['native_processes_started']==6 and receipt['accepted_parent_stages_rerun']==0 and all(x['returncode']==0 and not x['timed_out'] for x in receipt['stages']))
check('parent-original95-and1476',len(old['objects'])==95 and len(old['runtime_and_standard'])==1476 and sum(len(x['receipt_origins']) for x in old['objects'])==98)
check('saved-current-cost',receipt['prior_consumed_seconds']=='725.6816384649926' and receipt['current_charge_seconds']=='71.513742199' and receipt['all_column50_seconds']=='797.1953806639926' and sum(Decimal(x['seconds']) for x in receipt['stages'])==Decimal('71.513742199'))
new = copy.deepcopy(old)
new.update(status='DISABLED_FIRST_NEXT_PORTS51_SIX_STAGE_PREPARATION',source_commit=source_scope['commit'],source_readback=source_descriptor['readback']['commit'],source_root=source_scope['root'],module='SeventeenOneU26OneReturn40NextPorts51',component_order=['OneTenLow011High100NextPorts','SeventeenOneU26OneReturn40NextPorts51'])
restorations=[]
for row in new['objects']:
    before = row['path']; row['path']=str(root/'objects'/(row['module'].replace('.','/')+'.olean'))
    restorations.append(dict(module=row['module'],source=before,destination=row['path'],binding=row['binding'],permissions=row['permissions'],origin='exact_previous95'))
for name in ['ThreeTwelveTenSamePredecessorReturn','SeventeenOneU26OneReturn40TenNine50']:
    object_path=parent/'objects'/(name+'.olean')
    binding=receipt['generated_objects'][name]
    stages=[x for x in receipt['stages'] if x['module']==name]
    check(name+'-three-saved-stages-and-object',len(stages)==3 and [s['stage'] for s in stages]==['compile','official_replay','literal_audit'] and all(s['object']==binding for s in stages) and pin(object_path)==binding)
    for stage in stages:
        for key,binding_key in [('log','log_binding'),('resource_file','resource_binding')]:
            path=parent/stage[key]
            check(name+'-'+stage['stage']+'-'+key,pin(path)==stage[binding_key])
            reuse('supplier_evidence/'+stage[key],path,parent_scope,stage[key])
    origin=dict(module=name,path=str(object_path),binding=binding,origin='checked_parent_result',receipt_file='reference/PARENT_LEAN_VERIFICATION.json',receipt_binding=pin(root/'reference/PARENT_LEAN_VERIFICATION.json'),publication=parent_scope,readback=parent_descriptor['readback'],stages=[dict(label=s['label'],stage=s['stage'],returncode=s['returncode'],timed_out=s['timed_out'],log=s['log'],log_binding=s['log_binding'],resource_file=s['resource_file'],resource_binding=s['resource_binding']) for s in stages])
    row=dict(module=name,path=str(root/'objects'/(name+'.olean')),binding=binding,permissions=object_path.stat().st_mode&0o777,original_path=str(object_path),restoration='hardlink_exact_checked_parent_result',receipt_origins=[origin],parent_overlay_path=str(object_path))
    new['objects'].append(row)
    restorations.append(dict(module=name,source=str(object_path),destination=row['path'],binding=binding,permissions=row['permissions'],origin='new_checked_parent_result'))
check('exact95-prefix-retained',all({k:v for k,v in a.items() if k!='path'}=={k:v for k,v in b.items() if k!='path'} for a,b in zip(old['objects'],new['objects'][:95])))
check('exact97-unique-modules-and100-origins',len(new['objects'])==97 and len({r['module'] for r in new['objects']})==97 and sum(len(r['receipt_origins']) for r in new['objects'])==100)
for row in restorations:
    path=Path(row['destination']);path.parent.mkdir(parents=True,exist_ok=True)
    assert not path.exists(),str(path)
    try:os.link(row['source'],path);row['method']='hardlink'
    except OSError as exc:
        if exc.errno!=errno.EXDEV:raise
        shutil.copyfile(row['source'],path);os.chmod(path,row['permissions']);row['method']='exact_copy_after_EXDEV'
    assert pin(path)==row['binding'] and path.stat().st_mode&0o777==row['permissions'],str(path)
check('all97-current-physical-objects-exact',True)
check('runtime1476-map-byte-structure-retained',new['runtime_and_standard']==old['runtime_and_standard'])
for row in new['runtime_and_standard']:
    path=Path(row['path'])
    assert pin(path)=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and path.stat().st_mode&0o777==row['permissions'],str(path)
check('all1476-current-runtime-identities-exact',True)
source_names={'generic_source':'generic/OneTenLow011High100NextPorts.lean','generic_audit':'generic/OneTenLow011High100NextPortsAudit.lean','source':'SeventeenOneU26OneReturn40NextPorts51.lean','audit':'SeventeenOneU26OneReturn40NextPorts51Audit.lean'}
expected={x['path']: {k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} for x in peer_descriptor['source_files']}
new['sources']={}
for key,name in source_names.items():
    path=reuse('source/'+Path(name).name,source_root/'packet'/name,source_scope,name)
    os.chmod(path,0o444)
    check(key+'-exact-frozen-source',pin(path)==expected[name])
    new['sources'][key]=dict(path=str(path),relative_path=path.name,binding=pin(path),permissions=0o444)
new['component_imports']={key:re.findall(r'^import (\S+)$',(root/'source'/Path(name).name).read_text(),re.M) for key,name in source_names.items()}
new['explicit_imports']=new['component_imports']['source']
new['explicit_project_imports']=new['explicit_imports']
check('exact-current-import-map',new['component_imports']=={'generic_source':['P196.Foundations.LychrelDigitSums'],'generic_audit':['OneTenLow011High100NextPorts'],'source':['SeventeenOneU26OneReturn40TenNine50','OneTenLow011High100NextPorts'],'audit':['SeventeenOneU26OneReturn40NextPorts51']})
new['runtime_map_reused_from']=dict(candidate=parent_scope,readback=parent_descriptor['readback'],input_bindings=pin(parent/'INPUT_BINDINGS.json'),successful_six_stage_postchecks=True,standard_objects=1471,runtime_components=5)
new['search_path']=copy.deepcopy(old['search_path']);new['search_path']['LEAN_PATH']=str(root/'objects')+':'+str(Path(old['runtime_root'])/'lean4/lib/lean')
new['new_native_processes']=0
put_json('INPUT_BINDINGS.json',new)
put_json('OBJECT_RESTORATION.json',dict(schema=1,previous_objects=95,new_results=2,physical_objects=97,receipt_origins=100,entries=restorations,supplier_native_processes=0,old_checker_runs=0))

before=(root/'reference/PARENT_RUNNER.py').read_text()
operations=[
 ('physical-input-count',"assert len(inputs['objects'])==95 and len(inputs['runtime_and_standard'])==1476","assert len(inputs['objects'])==97 and len(inputs['runtime_and_standard'])==1476"),
 ('postcheck-input-count',"return {'input_objects':95,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}","return {'input_objects':97,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}"),
 ('current-source',"assert authority['source_commit']==inputs['source_commit']=='b483954f9d022742edf3520f63a86ba3e0846751'","assert authority['source_commit']==inputs['source_commit']=='d10687772227f66c83b50c2f30c48aa94bb62234'"),
 ('current-module',"module=inputs['module'];assert module=='SeventeenOneU26OneReturn40TenNine50'","module=inputs['module'];assert module=='SeventeenOneU26OneReturn40NextPorts51'"),
 ('current-imports',"assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40FiveRows49','ThreeTwelveTenSamePredecessorReturn']","assert inputs['explicit_imports']==['SeventeenOneU26OneReturn40TenNine50','OneTenLow011High100NextPorts']"),
 ('fresh-targets',"for fresh_module in ['ThreeTwelveTenSamePredecessorReturn','SeventeenOneU26OneReturn40TenNine50']:","for fresh_module in ['OneTenLow011High100NextPorts','SeventeenOneU26OneReturn40NextPorts51']:"),
 ('complete-prior-charge',"assert prior==Decimal('725.6816384649926') and history['cost_reset'] is False","assert prior==Decimal('797.1953806639926') and history['cost_reset'] is False"),
 ('current-six-stage-queries'," ('ThreeTwelveTenSamePredecessorReturn','generic_source','generic_audit','same_three_twelve_low011_high000_return'),\n ('SeventeenOneU26OneReturn40TenNine50','source','audit','same_u26_one_return40_ten_nine50')]"," ('OneTenLow011High100NextPorts','generic_source','generic_audit','same_one_ten_low011_high100_next_ports'),\n ('SeventeenOneU26OneReturn40NextPorts51','source','audit','same_u26_one_return40_next_ports51')]")]
after=before
for name,a,b in operations:
    check(name+'-unique-forward',after.count(a)==1)
    after=after.replace(a,b)
put('verify_six_stages.py',after)
inverse=after
for name,a,b in reversed(operations):
    check(name+'-unique-inverse',inverse.count(b)==1)
    inverse=inverse.replace(b,a)
check('whole-eight-operation-inverse',inverse==before)
put_json('RUNNER_DELTA.json',dict(schema=1,baseline=parent_scope,before_file='reference/PARENT_RUNNER.py',before=pin(root/'reference/PARENT_RUNNER.py'),after_file='verify_six_stages.py',after=pin(root/'verify_six_stages.py'),operations=[dict(name=n,before=a,after=b) for n,a,b in operations],inverse_count=8,native_execution_span_unchanged=True,limits_and_fence_unchanged=True))
limits=receipt['limits']
check('unchanged-limits',limits==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=3))
history=dict(schema=1,status='COMPLETE_HISTORY_THROUGH_CHECKED_TEN_NINE50',prior_consumed_seconds='797.1953806639926',cost_reset=False,previous_history_file='reference/PARENT_PRIOR_ATTEMPT_HISTORY.json',previous_history_binding=pin(root/'reference/PARENT_PRIOR_ATTEMPT_HISTORY.json'),previous_history_scope={**parent_scope,'file':'PRIOR_ATTEMPT_HISTORY.json'},previous_consumed_seconds='725.6816384649926',new_closed_attempt=dict(candidate=parent_scope,readback=parent_descriptor['readback'],session=51592,report_file='reference/PARENT_LEAN_VERIFICATION.json',report_binding=pin(root/'reference/PARENT_LEAN_VERIFICATION.json'),charge_seconds='71.513742199',stage_count=6,all_stages_pass=True),preserved_failed_attempts=[dict(session=86169,report_file='history/FIRST_FAILED_LEAN_VERIFICATION.json',charge_seconds='13.903395412'),dict(session=65496,report_file='history/SECOND_FAILED_LEAN_VERIFICATION.json',charge_seconds='25.018492575')],all_prior_failures_and_successful_supplier_costs_preserved=True,historical_embedded_paths_resolve_in_original_frozen_roots=True,accepted_supplier_reruns=0,new_native_processes=0,P196='UNDECIDED')
for failed in history['preserved_failed_attempts']:
    record=json.loads((root/failed['report_file']).read_text())
    check('preserved-failure-'+str(failed['session']),record['status']=='FAILED' and record['current_charge_seconds']==failed['charge_seconds'] and len(record['stages'])==1 and record['generated_objects']=={})
check('full-history-arithmetic',Decimal(history['previous_consumed_seconds'])+sum(Decimal(s['seconds']) for s in receipt['stages'])==Decimal(history['prior_consumed_seconds']))
put_json('PRIOR_ATTEMPT_HISTORY.json',history)
put_json('DISABLED_AUTHORITY.json',dict(schema=1,native_enabled=False,agent=468,expected_execution_fence=4,taskId='p196-f86-u26-one-sevenrows49-column50-continuation',source_commit=source_scope['commit'],proposed_new_processes=6,limits=limits,prior_consumed_seconds=history['prior_consumed_seconds'],current_root_control_review=None,current_root_authority=None,fresh_claim_snapshot_required_before_activation=True,P196='UNDECIDED'))
put_json('CURRENT_DEPENDENCY_RESOLUTION.json',dict(schema=1,current_source=source_scope,current_source_readback=source_descriptor['readback'],current_source_review=peer_scope,current_source_review_readback=peer_descriptor['readback'],current_genuine_review_file='source_review/INDEPENDENT_SOURCE_REVIEW.json',source_review_status='PASS_UNCOMPILED',checked_parent=parent_scope,checked_parent_readback=parent_descriptor['readback'],supplier_objects=97,receipt_origins=100,runtime_entries=1476,previous95_rows_preserved_except_overlay_path=True,new_checked_result_modules=[x['module'] for x in new['objects'][95:]],source_imports=new['component_imports'],whole_parent_conclusion_retained=True,late_guards_retained=True,current_control_review_pending=True,current_native_authority=None,following_future_ports_source={'commit':'1e9d1faba728a979a66094a78b37324ae7a0cd68','readback':'260f8d9c8cc09ad8d9b7c2b2a3d3b138d3fb0c0b','included_in_this_execution':False,'status':'SOURCE_ONLY_IMMEDIATE_PARENT_PENDING'},historical_preparation_strings_preserved_in_their_frozen_phases=True,P196='UNDECIDED'))
for n in ['ACTIVATION_CONSUMED.json','LEAN_VERIFICATION.json','PRELAUNCH_AUTHORITY.json','PRELAUNCH_PUBLICATION.json']:
    check('no-current-'+n,not (root/n).exists())
check('no-current-target-objects',all(not (root/'objects'/(n+'.olean')).exists() for n in new['component_order']))
scope=dict(schema=1,status='DISABLED_FIRST_NEXT_PORTS51_SIX_STAGE_PREPARATION',source=source_scope,source_readback=source_descriptor['readback'],source_review=peer_scope,source_review_readback=peer_descriptor['readback'],checked_parent=parent_scope,checked_parent_readback=parent_descriptor['readback'],runner=pin(root/'verify_six_stages.py'),inputs=pin(root/'INPUT_BINDINGS.json'),source_files=4,physical_accepted_objects=97,receipt_origin_rows=100,runtime_map_entries=1476,runner_inverse_groups=8,component_order=new['component_order'],proposed_new_stages=6,limits=limits,proposed_fence=4,current_authority=None,current_control_review=None,new_native_processes=0,old_author_suite_reruns=0,accepted_parent_replays=0,prior_consumed_seconds='797.1953806639926',cost_reset=False,P196='UNDECIDED')
put_json('PREPARATION_SCOPE.json',scope)
report=dict(schema=1,status='PASS_CURRENT_DISABLED_NEXT_PORTS51_PREPARATION',passed=len(checks),failed=0,checks=checks,physical_objects=97,receipt_origins=100,runtime_entries=1476,source_files=4,runner_inverse_groups=8,native_processes=0,historical_author_suites_rerun=0,accepted_parent_replays=0,prior_consumed_seconds='797.1953806639926')
put_json('PREPARATION_DATA_REPORT.json',report)
put_json('EXACT_REUSE_BINDINGS.json',dict(schema=1,entries=aliases,local_materialization_is_complete=True,qualified_external_descriptors=[x['path'] for x in aliases if 'external_descriptor_for' in x['original_scope']]))
paths=[p for p in root.rglob('*') if p.is_file() and 'objects' not in p.relative_to(root).parts]
manifest=dict(schema=1,scope='DISABLED_PREPARATION_EXCLUDING_MANIFEST_SELF',files=[dict(path=p.relative_to(root).as_posix(),**pin(p)) for p in sorted(paths)],native_processes=0)
put_json('PREPARATION_PACKET_MANIFEST.json',manifest)
packet.mkdir()
for p in [*paths,root/'PREPARATION_PACKET_MANIFEST.json']:
    relative=p.relative_to(root);target=packet/relative;target.parent.mkdir(parents=True,exist_ok=True);os.link(p,target)
print(json.dumps(dict(status=report['status'],checks=report['passed'],files=len(paths)+1,runner=scope['runner'],inputs=scope['inputs'],objects=97,receipt_origins=100,runtime=1476,prior_consumed_seconds=scope['prior_consumed_seconds'],local_root=str(root),native_processes=0)))
