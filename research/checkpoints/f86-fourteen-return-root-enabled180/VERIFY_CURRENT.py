from pathlib import Path
from decimal import Decimal
import hashlib, json, os

out = Path(__file__).resolve().parent
spec = json.loads((out/'CONTROL_SPEC.json').read_text())
root = Path(spec['packet']['local_directory'])
def pin(path):
    p=Path(path); raw=p.read_bytes()
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),'mode':'100644'}
def read(name): return json.loads((root/name).read_text())
checks=[]
def check(name, condition):
    checks.append({'name':name,'pass':bool(condition)})
    assert condition, name
for name, binding in spec['raw_pins'].items(): check('Exact frozen body '+name, pin(root/name)==binding)
runner=(root/'verify_six_stages.py').read_text(); baseline=(root/'baseline/verify_six_stages.py').read_text()
delta=read('RUNNER_EXACT_DELTA.json'); inverse=runner
for edit in reversed(delta['groups']):
    check('Unique runner inverse '+edit['id'], inverse.count(edit['after'])==1)
    inverse=inverse.replace(edit['after'],edit['before'])
check('Nine inverse groups recover entire executed runner',len(delta['groups'])==9 and inverse==baseline)
i=read('INPUT_BINDINGS.json'); b=read('baseline/INPUT_BINDINGS.json')
check('Input key sets exact',i.keys()==b.keys())
changed={'source_commit','source_readback','source_root','module','component_order','sources','objects','explicit_imports','explicit_project_imports','component_imports','search_path'}
for k in i:
    if k not in changed: check('Unchanged input field '+k,i[k]==b[k])
check('Exactly123 inherited plus2 checked objects',len(b['objects'])==123 and len(i['objects'])==125)
for old,new in zip(b['objects'],i['objects'][:123]):
    expected=dict(old);expected['path']=str(root/'objects'/Path(old['path']).relative_to('/workspace/scratch/audit-phase-b-matched-exit-first-native178-0001/objects'))
    check('Inherited whole object row exact '+old['module'],new==expected)
parent=read('reference/CheckedMatchedExit/LEAN_VERIFICATION.json')
check('Parent six-stage result successful',parent['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(parent['stages'])==6)
check('Parent cumulative charge exact',parent['all_column50_seconds']=='1284.9387259939926')
for row in i['objects'][123:]:
    check('New checked-parent object '+row['module'],row['binding']==parent['generated_objects'][row['module']])
check('Runtime rows unchanged as exact Python integers',i['runtime_and_standard']==b['runtime_and_standard'] and len(i['runtime_and_standard'])==1476)
check('Four reviewed source rows exact',i['sources']==spec['expected_sources'] and len(i['sources'])==4)
check('Current source identity',i['source_commit']=='bf170ac8027b01c8e12a0fa8fedab6004e9762d8')
check('Dependency search path exact adaptation',i['search_path']=={k:v.replace('/workspace/scratch/audit-phase-b-matched-exit-first-native178-0001',str(root)) for k,v in b['search_path'].items()})
for row in i['objects']:
    check('Physical object '+row['module'],pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
for row in i['runtime_and_standard']:
    check('Physical runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
for key,row in i['sources'].items():
    check('Physical source '+key,pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
    imports=[line.removeprefix('import ').strip() for line in Path(row['path']).read_text().splitlines() if line.startswith('import ')]
    check('Exact imports '+key,imports==i['component_imports'][row['relative_path']])
available={row['module'] for row in i['objects']}|set(i['component_order'])
check('All current imports resolved',all(m in available for imports in i['component_imports'].values() for m in imports))
authority=read('PRELAUNCH_AUTHORITY.json');history=read('PRIOR_ATTEMPT_HISTORY.json')
check('Frozen authority disabled',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
check('Existing Root468 fence5',authority['agent']==468 and authority['fence']==5 and authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
check('Exact inherited limits',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
check('History preserved',history['prior_consumed_seconds']=='1284.9387259939926' and history['cost_reset'] is False and history['separate_phase_b_seconds']=='191.541972642')
check('History addition exact',Decimal(parent['prior_consumed_seconds'])+Decimal(parent['current_charge_seconds'])==Decimal(history['prior_consumed_seconds']))
check('No prior activation',(not (root/'ACTIVATION_CONSUMED.json').exists()) and (not (root/'LEAN_VERIFICATION.json').exists()))
check('No preexisting target object',all(not (root/'objects'/(m+'.olean')).exists() for m in i['component_order']))
check('CPU3 available',3 in os.sched_getaffinity(0))
check('Whole source review and actual parent exact',spec['source_review_exact'] and spec['parent_report_exact'])
check('Prior history complete',history['previous_history']==read('baseline/PRIOR_ATTEMPT_HISTORY.json'))
check('Whole native stage engine unchanged',runner.split('current_charge=Decimal(0)',1)[1]==baseline.split('current_charge=Decimal(0)',1)[1])
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','reviewer':468,'approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'source_commit':i['source_commit'],'source_review':'c5028a4238d253656af8d94cf3deb8d5bc19e493','source_review_readback':'b8ed1b5e546b8ff521738e5d3b8f379c4dd76a49','checks':checks,'checked_objects':125,'runtime_entries':1476,'source_files':4,'runner_inverse_groups':9,'source_review_byte_exact':spec['source_exact'],'native_runs':0,'prior_column_seconds':history['prior_consumed_seconds'],'separate_phase_b_seconds':history['separate_phase_b_seconds'],'native_authority':False,'P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'objects':125,'runtime':1476,'sources':4,'native_runs':0}))
