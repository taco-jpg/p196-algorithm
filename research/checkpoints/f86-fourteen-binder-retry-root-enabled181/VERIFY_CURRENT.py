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
for edit in reversed(delta['edits']):
    check('Unique runner inverse '+edit['label'], inverse.count(edit['after'])==1)
    inverse=inverse.replace(edit['after'],edit['before'])
check('Ten inverse groups recover entire executed runner',len(delta['edits'])==10 and inverse==baseline)
i=read('INPUT_BINDINGS.json'); b=read('baseline/INPUT_BINDINGS.json')
expected_keys=set(b)
for e in read('INPUT_EXACT_DELTA.json')['groups']:
    if e['after_present']:expected_keys.add(e['key'])
    else:expected_keys.discard(e['key'])
check('Input key sets match exact declared delta',set(i)==expected_keys)
changed={e['key'] for e in read('INPUT_EXACT_DELTA.json')['groups']}
for k in i:
    if k not in changed: check('Unchanged input field '+k,i[k]==b[k])
check('All125 accepted input rows unchanged',len(i['objects'])==125 and i['objects']==b['objects'])
parent=read('reference/CheckedMatchedExit/LEAN_VERIFICATION.json')
check('Parent six-stage result successful',parent['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and len(parent['stages'])==6)
check('Parent cumulative charge exact',parent['all_column50_seconds']=='1284.9387259939926')
check('Runtime rows unchanged as exact Python integers',i['runtime_and_standard']==b['runtime_and_standard'] and len(i['runtime_and_standard'])==1476)
check('Four reviewed source rows exact',i['sources']==spec['expected_sources'] and len(i['sources'])==4)
check('Current source identity',i['source_commit']=='28fbeb409e4977fa9ee91ffd2f66a0f1fbc12bf0')
check('Current overlay and inherited search paths',i['search_path']==dict(b['search_path'],LEAN_PATH=str(root/'objects')+':'+b['search_path']['LEAN_PATH']))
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
authority=read('PRELAUNCH_AUTHORITY.json');history=read('PRIOR_ATTEMPT_HISTORY.json');failed=read('reference/FailedFirstAttempt/LEAN_VERIFICATION.json')
check('Frozen authority disabled',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
check('Existing Root468 fence5',authority['agent']==468 and authority['fence']==5 and authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
check('Exact inherited limits',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
check('History preserved',history['prior_consumed_seconds']=='1313.9144862089926' and history['cost_reset'] is False and history['separate_phase_b_seconds']=='191.541972642')
check('History addition exact',Decimal(failed['prior_consumed_seconds'])+Decimal(failed['current_charge_seconds'])==Decimal(history['prior_consumed_seconds']))
check('No prior activation',(not (root/'ACTIVATION_CONSUMED.json').exists()) and (not (root/'LEAN_VERIFICATION.json').exists()))
check('No preexisting target object',all(not (root/'objects'/(m+'.olean')).exists() for m in i['component_order']))
check('CPU3 available',3 in os.sched_getaffinity(0))
check('Whole source review and actual parent exact',spec['source_review_exact'] and spec['parent_report_exact'])
check('Prior history complete',history['prior_preparation_history']==read('baseline/PRIOR_ATTEMPT_HISTORY.json'))
check('Whole native stage engine unchanged',runner.split('current_charge=Decimal(0)',1)[1]==baseline.split('current_charge=Decimal(0)',1)[1])
for cur,delt,old in [('INPUT_BINDINGS.json','INPUT_EXACT_DELTA.json','baseline/INPUT_BINDINGS.json'),('PRIOR_ATTEMPT_HISTORY.json','HISTORY_EXACT_DELTA.json','baseline/PRIOR_ATTEMPT_HISTORY.json')]:
    inverse=dict(read(cur))
    for e in reversed(read(delt)['groups']):
        check('Exact delta '+cur+' '+e['key'],(e['key'] in inverse)==e['after_present'] and (not e['after_present'] or inverse[e['key']]==e['after']))
        if e['before_present']:inverse[e['key']]=e['before']
        else:inverse.pop(e['key'],None)
    check('Whole inverse '+cur,inverse==read(old))
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','reviewer':468,'approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'source_commit':i['source_commit'],'source_review':'e425e975d948d682e4091ec9714bb95f3b65fe0c','source_review_readback':'30f6e77f2198618f10deefc9e5a24d83f1ca14b4','checks':checks,'checked_objects':125,'runtime_entries':1476,'source_files':4,'runner_inverse_groups':10,'source_review_byte_exact':spec['source_exact'],'native_runs':0,'prior_column_seconds':history['prior_consumed_seconds'],'separate_phase_b_seconds':history['separate_phase_b_seconds'],'native_authority':False,'P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'objects':125,'runtime':1476,'sources':4,'native_runs':0}))
