from pathlib import Path
from decimal import Decimal
import hashlib,json,os
out=Path(__file__).resolve().parent
spec=json.loads((out/'CONTROL_SPEC.json').read_text());root=Path(spec['packet']['local_directory'])
def pin(p):
 p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for z in iter(lambda:f.read(1048576),b''):s.update(z);g.update(z)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def read(n):return json.loads((root/n).read_text())
checks=[]
def check(n,v):
 checks.append({'name':n,'pass':bool(v)})
 assert v,n
for n,p in spec['raw_pins'].items():check('Frozen body '+n,pin(root/n)==p)
for k in ['runner_inverse','executed_baseline_exact','marker_reconstruction','canonical_source_and_audit_exact','current_failure_exact','source_peer_exact']:check(k,spec[k])
i=read('INPUT_BINDINGS.json');base=read('reference/BASELINE_CANONICAL_INPUT_BINDINGS.json');inverse=dict(i)
for e in reversed(read('INPUT_MAP_EXACT_DELTA.json')['operations']):
 check('Input delta '+e['key'],(e['key'] in inverse)==e['after_present'] and (not e['after_present'] or inverse[e['key']]==e['after']))
 if e['before_present']:inverse[e['key']]=e['before']
 else:inverse.pop(e['key'],None)
check('Whole input inverse including exact integers',inverse==base)
check('Accepted rows unchanged',i['objects']==base['objects'] and len(i['objects'])==65)
check('Runtime rows unchanged',i['runtime_and_standard']==base['runtime_and_standard'] and len(i['runtime_and_standard'])==1476)
h=read('PRIOR_ATTEMPT_HISTORY.json');inverse=dict(h)
for e in reversed(read('HISTORY_EXACT_DELTA.json')['operations']):
 check('History delta '+e['key'],(e['key'] in inverse)==e['after_present'] and (not e['after_present'] or inverse[e['key']]==e['after']))
 if e['before_present']:inverse[e['key']]=e['before']
 else:inverse.pop(e['key'],None)
check('Whole prior history retained',inverse==read('reference/BASELINE_CANONICAL_HISTORY.json'))
for row in i['objects']:check('Object '+row['module'],pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
for row in i['runtime_and_standard']:check('Runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
for k,row in i['sources'].items():check('Source '+k,pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
a=read('PRELAUNCH_AUTHORITY.json');p=read('MARKER_PLAN.json')
check('Disabled authority',a['native_enabled'] is False and a['root_review_complete'] is False and a['new_processes_allowed']==0)
check('Same task fence',a['agent']==468 and a['fence']==2 and a['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports')
check('Exact limits',a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0})
check('One diagnostic without admission',a['diagnostic_only'] is True and a['diagnostic_object_admission'] is False and a['intended_maximum_stages']==1 and a['accepted_parent_reruns_allowed']==0 and a['downstream_launches_allowed']==0)
check('Retained lower bound',h['prior_full_history_lower_bound_seconds']=='1053.01450500799588')
check('Retained native history',h['prior_comparable_native_seconds']=='744.72783280999588')
old=read('reference/CLOSED_TIMEOUT_REPORT.json')
check('Exact latest cost addition',Decimal(old['prior_full_history_lower_bound_seconds'])+Decimal(old['current_full_wrapper_seconds'])==Decimal(h['prior_full_history_lower_bound_seconds']))
check('No prior activation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('No old progress',not (root/'source'/p['marker_file']).exists())
check('No diagnostic object',not (root/'objects'/'LowerLongExitAncestorFilter.olean').exists())
check('CPU0 available',0 in os.sched_getaffinity(0))
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'checks':checks,'objects':65,'runtime_entries':1476,'sources':3,'runner_inverse_groups':11,'markers':30,'native_runs':0,'prior_full_history_lower_bound_seconds':'1053.01450500799588','prior_comparable_native_seconds':'744.72783280999588','earliest_overhead':'UNKNOWN','native_authority':False,'P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'native_runs':0}))
