from pathlib import Path
from decimal import Decimal
import hashlib,json,os,stat
out=Path(__file__).resolve().parent
spec=json.loads((out/'CONTROL_SPEC.json').read_text());root=Path(spec['packet']['local_directory']);checks=[]
def check(n,v):
 checks.append({'name':n,'pass':bool(v)})
 assert v,n
def pin(p):
 p=Path(p);assert stat.S_ISREG(p.lstat().st_mode) and not p.is_symlink()
 n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
 with p.open('rb') as f:
  for z in iter(lambda:f.read(1048576),b''):s.update(z);g.update(z)
 return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def read(n):return json.loads((root/n).read_text())
for n,p in spec['raw_pins'].items():check('Frozen '+n,pin(root/n)==p)
for k,v in spec['independent_checks'].items():check(k,v)
i=read('INPUT_BINDINGS.json');base=read('baseline/INPUT_BINDINGS.json')
for filename,delta,baseline in [('INPUT_BINDINGS.json','INPUT_MAP_EXACT_DELTA.json','baseline/INPUT_BINDINGS.json'),('PRIOR_ATTEMPT_HISTORY.json','HISTORY_EXACT_DELTA.json','baseline/PRIOR_ATTEMPT_HISTORY.json')]:
 inverse=dict(read(filename))
 for e in reversed(read(delta)['groups']):
  check('Delta '+filename+' '+e['key'],(e['key'] in inverse)==e['after_present'] and (not e['after_present'] or inverse[e['key']]==e['after']))
  if e['before_present']:inverse[e['key']]=e['before']
  else:inverse.pop(e['key'],None)
 check('Whole exact integer inverse '+filename,inverse==read(baseline))
check('Unchanged accepted input records',i['objects']==base['objects'] and len(i['objects'])==65)
check('Unchanged runtime records',i['runtime_and_standard']==base['runtime_and_standard'] and len(i['runtime_and_standard'])==1476)
check('Canonical source count',len(i['sources'])==2)
for row in i['objects']:check('Object '+row['module'],pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for row in i['runtime_and_standard']:check('Runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for k,row in i['sources'].items():check('Source '+k,pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
h=read('PRIOR_ATTEMPT_HISTORY.json');a=read('PRELAUNCH_AUTHORITY.json');failed=read('reference/ChangedSourceTimeout/LEAN_VERIFICATION.json');diag=read('reference/CompleteDiagnostic/LEAN_VERIFICATION.json');exact=read('reference/CompleteDiagnostic/EXACT_RESULT_CHECK.json')
check('Complete diagnostic exact marker timestamp',str(diag['last_marker']['mtime_ns'])==exact['marker_mtime_ns']=='1798491726133356132' and int(exact['launch_unix_ns'])<=diag['last_marker']['mtime_ns']<=int(exact['end_unix_ns']))
check('Complete diagnostic not admitted',diag['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' and diag['diagnostic_object_acceptance'] is False and diag['last_marker']['index']==29 and len(diag['stages'][0]['query_reports'])==4)
check('Marked object excluded',i['diagnostic_object_used'] is False and spec['diagnostic_object_sha256'] not in {x['binding']['sha256'] for x in i['objects']})
check('Both cost additions retained',Decimal(failed['prior_full_history_lower_bound_seconds'])+Decimal(failed['current_full_wrapper_seconds'])==Decimal(diag['prior_full_history_lower_bound_seconds']) and Decimal(diag['prior_full_history_lower_bound_seconds'])+Decimal(diag['current_full_wrapper_seconds'])==Decimal(h['prior_full_history_lower_bound_seconds']))
check('Native history retained',Decimal(diag['history']['prior_comparable_native_seconds'])+Decimal(diag['current_comparable_native_seconds'])==Decimal(h['prior_comparable_native_seconds']))
check('Exact history lower bounds',h['prior_full_history_lower_bound_seconds']=='1128.01726462599588' and h['prior_comparable_native_seconds']=='800.82376275799588' and h['cost_reset'] is False)
check('Frozen disabled',a['native_enabled'] is False and a['root_review_complete'] is False and a['new_processes_allowed']==0)
check('Same task fence',a['agent']==468 and a['fence']==2 and a['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports')
check('Exact limits',a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0})
check('Three canonical stages only',a['diagnostic_only'] is False and a['diagnostic_object_used'] is False and a['intended_maximum_stages']==3 and a['accepted_parent_reruns_allowed']==0 and a['downstream_launches_allowed']==0)
check('Fresh output directory',not any((root/'objects').iterdir()))
check('No prior activation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('CPU0 available',0 in os.sched_getaffinity(0))
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'checks':checks,'objects':65,'runtime_entries':1476,'sources':2,'runner_inverse_groups':10,'input_inverse_groups':4,'history_inverse_groups':7,'native_runs':0,'prior_full_history_lower_bound_seconds':'1128.01726462599588','prior_comparable_native_seconds':'800.82376275799588','earliest_overhead':'UNKNOWN','diagnostic_object_used':False,'native_authority':False,'P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'native_runs':0}))
