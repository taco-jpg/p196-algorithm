from pathlib import Path
from decimal import Decimal
import hashlib,json,os,stat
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
for n,p in spec['raw_pins'].items():check('Exact frozen body '+n,pin(root/n)==p)
i=read('INPUT_BINDINGS.json');h=read('PRIOR_ATTEMPT_HISTORY.json');a=read('PRELAUNCH_AUTHORITY.json');rest=read('RESTORATION_READBACK.json')
check('Current inverse and actual evidence',all(spec[k] for k in ['runner_whole_inverse_exact','input_whole_inverse_exact','executed_baseline_binding_exact','actual_previous_two_reports_exact','genuine_source_peer_exact']))
check('Exact current counts',len(i['objects'])==70 and len(i['runtime_and_standard'])==1476 and len(i['sources'])==2)
for row in i['objects']:check('Object '+row['module'],pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
for row in i['runtime_and_standard']:check('Runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
for k,row in i['sources'].items():check('Source '+k,pin(row['path'])==row['binding'] and (Path(row['path']).stat().st_mode&0o777)==row['permissions'])
reused=i['reused_compiled_object'];p=Path(reused['path'])
check('Same saved object',stat.S_ISREG(p.lstat().st_mode) and pin(p)==reused['binding'] and reused['binding']['sha256']==spec['unaccepted_object_sha256'] and (p.stat().st_mode&0o777)==420)
for row in i['saved_stage_evidence']:check('Saved original stage '+row['path'],stat.S_ISREG(Path(row['path']).lstat().st_mode) and pin(row['path'])==row['binding'])
check('Original saved report',pin(root/'reference/FAILED_LEAN_VERIFICATION.json')==i['saved_report_binding'])
for key in ['latest_audit_failure_report','previous_direct_audit_report','genuine_audit_source_review']:
 row=i[key];check('Saved current evidence '+key,stat.S_ISREG(Path(row['path']).lstat().st_mode) and pin(row['path'])==row['binding'])
check('Frozen controls disabled',a['native_enabled'] is False and a['root_review_complete'] is False and rest['native_enabled'] is False)
check('Same Root468 f2',a['agent']==468 and a['fence']==2 and a['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native')
check('One audit only',a['new_processes_allowed']==1 and a['source_compile_processes_allowed']==0 and a['official_replay_processes_allowed']==0)
check('Exact limits',a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2})
check('History total',h['prior_consumed_seconds']=='237.226625980' and h['cost_reset'] is False)
check('All costs retained',sum((Decimal(h[k]) for k in ['original_failed_compile_seconds','compiled_replayed_then_first_audit_timeout_seconds','direct_audit_timeout_seconds','marker_timeout_seconds']),Decimal(0))==Decimal(h['prior_consumed_seconds']))
check('Separate parent unchanged',h['parent_high_boundary_seconds_separate']=='155.096689046')
check('No prior activation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('CPU2 available',2 in os.sched_getaffinity(0))
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'checks':checks,'objects':70,'runtime_entries':1476,'sources':2,'saved_object_unchanged':True,'native_runs':0,'prior_component_seconds':'237.226625980','separate_parent_seconds':'155.096689046','P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'native_runs':0}))
