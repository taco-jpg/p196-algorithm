from pathlib import Path
from decimal import Decimal
import ast,hashlib,json,os,stat,time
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
runner=(root/'verify_three_stages.py').read_text();baseline=(root/'baseline/verify_six_stages.py').read_text();inverse=runner;edits=read('RUNNER_EXACT_DELTA.json')['edits']
for e in reversed(edits):
 check('Runner inverse '+e['id'],inverse.count(e['after'])==1)
 inverse=inverse.replace(e['after'],e['before'],1)
check('Sixteen groups recover entire previous runner',len(edits)==16 and inverse==baseline)
check('Entire stage engine unchanged',runner.split('current_charge=Decimal(0)',1)[1]==baseline.split('current_charge=Decimal(0)',1)[1])
current=spec['current_runner'];ast.parse(current);inverse=current
for e in reversed(spec['delta']['edits']):
 check('Custody inverse '+e['after'],inverse.count(e['after'])==1)
 inverse=inverse.replace(e['after'],e['before'],1)
check('Only two custody comparisons changed',inverse==runner and len(spec['delta']['edits'])==2)
for filename,deltafile,basefile in [('INPUT_BINDINGS.json','INPUT_EXACT_DELTA.json','baseline/INPUT_BINDINGS.json'),('PRIOR_ATTEMPT_HISTORY.json','HISTORY_EXACT_DELTA.json','baseline/PRIOR_ATTEMPT_HISTORY.json')]:
 inverse=dict(read(filename));delta=read(deltafile)
 if filename=='INPUT_BINDINGS.json':
  append=delta['object_append']
  check('Sole exact generic append',len(inverse['objects'])==126 and inverse['objects'][-1]==append['appended'] and inverse['objects'][:-1]==read(basefile)['objects'])
  inverse['objects']=inverse['objects'][:-1]
 for e in reversed(delta['groups']):
  check('Field delta '+filename+' '+e['key'],(e['key'] in inverse)==e['after_present'] and (not e['after_present'] or inverse[e['key']]==e['after']))
  if e['before_present']:inverse[e['key']]=e['before']
  else:inverse.pop(e['key'],None)
 check('Whole integer-preserving inverse '+filename,inverse==read(basefile))
i=read('INPUT_BINDINGS.json');b=read('baseline/INPUT_BINDINGS.json')
check('1476 unchanged runtime rows',len(i['runtime_and_standard'])==1476 and i['runtime_and_standard']==b['runtime_and_standard'])
check('Two exact reviewed sources',set(i['sources'])=={'source','audit'} and all(v['binding']==spec['expected_source_pins'][k] for k,v in i['sources'].items()))
for row in i['objects']:check('Object '+row['module'],pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for row in i['runtime_and_standard']:check('Runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for k,row in i['sources'].items():
 check('Source '+k,pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
 imports=[x.removeprefix('import ').strip() for x in Path(row['path']).read_text().splitlines() if x.startswith('import ')]
 check('Imports '+k,imports==i['component_imports'][row['relative_path']])
paths=i['search_path']['LEAN_PATH'].split(':')
for row in i['objects']:
 relative=row['module'].replace('.','/')+'.olean'
 resolved=next((Path(p)/relative for p in paths if (Path(p)/relative).exists()),None)
 check('First module resolution '+row['module'],resolved is not None and resolved.resolve()==Path(row['path']).resolve())

check('No prior activation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
check('No target objects',not any((root/'objects'/(m+'.olean')).exists() for m in ['EightSeventeenFourteenMatchedReturn','SeventeenOneU26OneFourteenMatchedReturn']))
a=read('PRELAUNCH_AUTHORITY.json');h=read('PRIOR_ATTEMPT_HISTORY.json')
check('Frozen authority disabled',a['native_enabled'] is False and a['new_processes_allowed']==0 and a['root_review_complete'] is False and a['fence']==5)
t=spec['task']
check('Current same-task custody',t['taskId']==a['task']['taskId'] and t['agentNumber']==468 and t['fence']==6 and t['status']=='active' and t['expiresAt']>time.time_ns()//1000000)
check('Exact limits',a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3} and 3 in os.sched_getaffinity(0))
closed=read('reference/ClosedBinderAttempt/LEAN_VERIFICATION.json')
check('Root13958 raw exact',spec['raw13958_exact'])
check('Closed result generic threepass actual failed',closed['status']=='FAILED' and len(closed['stages'])==4 and all(s['returncode']==0 and not s['timed_out'] for s in closed['stages'][:3]) and closed['stages'][3]['returncode']==1 and not closed['stages'][3]['timed_out'])
check('No accepted actual object',closed['stages'][3]['object'] is None and set(closed['generated_objects'])=={'EightSeventeenFourteenMatchedReturn'})
check('Exact accepted generic input',i['objects'][-1]['binding']==closed['generated_objects']['EightSeventeenFourteenMatchedReturn'])
for s in closed['stages'][:3]:
 check('Generic saved log '+s['label'],pin(root/'reference/ClosedBinderAttempt'/s['log'])==s['log_binding'])
 for q in s['query_reports']:check('Prior allowed axioms '+q['name'],set(q['axioms'])<={'propext','Classical.choice','Quot.sound'})
check('History exact decimal total',h['prior_consumed_seconds']==closed['all_column50_seconds']=='1434.1115850089926' and Decimal(closed['prior_consumed_seconds'])+Decimal(closed['current_charge_seconds'])==Decimal(h['prior_consumed_seconds']))
check('Separate histories retained',h['cost_reset'] is False and h['ledgers_not_silently_combined'] is True and h['separate_phase_b_seconds']=='191.541972642' and h['new_component_prior_seconds']=='149.172859015')
check('Current qualification peer exact',spec['source_review_exact'])
peer=read('SOURCE_REVIEW.json');correction=read('SOURCE_CORRECTION.json')
check('Source and peer identity',peer['candidate']['commit']==i['source_commit']=='b18ad3a9ccf7c0708169ab38b389fd5ddeca5689' and peer['readback']['commit']==i['source_readback']=='71eac52ea39f17920ac021bce18df3cdcd1ec63a' and peer['data']['current_failed']==0)
before=(root/'reference/PRIOR_ACTUAL_SOURCE.lean.txt').read_text();after=Path(i['sources']['source']['path']).read_text();edit=peer['edit']
check('One-name qualification exact',before.count(edit['before'])==1 and after.count(edit['after'])==1 and before.replace(edit['before'],edit['after'],1)==after)
check('Actual audit unchanged',i['sources']['audit']['binding']==closed['sources']['audit']['binding'])
check('Sole actual component',i['component_order']==['SeventeenOneU26OneFourteenMatchedReturn'] and "component_specs=[['SeventeenOneU26OneFourteenMatchedReturn','source','audit',['same_u26_one_phase_b_fourteen_return'],['literal_same_u26_one_phase_b_fourteen_return']]]" in current)
check('Exact public interface',peer['public_interface']['arity']==50 and correction['actual_proof_body_unchanged'] and correction['unchanged_actual_audit'])
(out/'verify_three_stages.f6.py').write_text(current)
(out/'FENCE_DELTA.json').write_text(json.dumps(spec['delta'],indent=2)+'\n')
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','reviewer':468,'approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'current_fence':6,'source_commit':i['source_commit'],'source_review':'331fef4702f13658db5415f0285472487e6b68e6','source_review_readback':'5492d8fdbfc6bdda4fc6b0d5fcbd021872b857cc','checks':checks,'objects':126,'runtime_entries':1476,'source_files':2,'runner_inverse_groups':16,'custody_comparison_delta':2,'f6_runner':pin(out/'verify_three_stages.f6.py'),'native_runs':0,'accepted_stage_repeats':0,'prior_column_seconds':h['prior_consumed_seconds'],'separate_phase_b_seconds':h['separate_phase_b_seconds'],'native_authority':False,'P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'objects':126,'runtime':1476,'sources':2,'native_runs':0}))
