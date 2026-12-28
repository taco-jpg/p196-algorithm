from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,stat,time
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
runner=(root/'verify_three_stages.py').read_text();baseline=(root/'baseline/verify_three_stages.py').read_text();ast.parse(runner)
for deltafile,beforefile,count in [('RUNNER_EXACT_DELTA.json','baseline/verify_three_stages.py',4),('SERIALIZED_LEDGER_RUNNER_DELTA.json','history/PRE_SERIALIZATION_RUNNER.py',2)]:
 inverse=runner;ops=read(deltafile)['operations']
 for j,e in enumerate(reversed(ops)):
  check('Runner inverse '+deltafile+' '+str(j),inverse.count(e['after'])==e['count'])
  inverse=inverse.replace(e['after'],e['before'])
 check('Whole runner inverse '+deltafile,len(ops)==count and inverse==(root/beforefile).read_text())
check('Complete engine unchanged',runner.split('current_charge=Decimal(0)',1)[1]==baseline.split('current_charge=Decimal(0)',1)[1])
i=read('INPUT_BINDINGS.json');b=read('baseline/INPUT_BINDINGS.json');inverse=copy.deepcopy(i)
for j,e in enumerate(reversed(read('INPUT_EXACT_DELTA.json')['operations'])):
 target=inverse
 for k in e['path'][:-1]:target=target[k]
 key=e['path'][-1]
 check('Input inverse '+str(j),target[key]==e['after'])
 target[key]=e['before']
check('Whole25 input inverse with exact integers',inverse==b and len(read('INPUT_EXACT_DELTA.json')['operations'])==25)
check('1476 runtime rows unchanged',len(i['runtime_and_standard'])==1476 and i['runtime_and_standard']==b['runtime_and_standard'])
check('One accepted Foundation',len(i['objects'])==1 and i['objects'][0]['module']=='P196.Foundations.LychrelDigitSums' and i['objects'][0]['binding']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4')
for row in i['objects']:check('Object '+row['module'],pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for row in i['runtime_and_standard']:check('Runtime '+row['path'],pin(row['path'])=={k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and Path(row['path']).stat().st_mode&0o777==row['permissions'])
for k,row in i['sources'].items():check('Source '+k,pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
check('Exactly source and audit',set(i['sources'])=={'source','audit'})
for k in ['source_peer_exact','source_exact','audit_exact','latest_raw_exact','baseline_inputs_exact']:check('Root independent identity '+k,spec[k])
custody=read('INPUT_CUSTODY.json');row=i['objects'][0]
check('Original accepted Foundation identity',custody['current_record']==row and custody['original_record'] in b['objects'] and row['binding']==custody['original_record']['binding'])
check('Physical owned Foundation hardlink',os.path.samefile(row['path'],custody['original_record']['path']))
resolved=next((Path(p)/'P196/Foundations/LychrelDigitSums.olean' for p in i['search_path']['LEAN_PATH'].split(':') if (Path(p)/'P196/Foundations/LychrelDigitSums.olean').exists()),None)
check('Foundation first import resolution',resolved==Path(row['path']))

h=read('PRIOR_ATTEMPT_HISTORY.json');latest=read('reference/ClosedActual85318/LEAN_VERIFICATION.json');a=read('PRELAUNCH_AUTHORITY.json')
check('Entire previous history retained',h['previous_column_history']==read('baseline/PRIOR_ATTEMPT_HISTORY.json'))
check('Latest closed exact charged result',latest['status']=='FAILED' and len(latest['stages'])==1 and latest['stages'][0]['timed_out'] is True and latest['stages'][0]['object'] is None)
check('Current1509 serialized column',h['prior_consumed_seconds']==latest['all_column50_seconds']=='1509.3516461689926' and Decimal(latest['prior_consumed_seconds'])+Decimal(latest['current_charge_seconds'])==Decimal(h['prior_consumed_seconds']))
check('No ledger reset or combination',h['cost_reset'] is False and h['ledgers_not_silently_combined'] is True and h['separate_phase_b_seconds']=='191.541972642' and h['lower_history_included'] is False and h['original153_history_included'] is False)
check('No old or accepted stage repeat',h['new_component_prior_seconds']=='0' and h['accepted_parent_replays']==0)
pre=read('history/PRE_SERIALIZATION_HISTORY.json');changed=read('SERIALIZED_LEDGER_EXACT_DELTA.json')['history_fields_changed']
check('Only declared serialized history fields changed',{k:v for k,v in h.items() if k not in changed}=={k:v for k,v in pre.items() if k not in changed})
check('Frozen authority disabled',a['native_enabled'] is False and a['new_processes_allowed']==0 and a['root_review_complete'] is False and a['fence']==6)
t=spec['task']
check('Fresh current same-task f6',t['taskId']==a['task']['taskId'] and t['agentNumber']==468 and t['fence']==6 and t['expiresAt']>time.time_ns()//1000000)
check('Exact retained limits',a['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3} and 3 in os.sched_getaffinity(0))
peer=read('SOURCE_REVIEW.json')
check('Current genuine peer and source',peer['candidate']['commit']==i['source_commit']=='a614020f259c6de2f2fc9740f4ddca77d26cf3ef' and peer['readback']['commit']==i['source_readback'] and peer['data']['passed']==87 and peer['data']['failed']==0)
check('24 args no new premise',peer['public_interface']['current_arity']==24 and peer['public_interface']['replacement_premises']==0)
check('Exact reviewed source/audit pins',peer['source']==i['sources']['source']['binding'] and peer['audit']==i['sources']['audit']['binding'])
check('Sole new component',i['component_order']==['ThreeTwelveCarryBalanceReturn'] and "component_specs=[['ThreeTwelveCarryBalanceReturn','source','audit',['same_three_twelve_low011_high000_return'],['literal_same_three_twelve_low011_high000_return']]]" in runner)
check('No previous activation or target',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'objects/ThreeTwelveCarryBalanceReturn.olean').exists())
report={'schema':1,'status':'PASS_ROOT_CURRENT_CONTROL_REVIEW','reviewer':468,'approved_preparation_commit':spec['packet']['candidate']['commit'],'approved_preparation_readback':spec['packet']['readback']['commit'],'source_commit':i['source_commit'],'source_peer':'495920b2375fe6274493fdd2c453bfa91de48210','checks':checks,'objects':1,'runtime_entries':1476,'source_files':2,'current_fence':6,'runner_inverse_groups':4,'serialized_runner_inverse_groups':2,'input_inverse_groups':25,'column_ledger_serialization_review_complete':True,'prior_column_seconds':h['prior_consumed_seconds'],'separate_phase_b_seconds':h['separate_phase_b_seconds'],'native_runs':0,'accepted_stage_repeats':0,'native_authority':False,'P196':'UNDECIDED'}
(out/'ROOT_CURRENT_CONTROL_REVIEW.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'status':report['status'],'checks':len(checks),'objects':1,'runtime':1476,'sources':2,'native_runs':0}))
