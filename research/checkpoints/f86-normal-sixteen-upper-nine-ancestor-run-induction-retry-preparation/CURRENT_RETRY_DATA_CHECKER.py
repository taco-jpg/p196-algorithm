from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,sys
r=Path(sys.argv[1]);checks=[]
def data(n):return json.loads((r/n).read_text())
def text(n):return (r/n).read_text()
def pin(t):
 b=t.encode();return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def need(n,v):checks.append(dict(label=n,passed=bool(v)));assert v,n
c=data('RETRY_CONFIG.json');x=data('INPUT_BINDINGS.json');old=data('reference/FIRST_INPUT_BINDINGS.json')
run=text('verify_three_stages.py');before=text('reference/FIRST_VERIFY_THREE_STAGES.py');d=data('EXACT_RETRY_RUNNER_DELTA.json')
a=data('PRELAUNCH_AUTHORITY.json');h=data('PRIOR_ATTEMPT_HISTORY.json');f=data('reference/FIRST_LEAN_VERIFICATION.json')
q=data('PRELAUNCH_PUBLICATION.json');physical=data('PHYSICAL_INPUT_READBACK.json')
need('exact current runner pin',pin(run)==c['runner']==d['current'])
need('exact executed baseline runner pin',pin(before)==c['baseline_runner']==d['baseline'])
need('four exact groups',len(d['operations'])==4)
forward=before
for op in d['operations']:
 need('forward '+op['label'],forward.count(op['before'])==op['count']);forward=forward.replace(op['before'],op['after'])
need('whole forward exact',forward==run)
inverse=run
for op in reversed(d['operations']):
 need('inverse '+op['label'],inverse.count(op['after'])==op['count']);inverse=inverse.replace(op['after'],op['before'])
need('whole inverse exact',inverse==before)
need('whole native engine and cleanup unchanged',run[run.index('current_charge=Decimal(0)'):]==before[before.index('current_charge=Decimal(0)'):])
need('runner AST parses',isinstance(ast.parse(run),ast.Module))
need('source guard exact',"authority['source_commit']==inputs['source_commit']=='be89b199afde7491d4325e0d3a7fd90d7e174877'" in run)
need('current fence guards',"authority['fence']==2" in run and "authority['task']['fence']==2" in run)
need('precise existing task guard',"authority['task']['taskId']=='p196-f86-normal-sixteen-upper-nine-ancestor-run-native-first'" in run)
need('prior cost guard exact',"assert prior==Decimal('11.44127249')" in run)
need('whole runtime rows unchanged',x['runtime_and_standard']==old['runtime_and_standard'])
need('same1471 standard and five runtime',len(x['runtime_and_standard'])==1476 and sum(z['kind']=='standard' for z in x['runtime_and_standard'])==1471)
need('same66 input modules',len(x['objects'])==len(old['objects'])==66 and [z['module'] for z in x['objects']]==[z['module'] for z in old['objects']])
for i,z in enumerate(old['objects']):
 current=x['objects'][i]
 need('exact prior object '+z['module'],{**current,'path':z['path']}==z and current['path']==str(r/'objects'/(z['module'].replace('.','/')+'.olean')))
restored=copy.deepcopy(x)
for z,previous in zip(restored['objects'],old['objects']):z['path']=previous['path']
for k in ['source_commit','source_readback','sources']:restored[k]=old[k]
restored['search_path']['LEAN_PATH']=old['search_path']['LEAN_PATH']
need('complete input-map inverse',json.dumps(restored,indent=2)+'\n'==text('reference/FIRST_INPUT_BINDINGS.json'))
need('current source and readback',x['source_commit']==c['source_commit']=='be89b199afde7491d4325e0d3a7fd90d7e174877' and x['source_readback']==c['source_readback']=='aa8e1170b6e51892b946b17da7e8775b3da38652')
for kind,suffix in [('source','.lean'),('audit','Audit.lean')]:
 z=x['sources'][kind];s=text('source/'+c['module']+suffix)
 need(kind+' full current pin',pin(s)==c[kind]==z['binding'])
 need(kind+' exact relative launch path',z['relative_path']==c['module']+suffix and z['path']==str(r/'source'/(c['module']+suffix)) and z['permissions']==0o444)
need('sole direct checked ancestor import',x['explicit_imports']==x['explicit_project_imports']==old['explicit_imports']==['NormalSixteenSixRowsAncestorTransition'])
need('new actual native tuple',a['task']==c['current_native_claim'] and a['task']['agentNumber']==468 and a['task']['owner']=='bowen' and a['task']['fence']==2 and a['fence']==2)
need('current source fence3 separately bound',c['current_source_claim']['fence']==3 and c['frozen_source_fence2_is_historical'] is True)
need('exact recovery snapshots',data('CURRENT_CLAIMS.json')['native']==c['current_native_claim'] and data('CURRENT_CLAIMS.json')['source']==c['current_source_claim'])
need('disabled authority',a['native_enabled'] is False and a['root_review_complete'] is False and a['root_review_file'] is None)
need('blocked publication',q['status']=='BLOCKED_PENDING_CURRENT_ROOT_RETRY_APPROVAL' and q['commit'] is None)
need('exact resource limits',a['limits']==c['limits']==dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,stack_bytes=67108864,log_bytes=67108864,cpus=1,cpu=2))
need('single planned three-stage attempt',a['one_attempt_only'] is True and a['stop_on_first_failure'] is True and a['new_processes_allowed']==3)
need('first failed report preserved',pin(text('reference/FIRST_LEAN_VERIFICATION.json'))==c['first_native_report'])
need('first attempt exactly one failed compile',f['status']=='FAILED' and f['native_processes_started']==1 and len(f['stages'])==1 and f['stages'][0]['returncode']==1 and f['stages'][0]['object'] is None and f['stages'][0]['timed_out'] is False)
need('prior cost retained without reset',h['prior_consumed_seconds']==a['prior_consumed_seconds']==f['all_component_seconds']=='11.44127249' and h['cost_reset'] is False and h['prior_current_candidate_attempts']==1)
need('whole prior history retained',h['retained_first_attempt_history']==data('reference/FIRST_PRIOR_ATTEMPT_HISTORY.json'))
need('first actual authority remains historical',data('reference/FIRST_PRELAUNCH_AUTHORITY.json')['fence']==1 and data('reference/FIRST_ACTIVATION_CONSUMED.json')['prelaunch']=='690982d31ec43e58d4eef817e7198a14cad7f031')
need('exact observed API error retained',text('reference/FIRST_COMPILE.log').startswith("NormalSixteenUpperNineAncestorRun.lean:338:22: error: unknown constant 'Nat.strong_induction_on'"))
need('source repair exact one block',data('reference/EXACT_SOURCE_DELTA.json')['operation']==dict(before="    induction n using Nat.strong_induction_on with\n    | h n ih =>",after="    induction n using Nat.strongRecOn with\n    | ind n ih =>",count=1))
need('corrected source current unavailable token absent',"Nat.strong_induction_on" not in text('source/'+c['module']+'.lean'))
need('same four public arities',[z['arity'] for z in data('reference/SOURCE_PUBLIC_INTERFACES.json')['generic_interfaces']]+[len(data('reference/SOURCE_PUBLIC_INTERFACES.json')['actual51_arguments'])]==[29,30,30,51])
need('current source readback complete',data('reference/SOURCE_SOURCE_READBACK.json')['whole16'] is True)
need('physical66 and runtime checks complete',physical['object_count']==66 and physical['standard_count']==1471 and physical['runtime_count']==5 and physical['all1476_fingerprints_and_permissions_verified'] is True)
need('input hardlink permissions unchanged',physical['prior_object_permissions_unchanged'] is True and all(z['same_inode'] for z in physical['objects']))
ledger=data('ZERO_CURRENT_NATIVE_LEDGER.json')
need('no new native or provider call',ledger['current_native_processes_started']==ledger['provider_calls']==ledger['accepted_parent_reruns']==0)
need('no new actual object',ledger['current_object'] is None and ledger['current_stages']==[] and not (r/'objects'/(c['module']+'.olean')).exists())
need('no activation token or actual report',not (r/'ACTIVATION_CONSUMED.json').exists() and not (r/'LEAN_VERIFICATION.json').exists())
for k,n in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json')]:
 need('exact blocked publication '+k,q[k]==pin(text(n)))
report=dict(schema=1,status='PASS_CURRENT_DISABLED_RETRY_DATA',checks=len(checks),failed=0,records=checks,
 old148_control_checks_rerun=False,old63_source_checks_rerun=False,current_native_executions=0,
 prior_charge_seconds_retained='11.44127249',source_status='SOURCE_ONLY_UNCOMPILED',
 Root_current_retry_review_pending=True,P196='UNDECIDED')
with Path(sys.argv[2]).open('x') as stream:json.dump(report,stream,indent=2);stream.write('\n')
print(json.dumps({k:report[k] for k in ['status','checks','failed','current_native_executions']}))
