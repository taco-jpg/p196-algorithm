from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, re

HERE=Path(__file__).resolve().parent
PACKET=HERE/'packet' if (HERE/'packet').is_dir() else HERE
records=[]
def check(name,value):records.append({'name':name,'pass':bool(value)})
def read(name):return (PACKET/name).read_text()
def doc(name):return json.loads(read(name))
def pin(text):
 b=text.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
runner=read('verify_six_stages.py');baseline=read('reference/BASELINE_LOWER_RUNNER.py');delta=doc('RUNNER_EXACT_DELTA.json')
inputs=doc('INPUT_BINDINGS.json');prior=doc('reference/BASELINE_INPUT_BINDINGS.json');restore=doc('INPUT_RESTORATION.json')
history=doc('PRIOR_ATTEMPT_HISTORY.json');head=doc('reference/HEAD_LEAN_VERIFICATION.json');claim=doc('ACTUAL_NATIVE_CLAIM.json')
scope=doc('PREPARATION_SCOPE.json');requirements=doc('ACTIVATION_REQUIREMENTS.json');template=doc('PRELAUNCH_AUTHORITY.template.json')
review=doc('SOURCE_REVIEW.json');review_binding=doc('SOURCE_REVIEW_BINDING.json')
ast.parse(runner)
check('current runner Python parse only',True)
check('current runner pin',pin(runner)==delta['current'])
check('baseline runner pin',pin(baseline)==delta['baseline']['binding'])
forward=baseline
for op in delta['operations']:
 check('unique forward region: '+op['label'],forward.count(op['old'])==1)
 forward=forward.replace(op['old'],op['new'],1)
check('whole forward exact',forward==runner)
inverse=runner
for op in reversed(delta['operations']):
 check('unique inverse region: '+op['label'],inverse.count(op['new'])==1)
 inverse=inverse.replace(op['new'],op['old'],1)
check('whole inverse exact',inverse==baseline)
check('nine exact inverse groups',len(delta['operations'])==9)
check('execution accounting cleanup tail exact',runner[runner.index('current_charge=Decimal(0)'):]==baseline[baseline.index('current_charge=Decimal(0)'):])
check('same strict flags',"flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']" in runner)
check('same CPU0/60/8GiB/64MiB limits',"limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0}" in runner)
check('single Popen site retained',sum(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr=='Popen' for n in ast.walk(ast.parse(runner)))==1)
check('first failure stops loop',"if code!=0 or timed_out:report['status']='FAILED';save();print(json.dumps(record),flush=True);break" in runner)
check('exception cleanup retained','os.killpg(process.pid,signal.SIGKILL)' in runner and "report['status']='WRAPPER_FAILED'" in runner)
check('stage and wrapper charge separation',"report['full_history_cost_lower_bound_seconds']=str(prior+wrapper)" in runner)
check('comparable native history preserved',"report['comparable_native_history_seconds']=str(prior_native+Decimal(report['current_comparable_native_seconds']))" in runner)
check('source root exact',inputs['source_commit']=='af6ce8dbc8074e0455e6579456b75ba4029dfbc5' and inputs['source_root']=='research/checkpoints/f86-existing-neutral-run-import-adaptation-source')
check('source readback exact',inputs['source_readback']=='67f41d82eca3c8cc84359d85ed5b0e07ba58e03b' and inputs['source_readback_root']==inputs['source_root']+'-readback')
check('all current locators asserted in runner',all(value in runner for value in [inputs['source_commit'],inputs['source_root'],inputs['source_readback']]))
check('same62 module order',[x['module'] for x in inputs['objects']]==[x['module'] for x in prior['objects']] and len(inputs['objects'])==62)
check('same62 complete content identities',[x['binding'] for x in inputs['objects']]==[x['binding'] for x in prior['objects']])
check('same62 paths within module tree',[x['relative_path'] for x in inputs['objects']]==[x['relative_path'] for x in prior['objects']])
check('same62 permissions',[x['permissions'] for x in inputs['objects']]==[x['permissions'] for x in prior['objects']])
check('exact62 physical hardlinks recorded',len(restore['objects'])==62 and restore['all62_exact_hardlinks'] and all(x['same_device_and_inode'] for x in restore['objects']))
check('all62 restoration sources exact',[x['restoration_source'] for x in inputs['objects']]==[x['path'] for x in prior['objects']])
check('no unused head or return object',not {'LowerNineMatchedExitReturn','LowerNineMatchedExitHeadResolved'} & {x['module'] for x in inputs['objects']})
check('runtime1476 exact list preserved',inputs['runtime_and_standard']==prior['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('runtime source authority exact',inputs['runtime_binding_source']==prior['runtime_binding_source'])
check('full5145 claim remains false',inputs['whole5145_runtime_equivalence_claimed'] is False)
check('two target order', [x['module'] for x in inputs['targets']]==['ExistingNeutralBandRunSupplier','LowerFirstExitCarryPorts'])
check('no long-exit target included','LowerLongExitCarryPorts' not in [x['module'] for x in inputs['targets']])
check('four exact source file keys',set(inputs['sources'])=={'carrier_source','carrier_audit','consumer_source','consumer_audit'})
expected_source_rows={x['path']:x for x in review['current_immutable_binding']['whole']}
for key,row in inputs['sources'].items():
 body=read('source/'+row['relative_path']);expected=expected_source_rows[row['immutable_candidate_path']]
 check('source file current pin: '+key,pin(body)==row['binding'])
 check('source file genuine approved body: '+key,all(row['binding'][k]==expected[k] for k in ['bytes','sha256','git_blob_sha1']))
for target in inputs['targets']:
 module=target['module'];source=read('source/'+inputs['sources'][target['source_key']]['relative_path']);audit=read('source/'+inputs['sources'][target['audit_key']]['relative_path'])
 check(module+' exact imports',re.findall(r'^import (.+)$',source,re.M)==target['imports']==inputs['explicit_imports'][module])
 check(module+' imported audit',re.findall(r'^import (.+)$',audit,re.M)==[module])
 check(module+' complete source queries',[target['query_namespace']+x for x in re.findall(r'^#print axioms (.+)$',source,re.M)]==target['source_queries'])
 check(module+' complete audit queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==target['audit_queries'])
check('all17 axiom queries retained',sum(len(t['source_queries'])+len(t['audit_queries']) for t in inputs['targets'])==17)
check('two replay stages empty-log contract',"if kind=='official_replay':assert log.read_bytes()==b''" in runner)
check('complete log match contract',"assert position==len(text)" in runner)
check('same objects after every stage',"else:assert object_binding==report['generated_objects'][name]" in runner and 'check_static();check_generated()' in runner)
check('exact full lower history advanced only by closed head',history['prior_full_history_lower_bound_seconds']==head['full_history_cost_lower_bound_seconds']=='358.00835215599588')
check('exact comparable history advanced only by closed head',history['prior_comparable_native_seconds']==head['comparable_native_history_seconds']=='235.68781026199588')
check('all pre-head historical fields retained',all(history[k]==v for k,v in head['history'].items() if k not in ['scope','prior_native_attempts','prior_full_history_lower_bound_seconds','prior_comparable_native_seconds']))
check('head attempt counted once',history['prior_native_attempts']==head['history']['prior_native_attempts']+1)
check('head object is history only',history['last_checked_head']['object']==head['generated_objects']['LowerNineMatchedExitHeadResolved'])
check('history no reset',history['cost_reset'] is False and history['historical_first_wrapper_overhead']=='UNKNOWN' and history['first_timeout_cause']=='UNESTABLISHED')
check('original153 ledger remains separate',history['original153_separate_ledger']['consumed_seconds']=='1177.128410577997596' and history['original153_separate_ledger']['residual_seconds']=='22.871589422002404' and history['original153_separate_ledger']['new_charge_seconds']=='0')
check('same task468 fence1 snapshot',claim['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports' and claim['task']['agentNumber']==468 and claim['task']['owner']=='bowen' and claim['task']['fence']==1)
check('disabled authority template',template['native_enabled'] is False and template['root_review_complete'] is False and template['approved_preparation_commit'] is None)
check('template requires six processes',template['new_processes_allowed']==6 and template['limits']==requirements['limits'])
check('Root owns live lease check',requirements['current_live_lease_check_owner']=='Root468')
check('acyclic preparation authority',"authority['approved_preparation_commit']==publication['approved_preparation_commit']" in runner and "'prelaunch':publication['commit']" in runner)
check('source review exact immutable identity',review_binding['commit']=='cf9148d12db4016d14885a8ee3d8c13bfd43d73f' and review_binding['readback_commit']=='71faa36af9430f76d4d023f5f9e72ee3a963430c')
check('source review exact body pin',pin(read('SOURCE_REVIEW.json'))==review_binding['main'])
check('source review pending compilation preserved',review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_UNCOMPILED' and review['compiled'] is False and review['control_approval'] is False)
check('source review no edits requested',review['source_changes_requested']==0)
check('full genuine source readback copied',pin(read('reference/SOURCE_REVIEW_READBACK.json'))==review_binding['readback'])
check('review targets the exact source/readback',review['candidate']==inputs['source_commit'] and review['readback']==inputs['source_readback'])
check('native authority still absent',not (HERE/'PRELAUNCH_AUTHORITY.json').exists())
check('native publication still absent',not (HERE/'PRELAUNCH_PUBLICATION.json').exists())
check('no consumed activation or result',not (HERE/'ACTIVATION_CONSUMED.json').exists() and not (HERE/'LEAN_VERIFICATION.json').exists())
check('no target output object',all(not (HERE/'objects'/(t['module']+'.olean')).exists() for t in inputs['targets']))
check('zero native operations',scope['native_processes_started']==0 and scope['accepted_parent_stages_rerun']==0 and scope['new_original_acquisitions']==0)
check('source and long successor scope explicit',scope['same51_consumer_and_full_literal_audit'] and scope['long_exit_45950_source_outside_this_execution'])
check('P196 remains undecided',scope['P196']=='UNDECIDED')
report={'schema':1,'status':'PASS_DISABLED_CURRENT_PREPARATION_DATA' if all(x['pass'] for x in records) else 'FAIL_DISABLED_CURRENT_PREPARATION_DATA',
 'checks':len(records),'failed':sum(not x['pass'] for x in records),'records':records,'native_executions':0,
 'old_source_or_control_suites_rerun':False,'runner_execution':False,
 'scope':'Current source/data/AST and exact inverse joins only. Current native controls still require Root approval and actual authority.'}
(PACKET/'CURRENT_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','checks','failed']}))
if report['failed']:
 print(json.dumps([x for x in records if not x['pass']]))
 raise SystemExit(1)
