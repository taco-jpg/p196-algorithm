from pathlib import Path
from decimal import Decimal
import ast,hashlib,json
build=Path(__file__).resolve().parent;x=json.loads((build/'LEDGER_JOIN_INPUT.json').read_text());root=Path(x['directory']);checks=[]
def pin(p):
 b=Path(p).read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def check(n,v):
 checks.append({'name':n,'pass':bool(v)})
 if not v:
  (build/'LEDGER_JOIN_FAILURE.json').write_text(json.dumps(checks,indent=2)+'\n');raise AssertionError(n)
def save(n,v):
 p=root/n;p.parent.mkdir(parents=True,exist_ok=True)
 if not isinstance(v,str):v=json.dumps(v,indent=2,ensure_ascii=False)+'\n'
 p.write_text(v)
for n,t in x['extra_files'].items():
 p=root/n
 if p.exists():check('existing_extra:'+n,p.read_text()==t)
 else:save(n,t)
before={n:(root/n).read_text() for n in ['verify_three_stages.py','PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json']}
for n,h in [('verify_three_stages.py','history/PRE_SERIALIZATION_RUNNER.py'),('PRIOR_ATTEMPT_HISTORY.json','history/PRE_SERIALIZATION_HISTORY.json'),('PRELAUNCH_AUTHORITY.json','history/PRE_SERIALIZATION_AUTHORITY.json')]:
 check('previous_exact:'+n,before[n]==(root/h).read_text())
check('no_new_native',not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists())
d=root/'reference/ClosedActual85318';r=json.loads((d/'LEAN_VERIFICATION.json').read_text());binding=json.loads((root/'LATEST_COLUMN_ATTEMPT_BINDING.json').read_text())
for field,n in [('report_binding','LEAN_VERIFICATION.json'),('log_binding','01_compile.log'),('resource_binding','01_compile.resource.json'),('terminal_binding','EXEC_TERMINAL_RECEIPT.json'),('launch_binding','EXEC_LAUNCH_RECEIPT.json'),('runner_binding','verify_three_stages.py'),('authority_binding','PRELAUNCH_AUTHORITY.json'),('publication_binding','PRELAUNCH_PUBLICATION.json'),('control_review_binding','ROOT_CURRENT_CONTROL_REVIEW.json')]:
 check('closed_pin:'+n,pin(d/n)==binding[field])
s=r['stages'][0]
check('closed_shape',r['status']=='FAILED' and len(r['stages'])==1 and r['native_processes_started']==1 and r['generated_objects']=={} and r['components']=={})
check('compile_only_timeout',s['stage']=='compile' and s['module']=='SeventeenOneU26OneFourteenMatchedReturn' and s['returncode']==-9 and s['timed_out'] is True and s['object'] is None and s['query_reports']==[])
check('empty_log',(d/'01_compile.log').read_bytes()==b'' and s['log_binding']==binding['log_binding'])
check('resources_exact',s['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]} and s['resource_binding']==binding['resource_binding'])
check('postcheck_exact',s['input_postcheck']=={'input_objects':126,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
check('sources_exact',all(pin(d/'source'/q['relative_path'])==q['binding'] for q in r['sources'].values()))
oldhistory=json.loads((root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text())
check('history_exact',r['history']==oldhistory and r['input_bindings']==pin(root/'baseline/INPUT_BINDINGS.json'))
check('prior1434',r['prior_consumed_seconds']==oldhistory['prior_consumed_seconds']=='1434.1115850089926')
check('charge75',r['current_charge_seconds']=='75.24006116' and sum((Decimal(q['seconds']) for q in r['stages']),Decimal(0))==Decimal(r['current_charge_seconds']))
check('total1509',Decimal(r['prior_consumed_seconds'])+Decimal(r['current_charge_seconds'])==Decimal(r['all_column50_seconds'])==Decimal('1509.3516461689926'))
check('no_parent_repeat',r['accepted_parent_stages_rerun']==0)
check('enabled_pair',r['prelaunch_publication']['commit']==binding['enabled_commit']=='8cc4fe38f410be03f1c4f3314b1591f1eb98fc1f' and r['prelaunch_publication']['readback']==binding['enabled_readback']=='6d9cdee577a482cc3ce3f5fe85f47503634f8298')
a=json.loads((d/'PRELAUNCH_AUTHORITY.json').read_text())
check('actual_f6',a['agent']==468 and a['fence']==6 and a['task']['fence']==6)
check('closed85318',json.loads((d/'EXEC_LAUNCH_RECEIPT.json').read_text())['session_id']==85318 and json.loads((d/'EXEC_TERMINAL_RECEIPT.json').read_text())['exit_code']==1)
oldrunner=(root/'baseline/verify_three_stages.py').read_text()
check('actual_only_two_fence_edits',oldrunner.replace("authority['fence']==5","authority['fence']==6").replace("authority['task']['fence']==5","authority['task']['fence']==6")==(d/'verify_three_stages.py').read_text())
check('cause_unestablished',binding['timeout_cause']=='UNESTABLISHED' and binding['unfinished_command_location']=='UNESTABLISHED')
rootread=json.loads((d/'SOURCE_READBACK.json').read_text())
check('root_failure_commit',rootread['candidate']['commit']==binding['failure_publication']['commit']=='19afa33e58bbc63d806b2e491a18d86852be1827')
for n,want in rootread['files'].items():check('root_failure_whole:'+n,pin(d/n)==want)
rootactual=json.loads((d/'ACTUAL_REVIEW.json').read_text())
check('root_closed_review',rootactual['session']==85318 and rootactual['object'] is None and rootactual['queries']==0 and rootactual['column_seconds']==binding['new_column_seconds'])
join=json.loads((root/'SERIALIZED_LEDGER_RUNNER_DELTA.json').read_text());newrunner=x['runner'];f=before['verify_three_stages.py']
for n,op in enumerate(join['operations']):
 check('join_forward_count:'+str(n),f.count(op['before'])==1);f=f.replace(op['before'],op['after'])
check('join_whole_forward',f==newrunner)
for n,op in enumerate(reversed(join['operations'])):
 check('join_inverse_count:'+str(n),f.count(op['after'])==1);f=f.replace(op['after'],op['before'])
check('join_whole_inverse',f==before['verify_three_stages.py'])
mark='current_charge=Decimal(0)\n'
check('native_engine_exact',newrunner[newrunner.index(mark):]==oldrunner[oldrunner.index(mark):])
ast.parse(newrunner);check('python_ast_only',True)
f=oldrunner
for n,op in enumerate(x['all_runner_operations']):
 check('all_forward_count:'+str(n),f.count(op['before'])==op['count']);f=f.replace(op['before'],op['after'])
check('whole_baseline_forward',f==newrunner)
for n,op in enumerate(reversed(x['all_runner_operations'])):
 check('all_inverse_count:'+str(n),f.count(op['after'])==op['count']);f=f.replace(op['after'],op['before'])
check('whole_baseline_inverse',f==oldrunner)
history=json.loads(before['PRIOR_ATTEMPT_HISTORY.json'])
history['prior_consumed_seconds']=r['all_column50_seconds']
history['status']='COMPLETE_COLUMN_HISTORY_THROUGH_ACTUAL85318_DISABLED_THREETWELVE'
history['column_serialization']={'closed_session':85318,'closed_report_binding':binding['report_binding'],
 'previous_closed_session':13958,'previous_closed_report_binding':history['column_serialization']['closed_report_binding'],
 'Root_serializes_next_launches':True,'fresh_ledger_review_required_for_activation':True,'prepared_snapshot_only':True,
 'qualification':'The exact actual-only 85318 timeout is included before the new module. Root must still authorize this serialized ledger; no attempt is forecast or repeated.'}
history['latest_closed_column_attempt']=binding
check('entire_previous_history',history['previous_column_history']==oldhistory)
check('separate_ledgers',history['separate_phase_b_seconds']=='191.541972642' and history['lower_history_included'] is False and history['original153_history_included'] is False)
check('no_reset',history['new_component_prior_seconds']=='0' and history['cost_reset'] is False)
save('PRIOR_ATTEMPT_HISTORY.json',history)
authority=json.loads(before['PRELAUNCH_AUTHORITY.json']);authority['prior_consumed_seconds']=r['all_column50_seconds'];authority['column_ledger_binding']=pin(root/'PRIOR_ATTEMPT_HISTORY.json')
check('disabled_authority',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
save('PRELAUNCH_AUTHORITY.json',authority);save('verify_three_stages.py',newrunner)
delta=json.loads((root/'history/PRE_SERIALIZATION_RUNNER_EXACT_DELTA.json').read_text())
delta['current']=pin(root/'verify_three_stages.py');delta['operations']=x['all_runner_operations']
save('RUNNER_EXACT_DELTA.json',delta)
save('SERIALIZED_LEDGER_EXACT_DELTA.json',{'schema':1,'old_runner':join['before'],'new_runner':pin(root/'verify_three_stages.py'),
 'old_history':pin(root/'history/PRE_SERIALIZATION_HISTORY.json'),'new_history':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),
 'old_authority':pin(root/'history/PRE_SERIALIZATION_AUTHORITY.json'),'new_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),
 'history_fields_changed':['status','prior_consumed_seconds','column_serialization','latest_closed_column_attempt'],
 'authority_fields_changed':['prior_consumed_seconds','column_ledger_binding'],'previous_complete_history_retained':True,
 'latest_closed_attempt':binding,'original99_data_not_repeated':True,'input_map_unchanged':True,
 'runtime_unchanged':True,'source_audit_unchanged':True,'native_runs':0})
review=json.loads((root/'SOURCE_REVIEW.json').read_text())
check('source_still_exact',pin(root/'source/ThreeTwelveCarryBalanceReturn.lean')==review['source'])
check('literal_still_exact',pin(root/'source/ThreeTwelveCarryBalanceReturnAudit.lean')==review['audit'])
check('input_map_unchanged',pin(root/'INPUT_BINDINGS.json')==x['unchanged_inputs'])
check('no_publication_authority',json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())['status']=='DISABLED_NO_ACTUAL_PRELAUNCH')
def ints(v):
 if isinstance(v,dict):return sum(ints(y) for y in v.values())
 if isinstance(v,list):return sum(ints(y) for y in v)
 return int(isinstance(v,int) and not isinstance(v,bool) and abs(v)>2**53)
save('LATEST_RAW_INTEGER_PRESERVATION.json',{'schema':1,'report':pin(d/'LEAN_VERIFICATION.json'),'integers_above_2pow53':ints(r),'raw_original_report_unchanged':True,'python_integer_parse':True,'native_runs':0})
report={'schema':1,'status':'PASS_BOUNDED_SERIALIZED_COLUMN_JOIN','passed':len(checks),'failed':0,'records':checks,
 'retained_original_data_checks':99,'original99_rerun':False,'native_runs':0,'source_changes':0,
 'prior_column_seconds':r['all_column50_seconds'],'separate_phase_b_seconds':'191.541972642','cause':'UNESTABLISHED'}
save('CURRENT_SERIALIZED_DATA_REPORT.json',report)
names=['PRIOR_ATTEMPT_HISTORY.json','PRELAUNCH_AUTHORITY.json','verify_three_stages.py','RUNNER_EXACT_DELTA.json','SERIALIZED_LEDGER_EXACT_DELTA.json','LATEST_RAW_INTEGER_PRESERVATION.json','CURRENT_SERIALIZED_DATA_REPORT.json']
(build/'GENERATED_LEDGER_FILES.json').write_text(json.dumps({n:(root/n).read_text() for n in names},ensure_ascii=False)+'\n')
print(json.dumps({'status':report['status'],'passed':report['passed'],'retained99':True,'runner':pin(root/'verify_three_stages.py'),'history':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'new_column':r['all_column50_seconds'],'native_runs':0}))
