from pathlib import Path
from decimal import Decimal
import json,hashlib
root=Path('/workspace/scratch/uniform-lower-ancestor-filter-scalar-retry175')
out=Path('/workspace/scratch/uniform-lower-ancestor-filter-fence2-timeout177');out.mkdir(parents=True,exist_ok=True)
r=json.loads((root/'LEAN_VERIFICATION.json').read_text());a=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
records=[]
def check(name,ok):
 records.append({'name':name,'pass':bool(ok)})
 if not ok:raise RuntimeError(name)
def pin(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(('blob '+str(len(b))+'\0').encode()+b).hexdigest(),'mode':'100644'}
check('terminal_failed',r['status']=='FAILED')
check('exactly_one_native_process',r['native_processes_started']==1)
check('exactly_one_compile_stage',len(r['stages'])==1 and r['stages'][0]['stage']=='compile')
s=r['stages'][0]
check('actual_timeout',s['returncode']==-9 and s['timed_out'] is True)
check('empty_exact_log',s['log_binding']==pin(root/'01_compile.log') and s['log_binding']['bytes']==0)
check('exact_resource_receipt',s['resource_binding']==pin(root/'01_compile.resource.json'))
check('exact_CPU0_limits',s['resources']=={'affinity':[0],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
check('no_object',s['object'] is None and r['generated_objects']=={} and not (root/'objects/LowerLongExitAncestorFilter.olean').exists())
check('no_replay_or_audit',not (root/'02_official_replay.log').exists() and not (root/'03_literal_audit.log').exists())
check('no_accepted_parent_repeat',r['accepted_parent_stages_rerun']==0)
check('complete_input_postcheck',s['input_postcheck']=={'input_objects':65,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True})
check('current_source_exact',r['source_commit']=='52042a889d0adf5d7d2955828878dc9db5690e4d' and r['source_readback']=='8c8aa407d31bbdc3551bf6a752c6858ccff80f40')
check('current_grant_fence2',a['fence']==2 and a['task']['fence']==2 and a['agent']==468)
check('entire_stage_within_frozen_lease',s['phase_timestamps']['stage_end']['unix_ns']//1000000<a['task']['expiresAt'])
check('same_enabled_commit',r['prelaunch_publication']['commit']=='b450e7dfe447a0b2debfaa5f591c377e3e39b806')
check('full_cost_addition',Decimal(r['full_history_cost_lower_bound_seconds'])==Decimal('832.00232754599588')+Decimal(r['current_full_wrapper_seconds']))
check('native_cost_addition',Decimal(r['comparable_native_history_seconds'])==Decimal('564.53848449399588')+Decimal(s['native_interval_seconds']))
check('exact_new_full_cost',r['full_history_cost_lower_bound_seconds']=='903.08337844199588')
check('exact_new_native_cost',r['comparable_native_history_seconds']=='624.59803014299588')
check('unknown_earliest_overhead_retained',r['historical_first_wrapper_overhead']=='UNKNOWN')
check('wall_wait_preserved',s['wait_seconds']==60.001852497)
check('cleanup_timestamps_retained',s['phase_timestamps']['timeout_cleanup_start'] is not None and s['phase_timestamps']['timeout_cleanup_end'] is not None)
check('no_axiom_acceptance',s['query_reports']==[])
check('no_global_admission',r['canonical_pool_admission'] is False and r['full_original196_endpoint_compiled'] is False)
report={'schema':1,'status':'PASS_EXACT_SAVED_TIMEOUT_EVIDENCE','checks':len(records),'failed':0,'records':records,'native_reruns':0,'cause':'UNESTABLISHED'}
(out/'CURRENT_FAILURE_DATA.json').write_text(json.dumps(report,indent=2)+'\n')
summary={'schema':1,'status':'REJECTED_COMPILE_TIMEOUT_NO_OBJECT','session':39477,'source_commit':r['source_commit'],'source_readback':r['source_readback'],'enabled_commit':r['prelaunch_publication']['commit'],'enabled_readback':r['prelaunch_publication']['readback_commit'],'task':a['task'],'stage':s,'full_report':pin(root/'LEAN_VERIFICATION.json'),'native_processes_started':1,'accepted_parent_stages_repeated':0,'replay_started':False,'literal_audit_started':False,'new_object':None,'cause':'UNESTABLISHED','hotspot':'UNESTABLISHED','prior_full_seconds':'832.00232754599588','current_full_wrapper_seconds':r['current_full_wrapper_seconds'],'full_history_cost_lower_bound_seconds':r['full_history_cost_lower_bound_seconds'],'prior_native_seconds':'564.53848449399588','current_native_interval_seconds':s['native_interval_seconds'],'comparable_native_history_seconds':r['comparable_native_history_seconds'],'historical_first_wrapper_overhead':'UNKNOWN','all_previous_failures_retained':True,'original153_ledger_separate_and_unchanged':True,'new_retry_authority':False,'P196':'UNDECIDED'}
(out/'CURRENT_RESULT_SCOPE.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps({'checks':len(records),'failed':0,'summary':str(out/'CURRENT_RESULT_SCOPE.json'),'full':r['full_history_cost_lower_bound_seconds'],'native':r['comparable_native_history_seconds']}))
