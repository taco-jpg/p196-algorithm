from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, sys
root=Path(sys.argv[1]);out=Path(sys.argv[2]);records=[]
def check(name,value):records.append({'name':name,'pass':value is True})
def pin(p):
    b=Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def load(name):return json.loads((root/name).read_text())
runner=(root/'verify_three_stages.py').read_text();old=(root/'reference/BASELINE_VERIFY_THREE_STAGES.py').read_text()
delta=load('EXACT_RUNNER_DELTA.json');inputs=load('INPUT_BINDINGS.json');old_inputs=load('reference/BASELINE_INPUT_BINDINGS.json')
inputs_delta=load('EXACT_INPUT_DELTA.json');config=load('PREPARATION_CONFIG.json')
history=load('PRIOR_ATTEMPT_HISTORY.json');old_history=load('reference/BASELINE_PRIOR_ATTEMPT_HISTORY.json')
authority=load('PRELAUNCH_AUTHORITY.json');publication=load('PRELAUNCH_PUBLICATION.json')
physical=load('PHYSICAL_INPUT_READBACK.json');source_review=load('reference/ROOT_SOURCE_REPAIR_REVIEW.json')
first=load('reference/FIRST_LEAN_VERIFICATION.json');source_delta=load('reference/EXACT_SOURCE_DELTA.json')
source=(root/'source/NormalSixteenUpperNineMatchedReturn.lean').read_text()
audit=(root/'source/NormalSixteenUpperNineMatchedReturnAudit.lean').read_text()
check('runner_ast_parse',isinstance(ast.parse(runner),ast.Module))
check('baseline_runner_ast_parse',isinstance(ast.parse(old),ast.Module))
check('exact_two_runner_groups',len(delta['operations'])==2)
forward=old
for i,op in enumerate(delta['operations']):
    check('runner_unique_preimage_'+str(i),forward.count(op['before'])==1)
    forward=forward.replace(op['before'],op['after'],1)
check('whole_runner_forward',forward==runner)
reverse=runner
for i,op in enumerate(reversed(delta['operations'])):
    check('runner_unique_inverse_'+str(i),reverse.count(op['after'])==1)
    reverse=reverse.replace(op['after'],op['before'],1)
check('whole_runner_inverse',reverse==old)
check('exact_baseline_runner_fingerprint',pin(root/'reference/BASELINE_VERIFY_THREE_STAGES.py')==delta['baseline'])
check('exact_current_runner_fingerprint',pin(root/'verify_three_stages.py')==delta['current']==authority['runner']==publication['runner']==physical['runner'])
check('whole_stage_engine_unchanged',runner[runner.index('current_charge=Decimal(0)'):]==old[old.index('current_charge=Decimal(0)'):])
check('strict_task_guard',"authority['task']['taskId']=='p196-f86-normal-sixteen-upper-nine-matched-return'" in runner)
check('strict_agent_fence',"authority['agent']==468 and authority['fence']==1" in runner and "authority['task']['agentNumber']==468 and authority['task']['fence']==1" in runner)
check('strict_owner_guard',"authority['task']['owner']=='bowen'" in runner)
check('source_commit_guard',"authority['source_commit']==inputs['source_commit']=='dbc565db26edcdeb3d4f91e2f4b030def8e394dc'" in runner)
check('exact_current_history_guard',"prior==Decimal('16.867842739')" in runner)
check('stage_expiry_guard',runner.count("authority['task']['expiresAt']>time.time_ns()//1000000")==2)
check('fresh_single_attempt_guard',"assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()" in runner)
check('durable_inflight_cleanup_unchanged',"report['inflight']=active;save()" in runner and "except BaseException as exc:" in runner and "os.killpg(process.pid,signal.SIGKILL)" in runner)
check('whole_axiom_and_replay_contract',"'sorryAx' not in text" in runner and "assert position==len(text)" in runner and "assert log.read_bytes()==b''" in runner)
forward=json.loads(json.dumps(old_inputs))
for i,op in enumerate(inputs_delta['operations']):
    value=forward
    for k in op['path'][:-1]:value=value[k]
    k=op['path'][-1];check('input_preimage_'+str(i),value[k]==op['before']);value[k]=op['after']
check('whole_input_forward',forward==inputs)
reverse=json.loads(json.dumps(inputs))
for op in reversed(inputs_delta['operations']):
    value=reverse
    for k in op['path'][:-1]:value=value[k]
    k=op['path'][-1];assert value[k]==op['after'];value[k]=op['before']
check('whole_input_inverse_text',(json.dumps(reverse,indent=2,ensure_ascii=False)+'\n')==(root/'reference/BASELINE_INPUT_BINDINGS.json').read_text())
check('input_current_fingerprint',pin(root/'INPUT_BINDINGS.json')==inputs_delta['current']==publication['inputs']==physical['input_bindings'])
check('input_baseline_fingerprint',pin(root/'reference/BASELINE_INPUT_BINDINGS.json')==inputs_delta['baseline'])
check('source_commit_current',inputs['source_commit']==config['source_commit']==authority['source_commit']==source_review['candidate']=='dbc565db26edcdeb3d4f91e2f4b030def8e394dc')
check('source_readback_current',inputs['source_readback']==config['source_readback']==authority['source_readback']==source_review['readback']=='36b52e502206d21a58ab8a9ef5cc9f582f8ce53f')
check('exact67_objects',len(inputs['objects'])==len(old_inputs['objects'])==len(physical['objects'])==67)
for i,(oldrow,row,actual) in enumerate(zip(old_inputs['objects'],inputs['objects'],physical['objects'])):
    restored=dict(row);restored['path']=oldrow['path']
    check('unchanged_object_identity_mode_provenance_'+str(i),restored==oldrow)
    check('physical_same_object_'+str(i),actual['module']==row['module'] and actual['path']==row['path'] and actual['binding']==row['binding'] and actual['permissions']==row['permissions'] and actual['same_inode'] is True)
check('all_runtime_rows_exact',inputs['runtime_and_standard']==old_inputs['runtime_and_standard'])
check('runtime_count1476',len(inputs['runtime_and_standard'])==1476)
check('actual_runtime_checks',physical['runtime_counts']=={'standard':1471,'runtime':5} and physical['all1476_current_runtime_pins_checked'] is True)
check('no_whole5145_claim',physical['whole5145_runtime_equivalence_claimed'] is False)
check('exact_search_path_roots',inputs['search_path']['LEAN_PATH']==str(root/'objects')+':/workspace/scratch/p196-manager365-native-recovery/runtime36/lean4/lib/lean')
for role,name in [('source','NormalSixteenUpperNineMatchedReturn.lean'),('audit','NormalSixteenUpperNineMatchedReturnAudit.lean')]:
    row=inputs['sources'][role]
    check('source_path_'+role,row['path']==str(root/'source'/name) and row['relative_path']==name)
    check('source_bytes_'+role,pin(root/'source'/name)==row['binding'])
    check('source_mode_'+role,(root/'source'/name).stat().st_mode&0o777==row['permissions']==0o444)
    check('physical_source_binding_'+role,any(x['role']==role and x['binding']==row['binding'] and x['exact'] is True for x in physical['source_files']))
check('same_audit_bytes',inputs['sources']['audit']['binding']==old_inputs['sources']['audit']['binding']==source_delta['audit'])
check('only_five_byte_source_change',inputs['sources']['source']['binding']==source_delta['after'] and old_inputs['sources']['source']['binding']==source_delta['before'] and len(source.encode())==36147)
check('current_root_source_review',source_review['status']=='PASS_INDEPENDENT_EXACT_BASE_ARGUMENT_SOURCE_CORRECTION' and source_review['native_processes']==0 and source_review['native_authority'] is False)
check('root_source_review_exact_file',pin(root/'reference/ROOT_SOURCE_REPAIR_REVIEW.json')=={k:authority['source_review'][k] for k in ['bytes','sha256','git_blob_sha1','mode']})
check('root_source_review_callee_arguments',source_review['callee_arguments']==['A','P','V','i','base','hA','hi','hGrowA','hAP','bounded','matched'])
check('root_all_public_interfaces_unchanged',source_review['all18_theorem_headers_unchanged'] is True and source_review['whole63720_byte_literal_audit_unchanged'] is True and source_review['public_arities_unchanged']==[12,31,40,51])
check('exact_explicit_import',inputs['explicit_imports']==inputs['explicit_project_imports']==['NormalSixteenUpperNineAncestorRun'] and source.splitlines()[0]=='import NormalSixteenUpperNineAncestorRun')
check('exact_prior_seconds',Decimal(history['prior_consumed_seconds'])==Decimal('16.867842739') and history['prior_current_candidate_attempts']==1 and history['cost_reset'] is False)
check('entire_previous_history_retained',history['retained_first_attempt_history']==old_history)
check('parent_cost_separate_not_double_added',Decimal(history['parent_all_component_seconds_separate'])==Decimal('46.888642463') and Decimal(history['parent_failed_seconds_included'])+Decimal(history['parent_successful_retry_seconds_included'])==Decimal('46.888642463') and history['parent_failure_not_added_twice'] is True)
check('first_actual_compile_failure',first['status']=='FAILED' and first['native_processes_started']==1 and len(first['stages'])==1 and first['stages'][0]['stage']=='compile' and first['stages'][0]['returncode']==1 and first['stages'][0]['timed_out'] is False)
check('first_exact_charge',Decimal(first['current_charge_seconds'])==Decimal(history['prior_consumed_seconds']))
check('first_no_object_or_acceptance',first['generated_objects']=={} and first['stages'][0]['object'] is None and history['failed_sorryAx_rejected'] is True)
check('first_report_binding',pin(root/'reference/FIRST_LEAN_VERIFICATION.json')==history['first_report'])
check('first_log_binding',pin(root/'reference/FIRST_COMPILE.log')==history['first_compile_log']==first['stages'][0]['log_binding'])
check('same_task_custody_tuple',authority['agent']==468 and authority['fence']==1 and authority['task']['taskId']=='p196-f86-normal-sixteen-upper-nine-matched-return' and authority['task']['agentNumber']==468 and authority['task']['fence']==1 and authority['task']['owner']=='bowen')
check('historical_snapshot_qualified',bool(authority['claim_snapshot_qualification']))
check('current_authority_disabled',authority['native_enabled'] is False and authority['root_review_complete'] is False and authority['root_review_file'] is None)
check('current_publication_disabled',publication['native_enabled'] is False and publication['commit'] is None and publication['new_object'] is None and publication['new_stages']==[])
check('authority_publication_hash',pin(root/'PRELAUNCH_AUTHORITY.json')==publication['authority'])
check('history_publication_hash',pin(root/'PRIOR_ATTEMPT_HISTORY.json')==publication['history'])
check('unchanged_strict_limits',authority['limits']==config['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2})
check('no_current_activation_or_result',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'objects/NormalSixteenUpperNineMatchedReturn.olean').exists())
check('no_native_materialization',physical['native_processes_started']==0 and physical['stage_engine_executed'] is False and physical['authority_disabled'] is True)
result={'schema':1,'status':'PASS' if all(x['pass'] for x in records) else 'FAIL','scope':'CURRENT_DISABLED_RETRY_DATA_AST_AND_ACTUAL_FILE_BINDINGS','checks':len(records),'passed':sum(x['pass'] for x in records),'failed':sum(not x['pass'] for x in records),'records':records,'runner_execution':0,'native_processes_started':0,'historical_suite_reruns':0,'new_object':None}
body=json.dumps(result,indent=2)+'\n'
if out.exists():assert out.read_text()==body
else:
    with out.open('x') as f:f.write(body)
print(json.dumps({'status':result['status'],'checks':result['checks'],'failed':result['failed'],'failed_names':[x['name'] for x in records if not x['pass']]}))
