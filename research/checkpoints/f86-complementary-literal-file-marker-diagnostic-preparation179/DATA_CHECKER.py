from pathlib import Path
from decimal import Decimal
import ast, hashlib, json, os, re, stat, sys
root=Path(sys.argv[1]).resolve()
records=[]
def check(name,ok,detail=None):
    records.append({'name':name,'pass':bool(ok),'detail':detail})
def text(name):return (root/name).read_text()
def obj(name):return json.loads(text(name))
def fp_bytes(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def fp(name):return fp_bytes((root/name).read_bytes())
runner=text('verify_literal_audit_diagnostic.py')
baseline=text('reference/EXECUTED_AUDIT_ONLY_RUNNER.py')
delta=obj('RUNNER_DELTA.json')
forward=baseline
for operation in delta['operations']:
    check('forward_'+operation['id'],forward.count(operation['before'])==operation['count'])
    forward=forward.replace(operation['before'],operation['after'])
check('whole_runner_forward',forward==runner)
inverse=runner
for operation in reversed(delta['operations']):
    check('inverse_'+operation['id'],inverse.count(operation['after'])==operation['count'])
    inverse=inverse.replace(operation['after'],operation['before'])
check('whole_runner_inverse',inverse==baseline)
check('baseline_runner_fingerprint',fp('reference/EXECUTED_AUDIT_ONLY_RUNNER.py')==delta['baseline'])
check('current_runner_fingerprint',fp('verify_literal_audit_diagnostic.py')==delta['current'])
input_text=text('INPUT_BINDINGS.json');old_input=text('reference/EXECUTED_INPUT_BINDINGS.json')
inputs=json.loads(input_text);old_inputs=json.loads(old_input);input_delta=obj('INPUT_DELTA.json')
recovered=input_text
for operation in reversed(input_delta['operations']):
    if operation.get('at_end'):
        check('input_inverse_'+operation['id'],recovered.endswith(operation['after']))
        recovered=recovered[:-len(operation['after'])]+operation['before']
    else:
        check('input_inverse_'+operation['id'],recovered.count(operation['after'])==1)
        recovered=recovered.replace(operation['after'],operation['before'])
check('entire_raw_input_inverse',recovered==old_input)
check('baseline_input_fingerprint',fp('reference/EXECUTED_INPUT_BINDINGS.json')==input_delta['baseline'])
check('current_input_fingerprint',fp('INPUT_BINDINGS.json')==input_delta['current'])
check('unchanged70_object_rows',inputs['objects']==old_inputs['objects'] and len(inputs['objects'])==70)
check('unchanged1476_runtime_rows',inputs['runtime_and_standard']==old_inputs['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
check('unchanged_exact_search_path',inputs['search_path']==old_inputs['search_path'])
check('unchanged_saved_object',inputs['reused_compiled_object']==old_inputs['reused_compiled_object'])
check('unchanged_saved_compile_replay_files',inputs['saved_stage_evidence']==old_inputs['saved_stage_evidence'])
for key in ['source','audit']:
    check('unchanged_canonical_'+key+'_binding',inputs['sources'][key]['binding']==old_inputs['sources'][key]['binding'])
plan=obj('MARKER_PLAN.json');canonical=text(plan['canonical_file']);effective=text(plan['effective_file'])
stripped=effective
for insertion in plan['insertions']:
    check('marker_unique_'+insertion['label'],stripped.count(insertion['text'])==1)
    stripped=stripped.replace(insertion['text'],'')
check('entire77389_canonical_strip_inverse',stripped==canonical and len(canonical.encode())==77389)
check('canonical_fp',fp(plan['canonical_file'])==plan['canonical_audit']==inputs['sources']['audit']['binding'])
check('effective_fp',fp(plan['effective_file'])==plan['effective_audit']==inputs['diagnostic_audit']['binding'])
check('marker_plan_fp',fp('MARKER_PLAN.json')==inputs['marker_plan_binding'])
canonical_u16=canonical.encode('utf-16-le');cursor=0;parts=[]
for insertion in plan['insertions']:
    end=insertion['offset']*2;parts.extend([canonical_u16[cursor:end].decode('utf-16-le'),insertion['text']]);cursor=end
parts.append(canonical_u16[cursor:].decode('utf-16-le'))
check('whole_forward_marker_insertion',''.join(parts)==effective)
names=re.findall(r'^theorem (literal_\w+)',canonical,re.M)
check('three_literal_declarations',len(names)==3)
for name in names:
    start=canonical.index('theorem '+name)
    ends=[x for x in [canonical.find('\ntheorem ',start+1),canonical.find('\n#print axioms ',start+1)] if x>=0]
    block=canonical[start:min(ends) if ends else len(canonical)]
    check('whole_header_type_application_'+name,block in effective and block in stripped)
queries=re.findall(r'^#print axioms .*$',canonical,re.M)
check('exact_three_queries',len(queries)==3 and queries==re.findall(r'^#print axioms .*$',effective,re.M)==plan['queries'])
check('same_single_original_import',re.findall(r'^import .*$',canonical,re.M)==re.findall(r'^import .*$',effective,re.M)==['import NormalSixteenHighBoundaryComplementaryEntry'])
check('nine_file_commands',len(re.findall(r'^#eval IO.FS.writeFile ',effective,re.M))==9)
check('no_extra_proof_source_change',fp('source/NormalSixteenHighBoundaryComplementaryEntry.lean')==inputs['sources']['source']['binding'])
authority=obj('PRELAUNCH_AUTHORITY.json');publication=obj('PRELAUNCH_PUBLICATION.json');history=obj('PRIOR_ATTEMPT_HISTORY.json');restoration=obj('RESTORATION_READBACK.json')
check('authority_disabled',authority['native_enabled'] is False and authority['root_review_complete'] is False)
check('diagnostic_nonacceptance',authority['diagnostic_only'] is True and authority['component_acceptance_allowed'] is False)
check('publication_disabled',publication['status']=='DISABLED_NO_PRELAUNCH_GRANT' and publication['commit'] is None)
check('restoration_pending',restoration['status']=='PENDING_ROOT_PHYSICAL_RESTORATION')
check('actual_f2_history',authority['agent']==468 and authority['fence']==2 and authority['task']['agentNumber']==468 and authority['task']['owner']=='bowen' and authority['task']['fence']==2)
check('one_audit_zero_source_replay',authority['new_processes_allowed']==1 and authority['source_compile_processes_allowed']==0 and authority['official_replay_processes_allowed']==0)
expected_limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2}
check('unchanged_limits',authority['limits']==expected_limits)
check('retained166_total',history['prior_consumed_seconds']=='166.506274374' and Decimal(history['prior_before_direct_audit_seconds'])+Decimal(history['direct_audit_timeout_seconds'])==Decimal(history['prior_consumed_seconds']) and history['cost_reset'] is False)
check('parent155_separate',history['parent_high_boundary_seconds_separate']=='155.096689046')
failed=obj('history/direct_audit/LEAN_VERIFICATION.json')
check('closed_single_direct_timeout',failed['status']=='FAILED' and len(failed['stages'])==1 and failed['stages'][0]['returncode']==-9 and failed['stages'][0]['timed_out'] is True and failed['native_processes_started']==1)
check('old_reused_object_exact',failed['generated_objects']=={inputs['module']:inputs['reused_compiled_object']['binding']})
check('old_total_exact',failed['all_component_seconds']==history['prior_consumed_seconds'])
check('new_failure_identity',inputs['latest_failed_audit_commit']=='de46670906603949dc166b52e033492213d6461a' and inputs['latest_failed_audit_readback']=='76212fb9700b322f6ba9a2a66f748f291af66f4c')
for item in inputs['current_direct_audit_evidence']:
    check('whole_current_failure_'+item['file'],fp(item['file'])==item['binding'])
tree=ast.parse(runner)
popen_calls=[x for x in ast.walk(tree) if isinstance(x,ast.Call) and isinstance(x.func,ast.Attribute) and isinstance(x.func.value,ast.Name) and x.func.value.id=='subprocess' and x.func.attr=='Popen']
check('one_child_launch_site',len(popen_calls)==1)
stage_assign=next(x for x in tree.body if isinstance(x,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='stages' for t in x.targets))
check('one_audit_stage_ast',isinstance(stage_assign.value,ast.List) and len(stage_assign.value.elts)==1 and ast.literal_eval(stage_assign.value.elts[0].elts[2])=='diagnostic_literal_audit')
check('no_source_output_option',not re.search(r"['\"]-o['\"]",ast.get_source_segment(runner,stage_assign)))
check('canonical_axiom_parser_unchanged',ast.get_source_segment(tree and runner,next(x for x in tree.body if isinstance(x,ast.FunctionDef) and x.name=='axiom_reports'))==ast.get_source_segment(baseline,next(x for x in ast.parse(baseline).body if isinstance(x,ast.FunctionDef) and x.name=='axiom_reports')))
check('durable_inflight_cleanup_retained',"report['inflight']=active;save()" in runner and "os.killpg(process.pid,signal.SIGKILL)" in runner and "partial['wrapper_exception']=True" in runner)
check('fresh_markers_guard',"assert not (root/'markers').exists()" in runner and "(root/'markers').mkdir(mode=0o700)" in runner)
check('exclusive_regular_wrapper_marker','os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW' in runner and 'stat.S_ISREG(os.fstat(marker_fd).st_mode)' in runner)
check('diagnostic_status_never_admits',"'status':'DIAGNOSTIC_LITERAL_COMPLETE_NO_ACCEPTANCE'" in runner and "'component_acceptance':False" in runner and "report['status']='DIAGNOSTIC_COMPLETE'" in runner)
check('preserved_cpu_metrics',"'child_cpu_delta'" in runner and "'timeout_cleanup_seconds'" in runner and "'stage_begin'" in runner)
check('no_native_artifacts_in_preparation',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists() and not (root/'markers').exists())
check('saved_object_physical_mode_join',restoration['reused_object_permissions']==obj('MATERIALIZATION_READBACK.json')['saved_object_permissions'] and obj('MATERIALIZATION_READBACK.json')['input_binding']==fp('INPUT_BINDINGS.json'))
report={'schema':1,'status':'PASS_DISABLED_DIAGNOSTIC_DATA' if all(x['pass'] for x in records) else 'FAIL_DISABLED_DIAGNOSTIC_DATA','check_count':len(records),'failed_count':sum(not x['pass'] for x in records),'checks':records,'native_processes_started':0,'historical_suites_rerun':0,'runner':fp('verify_literal_audit_diagnostic.py'),'input':fp('INPUT_BINDINGS.json'),'effective_audit':fp(plan['effective_file']),'canonical_audit':fp(plan['canonical_file'])}
Path(sys.argv[2]).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['status','check_count','failed_count','native_processes_started']}))
raise SystemExit(0 if report['failed_count']==0 else 1)
