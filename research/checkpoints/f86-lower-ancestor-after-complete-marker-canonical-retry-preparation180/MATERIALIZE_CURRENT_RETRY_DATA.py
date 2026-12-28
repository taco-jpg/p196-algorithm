from pathlib import Path
from decimal import Decimal
import ast,copy,hashlib,json,os,re
root=Path(__file__).resolve().parent
spec=json.loads((root/'RETRY_BUILD_SPEC.json').read_text())
bundle=json.loads((root/'LOCAL_BODY_BUNDLE.json').read_text())
assert str(root)==spec['directory']
checks=[]
def ck(name,value,detail=None):
    checks.append({'id':name,'pass':bool(value),'detail':detail})
    if not value:raise AssertionError(name)
def dumps(x):return json.dumps(x,indent=2,ensure_ascii=False)+'\n'
def pin_bytes(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def write(path,text):
    p=root/path;p.parent.mkdir(parents=True,exist_ok=True);b=text.encode()
    if p.exists():ck('existing-exact:'+path,p.read_bytes()==b)
    else:
        with p.open('xb') as f:f.write(b)
def read(path):return (root/path).read_text()
for path,text in bundle['files'].items():
    ck('body:'+path,pin_bytes(text.encode())==bundle['bindings'][path]);write(path,text)
(root/'objects').mkdir(exist_ok=True)
ck('fresh-empty-output',not any((root/'objects').iterdir()))
ck('no-native-start',not (root/'LEAN_VERIFICATION.json').exists() and not (root/'ACTIVATION_CONSUMED.json').exists())
old_input_text=read('baseline/INPUT_BINDINGS.json');old_inputs=json.loads(old_input_text)
old_history_text=read('baseline/PRIOR_ATTEMPT_HISTORY.json');old_history=json.loads(old_history_text)
ck('old-input-raw-roundtrip',dumps(old_inputs)==old_input_text)
ck('old-history-raw-roundtrip',dumps(old_history)==old_history_text)
inputs=copy.deepcopy(old_inputs);inputs['status']='DISABLED_CANONICAL_CONTINUATION_AFTER_COMPLETE_MARKER'
for row in inputs['sources'].values():
    row['path']=str(root/'source'/row['relative_path'])
    ck('canonical-source-copy:'+row['relative_path'],pin(row['path'])==row['binding']);os.chmod(row['path'],row['permissions'])
inputs['search_path']['LEAN_PATH']=str(root/'objects')+':'+old_inputs['search_path']['LEAN_PATH']
inputs['input_object_custody']={'objects_read_in_place':True,'objects_copied':0,'accepted_directory':spec['baseline_directory']+'/objects','output_directory':str(root/'objects'),'marked_object_excluded':True}
write('INPUT_BINDINGS.json',dumps(inputs))
failed=json.loads(read('reference/ChangedSourceTimeout/LEAN_VERIFICATION.json'))
diag=json.loads(read('reference/CompleteDiagnostic/LEAN_VERIFICATION.json'))
diag_binding=json.loads(read('COMPLETE_DIAGNOSTIC_BINDING.json'))
history=copy.deepcopy(old_history)
history['scope']='Lower carry-ports history; unchanged canonical AncestorFilter continuation after exact marked compilation completed. No accepted upstream stage repeats; no marked-object admission.'
history['prior_native_attempts']=diag['history']['prior_native_attempts']+diag['native_processes_started']
history['prior_full_history_lower_bound_seconds']=diag['full_history_cost_lower_bound_seconds']
history['prior_comparable_native_seconds']=diag['comparable_native_history_seconds']
history['pre_complete_diagnostic_scope']=old_history['scope']
history['last_changed_source_timeout']={**spec['failed_canonical'],'report_file':'reference/ChangedSourceTimeout/LEAN_VERIFICATION.json','report_binding':pin(root/'reference/ChangedSourceTimeout/LEAN_VERIFICATION.json'),'current_wrapper_seconds':failed['current_full_wrapper_seconds'],'current_native_seconds':failed['current_comparable_native_seconds'],'full_history_lower_bound_seconds':failed['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':failed['comparable_native_history_seconds'],'accepted_objects':0,'cause':'UNESTABLISHED'}
history['last_complete_changed_source_diagnostic']=diag_binding
write('PRIOR_ATTEMPT_HISTORY.json',dumps(history))
def top_delta(a,b):
    return [{'key':k,'before_present':k in a,'after_present':k in b,'before':a.get(k),'after':b.get(k)} for k in list(a)+[x for x in b if x not in a] if k not in a or k not in b or a[k]!=b[k]]
def inverse_top(current,changes):
    v=copy.deepcopy(current)
    for e in reversed(changes):
        ck('current-delta:'+e['key'],(e['key'] in v)==e['after_present'] and (not e['after_present'] or v[e['key']]==e['after']))
        if e['before_present']:v[e['key']]=e['before']
        else:del v[e['key']]
    return v
input_delta=top_delta(old_inputs,inputs);history_delta=top_delta(old_history,history)
ck('whole-input-inverse',dumps(inverse_top(inputs,input_delta))==old_input_text)
ck('whole-history-inverse',dumps(inverse_top(history,history_delta))==old_history_text)
write('INPUT_MAP_EXACT_DELTA.json',dumps({'schema':1,'baseline':pin(root/'baseline/INPUT_BINDINGS.json'),'current':pin(root/'INPUT_BINDINGS.json'),'groups':input_delta,'whole_inverse':True,'all65_object_records_unchanged':True,'all1476_runtime_records_unchanged':True}))
write('HISTORY_EXACT_DELTA.json',dumps({'schema':1,'baseline':pin(root/'baseline/PRIOR_ATTEMPT_HISTORY.json'),'current':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'groups':history_delta,'whole_inverse':True,'cost_reset':False}))
def large(x,path=''):
    if type(x) is int and abs(x)>2**53:return [{'path':path,'decimal':str(x)}]
    if isinstance(x,dict):return [r for k,v in x.items() for r in large(v,path+'/'+str(k))]
    if isinstance(x,list):return [r for k,v in enumerate(x) for r in large(v,path+'/'+str(k))]
    return []
ck('raw-input-large-integers-exact',large(old_inputs)==large(inputs))
write('RAW_INTEGER_PRESERVATION.json',dumps({'schema':1,'method':'Python arbitrary-precision JSON; raw saved reports are never rewritten from parsed values.','input_integer_rows':large(old_inputs),'failed_report_integer_rows':large(failed),'complete_diagnostic_integer_rows':large(diag),'all_input_integers_exact':True,'original_native_reports_retained_verbatim':True}))
ck('all65-objects-identical',inputs['objects']==old_inputs['objects'] and len(inputs['objects'])==65)
ck('all1476-runtime-identical',inputs['runtime_and_standard']==old_inputs['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
for group in ['objects','runtime_and_standard']:
    for row in inputs[group]:
        binding=row['binding'] if group=='objects' else {k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
        assert pin(row['path'])==binding,row['path']
        assert Path(row['path']).stat().st_mode&0o777==row['permissions'],row['path']
    ck('physical:'+group,True,{'count':len(inputs[group]),'streaming':True,'permissions':True})
for row in inputs['sources'].values():ck('source-physical:'+row['relative_path'],pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
ck('targets-unchanged',inputs['targets']==old_inputs['targets'] and len(inputs['targets'])==1)
ck('all-import-interfaces-unchanged',inputs['explicit_imports']==old_inputs['explicit_imports'] and inputs['explicit_project_imports']==old_inputs['explicit_project_imports'])
ck('output-before-accepted-search',inputs['search_path']['LEAN_PATH']==str(root/'objects')+':'+old_inputs['search_path']['LEAN_PATH'])
ck('other-search-paths-exact',{k:v for k,v in inputs['search_path'].items() if k!='LEAN_PATH'}=={k:v for k,v in old_inputs['search_path'].items() if k!='LEAN_PATH'})
canonical=read('source/LowerLongExitAncestorFilter.lean');audit=read('source/LowerLongExitAncestorFilterAudit.lean')
ck('no-instrumentation-in-canonical','#eval IO.FS.writeFile' not in canonical and 'ANCESTOR_CONTEXT_DIAGNOSTIC_PROGRESS' not in canonical)
ck('same-canonical-and-audit-pins',all(inputs['sources'][key]['binding']==old_inputs['sources'][key]['binding'] for key in inputs['sources']))
runner=read('verify_three_stages.py');old_runner=read('baseline/verify_three_stages.py');delta=json.loads(read('RUNNER_EXACT_DELTA.json'))
forward=old_runner
for i,e in enumerate(delta['edits']):
    ck('runner-forward-unique:'+str(i),forward.count(e['before'])==1);forward=forward.replace(e['before'],e['after'],1)
ck('whole-runner-forward',forward==runner)
inverse=runner
for i,e in reversed(list(enumerate(delta['edits']))):
    ck('runner-inverse-unique:'+str(i),inverse.count(e['after'])==1);inverse=inverse.replace(e['after'],e['before'],1)
ck('whole-runner-inverse',inverse==old_runner)
ck('entire-native-engine-exact',runner[runner.index('precheck=check_static()'):]==old_runner[old_runner.index('precheck=check_static()'):])
ast.parse(runner);ck('runner-AST-only',True)
plan=json.loads(read('reference/CompleteDiagnostic/MARKER_PLAN.json'))
marked=read('reference/CompleteDiagnostic/InstrumentedSource.lean.txt');stripped=marked
for row in reversed(plan['markers']):
    ck('marker-strip-unique:'+str(row['index']),stripped.count(row['text'])==1);stripped=stripped.replace(row['text'],'',1)
ck('whole-marker-stripping-inverse',stripped==canonical)
ck('canonical-marked-pair',pin_bytes(canonical.encode())==plan['canonical'] and pin_bytes(marked.encode())==plan['instrumented'])
ck('all30-markers-retained',plan['marker_count']==len(plan['markers'])==30 and plan['declaration_count']==14)
ck('source-proof-and-types-unchanged',plan['theorem_bodies_changed'] is False and plan['types_changed'] is False and plan['all_axiom_queries_retained'] is True)
target=inputs['targets'][0]
ck('all-four-source-queries',[target['query_namespace']+x for x in re.findall(r'^#print axioms (.+)$',canonical,re.M)]==target['source_queries'] and len(target['source_queries'])==4)
ck('all-four-audit-queries',re.findall(r'^#print axioms (.+)$',audit,re.M)==target['audit_queries'] and len(target['audit_queries'])==4)
peer=json.loads(read('SOURCE_REVIEW.json'));peer_binding=json.loads(read('SOURCE_REVIEW_BINDING.json'))
ck('source-peer-current-identity',peer_binding['review_commit']==spec['source_review']['commit'] and peer_binding['review_readback']==spec['source_review']['readback'])
ck('source-peer-whole',peer_binding['review_binding']==pin(root/'SOURCE_REVIEW.json'))
ck('source-root-commit-readback',peer['candidate']['commit']==inputs['source_commit']==spec['source']['commit'] and peer['candidate']['root']==inputs['source_root']==spec['source']['root'] and peer['readback']['commit']==inputs['source_readback']==spec['source']['readback'])
ck('unchanged-source-peer-status',peer['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_UNTESTED' and peer['native_calls']==0 and peer['native_authority'] is False)
ck('historical-source-peer-cost-qualified',peer['full_history_lower_bound_seconds']=='972.92623565099588' and peer['comparable_native_seconds']=='684.66174066599588' and json.loads(read('SOURCE_REVIEW_TIME_QUALIFICATION.json'))['unchanged_review_body'] is True)
ck('closed-failure-retained',failed['status']=='FAILED' and failed['generated_objects']=={} and len(failed['stages'])==1 and failed['stages'][0]['timed_out'] is True)
ck('same-failed-canonical-source',failed['source_commit']==inputs['source_commit'] and failed['sources']['consumer_source']['binding']==inputs['sources']['consumer_source']['binding'])
ck('failed-wrapper-cost-retained',failed['current_full_wrapper_seconds']=='80.088269357' and failed['full_history_cost_lower_bound_seconds']=='1053.01450500799588')
ck('failed-native-cost-retained',failed['current_comparable_native_seconds']=='60.066092144' and failed['comparable_native_history_seconds']=='744.72783280999588')
ck('complete-diagnostic-status',diag['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' and diag['diagnostic_only'] is True and diag['diagnostic_object_acceptance'] is False)
ck('one-complete-diagnostic-process',diag['native_processes_started']==1 and len(diag['stages'])==1 and diag['stages'][0]['returncode']==0 and diag['stages'][0]['timed_out'] is False)
ck('no-replay-audit-downstream',diag['replay_executions']==diag['audit_executions']==diag['downstream_launches']==0)
ck('diagnostic-canonical-pair',diag['canonical_source']==plan['canonical'] and diag['instrumented_source']==plan['instrumented'])
ck('diagnostic-not-input',all(x['module']!='LowerLongExitAncestorFilter' and x['binding']['sha256']!=diag['diagnostic_objects']['LowerLongExitAncestorFilter']['sha256'] for x in inputs['objects']) and inputs['diagnostic_object_used'] is False)
ck('last-complete-marker',diag['last_marker']['body']=='029 after all original queries' and diag['last_marker']['index']==29 and diag['last_marker']['complete_marker'] is True and diag['next_marker'] is None)
result=json.loads(read('reference/CompleteDiagnostic/EXACT_RESULT_CHECK.json'))
actual=json.loads(read('reference/CompleteDiagnostic/ROOT_ACTUAL_DIAGNOSTIC_REVIEW.json'))
for key,path in [('report_binding','LEAN_VERIFICATION.json'),('plan_binding','MARKER_PLAN.json'),('root_actual_review_binding','ROOT_ACTUAL_DIAGNOSTIC_REVIEW.json'),('exact_result_binding','EXACT_RESULT_CHECK.json'),('log_binding','01_compile.log'),('resource_binding','01_compile.resource.json'),('terminal_binding','EXEC_TERMINAL_RECEIPT.json')]:
    ck('whole-complete-evidence:'+path,diag_binding[key]==pin(root/'reference/CompleteDiagnostic'/path))
ck('marker-integer-exact',str(diag['last_marker']['mtime_ns'])==result['marker_mtime_ns']=='1798491726133356132')
ck('marker-current-stage',result['marker_current'] is True and int(result['launch_unix_ns'])<=diag['last_marker']['mtime_ns']<=int(result['end_unix_ns']))
ck('root-actual-completion',actual['status']=='ACTUAL_DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' and actual['session']==45299 and actual['closed'] is True)
ck('no-canonical-admission',actual['canonical_object_admitted'] is False and result['diagnostic_object_admitted'] is False)
ck('root-exact-stripping-scope',actual['canonical_source_equivalent_by_exact_marker_stripping'] is True and actual['all_four_original_axiom_queries'] is True)
ck('no-cause-inference',actual['previous_timeout_cause']=='UNESTABLISHED')
ck('query-name-order',[x['name'] for x in diag['stages'][0]['query_reports']]==target['source_queries'])
log=read('reference/CompleteDiagnostic/01_compile.log');pos=0;queries=[]
for name in target['source_queries']:
    match=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(log,pos)
    ck('whole-log-query:'+name,match is not None)
    axioms={x.strip() for x in (match.group(1) or '').split(',') if x.strip()}
    ck('standard-axioms:'+name,axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in log)
    queries.append({'name':name,'axioms':sorted(axioms)});pos=match.end()
ck('complete-log-no-tail',pos==len(log) and queries==diag['stages'][0]['query_reports']==result['queries'])
ck('diagnostic-resource-limits',diag['stages'][0]['resources']=={'affinity':[0],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
ck('failed-history-arithmetic',Decimal(failed['prior_full_history_lower_bound_seconds'])+Decimal(failed['current_full_wrapper_seconds'])==Decimal(failed['full_history_cost_lower_bound_seconds']))
ck('diagnostic-prior-links',diag['prior_full_history_lower_bound_seconds']==failed['full_history_cost_lower_bound_seconds'] and diag['history']['prior_comparable_native_seconds']==failed['comparable_native_history_seconds'])
ck('full-history-arithmetic',Decimal(diag['prior_full_history_lower_bound_seconds'])+Decimal(diag['current_full_wrapper_seconds'])==Decimal(history['prior_full_history_lower_bound_seconds']))
ck('native-history-arithmetic',Decimal(diag['history']['prior_comparable_native_seconds'])+Decimal(diag['current_comparable_native_seconds'])==Decimal(history['prior_comparable_native_seconds']))
ck('exact-new-history',history['prior_full_history_lower_bound_seconds']==spec['full_history_lower_bound_seconds']=='1128.01726462599588' and history['prior_comparable_native_seconds']==spec['comparable_native_history_seconds']=='800.82376275799588')
ck('latest-wrapper-native-scopes',diag['current_full_wrapper_seconds']=='75.002759618' and diag['current_comparable_native_seconds']=='56.095929948' and diag['current_charge_seconds']=='69.259058626')
ck('earliest-overhead-unknown',history['historical_first_wrapper_overhead']=='UNKNOWN' and actual['earliest_wrapper_overhead']=='UNKNOWN')
ck('no-reset-or-original153-mixing',history['cost_reset'] is False and history['original153_ledger_is_separate'] is True and history['original153_separate_ledger']==old_history['original153_separate_ledger'])
ck('native-count-history-retained',history['prior_native_attempts']==18)
for module,path,key in [('ExistingNeutralBandRunSupplier','CHECKED_CARRIER_REUSE.json','accepted_carrier_component'),('LowerFirstExitCarryPorts','CHECKED_FIRST_EXIT_REUSE.json','accepted_first_exit_component'),('LowerLongExitCarryPorts','CHECKED_LONG_EXIT_REUSE.json','accepted_long_exit_component')]:
    reuse=json.loads(read(path));rows=[x for x in inputs['objects'] if x['module']==module]
    ck('accepted-parent-object:'+module,len(rows)==1 and rows[0]['binding']==reuse['object']==inputs[key]['object'])
    ck('accepted-parent-stage-reuse:'+module,reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and reuse['repeat_stages_allowed']==0 and [x['stage'] for x in reuse['stages']]==['compile','official_replay','literal_audit'] and all(x['returncode']==0 and not x['timed_out'] and x['object']==rows[0]['binding'] for x in reuse['stages']))
authority=json.loads(read('PRELAUNCH_AUTHORITY.json'));publication=json.loads(read('PRELAUNCH_PUBLICATION.json'));contract=json.loads(read('ACTIVATION_CONTRACT.json'))
ck('disabled-authority',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
ck('same-task-fence2',authority['agent']==468 and authority['fence']==2 and authority['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports')
ck('exact-source-authority',authority['source_commit']==inputs['source_commit'] and authority['source_readback']==inputs['source_readback'])
ck('exact-peer-authority',authority['source_review_commit']==spec['source_review']['commit'] and authority['source_review_readback']==spec['source_review']['readback'])
ck('same-caps',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0})
ck('authority-cost-no-object',authority['prior_consumed_seconds']==spec['full_history_lower_bound_seconds'] and authority['prior_comparable_native_seconds']==spec['comparable_native_history_seconds'] and authority['diagnostic_object_used'] is False)
ck('no-enabled-publication',publication['commit'] is None and publication['approved_preparation_commit'] is None)
ck('acyclic-and-stop-first-failure',contract['acyclic'] is True and contract['stop_first_failure'] is True and contract['automatic_retry'] is False)
for row in contract['required_external_publication']['exact_file_pins']:ck('external-pin-file:'+row['field'],(root/row['file']).is_file())
write('CURRENT_PHYSICAL_BINDINGS.json',dumps({'schema':1,'status':'PASS_CURRENT_PHYSICAL_IDENTITIES','objects':65,'runtime':1476,'sources':2,'objects_read_in_place':True,'objects_copied':0,'all_permissions_match':True,'hashing':'streaming','native_runs':0}))
write('CURRENT_PREPARATION_DATA.json',dumps({'schema':1,'status':'PASS_DISABLED_CANONICAL_CONTINUATION_AFTER_COMPLETE_DIAGNOSTIC','count':len(checks),'failed':0,'checks':checks,'runner_inverse_groups':len(delta['edits']),'input_inverse_groups':len(input_delta),'history_inverse_groups':len(history_delta),'native_runs':0,'runner_imported_or_executed':False,'historical_suites_rerun':0,'accepted_parent_stage_repeats':0,'diagnostic_object_used':False,'full_history_lower_bound_seconds':spec['full_history_lower_bound_seconds'],'comparable_native_history_seconds':spec['comparable_native_history_seconds'],'earliest_overhead':'UNKNOWN','P196':'UNDECIDED'}))
print(json.dumps({'status':'PASS_DISABLED_CANONICAL_CONTINUATION_AFTER_COMPLETE_DIAGNOSTIC','checks':len(checks),'failed':0,'runner_inverse_groups':len(delta['edits']),'input_inverse_groups':len(input_delta),'history_inverse_groups':len(history_delta),'objects':65,'runtime':1476,'sources':2,'native_runs':0}))
