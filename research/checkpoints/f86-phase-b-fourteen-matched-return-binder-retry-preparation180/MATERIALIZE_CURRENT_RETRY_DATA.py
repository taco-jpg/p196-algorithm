from pathlib import Path
from decimal import Decimal
import ast, copy, hashlib, json, os
root=Path(__file__).resolve().parent
spec=json.loads((root/'RETRY_BUILD_SPEC.json').read_text())
bundle=json.loads((root/'LOCAL_BODY_BUNDLE.json').read_text())
assert str(root)==spec['directory']
checks=[]
def ck(name,value,detail=None):
    checks.append({'id':name,'pass':bool(value),'detail':detail})
    if not value: raise AssertionError(name)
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
    ck('body:'+path,pin_bytes(text.encode())==bundle['bindings'][path])
    write(path,text)
(root/'objects').mkdir(exist_ok=True)
ck('empty-new-output-directory',not any((root/'objects').iterdir()))
ck('no-native-record',not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists())
old_input_text=read('baseline/INPUT_BINDINGS.json')
old_inputs=json.loads(old_input_text)
old_history_text=read('baseline/PRIOR_ATTEMPT_HISTORY.json')
old_history=json.loads(old_history_text)
ck('old-input-raw-json-roundtrip',dumps(old_inputs)==old_input_text)
ck('old-history-raw-json-roundtrip',dumps(old_history)==old_history_text)
inputs=copy.deepcopy(old_inputs)
inputs['status']='DISABLED_CURRENT_BINDER_RETRY'
inputs['source_commit']=spec['source']['commit']
inputs['source_readback']=spec['source_readback']['commit']
inputs['source_root']=spec['source']['root']
for key,row in inputs['sources'].items():
    new=root/'source'/row['relative_path']
    row['path']=str(new);row['binding']=pin(new)
    os.chmod(new,row['permissions'])
inputs['search_path']['LEAN_PATH']=str(root/'objects')+':'+old_inputs['search_path']['LEAN_PATH']
inputs['input_object_custody']={'reuse':'Exact existing 125 accepted objects are read in place; no object copy, provider operation, or accepted stage rerun.','baseline_directory':spec['baseline_directory'],'output_directory':str(root/'objects'),'new_output_objects_are_not_inputs':True}
write('INPUT_BINDINGS.json',dumps(inputs))
closed=json.loads(read('reference/FailedFirstAttempt/LEAN_VERIFICATION.json'))
closed_binding=json.loads(read('FAILED_FIRST_ATTEMPT_BINDING.json'))
history=copy.deepcopy(old_history)
history['status']='COMPLETE_HISTORY_THROUGH_FAILED_FIRST_FOURTEEN_RETURN_COMPILE'
history['prior_consumed_seconds']=spec['column_seconds']
history['new_component_prior_seconds']=spec['same_component_spent_seconds']
history['closed_failed_attempt']=closed_binding
history['prior_preparation_history']=old_history
write('PRIOR_ATTEMPT_HISTORY.json',dumps(history))
def top_delta(a,b):
    rows=[]
    for key in list(a)+[k for k in b if k not in a]:
        if key not in a or key not in b or a[key]!=b[key]:
            rows.append({'key':key,'before_present':key in a,'after_present':key in b,'before':a.get(key),'after':b.get(key)})
    return rows
def reverse_top(current,changes):
    v=copy.deepcopy(current)
    for e in reversed(changes):
        ck('delta-current:'+e['key'],(e['key'] in v)==e['after_present'] and (not e['after_present'] or v[e['key']]==e['after']))
        if e['before_present']:v[e['key']]=e['before']
        else:del v[e['key']]
    return v
input_delta=top_delta(old_inputs,inputs);history_delta=top_delta(old_history,history)
ck('whole-input-inverse',dumps(reverse_top(inputs,input_delta))==old_input_text)
ck('whole-history-inverse',dumps(reverse_top(history,history_delta))==old_history_text)
write('INPUT_EXACT_DELTA.json',dumps({'schema':1,'baseline':pin(root/'baseline/INPUT_BINDINGS.json'),'current':pin(root/'INPUT_BINDINGS.json'),'groups':input_delta,'whole_inverse':True,'objects_unchanged':True,'runtime_unchanged':True}))
write('HISTORY_EXACT_DELTA.json',dumps({'schema':1,'baseline':pin(root/'baseline/PRIOR_ATTEMPT_HISTORY.json'),'current':pin(root/'PRIOR_ATTEMPT_HISTORY.json'),'groups':history_delta,'whole_inverse':True,'cost_reset':False}))
def large(x,path=''):
    if type(x) is int and abs(x)>2**53:return [{'path':path,'decimal':str(x)}]
    if isinstance(x,dict):return [r for k,v in x.items() for r in large(v,path+'/'+str(k))]
    if isinstance(x,list):return [r for k,v in enumerate(x) for r in large(v,path+'/'+str(k))]
    return []
ck('all-input-large-integers-exact',large(old_inputs)==large(inputs))
ck('raw-failed-report-retained',pin(root/'reference/FailedFirstAttempt/LEAN_VERIFICATION.json')==closed_binding['report_binding'])
write('EXACT_INTEGER_PRESERVATION.json',dumps({'schema':1,'method':'Python arbitrary-precision JSON; original saved report text is never reserialized.','input_integer_rows':large(old_inputs),'failed_report_integer_rows':large(closed),'native_report_exact_text':True,'raw_input_inverse_exact':True}))
ck('125-object-records-identical',inputs['objects']==old_inputs['objects'] and len(inputs['objects'])==125)
ck('1476-runtime-records-identical',inputs['runtime_and_standard']==old_inputs['runtime_and_standard'] and len(inputs['runtime_and_standard'])==1476)
for group in ['objects','runtime_and_standard']:
    for row in inputs[group]:
        expected=row['binding'] if group=='objects' else {k:row[k] for k in ['bytes','sha256','git_blob_sha1','mode']}
        assert pin(row['path'])==expected,row['path']
        assert Path(row['path']).stat().st_mode&0o777==row['permissions'],row['path']
    ck('physical-'+group,True,{'count':len(inputs[group]),'streaming_hash':True,'permissions':True})
for key,row in inputs['sources'].items():
    ck('source-physical:'+key,pin(row['path'])==row['binding'] and Path(row['path']).stat().st_mode&0o777==row['permissions'])
ck('new-output-first-search',inputs['search_path']['LEAN_PATH']==str(root/'objects')+':'+old_inputs['search_path']['LEAN_PATH'])
ck('runtime-search-rest-exact',{k:v for k,v in inputs['search_path'].items() if k!='LEAN_PATH'}=={k:v for k,v in old_inputs['search_path'].items() if k!='LEAN_PATH'})
source_scope=json.loads(read('SOURCE_CORRECTION.json'))
prior_source=read('reference/PRIOR_GENERIC_SOURCE.lean.txt');current_source=read('source/EightSeventeenFourteenMatchedReturn.lean')
forward=prior_source
for i,e in enumerate(source_scope['edits']):
    ck('source-forward-unique:'+str(i),forward.count(e['before'])==1)
    forward=forward.replace(e['before'],e['after'],1)
ck('exact-two-source-forward',forward==current_source)
inverse=current_source
for i,e in reversed(list(enumerate(source_scope['edits']))):
    ck('source-reverse-unique:'+str(i),inverse.count(e['after'])==1)
    inverse=inverse.replace(e['after'],e['before'],1)
ck('whole-source-inverse',inverse==prior_source)
ck('exact-source-pairs',pin_bytes(prior_source.encode())==source_scope['source_before'] and pin_bytes(current_source.encode())==source_scope['source_after'])
for key in ['generic_audit','source','audit']:
    ck('unchanged-other-source:'+key,inputs['sources'][key]['binding']==old_inputs['sources'][key]['binding'])
runner=read('verify_six_stages.py');old_runner=read('baseline/verify_six_stages.py');delta=json.loads(read('RUNNER_EXACT_DELTA.json'))
forward=old_runner
for i,e in enumerate(delta['edits']):
    ck('runner-forward-unique:'+str(i),forward.count(e['before'])==1)
    forward=forward.replace(e['before'],e['after'],1)
ck('whole-runner-forward',forward==runner)
inverse=runner
for i,e in reversed(list(enumerate(delta['edits']))):
    ck('runner-inverse-unique:'+str(i),inverse.count(e['after'])==1)
    inverse=inverse.replace(e['after'],e['before'],1)
ck('whole-runner-inverse',inverse==old_runner)
ck('full-stage-engine-exact',runner[runner.index('current_charge=Decimal(0)'):]==old_runner[old_runner.index('current_charge=Decimal(0)'):])
ast.parse(runner)
ck('runner-AST-only',True)
peer=json.loads(read('SOURCE_REVIEW.json'));peer_binding=json.loads(read('SOURCE_REVIEW_BINDING.json'))
baseline_peer=json.loads(read('BASELINE_SOURCE_REVIEW.json'));baseline_peer_binding=json.loads(read('BASELINE_SOURCE_REVIEW_BINDING.json'))
ck('genuine-current-peer-status',peer['status']=='PASS_INDEPENDENT_EXACT_PRIVATE_BINDER_SOURCE_REPAIR_NATIVE_PENDING')
ck('genuine-current-peer-identity',peer_binding['review_commit']==spec['peer']['candidate']['commit'] and peer_binding['review_readback']==spec['peer']['readback']['commit'])
ck('genuine-current-peer-whole',peer_binding['review_binding']==pin(root/'SOURCE_REVIEW.json') and peer_binding['readback_binding']==pin(root/'reference/SOURCE_REVIEW_READBACK.json'))
ck('current-peer-candidate',peer['candidate']==spec['source'] and peer['source_readback']['commit']==spec['source_readback']['commit'])
ck('current-root-source-pair',inputs['source_commit']==spec['source']['commit'] and inputs['source_readback']==spec['source_readback']['commit'] and inputs['source_root']==spec['source']['root'])
ck('current-peer-source-only',peer['native_runs']==0 and peer['control_approval'] is False and peer['native_acceptance'] is False)
ck('retained-authorship-disclosure',peer['independence']['unchanged_parent_author']=='/root/audit_existing' and peer['independence']['current_two_edits_author']=='Root468')
ck('baseline-peer-whole',baseline_peer_binding['review_binding']==pin(root/'BASELINE_SOURCE_REVIEW.json'))
ck('baseline-peer-source',baseline_peer['source']['commit']=='bf170ac8027b01c8e12a0fa8fedab6004e9762d8' and baseline_peer['readback']['commit']=='44bfc00d22d3dda394562de0e602a5f848b97b8d')
ck('baseline-peer-status',baseline_peer['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING')
ck('baseline-full-arities-and-guards',baseline_peer['public_arities']==[24,19,31,50] and baseline_peer['original_guards']=={'leading':12,'later':5})
ck('baseline-literal-scope',all(x['telescope_exact'] and x['guards_exact'] and x['whole_parent_tail_retained'] for x in baseline_peer['literal_checks']))
ck('baseline-full-parent',baseline_peer['actual_complete_guarded_parent']['leading12_exact'] and baseline_peer['actual_complete_guarded_parent']['whole_parent_tail_retained'])
ck('current-peer-baseline-link',peer['reused_genuine_parent_review']['commit']==baseline_peer_binding['review_commit'] and peer['reused_genuine_parent_review']['readback']==baseline_peer_binding['review_readback'])
ck('current-peer-baseline-binding',{k:peer['reused_genuine_parent_review'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}==pin(root/'BASELINE_SOURCE_REVIEW.json'))
ck('current-peer-two-edits',[x['declaration'] for x in peer['exact_changes']]==['matched_eight_not_head','next_base_nonhead'] and all(x['argument_type_and_result_unchanged'] for x in peer['exact_changes']))
for row in inputs['sources'].values():ck('current-peer-source-pin:'+row['relative_path'],peer['whole_source_and_audit_bindings']['source/'+row['relative_path']]==row['binding'])
ck('source-correction-before-and-after',peer['exact_source_before']==source_scope['source_before'] and peer['exact_source_after']==source_scope['source_after'])
ck('source-correction-unchanged-options',source_scope['compiler_options_unchanged'] and source_scope['private_proof_bodies_unchanged'] and source_scope['private_assumption_types_unchanged'])
ck('source-correction-public-scope',source_scope['all_public_statements_and_proofs_unchanged'] and source_scope['all_literal_audits_unchanged'])
for filename,field in [('01_compile.log','log_binding'),('01_compile.resource.json','resource_binding'),('EXEC_TERMINAL_RECEIPT.json','terminal_binding'),('ROOT_ACTUAL_FAILURE_REVIEW.json','review_binding')]:
    ck('closed-binding:'+filename,pin(root/'reference/FailedFirstAttempt'/filename)==closed_binding[field])
failed_stage=closed['stages'][0]
ck('closed-original-first-attempt',closed['status']=='FAILED' and len(closed['stages'])==1 and closed['native_processes_started']==1)
ck('closed-concrete-failure-no-output',failed_stage['returncode']==1 and failed_stage['timed_out'] is False and failed_stage['object'] is None and closed['generated_objects']=={})
ck('closed-current-module',failed_stage['module']=='EightSeventeenFourteenMatchedReturn' and failed_stage['stage']=='compile')
ck('closed-input-map',closed['input_bindings']==pin(root/'baseline/INPUT_BINDINGS.json') and closed['sources']==old_inputs['sources'])
ck('closed-history-exact',closed['history']==old_history)
ck('closed-source-scope',closed['source_commit']==baseline_peer['source']['commit'] and closed['source_readback']==baseline_peer['readback']['commit'])
ck('closed-log-exact',failed_stage['log_binding']==closed_binding['log_binding'])
ck('closed-resource-exact',failed_stage['resource_binding']==closed_binding['resource_binding'] and failed_stage['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]})
ck('closed-input-postcheck',failed_stage['input_postcheck']=={'input_objects':125,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True})
closed_log=read('reference/FailedFirstAttempt/01_compile.log')
ck('closed-two-unused-diagnostics',closed_log.count(': error:')==2 and 'unused variable '+chr(96)+'hb'+chr(96) in closed_log and 'unused variable '+chr(96)+'bit'+chr(96) in closed_log)
ck('closed-current-cost',closed['current_charge_seconds']==spec['same_component_spent_seconds'] and closed['all_column50_seconds']==spec['column_seconds'])
ck('closed-cost-arithmetic',Decimal(closed['prior_consumed_seconds'])+sum((Decimal(x['seconds']) for x in closed['stages']),Decimal(0))==Decimal(spec['column_seconds']))
ck('closed-no-parent-repeat',closed['accepted_parent_stages_rerun']==0)
reuse=json.loads(read('CHECKED_MATCHED_EXIT_REUSE.json'));parent=json.loads(read('reference/CheckedMatchedExit/LEAN_VERIFICATION.json'))
ck('accepted-parent-whole-report',reuse['report_binding']==pin(root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json'))
ck('accepted-parent-status',reuse['status']=='PASS_SIX_STAGE_PARENT_WITHOUT_REEXECUTION' and parent['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT')
ck('accepted-parent-no-repeat',reuse['repeat_stages_allowed']==0 and parent['accepted_parent_stages_rerun']==0)
ck('accepted-parent-six-stages',parent['native_processes_started']==6 and len(parent['stages'])==6)
ck('accepted-parent-before-failure',parent['all_column50_seconds']==closed['prior_consumed_seconds']=='1284.9387259939926')
ck('accepted-parent-cost-arithmetic',Decimal(parent['prior_consumed_seconds'])+Decimal(parent['current_charge_seconds'])==Decimal(parent['all_column50_seconds']))
ck('accepted-parent-historical-join',history['closed_parent']['report_binding']==reuse['report_binding'] and history['closed_parent']['candidate']==reuse['candidate'])
for module in ['EightSeventeenMatchedExitConnection','SeventeenOneU26OneMatchedExitConnection']:
    rows=[x for x in inputs['objects'] if x['module']==module];stages=[x for x in parent['stages'] if x['module']==module]
    ck('accepted-parent-object:'+module,len(rows)==1 and rows[0]['binding']==reuse['objects'][module])
    ck('accepted-parent-stages:'+module,[x['stage'] for x in stages]==['compile','official_replay','literal_audit'] and all(x['returncode']==0 and not x['timed_out'] and x['object']==rows[0]['binding'] for x in stages))
ck('new-modules-not-accepted-inputs',not set(inputs['component_order'])&{x['module'] for x in inputs['objects']})
ck('new-modules-not-old-output-files',all(not (Path(spec['baseline_directory'])/'objects'/(x+'.olean')).exists() for x in inputs['component_order']))
ck('separate-ledgers',history['separate_phase_b_seconds']=='191.541972642' and history['separate_phase_b_history']['full_component_seconds']=='191.541972642' and history['ledgers_not_silently_combined'] is True)
ck('no-other-history-mixed',history['lower_history_included'] is False and history['original153_history_included'] is False)
authority=json.loads(read('PRELAUNCH_AUTHORITY.json'));publication=json.loads(read('PRELAUNCH_PUBLICATION.json'));contract=json.loads(read('ACTIVATION_CONTRACT.json'))
ck('disabled-authority',authority['native_enabled'] is False and authority['new_processes_allowed']==0 and authority['root_review_complete'] is False)
ck('exact-current-authority-source',authority['source_commit']==inputs['source_commit'] and authority['source_readback']==inputs['source_readback'])
ck('exact-current-authority-peer',authority['root_source_review']==peer_binding['review_commit'] and authority['root_source_review_readback']==peer_binding['review_readback'])
ck('exact-baseline-authority-peer',authority['baseline_source_review']==baseline_peer_binding['review_commit'] and authority['baseline_source_review_readback']==baseline_peer_binding['review_readback'])
ck('same-task-f5',authority['agent']==468 and authority['fence']==5 and authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation')
ck('same-exact-caps',authority['limits']=={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3})
ck('current-cost-authority',authority['prior_consumed_seconds']==spec['column_seconds'] and authority['separate_phase_b_seconds']==spec['separate_phase_b_seconds'])
ck('no-enabled-publication',publication['commit'] is None and publication['approved_preparation_commit'] is None)
ck('acyclic-activation-contract',contract['acyclic'] is True and contract['external_publication']['approved_preparation_commit']=='Existing disabled preparation commit')
for row in contract['external_publication']['exact_file_pins']:ck('current-external-pin-file:'+row['field'],(root/row['file']).is_file())
ck('strict-failure-boundary',contract['stop_first_failure'] is True and contract['automatic_retry'] is False and contract['accepted_parent_replays']==0)
ck('source-review-not-current-controls',json.loads(read('ROOT_CURRENT_CONTROL_REVIEW.json'))['status']=='PENDING_ROOT_CURRENT_CONTROL_REVIEW')
write('CURRENT_SOURCE_BINDINGS.json',dumps({'schema':1,'source':spec['source'],'source_readback':spec['source_readback'],'files':inputs['sources'],'current_two_edit_peer':spec['peer']['candidate'],'unchanged_math_peer':peer['reused_genuine_parent_review'],'scope':'SOURCE_ONLY_UNCOMPILED_CURRENT_RETRY'}))
write('CURRENT_PHYSICAL_BINDINGS.json',dumps({'schema':1,'status':'PASS_CURRENT_PHYSICAL_IDENTITIES','objects':125,'runtime':1476,'sources':4,'objects_read_in_place':True,'objects_copied':0,'all_permissions_match':True,'hashing':'streaming','native_runs':0}))
write('CURRENT_DATA_REPORT.json',dumps({'schema':1,'status':'PASS_DISABLED_BINDER_RETRY_CURRENT_DATA','count':len(checks),'failed':0,'checks':checks,'runner_inverse_groups':len(delta['edits']),'input_inverse_groups':len(input_delta),'history_inverse_groups':len(history_delta),'physical_objects':125,'runtime_entries':1476,'sources':4,'native_runs':0,'runner_imported_or_executed':False,'historical_suite_reruns':0,'accepted_parent_stage_repeats':0,'column_seconds':spec['column_seconds'],'separate_phase_b_seconds':spec['separate_phase_b_seconds'],'P196':'UNDECIDED'}))
print(json.dumps({'status':'PASS_DISABLED_BINDER_RETRY_CURRENT_DATA','checks':len(checks),'failed':0,'runner_inverse_groups':len(delta['edits']),'input_inverse_groups':len(input_delta),'history_inverse_groups':len(history_delta),'objects':125,'runtime':1476,'sources':4,'native_runs':0}))
