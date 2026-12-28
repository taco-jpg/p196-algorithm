from pathlib import Path
from decimal import Decimal
import hashlib, json, math, os, re, resource, signal, subprocess, time

root=Path(__file__).resolve().parent
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
objects=root/'objects';source=root/'source';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}

def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')
def check_static():
    assert len(inputs['objects'])==125 and len(inputs['runtime_and_standard'])==1476
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    return {'input_objects':125,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}
def check_generated():
    for name,binding in report['generated_objects'].items():assert pin(objects/(name.replace('.','/')+'.olean'))==binding,name
def axiom_reports(path,names):
    text=path.read_text();position=0;out=[]
    for name in names:
        match=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*").match(text,position)
        assert match is not None,{'log':str(path),'expected':name,'position':position}
        axioms={x.strip() for x in (match.group(1) or '').split(',') if x.strip()}
        assert axioms<={'propext','Classical.choice','Quot.sound'} and 'sorryAx' not in text
        out.append({'name':name,'axioms':sorted(axioms)});position=match.end()
    assert position==len(text),{'log':str(path),'unexpected_tail':text[position:position+200]}
    return out

assert authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==5
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==468 and authority['task']['fence']==5
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='28fbeb409e4977fa9ee91ffd2f66a0f1fbc12bf0'
assert authority['source_readback']==inputs['source_readback']=='06a222e5b71041f7ecbf378cbe8a8359cdaf566e'
assert inputs['source_root']=='research/checkpoints/f86-fourteen-return-private-binder-repair180'
assert authority['baseline_source_review']=='c5028a4238d253656af8d94cf3deb8d5bc19e493'
assert authority['baseline_source_review_readback']=='b8ed1b5e546b8ff521738e5d3b8f379c4dd76a49'
assert authority['root_control_review_source']==publication['approved_preparation_commit']
assert re.fullmatch(r'[0-9a-f]{40}',authority['root_control_review_source'])
baseline_source_review=json.loads((root/'BASELINE_SOURCE_REVIEW.json').read_text())
baseline_source_review_binding=json.loads((root/'BASELINE_SOURCE_REVIEW_BINDING.json').read_text())
assert baseline_source_review_binding['review_commit']==authority['baseline_source_review']
assert baseline_source_review_binding['review_readback']==authority['baseline_source_review_readback']
assert baseline_source_review_binding['review_binding']==pin(root/'BASELINE_SOURCE_REVIEW.json')
assert baseline_source_review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_PENDING'
assert baseline_source_review['source']['commit']=='bf170ac8027b01c8e12a0fa8fedab6004e9762d8' and baseline_source_review['source']['root']=='research/checkpoints/f86-phase-b-fourteen-matched-nine-return-source178'
assert baseline_source_review['readback']['commit']=='44bfc00d22d3dda394562de0e602a5f848b97b8d'
assert baseline_source_review['public_arities']==[24,19,31,50]
assert baseline_source_review['old_suite_runs']==baseline_source_review['finite_enumerations']==baseline_source_review['native_runs']==0
assert baseline_source_review['actual_complete_guarded_parent']['leading12_exact'] is True
assert baseline_source_review['actual_complete_guarded_parent']['whole_parent_tail_retained'] is True
assert baseline_source_review['original_guards']=={'leading':12,'later':5}
assert all(x['telescope_exact'] and x['guards_exact'] and x['whole_parent_tail_retained'] for x in baseline_source_review['literal_checks'])
assert authority['root_source_review']=='e425e975d948d682e4091ec9714bb95f3b65fe0c'
assert authority['root_source_review_readback']=='30f6e77f2198618f10deefc9e5a24d83f1ca14b4'
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
source_review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert source_review_binding['review_commit']==authority['root_source_review']
assert source_review_binding['review_readback']==authority['root_source_review_readback']
assert source_review_binding['review_binding']==pin(root/'SOURCE_REVIEW.json')
assert source_review['status']=='PASS_INDEPENDENT_EXACT_PRIVATE_BINDER_SOURCE_REPAIR_NATIVE_PENDING'
assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']
assert source_review['source_readback']['commit']==inputs['source_readback']
assert source_review['native_runs']==0 and source_review['native_acceptance'] is False and source_review['control_approval'] is False
assert source_review['data']['failed']==0 and source_review['data']['passed']==125
assert source_review['data']['old_suite_runs']==source_review['data']['author_suite_runs']==0
assert source_review['reused_genuine_parent_review']['commit']==authority['baseline_source_review']
assert source_review['reused_genuine_parent_review']['readback']==authority['baseline_source_review_readback']
assert source_review['reused_genuine_parent_review']['source']=='bf170ac8027b01c8e12a0fa8fedab6004e9762d8'
assert source_review['reused_genuine_parent_review']['source_readback']=='44bfc00d22d3dda394562de0e602a5f848b97b8d'
assert {k:source_review['reused_genuine_parent_review'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}==pin(root/'BASELINE_SOURCE_REVIEW.json')
assert [x['declaration'] for x in source_review['exact_changes']]==['matched_eight_not_head','next_base_nonhead']
assert all(x['argument_type_and_result_unchanged'] is True for x in source_review['exact_changes'])
assert source_review['exact_source_before']==pin(root/'reference/PRIOR_GENERIC_SOURCE.lean.txt')
assert source_review['exact_source_after']==inputs['sources']['generic_source']['binding']
for current_source in inputs['sources'].values():
    assert source_review['whole_source_and_audit_bindings']['source/'+current_source['relative_path']]==current_source['binding']
source_correction=json.loads((root/'SOURCE_CORRECTION.json').read_text())
assert source_correction['prior_source']==baseline_source_review['source']['commit']
assert source_correction['prior_source_readback']==baseline_source_review['readback']['commit']
assert source_correction['source_before']==source_review['exact_source_before']
assert source_correction['source_after']==source_review['exact_source_after']
assert source_correction['whole_inverse'] and source_correction['unchanged_other_three_files']
assert source_correction['all_public_statements_and_proofs_unchanged'] and source_correction['all_literal_audits_unchanged']
assert source_correction['private_proof_bodies_unchanged'] and source_correction['private_assumption_types_unchanged']
assert source_correction['compiler_options_unchanged'] and source_correction['public_arities']==[24,19,31,50]
assert len(source_correction['edits'])==2 and source_correction['native_runs']==0
assert authority['prior_consumed_seconds']=='1313.9144862089926'
assert authority['separate_phase_b_seconds']=='191.541972642'
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert control_review['approved_preparation_commit']==publication['approved_preparation_commit']
assert authority['new_processes_allowed']==6 and authority['limits']==limits
assert authority['root_review_complete'] is True
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [('runner','verify_six_stages.py'),('inputs','INPUT_BINDINGS.json'),
                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),
                    ('source_review','SOURCE_REVIEW.json'),('source_review_binding','SOURCE_REVIEW_BINDING.json'),
                    ('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json'),
                    ('checked_parent_reuse','CHECKED_MATCHED_EXIT_REUSE.json'),
                    ('checked_parent_report','reference/CheckedMatchedExit/LEAN_VERIFICATION.json'),
                    ('baseline_source_review','BASELINE_SOURCE_REVIEW.json'),
                    ('baseline_source_review_binding','BASELINE_SOURCE_REVIEW_BINDING.json'),
                    ('source_correction','SOURCE_CORRECTION.json'),('source_inverse','SOURCE_EXACT_INVERSE.json'),
                    ('closed_first_report','reference/FailedFirstAttempt/LEAN_VERIFICATION.json'),
                    ('closed_first_binding','FAILED_FIRST_ATTEMPT_BINDING.json'),
                    ('closed_first_log','reference/FailedFirstAttempt/01_compile.log'),
                    ('closed_first_resource','reference/FailedFirstAttempt/01_compile.resource.json'),
                    ('closed_first_terminal','reference/FailedFirstAttempt/EXEC_TERMINAL_RECEIPT.json'),
                    ('closed_first_root_review','reference/FailedFirstAttempt/ROOT_ACTUAL_FAILURE_REVIEW.json')]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
module=inputs['module'];assert module=='SeventeenOneU26OneFourteenMatchedReturn'
assert inputs['explicit_imports']==['SeventeenOneU26OneMatchedExitConnection', 'EightSeventeenFourteenMatchedReturn']
assert inputs['explicit_project_imports']==inputs['explicit_imports']
for fresh_module in ['EightSeventeenFourteenMatchedReturn', 'SeventeenOneU26OneFourteenMatchedReturn']:
    assert not (objects/(fresh_module+'.olean')).exists()
prior=Decimal(history['prior_consumed_seconds'])
assert prior==Decimal('1313.9144862089926') and history['cost_reset'] is False
assert history['separate_phase_b_seconds']=='191.541972642'
assert history['separate_phase_b_history']['full_component_seconds']=='191.541972642'
assert history['ledgers_not_silently_combined'] is True
assert history['new_component_prior_seconds']=='28.975760215' and history['accepted_parent_replays']==0
parent_reuse=json.loads((root/'CHECKED_MATCHED_EXIT_REUSE.json').read_text())
parent_run=json.loads((root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json').read_text())
assert parent_reuse['status']=='PASS_SIX_STAGE_PARENT_WITHOUT_REEXECUTION'
assert parent_reuse['repeat_stages_allowed']==0 and parent_reuse['report_binding']==pin(root/'reference/CheckedMatchedExit/LEAN_VERIFICATION.json')
assert parent_reuse['source_commit']==parent_run['source_commit']=='f184b76f9ed796b56773452606522f5068ad0f80'
assert parent_run['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert parent_run['native_processes_started']==6 and len(parent_run['stages'])==6 and parent_run['accepted_parent_stages_rerun']==0
assert parent_run['all_column50_seconds']==history['closed_parent']['all_column50_seconds']=='1284.9387259939926'
assert sum((Decimal(x['seconds']) for x in parent_run['stages']),Decimal(0))==Decimal(parent_run['current_charge_seconds'])
assert Decimal(parent_run['prior_consumed_seconds'])+Decimal(parent_run['current_charge_seconds'])==Decimal(parent_run['all_column50_seconds'])
assert history['closed_parent']['report_binding']==parent_reuse['report_binding']
assert history['closed_parent']['candidate']==parent_reuse['candidate']
assert parent_reuse['objects']==parent_run['generated_objects']
for parent_module in ['EightSeventeenMatchedExitConnection','SeventeenOneU26OneMatchedExitConnection']:
    parent_rows=[x for x in inputs['objects'] if x['module']==parent_module]
    assert len(parent_rows)==1 and parent_rows[0]['binding']==parent_reuse['objects'][parent_module]
    saved=[x for x in parent_run['stages'] if x['module']==parent_module]
    assert [x['stage'] for x in saved]==['compile','official_replay','literal_audit']
    assert all(x['returncode']==0 and x['timed_out'] is False and x['object']==parent_rows[0]['binding'] for x in saved)
assert not {'EightSeventeenFourteenMatchedReturn','SeventeenOneU26OneFourteenMatchedReturn'} & {x['module'] for x in inputs['objects']}
failed_first=json.loads((root/'reference/FailedFirstAttempt/LEAN_VERIFICATION.json').read_text())
failed_binding=json.loads((root/'FAILED_FIRST_ATTEMPT_BINDING.json').read_text())
failed_review=json.loads((root/'reference/FailedFirstAttempt/ROOT_ACTUAL_FAILURE_REVIEW.json').read_text())
assert failed_binding['candidate']['commit']==source_correction['failure']=='814400f02a957568ddda28eb7614f1243dd9f151'
assert failed_binding['candidate']['readback']==source_correction['failure_readback']=='6ffc40f0ea61d9a1e1ea6bb53a738b48b483d2a1'
assert failed_binding['report_binding']==pin(root/'reference/FailedFirstAttempt/LEAN_VERIFICATION.json')
assert failed_binding['log_binding']==pin(root/'reference/FailedFirstAttempt/01_compile.log')
assert failed_binding['resource_binding']==pin(root/'reference/FailedFirstAttempt/01_compile.resource.json')
assert failed_binding['terminal_binding']==pin(root/'reference/FailedFirstAttempt/EXEC_TERMINAL_RECEIPT.json')
assert failed_binding['review_binding']==pin(root/'reference/FailedFirstAttempt/ROOT_ACTUAL_FAILURE_REVIEW.json')
assert failed_first['status']=='FAILED' and failed_first['native_processes_started']==1 and len(failed_first['stages'])==1
assert failed_first['generated_objects']=={} and failed_first['accepted_parent_stages_rerun']==0
assert failed_first['source_commit']==baseline_source_review['source']['commit']
assert failed_first['source_readback']==baseline_source_review['readback']['commit']
assert failed_first['input_bindings']==pin(root/'baseline/INPUT_BINDINGS.json')
assert failed_first['history']==history['prior_preparation_history']
assert failed_first['sources']['generic_source']['binding']==source_correction['source_before']
failed_stage=failed_first['stages'][0]
assert failed_stage['module']=='EightSeventeenFourteenMatchedReturn' and failed_stage['stage']=='compile'
assert failed_stage['returncode']==1 and failed_stage['timed_out'] is False and failed_stage['object'] is None
assert failed_stage['log_binding']==failed_binding['log_binding'] and failed_stage['resource_binding']==failed_binding['resource_binding']
assert failed_stage['input_postcheck']=={'input_objects':125,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}
assert failed_stage['resources']=={'affinity':[3],'cpu':[60,60],'file_bytes':[67108864,67108864],'memory':[8589934592,8589934592],'stack':[67108864,67108864]}
assert failed_review['status']=='ACTUAL_FIRST_COMPILE_FAILED_UNUSED_PRIVATE_BINDERS'
assert failed_review['session']==54770 and failed_review['closed'] is True
assert failed_review['accepted_objects']==failed_review['replay_runs']==failed_review['literal_audit_runs']==0
assert failed_review['resource_limits']==limits and failed_review['cost_reset'] is False
assert source_review['failure']['report_binding']==failed_binding['report_binding']
assert source_review['failure']['log_binding']==failed_binding['log_binding']
assert source_review['failure']['terminal_binding']==failed_binding['terminal_binding']
assert history['closed_failed_attempt']['report_binding']==failed_binding['report_binding']
assert Decimal(failed_first['prior_consumed_seconds'])==Decimal(parent_run['all_column50_seconds'])
assert failed_first['current_charge_seconds']==history['new_component_prior_seconds']=='28.975760215'
assert sum((Decimal(x['seconds']) for x in failed_first['stages']),Decimal(0))==Decimal(failed_first['current_charge_seconds'])
assert Decimal(failed_first['prior_consumed_seconds'])+Decimal(failed_first['current_charge_seconds'])==prior
assert failed_first['all_column50_seconds']==failed_review['new_column_seconds']==str(prior)
assert source_correction['current_column_seconds']==str(prior)
assert history['lower_history_included'] is False and history['original153_history_included'] is False
precheck=check_static()
report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_consumed_seconds':str(prior),'current_charge_seconds':'0','all_column50_seconds':str(prior),
    'components':{},'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],
    'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,
    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
env=dict(os.environ);env.update(inputs['search_path'])
component_specs=[['EightSeventeenFourteenMatchedReturn','generic_source','generic_audit',['same_eight_low111_high000_nine','same_phase_b_fourteen_matched_return','same_complete_phase_b_fourteen_return'],['literal_same_eight_low111_high000_nine','literal_same_phase_b_fourteen_matched_return','literal_same_complete_phase_b_fourteen_return']],['SeventeenOneU26OneFourteenMatchedReturn','source','audit',['same_u26_one_phase_b_fourteen_return'],['literal_same_u26_one_phase_b_fourteen_return']]]
assert inputs['component_order']==[x[0] for x in component_specs]
stages=[]
for index,(name,source_key,audit_key,endpoints,audit_queries) in enumerate(component_specs):
    first=index*3+1
    stages.extend([
      (f'{first:02d}_compile',name,'compile',[str(lean),*flags,'-o',str(objects/(name+'.olean')),inputs['sources'][source_key]['relative_path']],['P196.Research.'+name+'.'+endpoint for endpoint in endpoints]),
      (f'{first+1:02d}_official_replay',name,'official_replay',[str(checker),name],[]),
      (f'{first+2:02d}_literal_audit',name,'literal_audit',[str(lean),*flags,inputs['sources'][audit_key]['relative_path']],audit_queries)])
current_charge=Decimal(0)
active=None
process=None
try:
    for label,name,kind,command,queries in stages:
        assert authority['task']['expiresAt']>time.time_ns()//1000000, 'Task lease expired before next launch'
        stage_begin=stamp();process=None;code=None
        active={'label':label,'module':name,'stage':kind,'command':command,'stage_begin':stage_begin,
                'charge_applied':False,'launch_started':False,'process_returned':False}
        report['inflight']=active;save()
        check_static();check_generated();static_pre_end=stamp()
        elapsed_pre=Decimal(static_pre_end['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000)
        wall=Decimal(60)
        resource_file=root/(label+'.resource.json')
        def setup():
            os.setsid();os.sched_setaffinity(0,{3})
            resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
            measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
                'affinity':sorted(os.sched_getaffinity(0))}
            assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[3]}
            with resource_file.open('x') as f:json.dump(measured,f,sort_keys=True)
        log=root/(label+'.log');before=resource.getrusage(resource.RUSAGE_CHILDREN);timed_out=False;cleanup_start=None;cleanup_end=None
        launch_start=stamp()
        active['launch_start']=launch_start;active['launch_started']=True;save()
        with log.open('xb') as out:
            process=subprocess.Popen(command,cwd=source,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup)
            report['native_processes_started']+=1;launch_end=stamp();wait_start=stamp()
            active['launch_end']=launch_end;active['pid']=process.pid;save()
            try:code=process.wait(timeout=float(wall));wait_end=stamp()
            except subprocess.TimeoutExpired:
                wait_end=stamp();timed_out=True;cleanup_start=stamp();os.killpg(process.pid,signal.SIGKILL);code=process.wait();cleanup_end=stamp()
        active['process_returned']=True;active['returncode']=code;active['timed_out']=timed_out;active['wait_end']=wait_end;save()
        after=resource.getrusage(resource.RUSAGE_CHILDREN);post_start=stamp();post=check_static();check_generated();query_results=[]
        object_path=objects/(name.replace('.','/')+'.olean');object_binding=pin(object_path) if object_path.exists() else None
        if code==0 and not timed_out:
            if kind=='compile':assert object_binding is not None;report['generated_objects'][name]=object_binding
            else:assert object_binding==report['generated_objects'][name]
            if kind=='official_replay':assert log.read_bytes()==b''
            else:query_results=axiom_reports(log,queries)
        finish=stamp();charge=Decimal(finish['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000);current_charge+=charge;active['charge_applied']=True
        record={'label':label,'module':name,'stage':kind,'command':command,'cwd':str(source),'returncode':code,'timed_out':timed_out,
            'wall_wait_limit_seconds':str(wall),'seconds':str(charge),'log':log.name,'log_binding':pin(log),
            'object':object_binding,'resource_file':resource_file.name,'resources':json.loads(resource_file.read_text()),
            'resource_binding':pin(resource_file),'input_postcheck':post,'query_reports':query_results,
            'phase_timestamps':{'stage_begin':stage_begin,'static_precheck_end':static_pre_end,'launch_start':launch_start,'launch_end':launch_end,
                'wait_start':wait_start,'wait_end':wait_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,
                'postcheck_start':post_start,'stage_end':finish},
            'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,
            'launch_seconds':(launch_end['monotonic_ns']-launch_start['monotonic_ns'])/1e9,
            'timeout_cleanup_seconds':None if cleanup_start is None else (cleanup_end['monotonic_ns']-cleanup_start['monotonic_ns'])/1e9,
            'child_cpu_delta':{'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime},
            'child_maxrss_cumulative_kib':after.ru_maxrss}
        report['stages'].append(record);report['current_charge_seconds']=str(current_charge)
        report['all_column50_seconds']=str(prior+current_charge)
        report.pop('inflight',None);active=None
        if code!=0 or timed_out:report['status']='FAILED';save();print(json.dumps(record),flush=True);break
        if kind=='literal_audit':report['components'][name]={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding}
        save();print(json.dumps(record),flush=True)
    else:
        report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT';save()
except BaseException as exc:
    if process is not None and process.poll() is None:
        try:os.killpg(process.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        process.wait()
    if active is not None:
        end=stamp();partial=dict(active);partial['stage_end']=end
        if not active['charge_applied']:
            charge=Decimal(end['monotonic_ns']-active['stage_begin']['monotonic_ns'])/Decimal(1000000000);current_charge+=charge
            partial['seconds']=str(charge)
        partial['wrapper_exception']=True
        if process is not None:partial['returncode']=process.returncode
        log_path=root/(active['label']+'.log')
        if log_path.exists():partial['log']=log_path.name;partial['log_binding']=pin(log_path)
        partial['object_exists']=(objects/(active['module'].replace('.','/')+'.olean')).exists()
        report['stages'].append(partial);report.pop('inflight',None)
    report['current_charge_seconds']=str(current_charge);report['all_column50_seconds']=str(prior+current_charge)
    report['status']='WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)};save();raise
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],
                  'all_column50_seconds':report['all_column50_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)
