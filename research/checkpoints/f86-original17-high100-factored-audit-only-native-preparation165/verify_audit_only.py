from pathlib import Path
from decimal import Decimal
import hashlib, json, math, os, re, resource, signal, subprocess, time

root=Path(__file__).resolve().parent
runner_entry={'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def load_control(name):
    try:return json.loads((root/name).read_text())
    except BaseException as exc:
        charge=Decimal(time.monotonic_ns()-runner_entry['monotonic_ns'])/Decimal(1000000000)
        prior_setup=Decimal('1105.710400911997596')
        failure={'schema':1,'status':'CONTROL_LOAD_FAILED_NO_NATIVE','file':name,
            'exception':{'type':type(exc).__name__,'message':str(exc)},'native_processes_started':0,
            'attempt_begin':runner_entry,'current_charge_seconds':str(charge),
            'all_attempts_seconds':str(prior_setup+charge),'remaining_seconds':str(Decimal(1200)-prior_setup-charge),
            'charge_scope':'Wrapper entry through failure charge snapshot; final failure serialization excluded.'}
        (root/'CONTROL_LOAD_FAILURE.json').write_text(json.dumps(failure,indent=2)+'\n')
        raise
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
SOURCE_COMMIT='8b56448b42b6eeef71ac52a61311c21d59e08fdc'
SOURCE_ROOT='research/checkpoints/f86-original-seventeen-same-witness-six-high100-source'
SOURCE_READBACK='2da6000f189aa3821f8d6cfd4e59afd0a1d97820'
SOURCE_READBACK_ROOT=SOURCE_ROOT+'-readback'
TASK_ID='p196-f86-original17-same-witness-six-high100-attachment'
AUDIT_COMMIT='5d6f67619c485bb8d7b81d54f7937c8b09c8f3d3'
AUDIT_ROOT='research/checkpoints/f86-original17-high100-literal-five-factor-audit-proposal165'
AUDIT_READBACK='08fa2142e67b5cdbe3b346aa6ef40aa8f10c485b'
AUDIT_READBACK_ROOT=AUDIT_ROOT+'-readback'
FIRST_ATTEMPT_COMMIT='664b0e85c030da3ab7753b12b7e76967f3d847e4'
FIRST_ATTEMPT_ROOT='research/checkpoints/f86-original-seventeen-high100-first-audit-timeout165'
inputs=load_control('INPUT_BINDINGS.json')
history=load_control('PRIOR_ATTEMPT_HISTORY.json')
authority=load_control('PRELAUNCH_AUTHORITY.json')
publication=load_control('PRELAUNCH_PUBLICATION.json')
source_publication=load_control('SOURCE_PUBLICATION_BINDINGS.json')
source_readback=load_control('SOURCE_READBACK.json')
audit_publication=load_control('AUDIT_PROPOSAL_BINDINGS.json')
audit_readback=load_control('AUDIT_PROPOSAL_READBACK.json')
prior_report=load_control('history/first_attempt/LEAN_VERIFICATION.json')
prior_root_review=load_control('history/first_attempt/ROOT_CLOSED_REVIEW.json')
objects=root/'objects';source=root/'source';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1}

prior=Decimal(history['prior_consumed_seconds']);ceiling=Decimal(history['ceiling_seconds'])
attempt_begin=runner_entry;current_charge=Decimal(0);report=None;process=None;active=None
class SharedBudgetExhausted(RuntimeError):pass
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def elapsed():
    return Decimal(0) if attempt_begin is None else Decimal(time.monotonic_ns()-attempt_begin['monotonic_ns'])/Decimal(1000000000)
def budget_guard():
    if attempt_begin is not None and ceiling-prior-elapsed()<=Decimal(2):
        raise SharedBudgetExhausted('Shared original153 canonical budget reached the two-second shutdown reserve')
def pin(p,enforce_budget=True):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):
            if enforce_budget:budget_guard()
            s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def update_charge():
    global current_charge
    current_charge=elapsed()
    report['current_charge_seconds']=str(current_charge)
    report['all_attempts_seconds']=str(prior+current_charge)
    report['remaining_seconds']=str(ceiling-prior-current_charge)
    report['within_shared_ceiling']=prior+current_charge<=ceiling
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp'
    temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')

def check_preexisting():
    assert set(inputs['preexisting_objects'])=={inputs['module']}
    for name,row in inputs['preexisting_objects'].items():
        assert row['relative_path']==name.replace('.','/')+'.olean'
        assert Path(row['path'])==objects/row['relative_path']
        assert pin(row['path'])==row['binding'],name
        assert Path(row['path']).stat().st_mode&0o777==row['permissions']
        assert row['binding']==prior_report['generated_objects'][name]==prior_root_review['generated_object']
        assert row['first_attempt_commit']==FIRST_ATTEMPT_COMMIT and row['first_attempt_root']==FIRST_ATTEMPT_ROOT

def check_static():
    assert len(inputs['objects'])==235 and len(inputs['runtime_and_standard'])==1476
    assert sum(x['kind']=='standard' for x in inputs['runtime_and_standard'])==1471
    assert sum(x['kind']=='runtime' for x in inputs['runtime_and_standard'])==5
    for x in inputs['objects']:
        budget_guard()
        assert Path(x['path'])==objects/x['relative_path'],x['path']
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        budget_guard()
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    assert set(inputs['sources'])=={'source','audit'}
    for key,x in inputs['sources'].items():
        budget_guard()
        expected=source_publication['files'][key]
        assert Path(x['path'])==source/x['relative_path']
        assert x['relative_path']==expected['native_path'] and x['candidate_path']==expected['candidate_path']
        assert x['binding']==expected['binding'] and pin(x['path'])==x['binding'],x['path']
        assert x['source_commit']==SOURCE_COMMIT and x['source_root']==SOURCE_ROOT and x['source_readback']==SOURCE_READBACK
    x=inputs['selected_audit']
    assert x==audit_publication['file']
    assert Path(x['path'])==source/x['relative_path']
    assert x['relative_path']==x['candidate_path']=='FullTypeAuditFactored.lean'
    assert x['commit']==AUDIT_COMMIT and x['root']==AUDIT_ROOT
    assert x['readback']==AUDIT_READBACK and x['readback_root']==AUDIT_READBACK_ROOT
    assert pin(x['path'])==x['binding']
    check_preexisting()
    expected={x['relative_path'] for x in inputs['objects']}|{x['relative_path'] for x in inputs['preexisting_objects'].values()}
    actual={str(p.relative_to(objects)) for p in objects.rglob('*.olean')}
    assert actual==expected and len(actual)==236
    expected_sources={x['relative_path'] for x in inputs['sources'].values()}|{inputs['selected_audit']['relative_path']}
    assert {str(p.relative_to(source)) for p in source.rglob('*.lean')}==expected_sources
    return {'input_objects':235,'preexisting_target_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':3,'exact':True,'actual_object_paths':236}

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


module=inputs['module'];endpoint=inputs['endpoint']
def validate_initial_authority():
    assert authority['native_enabled'] is True,'Disabled preparation: current Root authorization is absent'
    assert authority['agent']==468 and authority['fence']==1
    assert authority['task']['taskId']==TASK_ID and authority['task']['owner']=='bowen'
    assert authority['task']['status']=='active' and authority['task']['agentNumber']==468 and authority['task']['fence']==1
    assert authority['task']['expiresAt']>time.time_ns()//1000000
    assert authority['new_processes_allowed']==1 and authority['limits']==limits
    assert authority['review']['complete_current_source_and_controls'] is True
    assert authority['audit_selection']['selected'] is True
    assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
    assert 1 in os.sched_getaffinity(0)
    assert ceiling==1200 and prior==Decimal('1105.710400911997596')
    assert ceiling-prior==Decimal('94.289599088002404')==Decimal(history['remaining_seconds'])
    assert history['reset'] is False
    assert (objects/(module.replace('.','/')+'.olean')).exists()
    assert set(inputs['preexisting_objects'])=={module}
    assert authority['prior_result_commit']==FIRST_ATTEMPT_COMMIT
    assert authority['preexisting_object']==inputs['preexisting_objects'][module]['binding']

report={'schema':1,'status':'VALIDATING_CURRENT_AUTHORITY','source_commit':SOURCE_COMMIT,'source_root':SOURCE_ROOT,
    'source_readback':SOURCE_READBACK,'source_readback_root':SOURCE_READBACK_ROOT,
    'sources':inputs['sources'],'selected_audit':inputs['selected_audit'],'audit_proposal_commit':AUDIT_COMMIT,'audit_proposal_root':AUDIT_ROOT,'audit_proposal_readback':AUDIT_READBACK,'prelaunch_publication':publication,'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'attempt_begin':attempt_begin,
    'preexisting_objects':{n:x['binding'] for n,x in inputs['preexisting_objects'].items()},'generated_objects':{},'stages':[],'native_processes_started':0,'native_launch_attempts':0,'accepted_parent_stages_rerun':0,'source_compile_repeats':0,'official_replay_repeats':0,'prior_result_commit':FIRST_ATTEMPT_COMMIT,
    'prior_consumed_seconds':str(prior),'ceiling_seconds':str(ceiling),'current_charge_seconds':'0',
    'remaining_seconds':str(ceiling-prior),'components':{},'canonical_pool_admission':False,
    'whole5145_runtime_equivalence_claimed':False,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
def terminate_signal(signum,frame):
    raise RuntimeError('Runner received signal '+str(signum))
signal.signal(signal.SIGTERM,terminate_signal);signal.signal(signal.SIGINT,terminate_signal)

def validate_controls():
    assert inputs['source_commit']==authority['source_commit']==publication['source_commit']==SOURCE_COMMIT
    assert inputs['source_root']==authority['source_root']==publication['source_root']==SOURCE_ROOT
    assert inputs['source_readback']==authority['source_readback']==publication['source_readback']==SOURCE_READBACK
    assert inputs['source_readback_root']==authority['source_readback_root']==publication['source_readback_root']==SOURCE_READBACK_ROOT
    assert source_publication['source']['commit']==SOURCE_COMMIT and source_publication['source']['root']==SOURCE_ROOT
    assert source_publication['readback']['commit']==SOURCE_READBACK and source_publication['readback']['root']==SOURCE_READBACK_ROOT
    assert source_readback['candidate']['commit']==SOURCE_COMMIT and source_readback['candidate']['root']==SOURCE_ROOT
    assert source_readback['candidate']['tree']==source_publication['source']['tree']
    assert source_readback['candidate']['packet_tree']==source_publication['source']['packet_tree']
    assert source_readback['status']=='PASS_COMPLETE_SOURCE_ONLY_READBACK'
    assert pin(root/'SOURCE_READBACK.json')=={k:source_publication['readback']['binding'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    actual_rows={x['path']:x for x in source_readback['physical_rows']}
    for key,row in source_publication['files'].items():
        expected={k:actual_rows[row['candidate_path']][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
        assert row['binding']==expected and inputs['sources'][key]['binding']==expected
    assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
    assert re.fullmatch('[0-9a-f]{40}',publication['commit'])
    assert re.fullmatch('[0-9a-f]{40}',publication['approved_preparation_commit'])
    assert authority['approved_preparation_commit']==publication['approved_preparation_commit']
    assert re.fullmatch('[0-9a-f]{40}',authority['review']['commit'])
    assert authority['review']['commit']!=publication['commit']
    assert authority['review']['artifact_kind'] in ['prior_actual_review_artifact','reviewed_disabled_preparation']
    assert authority['review']['source_commit']==SOURCE_COMMIT and authority['review']['source_readback']==SOURCE_READBACK
    assert pin(root/'CURRENT_GENUINE_REVIEW.json')==authority['review']['binding']
    assert authority['audit_selection']['audit_commit']==AUDIT_COMMIT and authority['audit_selection']['audit_root']==AUDIT_ROOT
    assert authority['audit_selection']['audit_readback']==AUDIT_READBACK and authority['audit_selection']['audit_readback_root']==AUDIT_READBACK_ROOT
    assert authority['audit_selection']['files']=={'audit':inputs['selected_audit']['binding']}
    assert authority['audit_selection']['original_audit']==inputs['sources']['audit']['binding']
    assert authority['review']['audit_commit']==AUDIT_COMMIT and authority['review']['audit_readback']==AUDIT_READBACK
    for field,name in [('runner','verify_audit_only.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),
                       ('history','PRIOR_ATTEMPT_HISTORY.json'),('source_publication','SOURCE_PUBLICATION_BINDINGS.json'),
                       ('source_readback_body','SOURCE_READBACK.json'),('genuine_review','CURRENT_GENUINE_REVIEW.json'),
                       ('audit_publication','AUDIT_PROPOSAL_BINDINGS.json'),('audit_readback_body','AUDIT_PROPOSAL_READBACK.json'),
                       ('factoring_delta','AUDIT_FACTORING_DELTA.json'),('prior_result','history/first_attempt/LEAN_VERIFICATION.json'),
                       ('prior_root_review','history/first_attempt/ROOT_CLOSED_REVIEW.json'),('first_attempt_publication','FIRST_ATTEMPT_PUBLICATION_BINDINGS.json')]:
        assert pin(root/name)==publication[field],name
    assert audit_publication['candidate']=={'commit':AUDIT_COMMIT,'tree':'f68b524a3329a43a0c6a5c4e5f4fca448ec43183','packet_tree':'b5840fa6b4eef1fb5592392cc62abcaa29bcd05b','root':AUDIT_ROOT}
    assert audit_publication['readback']['commit']==AUDIT_READBACK and audit_publication['readback']['root']==AUDIT_READBACK_ROOT
    assert audit_readback['status']=='PASS_COMPLETE_WHOLE_READBACK'
    assert {k:audit_readback['candidate'][k] for k in ['commit','tree','packet_tree','root']}==audit_publication['candidate']
    assert pin(root/'AUDIT_PROPOSAL_READBACK.json')=={k:audit_publication['readback']['source_readback'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
    assert pin(root/'AUDIT_FACTORING_DELTA.json')==audit_publication['delta']
    actual_audit_rows={x['path']:x for x in audit_readback['validation']['actual_packet_tree']['tree'] if x['type']=='blob'}
    row=actual_audit_rows['FullTypeAuditFactored.lean']
    assert inputs['selected_audit']['binding']['git_blob_sha1']==row['sha'] and inputs['selected_audit']['binding']['bytes']==row['size'] and row['mode']=='100644'
    assert publication['audit_commit']==AUDIT_COMMIT and publication['audit_root']==AUDIT_ROOT
    assert publication['audit_readback']==AUDIT_READBACK and publication['audit_readback_root']==AUDIT_READBACK_ROOT
    assert publication['prior_result_commit']==FIRST_ATTEMPT_COMMIT
    assert inputs['first_attempt_commit']==FIRST_ATTEMPT_COMMIT and inputs['first_attempt_root']==FIRST_ATTEMPT_ROOT
    assert audit_publication['first_attempt']['commit']==FIRST_ATTEMPT_COMMIT and audit_publication['first_attempt']['root']==FIRST_ATTEMPT_ROOT
    assert pin(root/'history/first_attempt/LEAN_VERIFICATION.json')==audit_publication['first_attempt']['report']==history['first_attempt_report']
    assert pin(root/'history/first_attempt/ROOT_CLOSED_REVIEW.json')==audit_publication['first_attempt']['root_closed_review']==history['first_attempt_root_review']
    assert prior_root_review['closed_exec_session']==62968 and prior_root_review['terminal_exit_code']==1
    assert prior_report['source_commit']==SOURCE_COMMIT and prior_report['source_readback']==SOURCE_READBACK
    assert prior_report['all_attempts_seconds']==history['prior_consumed_seconds']==prior_root_review['all_attempts_seconds']
    assert prior_report['remaining_seconds']==history['remaining_seconds']==prior_root_review['remaining_seconds']
    assert [s['stage'] for s in prior_report['stages']]==['compile','official_replay','literal_audit']
    assert [s['returncode'] for s in prior_report['stages']]==[0,0,-9]
    assert not any(s['timed_out'] for s in prior_report['stages'][:2]) and prior_report['stages'][2]['timed_out']
    assert prior_report['stages'][2]['log_binding']['bytes']==0
    assert prior_report['stages'][0]['object']==prior_report['stages'][1]['object']==inputs['preexisting_objects'][module]['binding']
    assert prior_report['sources']['source']['binding']==inputs['sources']['source']['binding']
    assert prior_report['sources']['audit']['binding']==inputs['sources']['audit']['binding']
    assert inputs['original_binders']==17 and inputs['original_premises']==14 and inputs['conclusion_implications']==5 and inputs['new_premises']==0
    check_preexisting()
    expected_search={'LEAN_PATH':str(objects)+':'+str(runtime/'lean4/lib/lean'),
                     'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin'}
    assert inputs['search_path']==expected_search
    report['input_bindings']=pin(root/'INPUT_BINDINGS.json')
    report['prelaunch_authority']=pin(root/'PRELAUNCH_AUTHORITY.json')
    report['current_genuine_review']=authority['review']
    report['current_audit_selection']=authority['audit_selection']
env=dict(os.environ);env.update(inputs['search_path'])

stages=[
 ('04_factored_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['selected_audit']['relative_path']],['P196.Research.Original17SameWitnessHigh100LiteralAudit.full_quantified_high100_exact_iff',endpoint])]
assert len(stages)==1 and stages[0][2]=='literal_audit' and '-o' not in stages[0][3]

def cleanup_process():
    result={'start':stamp(),'end':None,'attempted':False,'complete':True,'returncode':None}
    if process is not None:
        result['returncode']=process.poll()
        if result['returncode'] is None:
            result['attempted']=True
            try:os.killpg(process.pid,signal.SIGKILL)
            except ProcessLookupError:pass
            try:result['returncode']=process.wait(timeout=2)
            except subprocess.TimeoutExpired:result['complete']=False
    result['end']=stamp()
    return result

try:
    validate_initial_authority()
    with (root/'ACTIVATION_CONSUMED.json').open('x') as f:
        json.dump({'source_commit':SOURCE_COMMIT,'source_readback':SOURCE_READBACK,'audit_commit':AUDIT_COMMIT,'audit_readback':AUDIT_READBACK,'prior_result_commit':FIRST_ATTEMPT_COMMIT,'task':authority['task'],
                   'prelaunch_commit':publication['commit'],'approved_preparation_commit':authority['approved_preparation_commit'],'attempt_begin':attempt_begin},f)
    update_charge();save()
    validate_controls();report['status']='RUNNING';report['controls_complete']=stamp();update_charge();save()
    for label,name,kind,command,queries in stages:
        update_charge();budget_guard()
        assert authority['task']['expiresAt']>time.time_ns()//1000000,'Task lease expired before next launch'
        stage_begin=stamp();process=None;code=None;timed_out=False;cleanup=None;before=None
        active={'label':label,'module':name,'stage':kind,'command':command,'stage_begin':stage_begin,
                'launch_started':False,'process_returned':False,'input_postcheck_completed':False}
        report['inflight']=active;save()
        pre=check_static();check_preexisting();static_pre_end=stamp()
        if not report['stages']:report['input_precheck']=pre
        update_charge();wall=min(Decimal(60),ceiling-prior-current_charge-Decimal(2))
        assert wall>0
        resource_file=root/(label+'.resource.json')

        def setup():
            os.setsid();os.sched_setaffinity(0,{1})
            resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
            measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
                'affinity':sorted(os.sched_getaffinity(0))}
            assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[1]}
            with resource_file.open('x') as f:json.dump(measured,f,sort_keys=True)

        log=root/(label+'.log');before=resource.getrusage(resource.RUSAGE_CHILDREN)
        launch_start=stamp();deadline=launch_start['monotonic_ns']+int(wall*Decimal(1000000000))
        active.update({'launch_start':launch_start,'launch_started':True,'wall_process_limit_seconds':str(wall)})
        report['native_launch_attempts']+=1
        assert report['native_launch_attempts']<=authority['new_processes_allowed']
        update_charge();save()
        with log.open('xb') as out:
            process=subprocess.Popen(command,cwd=source,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup)
            report['native_processes_started']+=1;launch_end=stamp();wait_start=stamp()
            wait_limit=max(Decimal(0),Decimal(deadline-wait_start['monotonic_ns'])/Decimal(1000000000))
            active.update({'launch_end':launch_end,'pid':process.pid,'wait_start':wait_start,'wall_wait_limit_seconds':str(wait_limit)})
            save()
            try:code=process.wait(timeout=float(wait_limit));wait_end=stamp()
            except subprocess.TimeoutExpired:
                wait_end=stamp();timed_out=True;active.update({'timed_out':True,'wait_end':wait_end});cleanup=cleanup_process()
                active['cleanup']=cleanup
                if not cleanup['complete']:raise RuntimeError('SIGKILL cleanup remains incomplete; no further stage permitted')
                code=cleanup['returncode']
        active.update({'process_returned':True,'returncode':code,'timed_out':timed_out,'wait_end':wait_end})
        update_charge();save()
        after=resource.getrusage(resource.RUSAGE_CHILDREN);post_start=stamp()
        post=check_static();check_preexisting();query_results=[]
        object_path=objects/(name.replace('.','/')+'.olean')
        object_binding=pin(object_path) if object_path.exists() else None
        assert kind=='literal_audit' and object_binding==report['preexisting_objects'][name]
        assert report['generated_objects']=={}
        if code==0 and not timed_out:
            query_results=axiom_reports(log,queries)
        active['input_postcheck_completed']=True
        finish=stamp();stage_charge=Decimal(finish['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000)
        update_charge()

        record={'label':label,'module':name,'stage':kind,'command':command,'cwd':str(source),'returncode':code,'timed_out':timed_out,
            'wall_process_limit_seconds':str(wall),'wall_wait_limit_seconds':str(wait_limit),'seconds':str(stage_charge),
            'log':log.name,'log_binding':pin(log),'object':object_binding,
            'resource_file':resource_file.name,'resources':json.loads(resource_file.read_text()),'resource_binding':pin(resource_file),
            'input_postcheck':post,'input_postcheck_completed':True,'query_reports':query_results,
            'phase_timestamps':{'stage_begin':stage_begin,'static_precheck_end':static_pre_end,'launch_start':launch_start,'launch_end':launch_end,
                'wait_start':wait_start,'wait_end':wait_end,'timeout_cleanup_start':None if cleanup is None else cleanup['start'],
                'timeout_cleanup_end':None if cleanup is None else cleanup['end'],'postcheck_start':post_start,'stage_end':finish},
            'wait_seconds':str(Decimal(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/Decimal(1000000000)),
            'launch_seconds':str(Decimal(launch_end['monotonic_ns']-launch_start['monotonic_ns'])/Decimal(1000000000)),
            'timeout_cleanup_seconds':None if cleanup is None else str(Decimal(cleanup['end']['monotonic_ns']-cleanup['start']['monotonic_ns'])/Decimal(1000000000)),
            'child_cpu_delta':{'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime},
            'child_maxrss_cumulative_kib':after.ru_maxrss}
        report['stages'].append(record);report.pop('inflight',None);active=None
        update_charge()
        report['nonstage_control_seconds']=str(current_charge-sum(Decimal(x['seconds']) for x in report['stages']))
        assert report['within_shared_ceiling'],'Shared original153 canonical ceiling exceeded'
        if code!=0 or timed_out:
            report['status']='FAILED';save();print(json.dumps(record),flush=True);break
        if kind=='literal_audit':
            report['components'][name]={'status':'PASS_AUDIT_ONLY_WITH_SAVED_COMPILE_REPLAY','object':object_binding,'prior_result_commit':FIRST_ATTEMPT_COMMIT,'compile_replay_repeated':False}
        save();print(json.dumps(record),flush=True)
    else:
        report['status']='PASS_ORIGINAL17_HIGH100_FACTORED_LITERAL_AUDIT_ONLY';report['current_literal_audit_complete']=True
        update_charge();assert report['within_shared_ceiling'];save()

except BaseException as exc:
    cleanup=None
    if process is not None and process.poll() is None:
        cleanup=active.get('cleanup') if active is not None else None
        if cleanup is None:cleanup=cleanup_process()
    if active is not None:
        end=stamp();partial=dict(active);partial['stage_end']=end;partial['wrapper_exception']=True
        partial['seconds']=str(Decimal(end['monotonic_ns']-active['stage_begin']['monotonic_ns'])/Decimal(1000000000))
        partial['cleanup']=cleanup if cleanup is not None else active.get('cleanup')
        partial['process_returncode']=None if process is None else process.poll()
        partial['process_still_running']=process is not None and process.poll() is None
        if before is not None:
            after=resource.getrusage(resource.RUSAGE_CHILDREN)
            partial['child_cpu_delta']={'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime}
            partial['child_maxrss_cumulative_kib']=after.ru_maxrss
        for key,suffix in [('log','.log'),('resource','.resource.json')]:
            p=root/(active['label']+suffix)
            if p.exists():
                partial[key+'_file']=p.name
                try:partial[key+'_binding']=pin(p,False)
                except BaseException as e:partial[key+'_binding_error']={'type':type(e).__name__,'message':str(e)}
        p=objects/(active['module'].replace('.','/')+'.olean');partial['preexisting_object_exists']=p.exists()
        if p.exists():
            try:partial['preexisting_object_binding']=pin(p,False)
            except BaseException as e:partial['object_binding_error']={'type':type(e).__name__,'message':str(e)}
        report['stages'].append(partial);report.pop('inflight',None)
    report['status']='WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)}
    report['exception_cleanup']=cleanup
    update_charge();save()
    raise
update_charge()
if not report['within_shared_ceiling'] and report['status']=='PASS_ORIGINAL17_HIGH100_FACTORED_LITERAL_AUDIT_ONLY':report['status']='SHARED_BUDGET_EXCEEDED'
save()
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],
                  'remaining_seconds':report['remaining_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='PASS_ORIGINAL17_HIGH100_FACTORED_LITERAL_AUDIT_ONLY' else 1)
