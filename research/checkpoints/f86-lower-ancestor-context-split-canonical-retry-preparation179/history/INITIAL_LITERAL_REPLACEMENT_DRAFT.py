from pathlib import Path
from decimal import Decimal
import hashlib, json, math, os, re, resource, signal, subprocess, time

wrapper_started=time.monotonic_ns()
root=Path(__file__).resolve().parent
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
objects=root/'objects';source=root/'source';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':0}

def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')
def check_static():
    assert len(inputs['objects'])==65 and len(inputs['runtime_and_standard'])==1476 and len(inputs['sources'])==2
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    return {'input_objects':65,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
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

assert authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==2
assert authority['task']['taskId']=='p196-f86-lower-nine-first-matched-exit-carry-ports'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==468 and authority['task']['fence']==2
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='244c15af3159e91ac3ecc36b04025ecf88c04509'
assert authority['source_readback']==inputs['source_readback']=='954b79ef98c2c40de9a7234d450cbbd26daf6ba6'
assert inputs['source_root']=='research/checkpoints/f86-lower-ancestor-scalar-context-split-source178'
assert inputs['source_readback_root']==inputs['source_root']+'-readback'
assert authority['approved_preparation_commit']==publication['approved_preparation_commit']
assert re.fullmatch(r'[0-9a-f]{40}',authority['approved_preparation_commit'])
assert authority['source_review_commit']=='9932d93577ca8f23da598a053b77a57f3a3d7ca3'
assert authority['source_review_readback']=='574709df3a47fedf34df275bebc7615710eb3738'
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
source_review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert source_review_binding['review_commit']==authority['source_review_commit']
assert source_review_binding['review_readback']==authority['source_review_readback']
assert pin(root/'SOURCE_REVIEW.json')==source_review_binding['review_binding']
assert source_review['status']=='PASS_INDEPENDENT_SOURCE_REVIEW_NATIVE_UNTESTED'
assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']
assert source_review['readback']['commit']==inputs['source_readback'] and source_review['readback']['root']==inputs['source_readback_root']
assert len(source_review['checks'])==39 and all(x['pass'] is True for x in source_review['checks'])
assert source_review['native_calls']==0 and source_review['new_mathematical_results']==0
assert source_review['native_authority'] is False and source_review['performance']=='UNTESTED'
assert source_review['diagnostic']['candidate']=='6eb954129a8b075abf4db0e7483a7f1ae9c14832'
assert source_review['diagnostic']['readback']=='55a8e3aba191ada277acd62423109fde2302ecdd'
assert source_review['diagnostic']['actual_review']=='25427ea7f4c327586375e74ca08f8a2c404aab80'
assert source_review['diagnostic']['actual_readback']=='0ff476f4ef9b9427bb810a8a7b7e8454453205b7'
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['approved_preparation_commit']==authority['approved_preparation_commit']
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert authority['new_processes_allowed']==3 and authority['limits']==limits
assert authority['root_review_complete'] is True
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),
                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),
                    ('source_review','SOURCE_REVIEW.json'),('source_review_binding','SOURCE_REVIEW_BINDING.json'),
                    ('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json'),('checked_carrier_reuse','CHECKED_CARRIER_REUSE.json'),('checked_first_exit_reuse','CHECKED_FIRST_EXIT_REUSE.json'),('checked_long_exit_reuse','CHECKED_LONG_EXIT_REUSE.json'),
                    ('failed_ancestor_report','reference/FAILED_ANCESTOR_NATIVE_REPORT.json'),
                    ('closed_canonical_report','reference/CLOSED_CANONICAL_TIMEOUT_REPORT.json'),
                    ('closed_marker_report','reference/CLOSED_MARKER_REPORT.json'),
                    ('closed_marker_scope','reference/CLOSED_MARKER_SCOPE.json'),
                    ('root_marker_actual_review','reference/ROOT_MARKER_ACTUAL_REVIEW.json'),
                    ('root_marker_cost_check','reference/ROOT_MARKER_COST_CHECK.json'),
                    ('root_marker_actual_binding','ROOT_MARKER_ACTUAL_BINDING.json')]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 0 in os.sched_getaffinity(0)
targets=inputs['targets']
assert [x['module'] for x in targets]==['LowerLongExitAncestorFilter']
assert inputs['explicit_imports']=={'LowerLongExitAncestorFilter':['LowerLongExitCarryPorts']}
assert inputs['explicit_project_imports']==inputs['explicit_imports']
assert not {'LowerNineMatchedExitReturn','LowerNineMatchedExitHeadResolved'} & {x['module'] for x in inputs['objects']}
assert inputs['search_path']=={
    'LEAN_PATH':str(objects)+':'+str(runtime/'lean4/lib/lean'),
    'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin',
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean')}
for target in targets:
    module=target['module']
    assert not (objects/(module+'.olean')).exists()
    assert target['imports']==inputs['explicit_imports'][module]
    source_text=(source/inputs['sources'][target['source_key']]['relative_path']).read_text()
    audit_text=(source/inputs['sources'][target['audit_key']]['relative_path']).read_text()
    assert re.findall(r'^import (.+)$',source_text,re.M)==target['imports']
    assert re.findall(r'^import (.+)$',audit_text,re.M)==[module]
    source_queries=re.findall(r'^#print axioms (.+)$',source_text,re.M)
    assert [target['query_namespace']+x for x in source_queries]==target['source_queries']
    assert re.findall(r'^#print axioms (.+)
prior=Decimal(history['prior_full_history_lower_bound_seconds'])
prior_native=Decimal(history['prior_comparable_native_seconds'])
assert prior==Decimal('832.00232754599588') and prior_native==Decimal('564.53848449399588') and history['cost_reset'] is False
assert history['historical_first_wrapper_overhead']=='UNKNOWN' and history['diagnostic_object_admitted'] is False
assert history['last_failed_carrier']['commit']=='761f29073f504a42be8048df406016441840c124'
assert history['last_carrier_diagnostic']['commit']=='1f6f602f927aac61789fda12b15fd3eb795e9634'
assert history['last_carrier_diagnostic']['admitted'] is False
assert history['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']}
assert 'LowerLongExitAncestorFilter' not in {x['module'] for x in inputs['objects']}
carrier=[x for x in inputs['objects'] if x['module']=='ExistingNeutralBandRunSupplier']
assert len(carrier)==1
carrier_reuse=json.loads((root/'CHECKED_CARRIER_REUSE.json').read_text())
assert carrier_reuse['outcome_commit']=='6f37abc8deb6750001835058890ecf78af04b14c'
assert carrier_reuse['outcome_readback']=='c08a9a228945d10c4ec470c3db90863c5c329bf1'
assert carrier_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and carrier_reuse['repeat_stages_allowed']==0
assert carrier_reuse['object']==carrier[0]['binding']==inputs['accepted_carrier_component']['object']
assert carrier[0]['binding']=={'bytes':847456,'sha256':'6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b','git_blob_sha1':'4d1669964f2d4466a6067ffa33d7fec3903576b6','mode':'100644'}
assert [x['stage'] for x in carrier_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==carrier[0]['binding'] for x in carrier_reuse['stages'])
assert history['last_canonical_outcome']['commit']==carrier_reuse['outcome_commit']
assert history['last_canonical_outcome']['carrier']['object']==carrier[0]['binding']
first_exit=[x for x in inputs['objects'] if x['module']=='LowerFirstExitCarryPorts']
assert len(first_exit)==1
first_exit_reuse=json.loads((root/'CHECKED_FIRST_EXIT_REUSE.json').read_text())
assert first_exit_reuse['outcome_commit']=='26cbe35a1587687641ae12516133451272af1bc8'
assert first_exit_reuse['outcome_readback']=='4ce2aea67347e47c7d698ea445b0b61c1b7fa018'
assert first_exit_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and first_exit_reuse['repeat_stages_allowed']==0
assert first_exit_reuse['object']==first_exit[0]['binding']==inputs['accepted_first_exit_component']['object']
assert first_exit[0]['binding']=={'bytes':4019816,'sha256':'1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7','git_blob_sha1':'a29abf6170cbc1dd6e4329a86473df9499dc6e2c','mode':'100644'}
assert [x['stage'] for x in first_exit_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==first_exit[0]['binding'] for x in first_exit_reuse['stages'])
assert history['last_checked_first_exit']['commit']==first_exit_reuse['outcome_commit']
assert history['last_checked_first_exit']['object']==first_exit[0]['binding']
long_exit=[x for x in inputs['objects'] if x['module']=='LowerLongExitCarryPorts']
assert len(long_exit)==1
long_exit_reuse=json.loads((root/'CHECKED_LONG_EXIT_REUSE.json').read_text())
assert long_exit_reuse['outcome_commit']=='5416e7eb5bd56f098f37f338856b97f4d8f01563'
assert long_exit_reuse['outcome_readback']=='4d8be5a783565a250c46c334739a8f6e54e982fd'
assert long_exit_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and long_exit_reuse['repeat_stages_allowed']==0
assert long_exit_reuse['object']==long_exit[0]['binding']==inputs['accepted_long_exit_component']['object']
assert long_exit[0]['binding']=={'bytes':2581840,'sha256':'63d806928044cc290325b1b3e019023aef8f003cf0b1d440b4c8801fe3b38133','git_blob_sha1':'e293cc906d69467184737db6162d1386e9e65fa0','mode':'100644'}
assert [x['stage'] for x in long_exit_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==long_exit[0]['binding'] for x in long_exit_reuse['stages'])
assert history['last_checked_long_exit']['commit']==long_exit_reuse['outcome_commit']
assert history['last_checked_long_exit']['object']==long_exit[0]['binding']
failed_ancestor=json.loads((root/'reference/FAILED_ANCESTOR_NATIVE_REPORT.json').read_text())
assert history['last_failed_ancestor_filter']['commit']=='436a37b74dd05ede0d3ec6649caedad14baf05e8'
assert history['last_failed_ancestor_filter']['readback']=='83d282e65145c2a215a0f501adcdf3b6d2baa093'
assert history['last_failed_ancestor_filter']['report_binding']==pin(root/'reference/FAILED_ANCESTOR_NATIVE_REPORT.json')
assert failed_ancestor['status']=='FAILED' and failed_ancestor['generated_objects']=={}
assert failed_ancestor['source_commit']=='a09232d5f98a9f3ec971481a1be2bdb08615abf1'
assert failed_ancestor['native_processes_started']==1 and len(failed_ancestor['stages'])==1
failed_stage=failed_ancestor['stages'][0]
assert failed_stage['stage']=='compile' and failed_stage['returncode']==1 and failed_stage['timed_out'] is False and failed_stage['object'] is None
assert failed_ancestor['full_history_cost_lower_bound_seconds']==str(prior)
assert failed_ancestor['comparable_native_history_seconds']==str(prior_native)
assert source_review['failed_attempt']['commit']==history['last_failed_ancestor_filter']['commit']
assert source_review['prior_failure_full_seconds']==str(prior) and source_review['prior_failure_native_seconds']==str(prior_native)
precheck=check_static()
report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'source_root':inputs['source_root'],'source_readback_root':inputs['source_readback_root'],'target_count':1,'planned_stages':3,
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_full_history_lower_bound_seconds':str(prior),'current_charge_seconds':'0','full_history_cost_lower_bound_seconds':str(prior),'historical_first_wrapper_overhead':'UNKNOWN',
    'components':{},'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],
    'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,
    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
env=dict(os.environ);env.update(inputs['search_path'])
stages=[]
for index,target in enumerate(targets):
    module=target['module'];offset=index*3
    stages.extend([
      (str(offset+1).zfill(2)+'_compile',module,'compile',
       [str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources'][target['source_key']]['relative_path']],target['source_queries']),
      (str(offset+2).zfill(2)+'_official_replay',module,'official_replay',[str(checker),module],[]),
      (str(offset+3).zfill(2)+'_literal_audit',module,'literal_audit',
       [str(lean),*flags,inputs['sources'][target['audit_key']]['relative_path']],target['audit_queries'])])
assert len(stages)==3
current_charge=Decimal(0)
def update_costs():
    wrapper=Decimal(time.monotonic_ns()-wrapper_started)/Decimal(1000000000)
    measured=[x.get('native_interval_seconds') for x in report['stages']]
    report['current_full_wrapper_seconds']=str(wrapper)
    report['current_wrapper_scope']='Wrapper entry through latest measurement; final JSON write and terminal print excluded.'
    report['full_history_cost_lower_bound_seconds']=str(prior+wrapper)
    report['full_history_qualification']='First-attempt wrapper overhead UNKNOWN; this is a lower bound, not an exact full historical total.'
    report['current_comparable_native_seconds']=str(sum((Decimal(x) for x in measured if x is not None),Decimal(0)))
    report['comparable_native_history_seconds']=str(prior_native+Decimal(report['current_comparable_native_seconds']))
    report['comparable_native_measurement_complete']=all(x is not None for x in measured)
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
            os.setsid();os.sched_setaffinity(0,{0})
            resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
            measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
                'affinity':sorted(os.sched_getaffinity(0))}
            assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[0]}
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
        native_interval_end=stamp()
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
                'wait_start':wait_start,'wait_end':wait_end,'native_interval_end':native_interval_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,
                'postcheck_start':post_start,'stage_end':finish},
            'native_interval_seconds':str(Decimal(native_interval_end['monotonic_ns']-launch_start['monotonic_ns'])/Decimal(1000000000)),
            'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,
            'launch_seconds':(launch_end['monotonic_ns']-launch_start['monotonic_ns'])/1e9,
            'timeout_cleanup_seconds':None if cleanup_start is None else (cleanup_end['monotonic_ns']-cleanup_start['monotonic_ns'])/1e9,
            'child_cpu_delta':{'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime},
            'child_maxrss_cumulative_kib':after.ru_maxrss}
        report['stages'].append(record);report['current_charge_seconds']=str(current_charge)
        update_costs()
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
    report['current_charge_seconds']=str(current_charge);update_costs()
    report['status']='WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)};save();raise
update_costs();save()
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_stage_charge_seconds':report['current_charge_seconds'],
                  'current_full_wrapper_seconds':report['current_full_wrapper_seconds'],'full_history_cost_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':report['comparable_native_history_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)
,audit_text,re.M)==target['audit_queries']
    assert '#eval IO.FS.writeFile' not in source_text and 'ANCESTOR_DIAGNOSTIC_PROGRESS' not in source_text
prior=Decimal(history['prior_full_history_lower_bound_seconds'])
prior_native=Decimal(history['prior_comparable_native_seconds'])
assert prior==Decimal('832.00232754599588') and prior_native==Decimal('564.53848449399588') and history['cost_reset'] is False
assert history['historical_first_wrapper_overhead']=='UNKNOWN' and history['diagnostic_object_admitted'] is False
assert history['last_failed_carrier']['commit']=='761f29073f504a42be8048df406016441840c124'
assert history['last_carrier_diagnostic']['commit']=='1f6f602f927aac61789fda12b15fd3eb795e9634'
assert history['last_carrier_diagnostic']['admitted'] is False
assert history['last_carrier_diagnostic']['object']['sha256'] not in {x['binding']['sha256'] for x in inputs['objects']}
assert 'LowerLongExitAncestorFilter' not in {x['module'] for x in inputs['objects']}
carrier=[x for x in inputs['objects'] if x['module']=='ExistingNeutralBandRunSupplier']
assert len(carrier)==1
carrier_reuse=json.loads((root/'CHECKED_CARRIER_REUSE.json').read_text())
assert carrier_reuse['outcome_commit']=='6f37abc8deb6750001835058890ecf78af04b14c'
assert carrier_reuse['outcome_readback']=='c08a9a228945d10c4ec470c3db90863c5c329bf1'
assert carrier_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and carrier_reuse['repeat_stages_allowed']==0
assert carrier_reuse['object']==carrier[0]['binding']==inputs['accepted_carrier_component']['object']
assert carrier[0]['binding']=={'bytes':847456,'sha256':'6df006d3de5f7a5eec45f509becdb69ce531e0dddff959c0d9ca40cd604b595b','git_blob_sha1':'4d1669964f2d4466a6067ffa33d7fec3903576b6','mode':'100644'}
assert [x['stage'] for x in carrier_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==carrier[0]['binding'] for x in carrier_reuse['stages'])
assert history['last_canonical_outcome']['commit']==carrier_reuse['outcome_commit']
assert history['last_canonical_outcome']['carrier']['object']==carrier[0]['binding']
first_exit=[x for x in inputs['objects'] if x['module']=='LowerFirstExitCarryPorts']
assert len(first_exit)==1
first_exit_reuse=json.loads((root/'CHECKED_FIRST_EXIT_REUSE.json').read_text())
assert first_exit_reuse['outcome_commit']=='26cbe35a1587687641ae12516133451272af1bc8'
assert first_exit_reuse['outcome_readback']=='4ce2aea67347e47c7d698ea445b0b61c1b7fa018'
assert first_exit_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and first_exit_reuse['repeat_stages_allowed']==0
assert first_exit_reuse['object']==first_exit[0]['binding']==inputs['accepted_first_exit_component']['object']
assert first_exit[0]['binding']=={'bytes':4019816,'sha256':'1e7f8cfea5f71de830edcc2e9a101b7aefb46820cba5f476a537ee85cb99bcd7','git_blob_sha1':'a29abf6170cbc1dd6e4329a86473df9499dc6e2c','mode':'100644'}
assert [x['stage'] for x in first_exit_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==first_exit[0]['binding'] for x in first_exit_reuse['stages'])
assert history['last_checked_first_exit']['commit']==first_exit_reuse['outcome_commit']
assert history['last_checked_first_exit']['object']==first_exit[0]['binding']
long_exit=[x for x in inputs['objects'] if x['module']=='LowerLongExitCarryPorts']
assert len(long_exit)==1
long_exit_reuse=json.loads((root/'CHECKED_LONG_EXIT_REUSE.json').read_text())
assert long_exit_reuse['outcome_commit']=='5416e7eb5bd56f098f37f338856b97f4d8f01563'
assert long_exit_reuse['outcome_readback']=='4d8be5a783565a250c46c334739a8f6e54e982fd'
assert long_exit_reuse['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' and long_exit_reuse['repeat_stages_allowed']==0
assert long_exit_reuse['object']==long_exit[0]['binding']==inputs['accepted_long_exit_component']['object']
assert long_exit[0]['binding']=={'bytes':2581840,'sha256':'63d806928044cc290325b1b3e019023aef8f003cf0b1d440b4c8801fe3b38133','git_blob_sha1':'e293cc906d69467184737db6162d1386e9e65fa0','mode':'100644'}
assert [x['stage'] for x in long_exit_reuse['stages']]==['compile','official_replay','literal_audit']
assert all(x['returncode']==0 and not x['timed_out'] and x['object']==long_exit[0]['binding'] for x in long_exit_reuse['stages'])
assert history['last_checked_long_exit']['commit']==long_exit_reuse['outcome_commit']
assert history['last_checked_long_exit']['object']==long_exit[0]['binding']
failed_ancestor=json.loads((root/'reference/FAILED_ANCESTOR_NATIVE_REPORT.json').read_text())
assert history['last_failed_ancestor_filter']['commit']=='436a37b74dd05ede0d3ec6649caedad14baf05e8'
assert history['last_failed_ancestor_filter']['readback']=='83d282e65145c2a215a0f501adcdf3b6d2baa093'
assert history['last_failed_ancestor_filter']['report_binding']==pin(root/'reference/FAILED_ANCESTOR_NATIVE_REPORT.json')
assert failed_ancestor['status']=='FAILED' and failed_ancestor['generated_objects']=={}
assert failed_ancestor['source_commit']=='a09232d5f98a9f3ec971481a1be2bdb08615abf1'
assert failed_ancestor['native_processes_started']==1 and len(failed_ancestor['stages'])==1
failed_stage=failed_ancestor['stages'][0]
assert failed_stage['stage']=='compile' and failed_stage['returncode']==1 and failed_stage['timed_out'] is False and failed_stage['object'] is None
assert failed_ancestor['full_history_cost_lower_bound_seconds']==str(prior)
assert failed_ancestor['comparable_native_history_seconds']==str(prior_native)
assert source_review['failed_attempt']['commit']==history['last_failed_ancestor_filter']['commit']
assert source_review['prior_failure_full_seconds']==str(prior) and source_review['prior_failure_native_seconds']==str(prior_native)
precheck=check_static()
report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'source_root':inputs['source_root'],'source_readback_root':inputs['source_readback_root'],'target_count':1,'planned_stages':3,
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_full_history_lower_bound_seconds':str(prior),'current_charge_seconds':'0','full_history_cost_lower_bound_seconds':str(prior),'historical_first_wrapper_overhead':'UNKNOWN',
    'components':{},'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],
    'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,
    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
env=dict(os.environ);env.update(inputs['search_path'])
stages=[]
for index,target in enumerate(targets):
    module=target['module'];offset=index*3
    stages.extend([
      (str(offset+1).zfill(2)+'_compile',module,'compile',
       [str(lean),*flags,'-o',str(objects/(module+'.olean')),inputs['sources'][target['source_key']]['relative_path']],target['source_queries']),
      (str(offset+2).zfill(2)+'_official_replay',module,'official_replay',[str(checker),module],[]),
      (str(offset+3).zfill(2)+'_literal_audit',module,'literal_audit',
       [str(lean),*flags,inputs['sources'][target['audit_key']]['relative_path']],target['audit_queries'])])
assert len(stages)==3
current_charge=Decimal(0)
def update_costs():
    wrapper=Decimal(time.monotonic_ns()-wrapper_started)/Decimal(1000000000)
    measured=[x.get('native_interval_seconds') for x in report['stages']]
    report['current_full_wrapper_seconds']=str(wrapper)
    report['current_wrapper_scope']='Wrapper entry through latest measurement; final JSON write and terminal print excluded.'
    report['full_history_cost_lower_bound_seconds']=str(prior+wrapper)
    report['full_history_qualification']='First-attempt wrapper overhead UNKNOWN; this is a lower bound, not an exact full historical total.'
    report['current_comparable_native_seconds']=str(sum((Decimal(x) for x in measured if x is not None),Decimal(0)))
    report['comparable_native_history_seconds']=str(prior_native+Decimal(report['current_comparable_native_seconds']))
    report['comparable_native_measurement_complete']=all(x is not None for x in measured)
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
            os.setsid();os.sched_setaffinity(0,{0})
            resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
            measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
                'affinity':sorted(os.sched_getaffinity(0))}
            assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[0]}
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
        native_interval_end=stamp()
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
                'wait_start':wait_start,'wait_end':wait_end,'native_interval_end':native_interval_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,
                'postcheck_start':post_start,'stage_end':finish},
            'native_interval_seconds':str(Decimal(native_interval_end['monotonic_ns']-launch_start['monotonic_ns'])/Decimal(1000000000)),
            'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,
            'launch_seconds':(launch_end['monotonic_ns']-launch_start['monotonic_ns'])/1e9,
            'timeout_cleanup_seconds':None if cleanup_start is None else (cleanup_end['monotonic_ns']-cleanup_start['monotonic_ns'])/1e9,
            'child_cpu_delta':{'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime},
            'child_maxrss_cumulative_kib':after.ru_maxrss}
        report['stages'].append(record);report['current_charge_seconds']=str(current_charge)
        update_costs()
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
    report['current_charge_seconds']=str(current_charge);update_costs()
    report['status']='WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)};save();raise
update_costs();save()
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_stage_charge_seconds':report['current_charge_seconds'],
                  'current_full_wrapper_seconds':report['current_full_wrapper_seconds'],'full_history_cost_lower_bound_seconds':report['full_history_cost_lower_bound_seconds'],'comparable_native_history_seconds':report['comparable_native_history_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)
