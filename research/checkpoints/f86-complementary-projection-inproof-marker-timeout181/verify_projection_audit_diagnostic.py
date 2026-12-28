from pathlib import Path
from decimal import Decimal
import hashlib, json, math, os, re, resource, signal, stat, subprocess, time

root=Path(__file__).resolve().parent
runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
restoration=json.loads((root/'RESTORATION_READBACK.json').read_text())
prior_report=json.loads((root/'reference/FAILED_LEAN_VERIFICATION.json').read_text())
latest_failure=json.loads((root/'reference/LATEST_MARKER_FAILURE_REPORT.json').read_text())
previous_audit_failure=json.loads((root/'reference/PREVIOUS_DIRECT_AUDIT_REPORT.json').read_text())
projection_failure=json.loads((root/'reference/PROJECTION_AUDIT_FAILURE_REPORT.json').read_text())
marker_plan=json.loads((root/'MARKER_PLAN.json').read_text())
diagnostic_runtime=json.loads((root/'DIAGNOSTIC_TACTIC_RUNTIME.json').read_text())
objects=Path('/workspace/scratch/root468-complementary-carry-alias-retry178/objects');source=root/'source';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':2}

def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')
def check_static():
    assert len(inputs['objects'])==70 and len(inputs['runtime_and_standard'])==1476
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    effective=inputs['diagnostic_audit'];effective_path=Path(effective['path'])
    assert stat.S_ISREG(effective_path.lstat().st_mode) and pin(effective_path)==effective['binding']
    assert effective_path.stat().st_mode&0o777==effective['permissions']
    assert pin(root/'MARKER_PLAN.json')==inputs['marker_plan_binding']
    assert pin(root/'DIAGNOSTIC_TACTIC_RUNTIME.json')==inputs['diagnostic_tactic_runtime']['binding']
    stripped=effective_path.read_bytes()
    for insertion in reversed(marker_plan['insertions']):
        at=insertion['effective_utf8_byte_offset'];added=insertion['text'].encode()
        assert stripped[at:at+len(added)]==added
        stripped=stripped[:at]+stripped[at+len(added):]
    assert stripped==Path(inputs['sources']['audit']['path']).read_bytes()
    assert marker_plan['canonical']==inputs['sources']['audit']['binding'] and marker_plan['effective']==effective['binding']
    assert diagnostic_runtime['explicit_diagnostic_imports']==['Lean.Elab.Tactic.Basic','Lean.Elab.ElabRules']
    assert diagnostic_runtime['additional_count']==0 and diagnostic_runtime['additional_runtime_objects']==[]
    current_runtime={x['path']:{k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']} for x in inputs['runtime_and_standard']}
    assert len(diagnostic_runtime['existing_exact_runtime_entries'])==420
    for item in diagnostic_runtime['existing_exact_runtime_entries']:
        assert current_runtime[item['path']]==item['binding']
    reused=inputs['reused_compiled_object'];p=Path(reused['path'])
    assert stat.S_ISREG(p.lstat().st_mode) and pin(p)==reused['binding']
    assert p.stat().st_mode&0o777==restoration['reused_object_permissions']
    for x in inputs['saved_stage_evidence']:
        assert stat.S_ISREG(Path(x['path']).lstat().st_mode) and pin(x['path'])==x['binding'],x['path']
    assert pin(root/'reference/FAILED_LEAN_VERIFICATION.json')==inputs['saved_report_binding']
    for field in ['latest_audit_failure_report','previous_direct_audit_report','genuine_audit_source_review','projection_failure_report']:
        saved=inputs[field];assert stat.S_ISREG(Path(saved['path']).lstat().st_mode) and pin(saved['path'])==saved['binding'],saved['path']
    return {'input_objects':70,'standard_objects':1471,'runtime_components':5,'source_files':2,'reused_unaccepted_objects':1,'saved_stage_files':6,'recent_failure_reports':3,'current_source_review':1,'effective_diagnostic_audits':1,'diagnostic_import_objects_already_pinned':420,'exact':True}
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

def marker_observation():
    directory=source/'projection180_markers'
    expected=marker_plan['markers']
    result={'expected_labels':[x['label'] for x in expected],'complete_labels':[],'present_files':[],'incomplete_files':[],
            'all_complete':False,'qualification':'Completed file markers delimit this effective audit only; internal cause remains unestablished.'}
    if not directory.exists():return result
    assert stat.S_ISDIR(directory.lstat().st_mode) and not directory.is_symlink()
    allowed={Path(x['file']).name for x in expected}
    assert all(x.name in allowed for x in directory.iterdir())
    for item in expected:
        path=source/item['file']
        if not path.exists():continue
        measured=path.lstat()
        assert stat.S_ISREG(measured.st_mode) and not path.is_symlink()
        body=path.read_bytes();complete=body==(item['label']+'\n').encode()
        record={'label':item['label'],'file':item['file'],'binding':pin(path),'text':body.decode(),
                'mtime_ns':measured.st_mtime_ns,'ctime_ns':measured.st_ctime_ns,'permissions':measured.st_mode&0o777}
        result['present_files'].append(record)
        if complete:result['complete_labels'].append(item['label'])
        else:result['incomplete_files'].append(record)
    result['all_complete']=len(result['complete_labels'])==len(expected) and not result['incomplete_files']
    result['last_complete_label']=result['complete_labels'][-1] if result['complete_labels'] else None
    return result

assert authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==2
assert authority['task']['taskId']=='p196-f86-normal-sixteen-complementary-entry-native'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==468 and authority['task']['owner']=='bowen' and authority['task']['fence']==2
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='c1cca49e9a479dcf31e85f6f8ced37f3ca5159aa'
assert authority['audit_commit']==inputs['audit_commit']=='5919be1c54f4a84ef7ba7be97d54cf7e9889fca4'
assert authority['failed_attempt_commit']==inputs['failed_attempt_commit']=='02b5f08bac832982adb757a1e95fd52607049d35'
assert inputs['saved_compile_replay_commit']=='436f56062df68f07a19de819b8e057ce29a24ae5'
assert inputs['saved_compile_replay_readback']=='9d9c33fd645b40711ed5d37b1275bac4b2919e3a'
assert authority['new_processes_allowed']==1 and authority['source_compile_processes_allowed']==0 and authority['official_replay_processes_allowed']==0 and authority['limits']==limits
assert authority['root_review_complete'] is True
assert authority['diagnostic_only'] is True and authority['component_acceptance_allowed'] is False
assert authority['effective_audit']==inputs['diagnostic_audit']['binding']
assert authority['marker_plan']==inputs['marker_plan_binding']
assert authority['diagnostic_tactic_runtime']==inputs['diagnostic_tactic_runtime']['binding']
assert restoration['diagnostic_audit_verified'] and restoration['projection_failure_verified']
assert restoration['marker_plan']==inputs['marker_plan_binding']
assert restoration['diagnostic_tactic_runtime']==inputs['diagnostic_tactic_runtime']['binding']
assert authority['restoration_readback']==pin(root/'RESTORATION_READBACK.json')
assert restoration['status']=='PASS_ROOT_PHYSICAL_RESTORATION'
assert restoration['input_bindings']==pin(root/'INPUT_BINDINGS.json')
assert restoration['reused_object']==inputs['reused_compiled_object']['binding']
assert isinstance(restoration['reused_object_permissions'],int)
assert restoration['object_whole_body_verified'] and restoration['all_saved_stage_files_verified'] and restoration['all_70_inputs_and_1476_runtime_and_2_sources_verified']
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [('runner','verify_projection_audit_diagnostic.py'),('inputs','INPUT_BINDINGS.json'),
                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json'),
                    ('restoration','RESTORATION_READBACK.json'),('saved_report','reference/FAILED_LEAN_VERIFICATION.json'),
                    ('marker_plan','MARKER_PLAN.json'),('effective_audit','source/NormalSixteenHighBoundaryComplementaryEntryAuditProjectionMarked.lean'),
                    ('projection_failure','reference/PROJECTION_AUDIT_FAILURE_REPORT.json'),('diagnostic_tactic_runtime','DIAGNOSTIC_TACTIC_RUNTIME.json')]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert not (source/'projection180_markers').exists()
assert 2 in os.sched_getaffinity(0)
module=inputs['module'];assert module=='NormalSixteenHighBoundaryComplementaryEntry'
assert inputs['explicit_imports']==['NormalSixteenMatchedReturnHighBoundary']
assert inputs['explicit_project_imports']==inputs['explicit_imports']
reused=inputs['reused_compiled_object'];assert reused['module']==module
assert Path(reused['path'])==objects/(module+'.olean')
assert prior_report['status']=='FAILED' and len(prior_report['stages'])==3
assert prior_report['prior_consumed_seconds']=='16.360649335' and prior_report['current_charge_seconds']=='83.589852623' and prior_report['all_component_seconds']=='99.950501958'
assert prior_report['generated_objects']=={module:reused['binding']}
assert prior_report['source_commit']==inputs['source_commit']
assert prior_report['sources']['source']['binding']==inputs['sources']['source']['binding']
for index,kind in enumerate(['compile','official_replay','literal_audit']):
    old_stage=prior_report['stages'][index]
    assert old_stage['stage']==kind and old_stage['object']==reused['binding']
    assert old_stage['returncode']==[0,0,-9][index] and old_stage['timed_out']==[False,False,True][index]
assert latest_failure['status']=='DIAGNOSTIC_FAILED' and len(latest_failure['stages'])==1
assert latest_failure['source_commit']==inputs['source_commit']
assert latest_failure['sources']['source']['binding']==inputs['sources']['source']['binding']
assert latest_failure['audit_commit']=='79e13fbfd1ae3c2c463842cc86594e8ccea6f890'
assert latest_failure['generated_objects']=={module:reused['binding']} and latest_failure['new_objects_created']==0
assert latest_failure['source_compile_processes_started']==0 and latest_failure['official_replay_processes_started']==0
assert latest_failure['prior_consumed_seconds']=='166.506274374' and latest_failure['current_charge_seconds']=='70.720351606' and latest_failure['all_component_seconds']=='237.226625980'
assert latest_failure['marker_observation']['last_complete_label']=='06_BEFORE_LITERAL_51'
last_stage=latest_failure['stages'][0]
assert last_stage['stage']=='diagnostic_literal_audit' and last_stage['returncode']==-9 and last_stage['timed_out'] is True and last_stage['object']==reused['binding']
assert previous_audit_failure['status']=='FAILED' and len(previous_audit_failure['stages'])==1
assert previous_audit_failure['prior_consumed_seconds']==prior_report['all_component_seconds']
assert previous_audit_failure['current_charge_seconds']=='66.555772416' and previous_audit_failure['all_component_seconds']==latest_failure['prior_consumed_seconds']
assert previous_audit_failure['generated_objects']=={module:reused['binding']}
assert previous_audit_failure['source_compile_processes_started']==0 and previous_audit_failure['official_replay_processes_started']==0
assert inputs['sources']['audit']['binding']['sha256']=='e429b14686d3cde7327265e761d1d269771c3cb9094cb387aad0afe671309c46'
prior=Decimal(history['prior_consumed_seconds'])
assert projection_failure['status']=='FAILED' and len(projection_failure['stages'])==1
assert projection_failure['audit_commit']==inputs['audit_commit'] and projection_failure['source_commit']==inputs['source_commit']
assert projection_failure['sources']['audit']['binding']==inputs['sources']['audit']['binding']
assert projection_failure['sources']['source']['binding']==inputs['sources']['source']['binding']
assert projection_failure['generated_objects']=={module:reused['binding']} and projection_failure['new_objects_created']==0
assert projection_failure['source_compile_processes_started']==0 and projection_failure['official_replay_processes_started']==0
assert projection_failure['prior_consumed_seconds']==latest_failure['all_component_seconds']=='237.226625980'
assert projection_failure['current_charge_seconds']=='72.550104922' and projection_failure['all_component_seconds']=='309.776730902'
projection_stage=projection_failure['stages'][0]
assert projection_stage['stage']=='literal_audit' and projection_stage['returncode']==-9 and projection_stage['timed_out'] is True and projection_stage['query_reports']==[]
assert prior==Decimal('309.776730902') and str(prior)==projection_failure['all_component_seconds'] and history['cost_reset'] is False
precheck=check_static()
report={'schema':1,'status':'DIAGNOSTIC_RUNNING','diagnostic_only':True,'component_acceptance':False,
    'effective_audit':inputs['diagnostic_audit'],'marker_plan':inputs['marker_plan_binding'],'diagnostic_tactic_runtime':inputs['diagnostic_tactic_runtime'],
    'source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{module:reused['binding']},'generated_objects_are_reused_prior_outputs':True,'new_objects_created':0,
    'prior_compile_and_replay_reused':True,'source_compile_processes_started':0,'official_replay_processes_started':0,
    'audit_commit':inputs['audit_commit'],'failed_attempt_commit':inputs['failed_attempt_commit'],
    'saved_compile_replay_commit':inputs['saved_compile_replay_commit'],
    'latest_audit_failure_report':inputs['latest_audit_failure_report'],'previous_direct_audit_report':inputs['previous_direct_audit_report'],
    'genuine_audit_source_review':inputs['genuine_audit_source_review'],'projection_failure_report':inputs['projection_failure_report'],
    'restoration_readback':pin(root/'RESTORATION_READBACK.json'),
    'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_consumed_seconds':str(prior),'current_charge_seconds':'0','all_component_seconds':str(prior),
    'components':{},'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],
    'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,
    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
(source/'projection180_markers').mkdir(mode=0o700)
env=dict(os.environ);env.update(inputs['search_path'])
assert inputs['component_order']==['NormalSixteenHighBoundaryComplementaryEntry']
stages=[('01_projection_audit_file_marker_diagnostic',module,'diagnostic_literal_audit',
         [str(lean),*flags,inputs['diagnostic_audit']['relative_path']],
         ['P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_high_future_nine_keeps_lower_one','P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_high_future_two_nines_enter_complementary','P196.Research.NormalSixteenHighBoundaryComplementaryEntryAudit.literal_same_u26_nine_one_nine_high_two_nines_enter_complementary'])]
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
            os.setsid();os.sched_setaffinity(0,{2})
            resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
            resource.setrlimit(resource.RLIMIT_FSIZE,(limits['log_bytes'],)*2)
            measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'file_bytes':list(resource.getrlimit(resource.RLIMIT_FSIZE)),
                'affinity':sorted(os.sched_getaffinity(0))}
            assert measured=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[2]}
            with resource_file.open('x') as f:json.dump(measured,f,sort_keys=True)
        log=root/(label+'.log');before=resource.getrusage(resource.RUSAGE_CHILDREN);timed_out=False;cleanup_start=None;cleanup_end=None
        launch_start=stamp()
        active['launch_start']=launch_start;active['launch_started']=True;save()
        with log.open('xb') as out:
            start_marker=source/'projection180_markers/000_BEFORE_PROCESS.txt'
            marker_fd=os.open(start_marker,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
            try:
                assert stat.S_ISREG(os.fstat(marker_fd).st_mode)
                os.write(marker_fd,b'000_BEFORE_PROCESS\n');os.fsync(marker_fd)
            finally:os.close(marker_fd)
            process=subprocess.Popen(command,cwd=source,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup)
            report['native_processes_started']+=1;launch_end=stamp();wait_start=stamp()
            active['launch_end']=launch_end;active['pid']=process.pid;save()
            try:code=process.wait(timeout=float(wall));wait_end=stamp()
            except subprocess.TimeoutExpired:
                wait_end=stamp();timed_out=True;cleanup_start=stamp();os.killpg(process.pid,signal.SIGKILL);code=process.wait();cleanup_end=stamp()
        active['process_returned']=True;active['returncode']=code;active['timed_out']=timed_out;active['wait_end']=wait_end;save()
        after=resource.getrusage(resource.RUSAGE_CHILDREN);post_start=stamp();post=check_static();check_generated();query_results=[]
        markers=marker_observation();report['marker_observation']=markers
        object_path=objects/(name.replace('.','/')+'.olean');object_binding=pin(object_path) if object_path.exists() else None
        if code==0 and not timed_out:
            assert kind=='diagnostic_literal_audit' and object_binding==report['generated_objects'][name]
            assert markers['all_complete']
            query_results=axiom_reports(log,queries)
        finish=stamp();charge=Decimal(finish['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000);current_charge+=charge;active['charge_applied']=True
        record={'label':label,'module':name,'stage':kind,'command':command,'cwd':str(source),'returncode':code,'timed_out':timed_out,
            'wall_wait_limit_seconds':str(wall),'seconds':str(charge),'log':log.name,'log_binding':pin(log),
            'object':object_binding,'resource_file':resource_file.name,'resources':json.loads(resource_file.read_text()),
            'resource_binding':pin(resource_file),'input_postcheck':post,'query_reports':query_results,'marker_observation':markers,
            'phase_timestamps':{'stage_begin':stage_begin,'static_precheck_end':static_pre_end,'launch_start':launch_start,'launch_end':launch_end,
                'wait_start':wait_start,'wait_end':wait_end,'timeout_cleanup_start':cleanup_start,'timeout_cleanup_end':cleanup_end,
                'postcheck_start':post_start,'stage_end':finish},
            'wait_seconds':(wait_end['monotonic_ns']-wait_start['monotonic_ns'])/1e9,
            'launch_seconds':(launch_end['monotonic_ns']-launch_start['monotonic_ns'])/1e9,
            'timeout_cleanup_seconds':None if cleanup_start is None else (cleanup_end['monotonic_ns']-cleanup_start['monotonic_ns'])/1e9,
            'child_cpu_delta':{'user_seconds':after.ru_utime-before.ru_utime,'system_seconds':after.ru_stime-before.ru_stime},
            'child_maxrss_cumulative_kib':after.ru_maxrss}
        report['stages'].append(record);report['current_charge_seconds']=str(current_charge)
        report['all_component_seconds']=str(prior+current_charge)
        report.pop('inflight',None);active=None
        if code!=0 or timed_out:report['status']='DIAGNOSTIC_FAILED';save();print(json.dumps(record),flush=True);break
        if kind=='diagnostic_literal_audit':report['components'][name]={'status':'DIAGNOSTIC_LITERAL_COMPLETE_NO_ACCEPTANCE','object':object_binding,'effective_audit':inputs['diagnostic_audit']['binding'],'component_acceptance':False}
        save();print(json.dumps(record),flush=True)
    else:
        report['status']='DIAGNOSTIC_COMPLETE_NO_ACCEPTANCE';save()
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
    report['current_charge_seconds']=str(current_charge);report['all_component_seconds']=str(prior+current_charge)
    report['status']='DIAGNOSTIC_WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)}
    try:report['marker_observation']=marker_observation()
    except BaseException as marker_error:report['marker_observation_error']={'type':type(marker_error).__name__,'message':str(marker_error)}
    save();raise
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],
                  'all_component_seconds':report['all_component_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='DIAGNOSTIC_COMPLETE_NO_ACCEPTANCE' else 1)
