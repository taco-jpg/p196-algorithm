from pathlib import Path
from decimal import Decimal
import hashlib, json, math, os, re, resource, signal, subprocess, time

root=Path(__file__).resolve().parent
runtime=Path('/dev/shm/p196-root468-runtime184')
standard_runtime=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean=runtime/'lean4/bin/lean';checker=runtime/'checker/.lake/build/bin/lean4checker'
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
authority=json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
objects=root/'objects';source=root/'source';flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':120,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':3}

def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')
def check_static():
    assert len(inputs['objects'])==33 and len(inputs['runtime_and_standard'])==1476
    assert set(inputs['sources'])=={'source','audit'}
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        if x['kind']=='runtime':assert Path(x['path']).is_file() and not Path(x['path']).is_symlink() and Path(x['path']).resolve()==Path(x['path'])
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    return {'input_objects':33,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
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

assert authority['native_enabled'] is True and authority['agent']==516 and authority['fence']==7
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==516 and authority['task']['fence']==7
assert authority['task']['owner']=='bowen' and authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='051eb29373430413d3183714cafcac537fed90af'
assert authority['source_readback']==inputs['source_readback']=='d21b47b191f82568102a0062db557a705f180863'
assert inputs['source_root']=='research/checkpoints/f86-matched-zero-reflected-successor-source187'
assert authority['source_review_commit']=='99c707fde1eec22c3a5890b5940ef38f74f232d4'
assert authority['source_review_readback']=='ff988ecbb1c81e3b653183b418cc2c8271b929df'
assert authority['source_review_binding']==pin(root/'SOURCE_REVIEW.json')
assert authority['source_review_readback_binding']==pin(root/'reference/Peer/SOURCE_READBACK.json')
assert authority['new_processes_allowed']==3 and authority['limits']==limits
assert authority['root_review_complete'] is True and authority['column_ledger_serialization_review_complete'] is True
assert authority['runtime_hosting_review_complete'] is True and authority['wall120_cpu60_review_complete'] is True
assert authority['accepted_parent_stage_repeats']==0 and authority['canonical_pool_admission'] is False
assert authority['component_prior_seconds']=='0' and authority['separate_phase_b_seconds']=='191.541972642'
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for key in ['commit','readback','approved_preparation_commit','approved_preparation_readback']:
    assert re.fullmatch(r'[0-9a-f]{40}',publication[key])
for field,name in [('runner','verify_three_stages.py'),('inputs','INPUT_BINDINGS.json'),('authority','PRELAUNCH_AUTHORITY.json'),
    ('history','PRIOR_ATTEMPT_HISTORY.json'),('late_ledger','LATE_COLUMN_LEDGER.json'),('root_control_review','ROOT_CURRENT_CONTROL_REVIEW.json'),
    ('source_review','SOURCE_REVIEW.json'),('source_review_binding','SOURCE_REVIEW_BINDING.json'),('source_scope','SOURCE_SCOPE.json'),
    ('source_readback','reference/Source/SOURCE_READBACK.json'),('peer_readback','reference/Peer/SOURCE_READBACK.json'),
    ('task_snapshot','CURRENT_TASK_SNAPSHOT.json'),('claim_recovery','CLAIM_RECOVERY.json'),
    ('subset','SUBSET_DEPENDENCY_INTAKE.json'),('closure_graph','reference/Closure/FINAL_DEPENDENCY_INTAKE.json'),
    ('closure_review','reference/Closure/ROOT_CLOSURE_REVIEW.json'),('closure_readback','reference/Closure/SOURCE_READBACK.json'),
    ('cache_manifest','CACHE_MANIFEST.json'),('cache_profile','ENVIRONMENT_PROFILE.json'),('cache_map','NATIVE_RUNTIME_MAP.json'),
    ('cache_binding','RUNTIME_CACHE_BINDING.json'),('baseline_inputs','baseline/INPUT_BINDINGS.json'),
    ('baseline_runner','baseline/verify_three_stages.py'),('baseline_history','baseline/PRIOR_ATTEMPT_HISTORY.json'),
    ('known_closed_report','reference/Supplier24/LEAN_VERIFICATION.json')]:
    assert pin(root/name)==publication[field],name
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert control_review['approved_preparation_commit']==publication['approved_preparation_commit']
assert control_review['approved_preparation_readback']==publication['approved_preparation_readback']
assert control_review['source_review_commit']==authority['source_review_commit']
assert control_review['source_review_readback']==authority['source_review_readback']
assert authority['root_control_review_binding']==pin(root/'ROOT_CURRENT_CONTROL_REVIEW.json')
snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
assert snapshot['task']==authority['task']
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
assert not (objects/'MatchedZeroReflectedSuccessor.olean').exists()
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert source_review['status']=='PASS_GENUINE_INDEPENDENT_SOURCE_ONLY_UNCOMPILED'
assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']
assert source_review['readback']['commit']==inputs['source_readback']
for key in ['source','audit']:
    assert {k:source_review[key][k] for k in ['bytes','sha256','git_blob_sha1','mode']}==inputs['sources'][key]['binding']
assert source_review['data']['passed']==80 and source_review['data']['failed']==0
assert source_review['coverage']['public_arities']==[13,21]
assert source_review['compiled'] is False and source_review['native_acceptance'] is False and source_review['new_object'] is None
assert review_binding['review_commit']==authority['source_review_commit'] and review_binding['review_readback']==authority['source_review_readback']
assert review_binding['review_binding']==pin(root/'SOURCE_REVIEW.json') and review_binding['readback_binding']==pin(root/'reference/Peer/SOURCE_READBACK.json')
source_text=Path(inputs['sources']['source']['path']).read_text();audit_text=Path(inputs['sources']['audit']['path']).read_text()
assert inputs['module']=='MatchedZeroReflectedSuccessor'
assert inputs['explicit_imports']==inputs['explicit_project_imports']==['ActualAncestorPhaseClosure']
assert re.findall(r'^import\s+(\S+)\s*$',source_text,re.M)==inputs['explicit_imports']
assert re.findall(r'^import\s+(\S+)\s*$',audit_text,re.M)==['MatchedZeroReflectedSuccessor']
assert re.findall(r'^#print axioms\s+(\S+)\s*$',source_text,re.M)==[
    'P196.Research.MatchedZeroReflectedSuccessor.same_matched_zero_reflected_zero_successor',
    'P196.Research.MatchedZeroReflectedSuccessor.same_matched_zero_low00_high100_upper_successor']
assert re.findall(r'^#print axioms\s+(\S+)\s*$',audit_text,re.M)==[
    'literal_same_matched_zero_reflected_zero_successor','literal_same_matched_zero_low00_high100_upper_successor']
for interface in source_review['interfaces']:
    assert interface['complete_source_header'] in source_text and interface['complete_literal_header'] in audit_text
subset=json.loads((root/'SUBSET_DEPENDENCY_INTAKE.json').read_text())
assert subset['root_module']=='ActualAncestorPhaseClosure' and subset['object_count']==33 and subset['object_bytes']==73411688
assert subset['source_closure_authority']['commit']=='754c703b33f634f14540da9fc00eb5d3ebff35fa'
assert subset['source_closure_authority']['readback']=='906d9c487303df61d194db75daecdf74d78bc4bb'
assert subset['whole_graph_binding']==pin(root/'reference/Closure/FINAL_DEPENDENCY_INTAKE.json')
assert subset['source_closure_authority']['review_binding']==pin(root/'reference/Closure/ROOT_CLOSURE_REVIEW.json')
assert subset['source_closure_authority']['sidecar_binding']==pin(root/'reference/Closure/SOURCE_READBACK.json')
nodes={x['module']:x for x in subset['nodes']};seen=set()
def visit(name):
    if name in seen:return
    seen.add(name)
    for dep in nodes[name]['source_imports']:visit(dep)
visit('ActualAncestorPhaseClosure')
assert seen==set(nodes)==set(subset['module_order'])=={x['module'] for x in inputs['objects']}
assert len(inputs['objects'])==len(seen)==33
for row in inputs['objects']:
    assert row['binding']==nodes[row['module']]['accepted_object']
    assert Path(row['path'])==objects/(row['module'].replace('.','/')+'.olean')
assert sum(x['binding']['bytes'] for x in inputs['objects'])==73411688
assert inputs['runtime_and_standard']==json.loads((root/'baseline/INPUT_BINDINGS.json').read_text())['runtime_and_standard']
assert inputs['search_path']=={'LEAN_PATH':str(objects)+':'+str(standard_runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin',
    'LEAN_SYSROOT':str(standard_runtime/'lean4')}
assert inputs['runtime_cache_binding']['manifest_binding']==pin(root/'CACHE_MANIFEST.json')
assert history['status']=='FROZEN_KNOWN_COLUMN_HISTORY_LATE_BINDING_REQUIRED'
assert history['cost_reset'] is False and history['new_component_prior_seconds']=='0'
assert history['previous_history_binding']==pin(root/history['previous_history_file'])
known=history['known_closed_supplier'];assert known['report_binding']==pin(root/known['report_file'])
known_report=json.loads((root/known['report_file']).read_text())
assert known_report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'
assert known_report['native_processes_started']==3 and known_report['accepted_parent_stages_rerun']==0
assert known_report['prior_consumed_seconds']==known['prior_seconds']=='1673.6552456819926'
assert known_report['current_charge_seconds']==known['current_seconds']=='34.380041981'
assert known_report['all_column50_seconds']==known['new_column_seconds']==history['known_prior_consumed_seconds']=='1708.0352876629926'
assert Decimal(known['prior_seconds'])+Decimal(known['current_seconds'])==Decimal(known['new_column_seconds'])
assert sum((Decimal(x['seconds']) for x in known_report['stages']),Decimal(0))==Decimal(known['current_seconds'])
ledger=json.loads((root/'LATE_COLUMN_LEDGER.json').read_text())
assert ledger['status']=='ROOT_CLOSED_COLUMN_LEDGER_BOUND' and ledger['root_serialization_review_complete'] is True
assert ledger['no_other_native_running'] is True and ledger['cost_reset'] is False
assert ledger['base_report_file']==known['report_file'] and ledger['base_report_binding']==known['report_binding']
assert ledger['base_seconds']==history['known_prior_consumed_seconds'] and ledger['component_prior_seconds']=='0'
running_total=Decimal(ledger['base_seconds'])
for event in ledger['additional_closed_events']:
    assert event['closed'] is True and event['accepted_parent_replays']==0
    assert pin(root/event['report_file'])==event['report_binding']
    closed=json.loads((root/event['report_file']).read_text())
    assert closed['status']!='RUNNING' and closed.get('inflight') is None
    assert closed['prior_consumed_seconds']==event['prior_seconds'] and Decimal(event['prior_seconds'])==running_total
    assert closed['current_charge_seconds']==event['current_seconds'] and Decimal(event['current_seconds'])>=0
    running_total+=Decimal(event['current_seconds'])
    assert closed['all_column50_seconds']==event['new_column_seconds'] and Decimal(event['new_column_seconds'])==running_total
prior=Decimal(ledger['prior_consumed_seconds'])
assert prior==running_total and str(prior)==authority['prior_consumed_seconds']
assert authority['column_ledger_binding']==pin(root/'LATE_COLUMN_LEDGER.json')
assert ledger['separate_phase_b_seconds']==history['separate_phase_b_seconds']==authority['separate_phase_b_seconds']=='191.541972642'
precheck=check_static()
report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_consumed_seconds':str(prior),'current_charge_seconds':'0','all_column50_seconds':str(prior),
    'components':{},'late_bound_column_ledger':ledger,'canonical_pool_admission':False,'explicit_imports':inputs['explicit_imports'],
    'explicit_project_imports':inputs['explicit_project_imports'],'whole5145_runtime_equivalence_claimed':False,
    'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
env=dict(os.environ);env.update(inputs['search_path'])
component_specs=[['MatchedZeroReflectedSuccessor','source','audit',['same_matched_zero_reflected_zero_successor','same_matched_zero_low00_high100_upper_successor'],['literal_same_matched_zero_reflected_zero_successor','literal_same_matched_zero_low00_high100_upper_successor']]]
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
        wall=Decimal(120)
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
