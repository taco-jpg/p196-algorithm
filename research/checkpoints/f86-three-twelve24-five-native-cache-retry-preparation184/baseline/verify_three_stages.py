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
    assert len(inputs['objects'])==1 and len(inputs['runtime_and_standard'])==1476
    assert set(inputs['sources'])=={'source','audit'}
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    return {'input_objects':1,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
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

assert authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==6
assert authority['task']['taskId']=='p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==468 and authority['task']['fence']==6
assert authority['task']['owner']=='bowen' and authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='a614020f259c6de2f2fc9740f4ddca77d26cf3ef'
assert authority['source_readback']==inputs['source_readback']=='d1d4b8a4f2b54e2b3a5bcfb6c020091b8c0c6f8a'
assert inputs['source_root']=='research/checkpoints/f86-three-twelve-incoming-carry-generalization-source182'
assert authority['root_source_review']=='495920b2375fe6274493fdd2c453bfa91de48210'
assert authority['root_source_review_readback']=='8dcd158edb45636b217f6f210f4c1c86418d042e'
assert authority['root_control_review_source']==publication['approved_preparation_commit']
assert re.fullmatch(r'[0-9a-f]{40}',authority['root_control_review_source'])
control_review=json.loads((root/'ROOT_CURRENT_CONTROL_REVIEW.json').read_text())
assert control_review['status']=='PASS_ROOT_CURRENT_CONTROL_REVIEW'
assert control_review['approved_preparation_commit']==publication['approved_preparation_commit']
assert authority['new_processes_allowed']==3 and authority['limits']==limits
assert authority['root_review_complete'] is True and authority['column_ledger_serialization_review_complete'] is True
assert authority['column_ledger_binding']==pin(root/'PRIOR_ATTEMPT_HISTORY.json')
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [["runner","verify_three_stages.py"],["inputs","INPUT_BINDINGS.json"],["authority","PRELAUNCH_AUTHORITY.json"],["history","PRIOR_ATTEMPT_HISTORY.json"],["source_review","SOURCE_REVIEW.json"],["source_review_binding","SOURCE_REVIEW_BINDING.json"],["root_control_review","ROOT_CURRENT_CONTROL_REVIEW.json"],["source_scope","SOURCE_SCOPE.json"],["source_readback","reference/Source/SOURCE_READBACK.json"],["source_review_readback","reference/Peer/SOURCE_READBACK.json"],["source_review_time_qualification","SOURCE_REVIEW_TIME_QUALIFICATION.json"],["claim_recovery","CLAIM_RECOVERY.json"],["task_snapshot","CURRENT_TASK_SNAPSHOT.json"],["input_custody","INPUT_CUSTODY.json"],["baseline_inputs","baseline/INPUT_BINDINGS.json"],["baseline_history","baseline/PRIOR_ATTEMPT_HISTORY.json"],["closed_column_report","reference/ClosedColumn/LEAN_VERIFICATION.json"],["closed_column_terminal","reference/ClosedColumn/EXEC_TERMINAL_RECEIPT.json"],["closed_column_binding","CLOSED_COLUMN_BINDING.json"],["peer_public_interface","reference/Peer/PUBLIC_INTERFACE.json"],["latest_column_binding","LATEST_COLUMN_ATTEMPT_BINDING.json"],["latest_column_report","reference/ClosedActual85318/LEAN_VERIFICATION.json"],["latest_column_terminal","reference/ClosedActual85318/EXEC_TERMINAL_RECEIPT.json"],["latest_column_launch","reference/ClosedActual85318/EXEC_LAUNCH_RECEIPT.json"],["latest_column_log","reference/ClosedActual85318/01_compile.log"],["latest_column_resource","reference/ClosedActual85318/01_compile.resource.json"]]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 3 in os.sched_getaffinity(0)
claim_recovery=json.loads((root/'CLAIM_RECOVERY.json').read_text())
snapshot=json.loads((root/'CURRENT_TASK_SNAPSHOT.json').read_text())
assert claim_recovery['status']=='EXACT_SAME_AGENT_EXPIRED_LEASE_RECOVERY_COMPLETE'
assert claim_recovery['native_runs']==0 and claim_recovery['accepted_objects_replayed']==0 and claim_recovery['cost_reset'] is False
assert snapshot==claim_recovery['after']['root_column50_claim_latest']
assert claim_recovery['before']['root_column50_claim_latest']['task']['fence']==5
assert snapshot['task']['fence']==6 and snapshot['task']['agentNumber']==468
for key in ['taskId','agentNumber','owner','fence']:
    assert authority['task'][key]==snapshot['task'][key]
assert authority['claim_recovery_binding']==pin(root/'CLAIM_RECOVERY.json')
source_review=json.loads((root/'SOURCE_REVIEW.json').read_text())
review_binding=json.loads((root/'SOURCE_REVIEW_BINDING.json').read_text())
assert review_binding['review_commit']==authority['root_source_review']
assert review_binding['review_readback']==authority['root_source_review_readback']
assert review_binding['review_binding']==pin(root/'SOURCE_REVIEW.json')
assert source_review['status']=='PASS_INDEPENDENT_SOURCE_ONLY_CURRENT_NATIVE_PENDING'
assert source_review['candidate']['commit']==inputs['source_commit'] and source_review['candidate']['root']==inputs['source_root']
assert source_review['readback']['commit']==inputs['source_readback']
assert source_review['source']==inputs['sources']['source']['binding'] and source_review['audit']==inputs['sources']['audit']['binding']
assert source_review['data']['passed']==87 and source_review['data']['failed']==0
assert source_review['data']['old_suite_runs']==source_review['data']['author_suite_runs']==source_review['native_runs']==0
assert source_review['native_acceptance'] is False and source_review['control_approval'] is False and source_review['new_object'] is None
assert source_review['public_interface']['current_arity']==24 and source_review['public_interface']['replacement_premises']==0
source_text=Path(inputs['sources']['source']['path']).read_text()
audit_text=Path(inputs['sources']['audit']['path']).read_text()
assert source_review['public_interface']['complete_source_header'] in source_text
assert source_review['public_interface']['full_literal_audit']=='PUBLIC_INTERFACE.json'
public_interface=json.loads((root/'reference/Peer/PUBLIC_INTERFACE.json').read_text())
assert public_interface['new_complete_source_header']==source_review['public_interface']['complete_source_header']
assert public_interface['new_complete_literal_audit']==audit_text
assert len(public_interface['current_telescope']['args'])==24 and public_interface['same_conclusion'] is True
scope=json.loads((root/'SOURCE_SCOPE.json').read_text())
assert scope['new_source']==inputs['sources']['source']['binding'] and scope['new_audit']==inputs['sources']['audit']['binding']
assert scope['new_arity']==24 and scope['old_arity']==25 and scope['replacement_premise'] is None
assert scope['source_delta']==source_review['exact_operations'] and scope['native_runs']==0
assert scope['all_private_proofs_inherited_unchanged'] and scope['all_other_public_proof_steps_inherited_unchanged'] and scope['conclusion_exact']
module=inputs['module'];assert module=='ThreeTwelveCarryBalanceReturn'
assert inputs['explicit_imports']==inputs['explicit_project_imports']==['P196.Foundations.LychrelDigitSums']
assert re.findall(r'^import\s+(\S+)\s*$',source_text,re.M)==inputs['explicit_imports']
assert re.findall(r'^import\s+(\S+)\s*$',audit_text,re.M)==[module]
assert not (objects/(module+'.olean')).exists()
baseline_inputs=json.loads((root/'baseline/INPUT_BINDINGS.json').read_text())
assert inputs['runtime_and_standard']==baseline_inputs['runtime_and_standard']
custody=json.loads((root/'INPUT_CUSTODY.json').read_text())
old_rows=[x for x in baseline_inputs['objects'] if x['module']=='P196.Foundations.LychrelDigitSums']
assert len(old_rows)==1 and custody['original_record']==old_rows[0]
assert custody['baseline_input_binding']==pin(root/'baseline/INPUT_BINDINGS.json')
assert len(inputs['objects'])==1 and inputs['objects'][0]==custody['current_record']
foundation=inputs['objects'][0]
assert foundation['module']=='P196.Foundations.LychrelDigitSums' and foundation['binding']==old_rows[0]['binding']
assert foundation['permissions']==old_rows[0]['permissions'] and foundation['binding']['bytes']==13922984
assert foundation['binding']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
assert foundation['path']==str(objects/'P196/Foundations/LychrelDigitSums.olean')
assert inputs['search_path']=={'LEAN_PATH':str(objects)+':'+str(runtime/'lean4/lib/lean'),
    'LD_LIBRARY_PATH':str(runtime/'lean4/lib/lean'),'PATH':str(runtime/'lean4/bin')+':/usr/bin:/bin'}
found=[str(Path(p)/'P196/Foundations/LychrelDigitSums.olean') for p in inputs['search_path']['LEAN_PATH'].split(':') if (Path(p)/'P196/Foundations/LychrelDigitSums.olean').is_file()]
assert found and found[0]==foundation['path']
prior=Decimal(history['prior_consumed_seconds'])
assert authority['prior_consumed_seconds']==str(prior) and history['cost_reset'] is False
assert authority['separate_phase_b_seconds']==history['separate_phase_b_seconds']=='191.541972642'
assert history['ledgers_not_silently_combined'] is True and history['lower_history_included'] is False and history['original153_history_included'] is False
assert history['new_component_prior_seconds']=='0' and history['accepted_parent_replays']==0
assert history['previous_column_history_binding']==pin(root/'baseline/PRIOR_ATTEMPT_HISTORY.json')
assert history['previous_column_history']==json.loads((root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text())
closed=json.loads((root/'reference/ClosedColumn/LEAN_VERIFICATION.json').read_text())
closed_binding=json.loads((root/'CLOSED_COLUMN_BINDING.json').read_text())
assert closed_binding['candidate']['commit']=='ef1e758b306d11210ea5ab08c22b760e93d7f5b9'
assert closed_binding['candidate']['readback']=='71c942897efe1404561ca44c7f96113b4e0fb5bf'
assert closed_binding['report_binding']==pin(root/'reference/ClosedColumn/LEAN_VERIFICATION.json')
assert closed_binding['terminal_binding']==pin(root/'reference/ClosedColumn/EXEC_TERMINAL_RECEIPT.json')
assert closed['status']=='FAILED' and closed['native_processes_started']==4 and len(closed['stages'])==4
assert closed['accepted_parent_stages_rerun']==0
assert sum((Decimal(x['seconds']) for x in closed['stages']),Decimal(0))==Decimal(closed['current_charge_seconds'])
assert Decimal(closed['prior_consumed_seconds'])+Decimal(closed['current_charge_seconds'])==Decimal(closed['all_column50_seconds'])
assert Decimal(closed['all_column50_seconds'])==Decimal(history['previous_column_history']['prior_consumed_seconds'])
latest_binding=json.loads((root/'LATEST_COLUMN_ATTEMPT_BINDING.json').read_text())
latest=json.loads((root/'reference/ClosedActual85318/LEAN_VERIFICATION.json').read_text())
latest_terminal=json.loads((root/'reference/ClosedActual85318/EXEC_TERMINAL_RECEIPT.json').read_text())
latest_launch=json.loads((root/'reference/ClosedActual85318/EXEC_LAUNCH_RECEIPT.json').read_text())
assert latest_binding['session']==latest_launch['session_id']==85318 and latest_terminal['exit_code']==1
for field,name in [('report_binding','LEAN_VERIFICATION.json'),('terminal_binding','EXEC_TERMINAL_RECEIPT.json'),('launch_binding','EXEC_LAUNCH_RECEIPT.json'),('log_binding','01_compile.log'),('resource_binding','01_compile.resource.json')]:
    assert latest_binding[field]==pin(root/'reference/ClosedActual85318'/name)
assert latest['status']=='FAILED' and latest['native_processes_started']==1 and len(latest['stages'])==1
assert latest['generated_objects']=={} and latest['components']=={} and latest['accepted_parent_stages_rerun']==0
assert latest['prelaunch_publication']['commit']==latest_binding['enabled_commit']=='8cc4fe38f410be03f1c4f3314b1591f1eb98fc1f'
assert latest['prelaunch_publication']['readback']==latest_binding['enabled_readback']=='6d9cdee577a482cc3ce3f5fe85f47503634f8298'
assert latest['input_bindings']==pin(root/'baseline/INPUT_BINDINGS.json')
assert latest['history']==json.loads((root/'baseline/PRIOR_ATTEMPT_HISTORY.json').read_text())
failed=latest['stages'][0]
assert failed['stage']=='compile' and failed['module']=='SeventeenOneU26OneFourteenMatchedReturn'
assert failed['returncode']==-9 and failed['timed_out'] is True and failed['object'] is None and failed['query_reports']==[]
assert failed['log_binding']==latest_binding['log_binding'] and (root/'reference/ClosedActual85318/01_compile.log').read_bytes()==b''
assert failed['resource_binding']==latest_binding['resource_binding']
assert failed['resources']=={'memory':[8589934592]*2,'cpu':[60]*2,'stack':[67108864]*2,'file_bytes':[67108864]*2,'affinity':[3]}
assert failed['input_postcheck']=={'input_objects':126,'standard_objects':1471,'runtime_components':5,'source_files':2,'exact':True}
assert latest['prior_consumed_seconds']==closed['all_column50_seconds']
assert sum((Decimal(x['seconds']) for x in latest['stages']),Decimal(0))==Decimal(latest['current_charge_seconds'])
assert Decimal(latest['prior_consumed_seconds'])+Decimal(latest['current_charge_seconds'])==Decimal(latest['all_column50_seconds'])
assert latest['all_column50_seconds']==latest_binding['new_column_seconds']=='1509.3516461689926'
assert history['column_serialization']['closed_report_binding']==latest_binding['report_binding']
assert history['latest_closed_column_attempt']==latest_binding
assert prior==Decimal(latest['all_column50_seconds'])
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
component_specs=[['ThreeTwelveCarryBalanceReturn','source','audit',['same_three_twelve_low011_high000_return'],['literal_same_three_twelve_low011_high000_return']]]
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
