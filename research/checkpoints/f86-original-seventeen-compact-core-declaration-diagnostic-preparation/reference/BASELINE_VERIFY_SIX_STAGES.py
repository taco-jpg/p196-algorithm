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
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1}

def pin(p):
    p=Path(p);n=p.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''):s.update(b);g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
def save():
    temp=root/'LEAN_VERIFICATION.json.tmp';temp.write_text(json.dumps(report,indent=2)+'\n');os.replace(temp,root/'LEAN_VERIFICATION.json')
def check_static():
    assert len(inputs['objects'])==228 and len(inputs['runtime_and_standard'])==1476
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values(): assert pin(x['path'])==x['binding'],x['path']
    return {'input_objects':228,'standard_objects':1471,'runtime_components':5,'source_files':4,'exact':True}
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

assert authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==1
assert authority['task']['taskId']=='p196-f86-original17-two-checked-exit-successors-full153'
assert authority['task']['status']=='active' and authority['task']['agentNumber']==468 and authority['task']['fence']==1
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['source_commit']==inputs['source_commit']=='e252c346652c4aba23de979da54ba6b0e04a3c6e'
assert authority['new_processes_allowed']==6 and authority['limits']==limits
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
for field,name in [('runner','verify_six_stages.py'),('inputs','INPUT_BINDINGS.json'),
                    ('authority','PRELAUNCH_AUTHORITY.json'),('history','PRIOR_ATTEMPT_HISTORY.json')]:
    assert pin(root/name)==publication[field]
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'LEAN_VERIFICATION.json').exists()
assert 1 in os.sched_getaffinity(0)
core=inputs['core_module'];module=inputs['module'];endpoint=inputs['endpoint']
for name in [core,module]:assert not (objects/(name.replace('.','/')+'.olean')).exists()
prior=Decimal(history['prior_consumed_seconds']);ceiling=Decimal(history['ceiling_seconds'])
assert ceiling==1200 and prior==Decimal('657.473090396997596') and ceiling-prior==Decimal(history['remaining_seconds'])
precheck=check_static()
report={'schema':1,'status':'RUNNING','source_commit':inputs['source_commit'],'source_readback':inputs['source_readback'],
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'sources':inputs['sources'],'prelaunch_publication':publication,
    'prelaunch_authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'history':history,'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),'input_precheck':precheck,
    'generated_objects':{},'stages':[],'native_processes_started':0,'accepted_parent_stages_rerun':0,
    'prior_consumed_seconds':str(prior),'ceiling_seconds':str(ceiling),'current_charge_seconds':'0',
    'remaining_seconds':str(ceiling-prior),'components':{},'canonical_pool_admission':False,
    'whole5145_runtime_equivalence_claimed':False,'full_original196_endpoint_compiled':False,'P196':'UNDECIDED'}
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:json.dump({'authority':pin(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f)
env=dict(os.environ);env.update(inputs['search_path'])
core_names=['P196.Research.Original17CheckedExitWitnessPorts.'+x for x in ['same_checked_actual49_exit_ports','same_original_witness_exit_ports','same_parent_witness_extension']]
bridge_names=['P196.Research.Original17CheckedExitWitnessPortsLiteralBridge.'+x for x in ['packed_witness_exact_iff','extended_witness_exact_iff','same_parent_witness_extension_literal']]
stages=[
 ('01_core_compile',core,'compile',[str(lean),*flags,'-o',str(objects/(core+'.olean')),inputs['sources']['core']['relative_path']],core_names),
 ('02_core_replay',core,'official_replay',[str(checker),core],[]),
 ('03_core_literal_audit',core,'literal_audit',[str(lean),*flags,inputs['sources']['witness_literal_bridge']['relative_path']],bridge_names),
 ('04_original_compile',module,'compile',[str(lean),*flags,'-o',str(objects/(module.replace('.','/')+'.olean')),inputs['sources']['source']['relative_path']],[endpoint]),
 ('05_original_replay',module,'official_replay',[str(checker),module],[]),
 ('06_original_literal_audit',module,'literal_audit',[str(lean),*flags,inputs['sources']['audit']['relative_path']],['P196.Research.Original17UpperFourSixRowsLiteralAudit.full_quantified_exact_iff',endpoint])]
current_charge=Decimal(0)
active=None
process=None
try:
    for label,name,kind,command,queries in stages:
        remaining=ceiling-prior-current_charge
        assert remaining>Decimal(2), 'Shared original153 budget exhausted before next launch'
        assert authority['task']['expiresAt']>time.time_ns()//1000000, 'Task lease expired before next launch'
        stage_begin=stamp();process=None;code=None
        active={'label':label,'module':name,'stage':kind,'command':command,'stage_begin':stage_begin,
                'charge_applied':False,'launch_started':False,'process_returned':False}
        report['inflight']=active;save()
        check_static();check_generated();static_pre_end=stamp()
        elapsed_pre=Decimal(static_pre_end['monotonic_ns']-stage_begin['monotonic_ns'])/Decimal(1000000000)
        wall=min(Decimal(60),remaining-elapsed_pre-Decimal(2));assert wall>0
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
        report['all_attempts_seconds']=str(prior+current_charge);report['remaining_seconds']=str(ceiling-prior-current_charge)
        report.pop('inflight',None);active=None
        assert prior+current_charge<=ceiling
        if code!=0 or timed_out:report['status']='FAILED';save();print(json.dumps(record),flush=True);break
        if kind=='literal_audit':report['components'][name]={'status':'PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT','object':object_binding}
        save();print(json.dumps(record),flush=True)
    else:
        report['status']='PASS_BOTH_COMPONENTS_SIX_STAGES';report['full_original196_endpoint_compiled']=True;save()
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
    report['current_charge_seconds']=str(current_charge);report['all_attempts_seconds']=str(prior+current_charge)
    report['remaining_seconds']=str(ceiling-prior-current_charge)
    report['status']='WRAPPER_FAILED';report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)};save();raise
print(json.dumps({'status':report['status'],'stage_count':len(report['stages']),'current_charge_seconds':report['current_charge_seconds'],
                  'remaining_seconds':report['remaining_seconds'],'P196':'UNDECIDED'}),flush=True)
raise SystemExit(0 if report['status']=='PASS_BOTH_COMPONENTS_SIX_STAGES' else 1)
