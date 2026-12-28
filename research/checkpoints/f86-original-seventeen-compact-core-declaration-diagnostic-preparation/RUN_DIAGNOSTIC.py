from pathlib import Path
from decimal import Decimal
import hashlib, json, os, re, resource, signal, subprocess, time

root = Path(__file__).resolve().parent
runtime = Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
lean = runtime / 'lean4/bin/lean'
source = root / 'source/Original17CheckedExitWitnessPorts.lean'
original = root / 'reference/Original17CheckedExitWitnessPorts.lean'
output = root / 'diagnostic_object/Original17CheckedExitWitnessPorts.olean'
markers_dir = root / 'markers'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'stack_bytes':67108864,'log_bytes':67108864,'cpus':1,'cpu':1}
expected_task = 'p196-f86-original17-two-checked-exit-successors-full153'

def pin(path):
    p=Path(path); n=p.stat().st_size; s=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with p.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''): s.update(b); g.update(b)
    return {'bytes':n,'sha256':s.hexdigest(),'git_blob_sha1':g.hexdigest(),'mode':'100644'}

def stamp():
    return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}

def save():
    p=root/'DIAGNOSTIC_RESULT.json.tmp'
    p.write_text(json.dumps(report,indent=2)+'\n')
    os.replace(p,root/'DIAGNOSTIC_RESULT.json')

def check_inputs():
    assert len(inputs['objects'])==228 and len(inputs['runtime_and_standard'])==1476
    assert sum(x['kind']=='standard' for x in inputs['runtime_and_standard'])==1471
    for x in inputs['objects']:
        assert pin(x['path'])==x['binding'],x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['runtime_and_standard']:
        assert pin(x['path'])=={k:x[k] for k in ['bytes','sha256','git_blob_sha1','mode']},x['path']
        assert Path(x['path']).stat().st_mode&0o777==x['permissions'],x['path']
    for x in inputs['sources'].values():
        assert pin(x['path'])==x['binding'],x['path']
    assert pin(original)==inverse['original']
    assert pin(source)==inverse['instrumented']
    restored=source.read_text()
    for marker in inverse['markers']:
        assert restored.count(marker['inserted_text'])==1
        restored=restored.replace(marker['inserted_text'],'',1)
    assert restored.encode()==original.read_bytes()
    assert original.read_bytes()==Path(inputs['sources']['core']['path']).read_bytes()
    return {'accepted_objects':228,'standard_objects':1471,'runtime_components':5,'original_source_files':4,
            'diagnostic_source_exact':True,'stripping_inverse_exact':True,'all_pins_and_permissions_exact':True,
            'inputs_rebuilt':0,'whole5145_runtime_equivalence_claimed':False}

def marker_observations():
    observed=[]
    for marker in inverse['markers']:
        p=Path(marker['path'])
        assert p.parent==markers_dir and p.name==marker['id']+'.txt'
        if p.exists():
            text=p.read_text()
            assert text==marker['expected_body'],str(p)
            observed.append({'index':marker['index'],'id':marker['id'],'kind':marker['kind'],
                'name':marker['name'],'original_line':marker['original_line'],
                'binding':pin(p),'mtime_ns':p.stat().st_mtime_ns,'path':str(p)})
    assert [x['index'] for x in observed]==list(range(len(observed))), 'Non-prefix marker files'
    return observed

def query_reports(log):
    text=log.read_text();position=0;rows=[]
    for name in ['P196.Research.Original17CheckedExitWitnessPorts.'+x for x in inverse['queries']]:
        pattern=re.compile("'"+re.escape(name)+r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)\s*")
        m=pattern.match(text,position)
        assert m is not None,{'expected':name,'position':position}
        axioms={a.strip() for a in (m.group(1) or '').split(',') if a.strip()}
        assert axioms<={'propext','Classical.choice','Quot.sound'}
        rows.append({'name':name,'axioms':sorted(axioms)});position=m.end()
    assert position==len(text) and 'sorryAx' not in text
    return rows

# Preparation never supplies this file. Root must issue the exact current authority after review.
authority=json.loads((root/'ROOT_DIAGNOSTIC_AUTHORIZATION.json').read_text())
publication=json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
inputs=json.loads((root/'INPUT_BINDINGS.json').read_text())
inverse=json.loads((root/'MARKER_STRIPPING_INVERSE.json').read_text())
history=json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
assert authority['native_enabled'] is True and authority['agent']==468 and authority['fence']==2
assert authority['kind']=='compile-diagnostic-only' and authority['new_processes_allowed']==1
assert authority['task']['taskId']==expected_task and authority['task']['agentNumber']==468
assert authority['task']['fence']==2 and authority['task']['status']=='active'
assert authority['task']['expiresAt']>time.time_ns()//1000000
assert authority['limits']==limits and authority['source_commit']==inputs['source_commit']=='e252c346652c4aba23de979da54ba6b0e04a3c6e'
assert authority['prelaunch_binding']==pin(root/'PRELAUNCH_PUBLICATION.json')
assert publication['status']=='PASS_COMPLETE_PRELAUNCH_READBACK'
assert authority['prelaunch_commit']==publication['commit']
for relative,binding in publication['required_files'].items():
    p=root/relative
    assert p.resolve().is_relative_to(root.resolve())
    assert pin(p)==binding,relative
required={'RUN_DIAGNOSTIC.py','INPUT_BINDINGS.json','PRIOR_ATTEMPT_HISTORY.json','MARKER_STRIPPING_INVERSE.json',
          'source/Original17CheckedExitWitnessPorts.lean','reference/Original17CheckedExitWitnessPorts.lean'}
assert required<=set(publication['required_files'])
assert not (root/'ACTIVATION_CONSUMED.json').exists() and not (root/'DIAGNOSTIC_RESULT.json').exists()
assert not output.exists() and not markers_dir.exists()
assert 1 in os.sched_getaffinity(0)
prior=Decimal(history['prior_consumed_seconds']);ceiling=Decimal(history['ceiling_seconds'])
assert prior==Decimal('724.066324343997596') and ceiling==Decimal(1200)
assert ceiling-prior==Decimal('475.933675656002404')==Decimal(history['remaining_seconds'])
assert authority['prior_consumed_seconds']==str(prior) and authority['remaining_seconds']==str(ceiling-prior)
assert inputs['search_path']['LEAN_PATH']=='/workspace/scratch/root468-original17-compact-native156/objects:'+str(runtime/'lean4/lib/lean')
assert inputs['search_path']['PATH']==str(runtime/'lean4/bin')+':/usr/bin:/bin'
assert inputs['search_path']['LD_LIBRARY_PATH']==str(runtime/'lean4/lib/lean')
command=[str(lean),*flags,'-o',str(output),source.name]
env=dict(os.environ);env.update(inputs['search_path'])
report={'schema':1,'status':'RUNNING_DIAGNOSTIC_ONLY','candidate':'e252c346652c4aba23de979da54ba6b0e04a3c6e',
    'authority':pin(root/'ROOT_DIAGNOSTIC_AUTHORIZATION.json'),'publication':publication,
    'input_bindings':pin(root/'INPUT_BINDINGS.json'),'source':inverse['instrumented'],'original_source':inverse['original'],
    'history':history,'command':command,'cwd':str(source.parent),'search_path':inputs['search_path'],
    'limits':limits,'allowed_cpu_list_before':sorted(os.sched_getaffinity(0)),
    'native_processes_started':0,'replay_executions':0,'audit_executions':0,
    'accepted_supplier_stages_rerun':0,'diagnostic_object_acceptance':False,'downstream_launches':0,
    'prior_consumed_seconds':str(prior),'current_charge_seconds':'0',
    'all_attempts_seconds':str(prior),'remaining_seconds':str(ceiling-prior),'cause':'UNESTABLISHED',
    'full_original196_endpoint_compiled':False,'canonical_pool_admission':False,'P196':'UNDECIDED'}
charge_start=stamp();report['phase_timestamps']={'charge_start':charge_start}
process=None;before_cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
log=root/'compile.log';resource_file=root/'compile.resource.json'
try:
    save()
    with (root/'ACTIVATION_CONSUMED.json').open('x') as f:
        json.dump({'authority':report['authority'],'prelaunch_commit':publication['commit'],'one_process_only':True},f)
    report['input_precheck']=check_inputs()
    pre_end=stamp();report['phase_timestamps']['precheck_end']=pre_end
    elapsed=Decimal(pre_end['monotonic_ns']-charge_start['monotonic_ns'])/Decimal(1000000000)
    wall=min(Decimal(60),ceiling-prior-elapsed-Decimal(2))
    assert wall>0 and authority['task']['expiresAt']>time.time_ns()//1000000
    report['wall_wait_limit_seconds']=str(wall)
    output.parent.mkdir(parents=True,exist_ok=False)
    markers_dir.mkdir(exist_ok=False)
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
    report['phase_timestamps']['launch_start']=stamp();save()
    with log.open('xb') as out:
        process=subprocess.Popen(command,cwd=source.parent,env=env,stdout=out,stderr=subprocess.STDOUT,preexec_fn=setup)
        report['native_processes_started']=1;report['pid']=process.pid
        report['phase_timestamps']['launch_end']=stamp()
        report['phase_timestamps']['wait_start']=stamp();save()
        timed_out=False
        try:
            code=process.wait(timeout=float(wall))
            report['phase_timestamps']['wait_end']=stamp()
        except subprocess.TimeoutExpired:
            report['phase_timestamps']['wait_end']=stamp();timed_out=True
            report['phase_timestamps']['timeout_cleanup_start']=stamp()
            os.killpg(process.pid,signal.SIGKILL);code=process.wait()
            report['phase_timestamps']['timeout_cleanup_end']=stamp()
    report.update({'returncode':code,'timed_out':timed_out})
    report['phase_timestamps'].setdefault('timeout_cleanup_start',None)
    report['phase_timestamps'].setdefault('timeout_cleanup_end',None)
    save()
    report['phase_timestamps']['postcheck_start']=stamp()
    report['input_postcheck']=check_inputs()
    observed=marker_observations();report['markers']=observed
    report['last_marker']=observed[-1] if observed else None
    report['next_marker']=inverse['markers'][len(observed)]['id'] if len(observed)<len(inverse['markers']) else None
    report['log_binding']=pin(log)
    report['diagnostic_object']=pin(output) if output.exists() else None
    report['resources']=json.loads(resource_file.read_text());report['resource_binding']=pin(resource_file)
    if code==0 and not timed_out:
        assert len(observed)==len(inverse['markers']) and output.exists()
        report['axiom_reports']=query_reports(log)
        report['status']='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED'
    else:
        report['status']='DIAGNOSTIC_COMPILE_FAILED'
except BaseException as exc:
    if process is not None and process.poll() is None:
        report['phase_timestamps']['exception_cleanup_start']=stamp()
        try:os.killpg(process.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        process.wait();report['phase_timestamps']['exception_cleanup_end']=stamp()
    report['status']='DIAGNOSTIC_WRAPPER_FAILED'
    report['wrapper_error']={'type':type(exc).__name__,'message':str(exc)}
    if process is not None:report['returncode']=process.returncode
    if log.exists():report['log_binding']=pin(log)
    if output.exists():report['diagnostic_object']=pin(output)
    try:
        observed=marker_observations();report['markers']=observed
        report['last_marker']=observed[-1] if observed else None
    except BaseException as marker_error:
        report['marker_capture_error']={'type':type(marker_error).__name__,'message':str(marker_error)}
finally:
    after_cpu=resource.getrusage(resource.RUSAGE_CHILDREN)
    report['child_cpu_delta']={'user_seconds':after_cpu.ru_utime-before_cpu.ru_utime,
                              'system_seconds':after_cpu.ru_stime-before_cpu.ru_stime}
    report['child_maxrss_cumulative_kib']=after_cpu.ru_maxrss
    finish=stamp();report['phase_timestamps']['charge_end']=finish
    charge=Decimal(finish['monotonic_ns']-charge_start['monotonic_ns'])/Decimal(1000000000)
    report['current_charge_seconds']=str(charge)
    report['all_attempts_seconds']=str(prior+charge);report['remaining_seconds']=str(ceiling-prior-charge)
    report['within_shared_ceiling']=prior+charge<=ceiling
    t=report['phase_timestamps']
    for field,a,b in [('launch_seconds','launch_start','launch_end'),('wait_seconds','wait_start','wait_end'),
                      ('timeout_cleanup_seconds','timeout_cleanup_start','timeout_cleanup_end')]:
        report[field]=None if not t.get(a) or not t.get(b) else str(Decimal(t[b]['monotonic_ns']-t[a]['monotonic_ns'])/Decimal(1000000000))
    save()
print(json.dumps({k:report.get(k) for k in ['status','returncode','timed_out','native_processes_started',
    'last_marker','next_marker','current_charge_seconds','remaining_seconds','diagnostic_object_acceptance']}),flush=True)
raise SystemExit(0 if report['status']=='DIAGNOSTIC_COMPILE_COMPLETE_NOT_ADMITTED' else 1)
