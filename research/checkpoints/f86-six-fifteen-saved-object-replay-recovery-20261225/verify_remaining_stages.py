import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root = root
foundation = foundation_root / 'P196/Foundations/LychrelDigitSums.olean'
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'SixFifteenFutureReturn'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 180, 'cpus': 1, 'stack_bytes': 67108864}
def binding(p):
    p = pathlib.Path(p); size = p.stat().st_size
    sha = hashlib.sha256(); git = hashlib.sha1(b'blob '+str(size).encode()+b'\0'); total = 0
    with p.open('rb') as handle:
        for block in iter(lambda: handle.read(1048576), b''):
            total += len(block); sha.update(block); git.update(block)
    assert total == size
    return {'bytes': size, 'sha256': sha.hexdigest(), 'git_blob_sha1': git.hexdigest(), 'mode': '100644'}
assert binding(lean)['sha256'] == '92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256'] == '4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256'] == 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
dependency_objects = {'/workspace/scratch/p196-manager365-native-recovery/exact38/objects/P196/Foundations/LychrelDigitSums.olean': 'a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
obj = root / (module+'.olean')
assert obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join([str(root), str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH'] = str(runtime/'lean4/lib/lean')
env['PATH'] = str(runtime/'lean4/bin') + os.pathsep + env.get('PATH','')
allowed_cpus_before_launch = sorted(os.sched_getaffinity(0))
preferred_cpu = 3
cpu = preferred_cpu if preferred_cpu in allowed_cpus_before_launch else min(allowed_cpus_before_launch)
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
    measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))}
    assert measured['memory']==[8589934592,8589934592] and measured['cpu']==[60,60] and measured['stack']==[67108864,67108864] and len(measured['affinity'])==1 and measured['affinity']==[cpu]
    with (root/(stage+'.resource.json')).open('x') as f: json.dump(measured,f,sort_keys=True)
prior_failure = json.loads((root/'history/initial_timeout/LEAN_VERIFICATION.json').read_text())
overlay = json.loads((root/'EXACT_OBJECT_OVERLAY.json').read_text())
assert binding(root/(module+'.lean')) == prior_failure['source'] and binding(root/(module+'Audit.lean')) == prior_failure['audit']
prior_overlay = json.loads((root/'history/overlay_attempt/LEAN_VERIFICATION.json').read_text())
assert prior_overlay['status']=='FAILED' and len(prior_overlay['stages'])==2
assert prior_overlay['stages'][0]['returncode']==0 and prior_overlay['stages'][0]['timed_out'] is False
assert prior_overlay['stages'][1]['returncode']==-9 and prior_overlay['stages'][1]['timed_out'] is True
assert binding(obj)==prior_overlay['object']==prior_overlay['stages'][0]['object']==prior_overlay['stages'][1]['object']
assert binding(root/'compile.log')['sha256']==prior_overlay['stages'][0]['log_sha256']
assert binding(root/(module+'.lean'))==prior_overlay['source'] and binding(root/(module+'Audit.lean'))==prior_overlay['audit']
report = {'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'limits':limits,'affinity_selection':{'preferred_cpu':preferred_cpu,'allowed_before_launch':allowed_cpus_before_launch,'selected_cpu':cpu,'policy':'CPU3 if allowed, otherwise minimum allowed CPU; exactly one CPU'},'stages':[],'dependency_count':len(dependency_objects),'dependency_objects_before':{p:binding(p) for p in dependency_objects},'full_project_endpoint_compiled':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'}
def save():
    (root/'LEAN_VERIFICATION.json').write_text(json.dumps(report,indent=2)+'\n')
commands = [('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
report['overlay'] = {'file':'EXACT_OBJECT_OVERLAY.json', **binding(root/'EXACT_OBJECT_OVERLAY.json')}
report['prior_failure'] = {'file':'history/initial_timeout/LEAN_VERIFICATION.json', **binding(root/'history/initial_timeout/LEAN_VERIFICATION.json')}
report['original_failure_seconds'] = prior_failure['stages'][0]['seconds']
report['source_and_audit_unchanged_from_failed_attempt'] = True
report['native_processes_started'] = 0
report['accepted_supplier_reruns'] = 0
report['new_compile_processes'] = 0
report['object'] = binding(obj)
report['reused_compile'] = prior_overlay['stages'][0]
report['prior_overlay'] = {'file':'history/overlay_attempt/LEAN_VERIFICATION.json', **binding(root/'history/overlay_attempt/LEAN_VERIFICATION.json')}
report['prior_overlay_wall_seconds'] = sum(x['seconds'] for x in prior_overlay['stages'])
report['changed_future_limit'] = {'wall_seconds_before':60,'wall_seconds_after':180,'cpu_seconds_unchanged':60,'memory_and_stack_unchanged':True}
report['execution_scope'] = 'At most one official replay then one unchanged original literal audit. Exact prior successful compile is reused; no new compilation.'
report['root_cause'] = 'UNESTABLISHED'
save()
for stage,command in commands:
    path = root/(stage+'.log'); assert not path.exists()
    def timestamp():
        return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}
    timing={'combined_begin':timestamp(),'launch_begin':None,'launch_end':None,
        'wait_begin':None,'wait_end':None,'timeout_cleanup_begin':None,'timeout_cleanup_end':None}
    start = time.monotonic(); timed_out = False
    cpu_before=resource.getrusage(resource.RUSAGE_CHILDREN)
    with path.open('xb') as log:
        timing['launch_begin']=timestamp()
        process = subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup)
        report['native_processes_started'] += 1
        timing['launch_end']=timestamp()
        timing['wait_begin']=timestamp()
        try:
            code = process.wait(timeout=180)
            timing['wait_end']=timestamp()
        except subprocess.TimeoutExpired:
            timing['wait_end']=timestamp()
            timed_out=True
            timing['timeout_cleanup_begin']=timestamp()
            os.killpg(process.pid,signal.SIGKILL); code=process.wait()
            timing['timeout_cleanup_end']=timestamp()
    cpu_after=resource.getrusage(resource.RUSAGE_CHILDREN)
    seconds=time.monotonic()-start
    timing['combined_end']=timestamp()
    timing['combined_wall_charge_seconds']=seconds
    timing['launch_seconds']=(timing['launch_end']['monotonic_ns']-timing['launch_begin']['monotonic_ns'])/1e9
    timing['wait_seconds']=(timing['wait_end']['monotonic_ns']-timing['wait_begin']['monotonic_ns'])/1e9
    timing['timeout_cleanup_seconds']=None if not timed_out else (timing['timeout_cleanup_end']['monotonic_ns']-timing['timeout_cleanup_begin']['monotonic_ns'])/1e9
    timing['child_user_cpu_delta_seconds']=cpu_after.ru_utime-cpu_before.ru_utime
    timing['child_system_cpu_delta_seconds']=cpu_after.ru_stime-cpu_before.ru_stime
    timing['child_cpu_measurement_scope']='RUSAGE_CHILDREN delta in this single-stage wrapper process; no other children launched concurrently by this wrapper'
    timing['child_maxrss_cumulative_kib']=cpu_after.ru_maxrss
    row={'stage':stage,'command':command,'cwd':str(root),'returncode':code,'seconds':seconds,'timed_out':timed_out,'timing':timing,'log':path.name,'log_sha256':binding(path)['sha256'],'foundation_sha256_after':binding(foundation)['sha256']}
    assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
    assert row['foundation_sha256_after']==report['foundation']['sha256']
    row['runtime_unchanged'] = binding(lean)==report['runtime']['compiler'] and binding(checker)==report['runtime']['checker']
    assert row['runtime_unchanged']
    row['exact_overlay_foundation_unchanged'] = binding(foundation)==overlay['foundation']['binding']
    assert row['exact_overlay_foundation_unchanged']
    if obj.exists(): row['object']=binding(obj)
    row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())
    assert row['dependency_objects_unchanged']
    row['resource_evidence']=json.loads((root/(stage+'.resource.json')).read_text())
    row['resource_evidence_binding']=binding(root/(stage+'.resource.json'))
    report['stages'].append(row); save(); print(json.dumps(row),flush=True)
    if code!=0 or timed_out: report['status']='FAILED'; save(); break
    if stage=='compile': report['object']=binding(obj)
    else: assert binding(obj)==report['object']
else:
    text=(root/'compile.log').read_text()+(root/'imported_audit.log').read_text()
    groups=re.findall(r'depends on axioms: \[([^\]]*)\]',text); assert len(groups)==2 and 'sorryAx' not in text
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()}); assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms; report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'; save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)


