import hashlib, json, os, pathlib, re, resource, signal, subprocess, time
root = pathlib.Path(__file__).resolve().parent
runtime = pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
input_bindings = json.loads((root/'INPUT_BINDINGS.json').read_text())
foundation = pathlib.Path(input_bindings['foundation']['path'])
lean = runtime / 'lean4/bin/lean'
checker = runtime / 'checker/.lake/build/bin/lean4checker'
module = 'Return40TwelveRows50'
flags = ['-j1', '-s65536', '-DElab.async=false', '-DwarningAsError=true', '-DautoImplicit=false']
limits = {'memory_bytes': 8589934592, 'cpu_seconds': 60, 'wall_seconds': 60, 'cpus': 1, 'stack_bytes': 67108864}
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
assert binding(foundation) == {k: input_bindings['foundation'][k] for k in ['bytes','sha256','git_blob_sha1','mode']}
dependency_objects = {str(foundation): input_bindings['foundation']['sha256']}
for path, expected in dependency_objects.items(): assert binding(path)['sha256'] == expected
def check_runtime_and_standard():
    entries=input_bindings['runtime_and_standard']
    assert len(entries)==1476
    for item in entries:
        path=pathlib.Path(item['path'])
        assert binding(path)=={k:item[k] for k in ['bytes','sha256','git_blob_sha1','mode']},str(path)
        assert path.stat().st_mode&0o777==item['permissions'],str(path)
    return {'standard':1471,'runtime':5,'content_and_permissions':'EXACT'}
runtime_precheck=check_runtime_and_standard()
obj = root / (module+'.olean')
assert not obj.exists() and not (root/'LEAN_VERIFICATION.json').exists()
env = dict(os.environ)
env.update(input_bindings['search_path'])
allowed_cpus_before_launch = sorted(os.sched_getaffinity(0))
preferred_cpu = 1
assert preferred_cpu in allowed_cpus_before_launch
cpu = preferred_cpu
def setup():
    os.setsid(); os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(60,60))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
    measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))}
    assert measured['memory']==[8589934592,8589934592] and measured['cpu']==[60,60] and measured['stack']==[67108864,67108864] and len(measured['affinity'])==1 and measured['affinity']==[cpu]
    with (root/(stage+'.resource.json')).open('x') as f: json.dump(measured,f,sort_keys=True)
prior_history = json.loads((root/'PRIOR_ATTEMPT_HISTORY.json').read_text())
authority = json.loads((root/'PRELAUNCH_AUTHORITY.json').read_text())
publication = json.loads((root/'PRELAUNCH_PUBLICATION.json').read_text())
assert publication['status'] == 'PASS_COMPLETE_PRELAUNCH_READBACK'
assert binding(root/'verify_three_stages.py') == publication['runner']
assert binding(root/'INPUT_BINDINGS.json') == publication['inputs']
assert binding(root/'PRELAUNCH_AUTHORITY.json') == publication['authority']
assert binding(root/'PRIOR_ATTEMPT_HISTORY.json') == publication['history']
assert authority['task']['expiresAt'] > time.time_ns()//1000000
assert authority['new_processes_allowed'] == 3 and authority['fence'] == 1
assert authority['native_enabled'] is True and authority['agent'] == 468
assert authority['task_id'] == 'p196-f86-u26-one-sevenrows49-column50-continuation'
assert authority['source_commit'] == input_bindings['source_commit']
assert binding(root/(module+'.lean')) == input_bindings['source'] and binding(root/(module+'Audit.lean')) == input_bindings['audit']
assert not (root/'P196').exists()
report = {'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'limits':limits,'affinity_selection':{'preferred_cpu':preferred_cpu,'allowed_before_launch':allowed_cpus_before_launch,'selected_cpu':cpu,'policy':'CPU1 required; exactly one CPU'},'stages':[],'dependency_count':len(dependency_objects),'dependency_objects_before':{p:binding(p) for p in dependency_objects},'full_project_endpoint_compiled':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'}
def save():
    target=root/'LEAN_VERIFICATION.json';temporary=root/'LEAN_VERIFICATION.json.tmp'
    temporary.write_text(json.dumps(report,indent=2)+'\n');os.replace(temporary,target)
commands = [('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
report['input_bindings'] = {'file':'INPUT_BINDINGS.json', **binding(root/'INPUT_BINDINGS.json')}
report['prelaunch_authority'] = {'file':'PRELAUNCH_AUTHORITY.json', **binding(root/'PRELAUNCH_AUTHORITY.json')}
report['prelaunch_publication'] = publication
report['search_path'] = input_bindings['search_path']
report['prior_history'] = {'file':'PRIOR_ATTEMPT_HISTORY.json', **binding(root/'PRIOR_ATTEMPT_HISTORY.json')}
report['prior_aggregate_seconds'] = prior_history['column50_total_seconds']
report['exact_source_revision'] = input_bindings['source_commit']
report['source_and_audit_unchanged_from_source_revision'] = True
report['explicit_project_imports'] = ['P196.Foundations.LychrelDigitSums']
report['runtime_standard_precheck'] = runtime_precheck
report['separate_original153_remaining_seconds'] = prior_history['separate_original153_remaining_seconds']
report['native_processes_started'] = 0
report['accepted_supplier_reruns'] = 0
save()
with (root/'ACTIVATION_CONSUMED.json').open('x') as f:
    json.dump({'authority':binding(root/'PRELAUNCH_AUTHORITY.json'),'prelaunch':publication['commit']},f,sort_keys=True)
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
            code = process.wait(timeout=60)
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
    row['runtime_and_standard_postcheck'] = check_runtime_and_standard()
    row['runtime_unchanged'] = binding(lean)==report['runtime']['compiler'] and binding(checker)==report['runtime']['checker']
    assert row['runtime_unchanged']
    row['exact_foundation_unchanged'] = binding(foundation)==report['foundation']
    assert row['exact_foundation_unchanged']
    if obj.exists(): row['object']=binding(obj)
    row['dependency_objects_unchanged'] = all(binding(path)['sha256'] == expected for path, expected in dependency_objects.items())
    assert row['dependency_objects_unchanged']
    row['resource_evidence']=json.loads((root/(stage+'.resource.json')).read_text())
    row['resource_evidence_binding']=binding(root/(stage+'.resource.json'))
    report['stages'].append(row)
    report['current_attempt_seconds'] = sum(r['seconds'] for r in report['stages'])
    report['all_column50_seconds_including_preserved_history'] = report['prior_aggregate_seconds'] + report['current_attempt_seconds']
    save(); print(json.dumps(row),flush=True)
    if code!=0 or timed_out: report['status']='FAILED'; save(); break
    if stage=='compile': report['object']=binding(obj)
    else: assert binding(obj)==report['object']
else:
    text=(root/'compile.log').read_text()+(root/'imported_audit.log').read_text()
    reports=re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",text)
    expected={'P196.Research.Return40TwelveRows50Scalars.six_next_two_rows','P196.Research.Return40TwelveRows50ScalarsAudit.literal_six_next_two_rows'}
    assert len(reports)==2 and {name for name,_ in reports}==expected and 'sorryAx' not in text
    groups=[group for _,group in reports]
    axioms=sorted({a.strip() for g in groups for a in g.split(',') if a.strip()}); assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    report['axioms']=axioms; report['status']='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT'; save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'P196':'UNDECIDED'}),flush=True)



raise SystemExit(0 if report['status']=='PASS_COMPILE_OFFICIAL_REPLAY_LITERAL_AUDIT' else 1)
