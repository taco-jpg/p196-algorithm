import fcntl, hashlib, json, os, pathlib, resource, signal, stat, subprocess, time

B=pathlib.Path(__file__).resolve().parent
P=pathlib.Path('/workspace/scratch/root64-middle-predecessor-repair106/packet')
R=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'
MODULE='P196.Actual196NongrowthAdjacency.'+NAME
review=json.loads((B/'ROOT_SOURCE_ADMISSION.json').read_text())
pins=json.loads(pathlib.Path('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json').read_text())
authority=json.loads((B/'LOCAL_FULL_AUTHORITY.json').read_text())
def fp(path):
    data=pathlib.Path(path).read_bytes()
    return {'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),'mode':'100644'}
assert review['failed']==0 and review['independent_peer_verified'] is True
assert authority['candidate']==review['candidate']=='a1b4520def8d5fda1e018c59f448c9f374bfa22a'
assert authority['wrapper']==fp(__file__) and authority['independent_review']==fp(B/'ROOT_SOURCE_ADMISSION.json')
assert authority['import_review']==fp('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json')
assert authority['allowed_stages']==['compile','official_replay','full_literal_audit']
limits=authority['limits']
assert limits=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
def check_inputs():
    for item in [*pins['accepted_objects'].values(),*pins['standard_objects'],*pins['runtime_components']]:
        actual=fp(item['path'])
        assert actual['bytes']==item['bytes'] and actual['sha256']==item['sha256'],item['path']
    return {'accepted_project_objects':63,'standard_objects':1471,'runtime_components':5,'status':'PASS_EXACT_SUBSET_PINS','full5145_runtime_restored':False}
before=check_inputs()
work=B/'full_local';work.mkdir(exist_ok=False)
source=work/'P196/Actual196NongrowthAdjacency'/f'{NAME}.lean';source.parent.mkdir(parents=True)
source.write_bytes((P/'draft'/f'{NAME}.lean.txt').read_bytes())
audit=work/'FullTypeAudit.lean';audit.write_bytes((P/'draft/FullTypeAudit.lean.txt').read_bytes())
assert fp(source)==review['source'] and fp(audit)==review['audit']
objects=work/'objects';obj=objects/'P196/Actual196NongrowthAdjacency'/f'{NAME}.olean';obj.parent.mkdir(parents=True)
for relative,item in pins['accepted_objects'].items():
    destination=objects/relative
    destination.parent.mkdir(parents=True,exist_ok=True)
    assert not destination.exists()
    destination.write_bytes(pathlib.Path(item['path']).read_bytes())
    assert fp(destination)['sha256']==item['sha256'] and fp(destination)['bytes']==item['bytes']
lean=R/'lean4/bin/lean';checker=R/'checker/.lake/build/bin/lean4checker'
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
env=dict(os.environ)
env['LEAN_PATH']=os.pathsep.join([str(objects),'/home/agent/uniform_six_native_prep_0001/accepted63_objects',str(R/'lean4/lib/lean')])
env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean')
env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
cpu=min(os.sched_getaffinity(0))
report={'schema':1,'status':'PREPARED','candidate':authority['candidate'],'root_review_commit':authority['root_review_commit'],'source':fp(source),'audit':fp(audit),'wrapper':fp(__file__),'authority':fp(B/'LOCAL_FULL_AUTHORITY.json'),'limits':limits,'runtime_scope':before,'stages':[],'launch_attempts':0,'processes_started':0,'provider_calls':0,'old_original_requests':0,'accepted_pool_change':0,'native_route_acceptance':False,'host_library_equivalence_to_R98':False,'P196':'UNDECIDED'}
reportpath=work/'RUN.json'
def save(): reportpath.write_text(json.dumps(report,indent=2)+'\n')
save()
commands=[('compile',[str(lean),*flags,'-o',str(obj),str(source.relative_to(work))]),('official_replay',[str(checker),MODULE]),('full_literal_audit',[str(lean),*flags,audit.name])]
for stage,command in commands:
    if stage!='compile': assert fp(obj)==report['object']
    logpath=work/(stage+'.log');resourcepath=work/(stage+'.resource.json')
    fd=os.open(logpath,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o600)
    resourcefd=os.open(resourcepath,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    assert stat.S_ISREG(os.fstat(fd).st_mode) and fcntl.fcntl(fd,fcntl.F_GETFL)&os.O_APPEND
    def setup():
        os.setsid();os.sched_setaffinity(0,{cpu})
        resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
        resource.setrlimit(resource.RLIMIT_CPU,(limits['cpu_seconds'],limits['cpu_seconds']))
        resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
        assert stat.S_ISREG(os.fstat(1).st_mode) and fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND
        measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0)),'stdout_regular_append':True}
        os.write(resourcefd,(json.dumps(measured,sort_keys=True)+'\n').encode());os.fsync(resourcefd)
    report['launch_attempts']+=1;report['status']='STARTING_'+stage.upper();save()
    start=time.monotonic();timed_out=False
    try:
        process=subprocess.Popen(command,cwd=work,env=env,stdout=fd,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(resourcefd,))
        report['processes_started']+=1;report['status']='RUNNING_'+stage.upper();report['active_pid']=process.pid;save()
        print(json.dumps({'status':report['status'],'pid':process.pid,'log':str(logpath)}),flush=True)
        try: code=process.wait(timeout=limits['wall_seconds'])
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
    finally:
        os.close(fd);os.close(resourcefd)
    duration=time.monotonic()-start
    assert fp(source)==report['source'] and fp(audit)==report['audit']
    after=check_inputs()
    row={'stage':stage,'command':command,'cwd':str(work),'returncode':code,'seconds':duration,'timed_out':timed_out,'log':fp(logpath),'resource':fp(resourcepath),'postcheck':after,'child_maxrss_kib_cumulative':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    if obj.exists(): row['object']=fp(obj)
    report['stages'].append(row);report.pop('active_pid',None)
    if code or timed_out:
        report['status']='FAILED_'+stage.upper();save();print(json.dumps(row),flush=True);raise SystemExit(1)
    if stage=='compile': report['object']=fp(obj)
    else: assert fp(obj)==report['object']
    report['status']='PASS_'+stage.upper();save();print(json.dumps(row),flush=True)
assert (work/'official_replay.log').read_bytes()==b''
axioms=set()
for stage in ['compile','full_literal_audit']:
    content=(work/(stage+'.log')).read_text()
    prefix="'"+MODULE+'.actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_middle_support'+"' depends on axioms: ["
    assert content.startswith(prefix) and content.endswith(']\n') and 'sorryAx' not in content and all(x.strip() in {'propext','Classical.choice','Quot.sound'} for x in content[len(prefix):-2].split(','))
    current={s.strip() for s in content[len(prefix):-2].split(',') if s.strip()}
    assert current<={'propext','Classical.choice','Quot.sound'}
    axioms|=current
report['axioms']=sorted(axioms);report['status']='PASS_FULL_LOCAL_COMPILE_REPLAY_LITERAL_AUDIT';save()
print(json.dumps({'status':report['status'],'object':report['object'],'axioms':report['axioms'],'stages':len(report['stages'])}),flush=True)
