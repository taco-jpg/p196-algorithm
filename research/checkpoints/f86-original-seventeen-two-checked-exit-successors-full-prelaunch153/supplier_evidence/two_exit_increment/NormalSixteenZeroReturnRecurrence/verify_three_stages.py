import hashlib,json,os,pathlib,re,resource,signal,subprocess,time

root=pathlib.Path(__file__).resolve().parent
runtime=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
foundation_root=pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay')
lean=runtime/'lean4/bin/lean'; checker=runtime/'checker/.lake/build/bin/lean4checker'
foundation=foundation_root/'P196/Foundations/LychrelDigitSums.olean'
module='NormalSixteenZeroReturnRecurrence'
limits={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
def binding(p):
    b=pathlib.Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
assert binding(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert binding(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert binding(foundation)['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
deps=json.loads((root/'INPUT_OBJECT_BINDINGS.json').read_text())
initial={p:binding(p) for p in deps}
assert all(initial[p]['sha256']==sha for p,sha in deps.items())
obj=root/(module+'.olean');report_path=root/'LEAN_VERIFICATION.json'
assert not obj.exists() and not report_path.exists()
assert __import__('shutil').disk_usage(root).free >= 33554432
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
env=dict(os.environ); env['PATH']=str(runtime/'lean4/bin')+os.pathsep+env.get('PATH','')
env['LEAN_PATH']=os.pathsep.join([str(root),*sorted({str(pathlib.Path(p).parent) for p in deps}),str(foundation_root),'/workspace/scratch/root64-forward-private14-full113/objects',str(runtime/'lean4/lib/lean')])
env['LD_LIBRARY_PATH']=str(runtime/'lean4/lib/lean')
cpu=min(os.sched_getaffinity(0))
report={'schema':1,'status':'RUNNING','source':binding(root/(module+'.lean')),'audit':binding(root/(module+'Audit.lean')),'foundation':binding(foundation),'runtime':{'compiler':binding(lean),'checker':binding(checker)},'dependency_objects_before':initial,'dependency_count':len(deps),'limits':limits,'stages':[],'launch_attempts':0,'native_processes_started':0,'full_original196_endpoint_compiled':False,'accepted_pool_change':0,'old_stage_reruns':0,'provider_calls':0,'P196':'UNDECIDED'}
def save():report_path.write_text(json.dumps(report,indent=2)+'\n')
save()
commands=[('compile',[str(lean),*flags,'-o',module+'.olean',module+'.lean']),('official_replay',[str(checker),module]),('imported_audit',[str(lean),*flags,module+'Audit.lean'])]
for stage,command in commands:
    log_path=root/(stage+'.log');receipt_path=root/(stage+'.resource.json')
    assert not log_path.exists() and not receipt_path.exists()
    started=time.monotonic();timed_out=False
    with log_path.open('xb') as log, receipt_path.open('xb') as rec:
        fd=rec.fileno()
        def setup():
            os.setsid();os.sched_setaffinity(0,{cpu})
            resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
            resource.setrlimit(resource.RLIMIT_CPU,(60,60))
            resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
            measured={'schema':'P196_ISOLATED_COMPONENT_LIMITS_V1','memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0))}
            assert measured['memory']==[8589934592,8589934592] and measured['cpu']==[60,60] and measured['stack']==[67108864,67108864] and len(measured['affinity'])==1
            os.write(fd,(json.dumps(measured,sort_keys=True)+'\n').encode());os.fsync(fd)
        report['launch_attempts']+=1;save()
        proc=subprocess.Popen(command,cwd=root,env=env,stdout=log,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(fd,))
        report['native_processes_started']+=1;save()
        try:rc=proc.wait(timeout=60)
        except subprocess.TimeoutExpired:
            timed_out=True;os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait()
    after={p:binding(p) for p in deps};assert after==initial
    assert binding(root/(module+'.lean'))==report['source'] and binding(root/(module+'Audit.lean'))==report['audit']
    assert binding(foundation)==report['foundation'] and binding(lean)==report['runtime']['compiler'] and binding(checker)==report['runtime']['checker']
    row={'stage':stage,'command':command,'cwd':str(root),'returncode':rc,'seconds':time.monotonic()-started,'timed_out':timed_out,'log':log_path.name,'log_binding':binding(log_path),'resource_receipt_file':receipt_path.name,'resource_receipt':binding(receipt_path),'dependency_objects_unchanged':True,'foundation_unchanged':True,'runtime_unchanged':True,'child_maxrss_kib_cumulative':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss}
    if obj.exists():row['object']=binding(obj)
    report['stages'].append(row);save();print(json.dumps(row),flush=True)
    if rc!=0 or timed_out:report['status']='FAILED';save();break
    if stage=='compile':report['object']=binding(obj)
    else:assert binding(obj)==report['object']
else:
    assert (root/'official_replay.log').read_bytes()==b''
    names=['zero_return_frame_not_standard', 'zero_return_frame_next_support', 'same_u26_nine_one_nine_zero_return_recurrence'];all_axioms=set()
    for file,prefix,extra in [('compile.log','P196.Research.NormalSixteenZeroReturnRecurrence.',''),('imported_audit.log','P196.Research.NormalSixteenZeroReturnRecurrenceAudit.','literal_')]:
        text=(root/file).read_text();pattern=''.join("'"+re.escape(prefix+extra+n)+"'\\s+depends on axioms:\\s*\\[([^\\]]*)\\]\\s*" for n in names)
        match=re.fullmatch(pattern,text);assert match and 'sorryAx' not in text,(file,text)
        for group in match.groups():
            axioms={a.strip() for a in group.split(',') if a.strip()};assert axioms<={'propext','Classical.choice','Quot.sound'};all_axioms|=axioms
    report['axioms']=sorted(all_axioms);report['status']='PASS_COMPILE_OFFICIAL_REPLAY_EXPANDED_LITERAL_AUDIT';save()
print(json.dumps({'status':report['status'],'stages':len(report['stages']),'processes':report['native_processes_started']}),flush=True)
