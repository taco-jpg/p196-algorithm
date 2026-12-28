import fcntl,hashlib,json,os,pathlib,resource,signal,stat,subprocess,time
B=pathlib.Path(__file__).resolve().parent;R=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36');OLD=pathlib.Path('/workspace/scratch/root64-refined-public-context-full126')
def fp(p):
 b=pathlib.Path(p).read_bytes();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def read(p):return json.loads(pathlib.Path(p).read_text())
a=read(B/'DIAGNOSTIC_AUTHORITY.json');r=read(B/'INSTRUMENTATION_REVIEW.json');pins=read('/workspace/scratch/root64-middle-local-diagnostic102/ROOT_PREPARATION_REVIEW.json')
assert a['wrapper']==fp(__file__) and a['review']==fp(B/'INSTRUMENTATION_REVIEW.json')
assert r['full_source_inverse'] and r['all_declarations_preserved'] and r['failed']==0
limits=a['limits'];assert limits=={'memory_bytes':8589934592,'cpu_seconds':1200,'wall_seconds':1200,'cpus':1,'stack_bytes':67108864}
parent=read(OLD/'target_01/RUN.json');assert parent['status']=='FAILED_COMPILE'
def check_inputs():
 for item in [*pins['accepted_objects'].values(),*pins['standard_objects'],*pins['runtime_components']]:
  actual=fp(item['path']);assert actual['bytes']==item['bytes'] and actual['sha256']==item['sha256'],item['path']
 for relative,expected in parent['input_objects'].items():
  actual=fp(OLD/'objects'/relative);assert all(actual[k]==v for k,v in expected.items()),relative
 return {'accepted':63,'checked_new_predecessors':2,'checked_scalar_dependencies':3,'total_input_objects':68,'standard':1471,'runtime_components':5,'full5145_equivalence':False}
claim=read(B/'CURRENT_CLAIM.json')
assert claim['taskId']==a['task_id'] and claim['agentNumber']==64 and claim['fence']==a['fence'] and claim['status']=='active' and claim['expiresAt']>int(time.time()*1000)
before=check_inputs();work=B/'progress';work.mkdir(exist_ok=False)
module=r['module'];source=work/(module.replace('.','/')+'.lean');source.parent.mkdir(parents=True);source.write_bytes((B/'INSTRUMENTED_SOURCE.lean.txt').read_bytes());assert fp(source)==r['instrumented']
obj=work/'diagnostic.olean';log=work/'ORIGINAL_STDOUT_STDERR.log';receipt=work/'RESOURCE.json'
env=dict(os.environ);env['LEAN_PATH']=os.pathsep.join([str(OLD/'objects'),str(R/'lean4/lib/lean')]);env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean');env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
command=[str(R/'lean4/bin/lean'),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false','-o',str(obj),str(source.relative_to(work))]
fd=os.open(log,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o600);rfd=os.open(receipt,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600);cpu=min(os.sched_getaffinity(0))
def setup():
 os.setsid();os.sched_setaffinity(0,{cpu});resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],)*2);resource.setrlimit(resource.RLIMIT_CPU,(limits['cpu_seconds'],)*2);resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],)*2)
 assert stat.S_ISREG(os.fstat(1).st_mode) and fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND
 measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),'affinity':sorted(os.sched_getaffinity(0)),'stdout_regular_append':True};os.write(rfd,(json.dumps(measured,sort_keys=True)+'\n').encode());os.fsync(rfd)
report={'schema':1,'status':'PREPARED','authority':fp(B/'DIAGNOSTIC_AUTHORITY.json'),'source':fp(source),'original_source':r['original'],'command':command,'cwd':str(work),'limits':limits,'runtime_scope':before,'diagnostic_only':True,'native_acceptance':False,'historical_attempt_reopened':False,'provider_calls':0,'P196':'UNDECIDED'}
def save():(work/'RUN.json').write_text(json.dumps(report,indent=2)+'\n')
save();start=time.monotonic();timed_out=False
try:
 proc=subprocess.Popen(command,cwd=work,env=env,stdout=fd,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(rfd,));report.update(status='RUNNING',pid=proc.pid);save();print(json.dumps({'status':'RUNNING','pid':proc.pid,'log':str(log)}),flush=True)
 try:code=proc.wait(timeout=limits['wall_seconds'])
 except subprocess.TimeoutExpired:timed_out=True;os.killpg(proc.pid,signal.SIGKILL);code=proc.wait()
finally:os.close(fd);os.close(rfd)
duration=time.monotonic()-start;after=check_inputs();assert fp(source)==r['instrumented']
markers=[line for line in log.read_text().splitlines() if line.startswith('P196_REFINED_PUBLIC_PROGRESS')]
valid=markers==r['markers'][:len(markers)];ok=code==0 and not timed_out and valid and markers==r['markers']
report.update(status='DIAGNOSTIC_COMPILE_COMPLETED' if ok else 'DIAGNOSTIC_FAILED',returncode=code,seconds=duration,timed_out=timed_out,log=fp(log),resource=fp(receipt),markers=markers,marker_order_valid=valid,postcheck=after,child_maxrss_kib_cumulative=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
if obj.exists():report['diagnostic_object']={'path':str(obj),**fp(obj),'admitted':False}
save();print(json.dumps({k:report[k] for k in ['status','returncode','seconds','timed_out','markers','log','child_maxrss_kib_cumulative']}),flush=True)
raise SystemExit(0 if ok else 1)
