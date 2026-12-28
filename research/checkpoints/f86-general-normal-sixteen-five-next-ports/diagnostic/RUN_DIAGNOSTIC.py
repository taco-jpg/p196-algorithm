from pathlib import Path
import fcntl,hashlib,json,os,resource,signal,stat,subprocess,time
B=Path(__file__).resolve().parent
R=Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
F=Path('/workspace/scratch/cap-normal-sixteen-nine-return-0002/namespace_overlay')
def fp(p):
 b=Path(p).read_bytes()
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def stamp():return dict(monotonic_ns=time.monotonic_ns(),unix_ns=time.time_ns())
def usage():
 r=resource.getrusage(resource.RUSAGE_CHILDREN)
 return dict(user_seconds=r.ru_utime,system_seconds=r.ru_stime)
A=json.loads((B/'ROOT_DIAGNOSTIC_AUTHORIZATION.json').read_text())
prep=json.loads((B/'DIAGNOSTIC_PREPARATION.json').read_text())
assert A['authorized'] is True and A['diagnostic_only'] is True
assert A['wrapper']==fp(__file__) and A['preparation']==fp(B/'DIAGNOSTIC_PREPARATION.json')
assert A['source']==fp(B/'PROGRESS_LITERAL_AUDIT.lean')==prep['instrumented_audit']
limits=dict(memory_bytes=8589934592,cpu_seconds=60,wall_seconds=60,cpus=1,stack_bytes=67108864)
assert A['limits']==prep['limits']==limits
lean=R/'lean4/bin/lean';checker=R/'checker/.lake/build/bin/lean4checker';foundation=F/'P196/Foundations/LychrelDigitSums.olean'
assert fp(lean)['sha256']=='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
assert fp(checker)['sha256']=='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
assert fp(foundation)['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4'
deps=json.loads((B/'INPUT_OBJECT_BINDINGS.json').read_text());before={p:fp(p) for p in deps}
assert all(before[p]['sha256']==sha for p,sha in deps.items())
runtime={str(p):fp(p) for p in [lean,checker,foundation]}
work=B/'run';work.mkdir(exist_ok=False)
source=B/'PROGRESS_LITERAL_AUDIT.lean';source_pin=fp(source)
env=dict(os.environ);env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean')
env['LEAN_PATH']=os.pathsep.join([*sorted({str(Path(p).parent) for p in deps}),str(F),'/workspace/scratch/root64-forward-private14-full113/objects',str(R/'lean4/lib/lean')])
command=[str(lean),'-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false',str(source)]
allowed=sorted(os.sched_getaffinity(0));cpu=2 if 2 in allowed else min(allowed)
logpath=work/'ORIGINAL_STDOUT_STDERR.log';fd=os.open(logpath,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o600)
assert stat.S_ISREG(os.fstat(fd).st_mode) and fcntl.fcntl(fd,fcntl.F_GETFL)&os.O_APPEND
report=dict(schema=1,status='PREPARED',source=source_pin,authority=fp(B/'ROOT_DIAGNOSTIC_AUTHORIZATION.json'),limits=limits,command=command,cwd=str(work),dependencies_before=before,runtime_before=runtime,diagnostic_only=True,native_acceptance=False,accepted_pool_change=0,provider_calls=0,output_object=None,affinity=dict(preferred=2,allowed=allowed,selected=cpu,cpus=1))
phases=dict(stage_start=stamp(),launch_start=None,launch_return=None,wait_start=None,wait_end=None,timeout_detected=None,timeout_cleanup_start=None,timeout_cleanup_end=None,postchecks_start=None,postchecks_end=None,stage_end=None)
def save():(work/'RUN.json').write_text(json.dumps(report,indent=2)+'\n')
def setup():
 os.setsid();os.sched_setaffinity(0,{cpu})
 resource.setrlimit(resource.RLIMIT_AS,(8589934592,8589934592))
 resource.setrlimit(resource.RLIMIT_CPU,(60,60))
 resource.setrlimit(resource.RLIMIT_STACK,(67108864,67108864))
 assert stat.S_ISREG(os.fstat(1).st_mode) and fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND
 measured=dict(schema='P196_ISOLATED_COMPONENT_LIMITS_V1',memory=list(resource.getrlimit(resource.RLIMIT_AS)),cpu=list(resource.getrlimit(resource.RLIMIT_CPU)),stack=list(resource.getrlimit(resource.RLIMIT_STACK)),affinity=sorted(os.sched_getaffinity(0)))
 assert measured['memory']==[8589934592]*2 and measured['cpu']==[60]*2 and measured['stack']==[67108864]*2 and measured['affinity']==[cpu]
 with (work/'RESOURCE_RECEIPT.json').open('x') as f:json.dump(measured,f);f.write('\n');f.flush();os.fsync(f.fileno())
save();cpu_before=usage();timed_out=False;phases['launch_start']=stamp()
try:
 proc=subprocess.Popen(command,cwd=work,env=env,stdout=fd,stderr=subprocess.STDOUT,preexec_fn=setup)
 phases['launch_return']=stamp();report.update(status='RUNNING',pid=proc.pid);save();phases['wait_start']=stamp()
 try:rc=proc.wait(timeout=60)
 except subprocess.TimeoutExpired:
  timed_out=True;phases['timeout_detected']=stamp();phases['timeout_cleanup_start']=stamp();os.killpg(proc.pid,signal.SIGKILL);rc=proc.wait();phases['timeout_cleanup_end']=stamp()
 phases['wait_end']=stamp();cpu_after=usage()
finally:os.close(fd)
phases['postchecks_start']=stamp();assert {p:fp(p) for p in deps}==before
assert {str(p):fp(p) for p in [lean,checker,foundation]}==runtime and fp(source)==source_pin
text=logpath.read_text();markers=[line for line in text.splitlines() if line.startswith('P196_FIVE_NEXT_AUDIT_PROGRESS ')]
expected=prep['marker_lines'];ordered=markers==expected[:len(markers)]
phases['postchecks_end']=stamp();phases['stage_end']=stamp()
report.update(status='DIAGNOSTIC_COMPLETED' if rc==0 and not timed_out and ordered and markers==expected else 'DIAGNOSTIC_FAILED',returncode=rc,timed_out=timed_out,log=fp(logpath),resource_receipt=fp(work/'RESOURCE_RECEIPT.json'),markers=markers,ordered_marker_prefix=ordered,all_inputs_unchanged=True,child_cpu_before=cpu_before,child_cpu_after=cpu_after,child_cpu_delta={k:cpu_after[k]-cpu_before[k] for k in cpu_before},phase_timestamps=phases,combined_seconds=(phases['stage_end']['monotonic_ns']-phases['stage_start']['monotonic_ns'])/1e9,wait_seconds=(phases['wait_end']['monotonic_ns']-phases['wait_start']['monotonic_ns'])/1e9)
save();print(json.dumps(dict(status=report['status'],returncode=rc,timed_out=timed_out,markers=markers)),flush=True)
