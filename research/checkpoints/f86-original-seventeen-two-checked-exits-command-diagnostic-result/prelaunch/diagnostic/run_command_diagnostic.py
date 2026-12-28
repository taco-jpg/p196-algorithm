"""One compile-only diagnostic, disabled until a separate Root authorization exists."""
from pathlib import Path
from decimal import Decimal
import fcntl, hashlib, json, os, resource, signal, stat, subprocess, time

BASE=Path(__file__).resolve().parent
LIMITS={'memory_bytes':8589934592,'cpu_seconds':60,'wall_seconds':60,'cpus':1,'stack_bytes':67108864}
FLAGS=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']

def fp(path):
    path=Path(path); n=path.stat().st_size
    h=hashlib.sha256(); g=hashlib.sha1(b'blob '+str(n).encode()+b'\0')
    with path.open('rb') as f:
        for b in iter(lambda:f.read(1048576),b''): h.update(b);g.update(b)
    return {'bytes':n,'sha256':h.hexdigest(),'git_blob_sha1':g.hexdigest()}
def read(path):return json.loads(Path(path).read_text())
def put(path,value):Path(path).write_text(json.dumps(value,indent=2)+'\n')
def stamp():return {'unix_ns':time.time_ns(),'monotonic_ns':time.monotonic_ns()}

def main():
    prep=read(BASE/'COMPILE_COMMAND_PREPARATION.json')
    authpath=BASE/'ROOT_COMMAND_DIAGNOSTIC_AUTHORIZATION.json'
    auth=read(authpath)
    assert auth['authorized'] is True and auth['consumed'] is False
    assert auth['native_processes_authorized']==1 and auth['selected_cpu']==1
    assert auth['limits']==LIMITS and auth['wrapper']==fp(__file__)
    assert auth['preparation']==fp(BASE/'COMPILE_COMMAND_PREPARATION.json')
    assert auth['canonical_source']==prep['canonical_source']
    assert auth['effective_source']==prep['effective_source']
    assert 1 in os.sched_getaffinity(0)
    work=Path(prep['workdir']); source=Path(prep['source_path']); obj=Path(prep['object_path'])
    marker=work/'ORIGINAL153_COMMAND_PROGRESS_0001.txt'
    assert not obj.exists() and not marker.exists()
    assert not(BASE/'COMPILE_DIAGNOSTIC_RESULT.json').exists()
    assert fp(BASE/'EXACT_ORIGINAL226_INPUTS.json')==prep['inputs']
    mapping=read(BASE/'EXACT_ORIGINAL226_INPUTS.json')
    assert len(mapping['project_inputs'])==226 and len(mapping['standard_objects'])==1471 and len(mapping['runtime_components'])==5
    def check():
        for row in mapping['project_inputs']+mapping['standard_objects']+mapping['runtime_components']:
            actual=fp(row['path'])
            assert all(actual[k]==row['binding'][k] for k in ['bytes','sha256']),row['path']
            assert stat.S_IMODE(Path(row['path']).stat().st_mode)==row['observed_permission_mode'],row['path']
        assert fp(source)==prep['effective_source']
        assert fp(BASE.parent/'history/ORIGINAL_3629_SOURCE.lean.txt')==prep['canonical_source']
        assert fp(BASE.parent/'history/ORIGINAL_3629_LITERAL_AUDIT.lean.txt')==prep['unchanged_literal_audit']
        return {'project_inputs':226,'standard_objects':1471,'runtime_components':5,'exact':True,'full5145_equivalence':False}
    before=check()
    diag=read(BASE/'COMMAND_DIAGNOSTIC_PREPARATION.json')
    stripped=source.read_text()
    for op in diag['markers']:
        assert stripped.count(op['inserted'])==1
        stripped=stripped.replace(op['inserted'],'',1)
    assert stripped==(BASE.parent/'history/ORIGINAL_3629_SOURCE.lean.txt').read_text()
    runtime=Path(mapping['runtime_root'])
    env=dict(os.environ)
    env['LEAN_PATH']=os.pathsep.join([mapping['object_root'],str(runtime/'lean4/lib/lean')])
    env['LD_LIBRARY_PATH']=str(runtime/'lean4/lib/lean')
    env['PATH']=str(runtime/'lean4/bin')+os.pathsep+env.get('PATH','')
    assert env['LEAN_PATH']==prep['environment']['LEAN_PATH']
    prior=Decimal(prep['prior_cumulative_seconds']);ceiling=Decimal('1200')
    assert prior==Decimal('597.446246239997')
    assert ceiling-prior==Decimal('602.553753760003')
    command=[str(runtime/'lean4/bin/lean'),*FLAGS,'-o',str(obj),str(source.relative_to(work))]
    assert command==prep['command']
    report={'schema':1,'status':'PREPARED','source':prep['canonical_source'],'effective_source':fp(source),
            'audit':prep['unchanged_literal_audit'],'limits':LIMITS,'selected_cpu':1,
            'precheck':before,'original_failure_unchanged':True,'cause':'UNESTABLISHED',
            'current_processes_started':0,'replay_processes':0,'audit_processes':0,
            'prior_cumulative_seconds':str(prior),'total_ceiling_seconds':'1200',
            'environment':{k:env[k] for k in ['LEAN_PATH','PATH','LD_LIBRARY_PATH']},
            'new_original_requests':0,'dependency_rebuilds':0,'P196':'UNDECIDED'}
    log=BASE/'compile_diagnostic.log'; receipt=BASE/'compile_diagnostic.resource.json'
    fd=os.open(log,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o600)
    rfd=os.open(receipt,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW,0o600)
    def setup():
        os.setsid();os.sched_setaffinity(0,{1})
        resource.setrlimit(resource.RLIMIT_AS,(LIMITS['memory_bytes'],)*2)
        resource.setrlimit(resource.RLIMIT_CPU,(60,60))
        resource.setrlimit(resource.RLIMIT_STACK,(LIMITS['stack_bytes'],)*2)
        assert stat.S_ISREG(os.fstat(1).st_mode) and fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND
        measured={'memory':list(resource.getrlimit(resource.RLIMIT_AS)),
                  'cpu':list(resource.getrlimit(resource.RLIMIT_CPU)),
                  'stack':list(resource.getrlimit(resource.RLIMIT_STACK)),
                  'affinity':sorted(os.sched_getaffinity(0)),'stdout_regular_append':True}
        os.write(rfd,(json.dumps(measured)+'\n').encode());os.fsync(rfd)
    auth['consumed']=True;auth['consumed_at']=stamp();put(authpath,auth)
    timings={'launch_start':stamp(),'cleanup_start':None,'cleanup_end':None}
    start=time.monotonic();cpu_before=resource.getrusage(resource.RUSAGE_CHILDREN);timed_out=False
    put(BASE/'COMPILE_DIAGNOSTIC_RESULT.json',report)
    try:
        process=subprocess.Popen(command,cwd=work,env=env,stdout=fd,stderr=subprocess.STDOUT,preexec_fn=setup,pass_fds=(rfd,))
        timings['launch_return']=stamp();report['current_processes_started']=1;report['active_pid']=process.pid
        report['status']='RUNNING_COMPILE_DIAGNOSTIC';put(BASE/'COMPILE_DIAGNOSTIC_RESULT.json',report)
        timings['wait_start']=stamp()
        try:code=process.wait(timeout=60);timings['wait_return']=stamp()
        except subprocess.TimeoutExpired:
            timed_out=True;timings['wait_return']=stamp();timings['cleanup_start']=stamp()
            os.killpg(process.pid,signal.SIGKILL);code=process.wait();timings['cleanup_end']=stamp()
    finally:os.close(fd);os.close(rfd)
    seconds=time.monotonic()-start;timings['stage_end']=stamp();cpu_after=resource.getrusage(resource.RUSAGE_CHILDREN)
    report.pop('active_pid',None)
    report['stage']={'command':command,'cwd':str(work),'returncode':code,'timed_out':timed_out,
                     'seconds':seconds,'timestamps':timings,'log':fp(log),'resource':fp(receipt),
                     'child_user_cpu_seconds':cpu_after.ru_utime-cpu_before.ru_utime,
                     'child_system_cpu_seconds':cpu_after.ru_stime-cpu_before.ru_stime,
                     'maxrss_kib_cumulative':cpu_after.ru_maxrss,
                     'marker':marker.read_text() if marker.exists() else None}
    report['postcheck']=check();report['object']=fp(obj) if obj.exists() else None
    report['same_theorem_cumulative_seconds']=str(prior+Decimal(str(seconds)))
    report['same_theorem_remaining_seconds']=str(ceiling-prior-Decimal(str(seconds)))
    report['status']='PASS_DIAGNOSTIC_COMPILE_ONLY' if code==0 and not timed_out and obj.exists() else 'FAILED_DIAGNOSTIC_COMPILE_ONLY'
    report['slot_released']=True;report['no_replay_or_audit_claim']=True
    put(BASE/'COMPILE_DIAGNOSTIC_RESULT.json',report)
    print(json.dumps({'status':report['status'],'stage':report['stage'],'slot_released':True}),flush=True)

if __name__=='__main__':main()
