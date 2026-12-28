import fcntl, hashlib, json, os, pathlib, resource, signal, stat, subprocess, sys, time

B=pathlib.Path(__file__).resolve().parent
P=pathlib.Path('/workspace/scratch/cap-middle-declaration-progress-0001/packet')
R=pathlib.Path('/workspace/scratch/p196-manager365-native-recovery/runtime36')
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSevenTwentiethMiddleSupport'
mode=sys.argv[1]
assert mode in ('probe','progress')
review=json.loads((B/'ROOT_PREPARATION_REVIEW.json').read_text())
authority=json.loads((B/'ROOT_DIAGNOSTIC_AUTHORITY.json').read_text())
assert review['failed']==0 and authority['modes'][mode]['authorized']
assert authority['candidate']=='f8a5e69ffc5c98978a787eb67f153726b194b86c'
def fp(p):
    b=pathlib.Path(p).read_bytes()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
assert fp(__file__)==authority['wrapper']
assert fp(B/'ROOT_PREPARATION_REVIEW.json')==authority['preparation_review']
def check_inputs():
    for row in [*review['accepted_objects'].values(),*review['standard_objects'],*review['runtime_components']]:
        got=fp(row['path']);assert got['sha256']==row['sha256'] and got['bytes']==row['bytes'], row['path']
    return {'accepted':63,'standard':1471,'runtime_components':5,'status':'PASS_SUBSET_PINS','full5145_runtime_restored':False}
before=check_inputs()
work=B/mode
work.mkdir(exist_ok=False)
limits=authority['modes'][mode]['limits']
assert limits['memory_bytes']==8589934592 and limits['cpus']==1 and limits['stack_bytes']==67108864
assert limits['cpu_seconds']==limits['wall_seconds']==(60 if mode=='probe' else 1200)
if mode=='probe':
    source=work/'ExactMiddleImportProbe.lean';source.write_bytes((P/'probe/ExactMiddleImportProbe.lean').read_bytes())
    expected=review['probe'];output=None
else:
    source=work/'P196/Actual196NongrowthAdjacency'/f'{NAME}.lean';source.parent.mkdir(parents=True)
    source.write_bytes((P/'draft'/f'{NAME}.lean.txt').read_bytes());expected=review['instrumented']
    output=B/'diagnostic_objects/P196/Actual196NongrowthAdjacency'/f'{NAME}.olean';output.parent.mkdir(parents=True)
assert fp(source)==expected
lean=R/'lean4/bin/lean'
env=dict(os.environ)
env['LEAN_PATH']=os.pathsep.join(['/home/agent/uniform_six_native_prep_0001/accepted63_objects',str(R/'lean4/lib/lean')])
env['LD_LIBRARY_PATH']=str(R/'lean4/lib/lean')
env['PATH']=str(R/'lean4/bin')+os.pathsep+env.get('PATH','')
flags=['-j1','-s65536','-DElab.async=false','-DwarningAsError=true','-DautoImplicit=false']
command=[str(lean),*flags]+(['-o',str(output)] if output else [])+[str(source.relative_to(work))]
cpu=min(os.sched_getaffinity(0))
def setup():
    os.setsid();os.sched_setaffinity(0,{cpu})
    resource.setrlimit(resource.RLIMIT_AS,(limits['memory_bytes'],limits['memory_bytes']))
    resource.setrlimit(resource.RLIMIT_CPU,(limits['cpu_seconds'],limits['cpu_seconds']))
    resource.setrlimit(resource.RLIMIT_STACK,(limits['stack_bytes'],limits['stack_bytes']))
    assert stat.S_ISREG(os.fstat(1).st_mode)
    assert fcntl.fcntl(1,fcntl.F_GETFL)&os.O_APPEND
logpath=work/'ORIGINAL_STDOUT_STDERR.log'
fd=os.open(logpath,os.O_WRONLY|os.O_CREAT|os.O_EXCL|os.O_NOFOLLOW|os.O_APPEND,0o600)
assert stat.S_ISREG(os.fstat(fd).st_mode) and fcntl.fcntl(fd,fcntl.F_GETFL)&os.O_APPEND
report={'schema':1,'status':'PREPARED','mode':mode,'authority':fp(B/'ROOT_DIAGNOSTIC_AUTHORITY.json'),'candidate':authority['candidate'],'source':fp(source),'command':command,'cwd':str(work),'limits':limits,'runtime_scope':before,'native_acceptance':False,'diagnostic_only':True,'P196':'UNDECIDED','host_library_equivalence_to_R98':False,'log_creation':'O_EXCL|O_NOFOLLOW|O_APPEND, regular FD1 asserted before exec','accepted_pool_change':0}
reportpath=work/'RUN.json'
def save():reportpath.write_text(json.dumps(report,indent=2)+'\n')
save();start=time.monotonic();timed_out=False
try:
    process=subprocess.Popen(command,cwd=work,env=env,stdout=fd,stderr=subprocess.STDOUT,preexec_fn=setup)
    report.update(status='RUNNING',pid=process.pid);save();print(json.dumps({'status':'RUNNING','mode':mode,'pid':process.pid,'log':str(logpath)}),flush=True)
    try:code=process.wait(timeout=limits['wall_seconds'])
    except subprocess.TimeoutExpired:
        timed_out=True;os.killpg(process.pid,signal.SIGKILL);code=process.wait()
finally:
    os.close(fd)
duration=time.monotonic()-start
after=check_inputs()
assert fp(source)==expected
logbytes=logpath.read_bytes();text=logbytes.decode('utf-8')
markers=[line for line in text.splitlines() if line.startswith('P196_MIDDLE_')]
expected_markers=['P196_MIDDLE_IMPORT_PROBE IMPORTS_COMPLETE'] if mode=='probe' else [f'P196_MIDDLE_DECLARATION_PROGRESS BEGIN {i:02d} {name}' for i,name in enumerate(review['declarations'],1)]+['P196_MIDDLE_DECLARATION_PROGRESS DECLARATIONS_COMPLETE 49']
marker_order_valid=markers==expected_markers[:len(markers)]
probe_exact=mode!='probe' or logbytes==b'P196_MIDDLE_IMPORT_PROBE IMPORTS_COMPLETE\n'
success=code==0 and not timed_out and marker_order_valid and probe_exact and len(markers)==len(expected_markers)
report.update(status=('PASS_IMPORT_PROBE' if mode=='probe' else 'DIAGNOSTIC_COMPILE_COMPLETED') if success else 'DIAGNOSTIC_FAILED',returncode=code,seconds=duration,timed_out=timed_out,log=fp(logpath),markers=markers,marker_order_valid=marker_order_valid,probe_log_exact=probe_exact,postcheck=after)
if output and output.exists():report['diagnostic_object']={'path':str(output),**fp(output),'admitted':False}
save();print(json.dumps(report),flush=True)
sys.exit(0 if success else 1)
