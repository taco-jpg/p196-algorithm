"""Reviewed-only official replay of unchanged objects in canonical784.
No compiler, source rewrite, or modification of another closure.
"""
from pathlib import Path
import argparse,datetime,fcntl,hashlib,json,os,resource
import signal,subprocess,tempfile,time
HERE=Path(__file__).resolve().parent
MANIFEST_SHA='203cfbefe727c3c5284d884a7e587ec830e7dbb2e3c2d4d1fe98d182c756f122'
RUNTIME=Path('/workspace/scratch/3bf3583add39/p196_runtime/installed')
LEAN=RUNTIME/'lean-4.19.0-linux/bin/lean'
CHECKER=RUNTIME/'bin/lean4checker'
LEAN_SHA='92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023'
CHECKER_SHA='4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9'
LIMIT_AS,LIMIT_CPU,LIMIT_WALL=8*1024**3,1200,1200
def sha(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        for b in iter(lambda:f.read(1024*1024),b''):h.update(b)
    return h.hexdigest()
def atomic_json(p,j):
    p.parent.mkdir(parents=True,exist_ok=True)
    fd,tmp=tempfile.mkstemp(dir=p.parent,prefix='.receipt_')
    try:
        with os.fdopen(fd,'w') as f:
            json.dump(j,f,indent=2,sort_keys=True);f.write('\n');f.flush();os.fsync(f.fileno())
        os.replace(tmp,p)
        fd=os.open(p.parent,os.O_RDONLY|os.O_DIRECTORY)
        try:os.fsync(fd)
        finally:os.close(fd)
    finally:
        if os.path.exists(tmp):os.unlink(tmp)
def now():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def limits():
    resource.setrlimit(resource.RLIMIT_AS,(LIMIT_AS,LIMIT_AS))
    resource.setrlimit(resource.RLIMIT_CPU,(LIMIT_CPU,LIMIT_CPU))
    allowed=sorted(os.sched_getaffinity(0))
    os.sched_setaffinity(0,{allowed[int(os.environ.get('P196_REPLAY_CPU_SLOT','10'))%len(allowed)]})
def stop_group(proc):
    # Cleanup is independent of successful logging or a writable filesystem.
    try:os.killpg(proc.pid,signal.SIGTERM)
    except ProcessLookupError:pass
    try:proc.wait(timeout=2)
    except subprocess.TimeoutExpired:
        try:os.killpg(proc.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        proc.wait()
def evidence_hashes(j):
    result={}
    def walk(x):
        if isinstance(x,dict):
            if 'path' in x and 'sha256' in x:
                p=Path(x['path']);assert p.resolve().is_relative_to((HERE/'evidence').resolve())
                result[str(p)]=x['sha256']
            for v in x.values():walk(v)
        elif isinstance(x,list):
            for v in x:walk(v)
    walk(j);return result
def verify_all(manifest):
    assert sha(HERE/'manifest.json')==MANIFEST_SHA
    assert sha(LEAN)==LEAN_SHA and sha(CHECKER)==CHECKER_SHA
    root=Path(manifest['frozen_root']);assert root.resolve()==(HERE/'lean').resolve()
    expected=set()
    for m,r in manifest['modules'].items():
        for ext,key in [('.lean','source_sha256'),('.olean','object_sha256')]:
            p=root/(m.replace('.','/')+ext)
            assert p.is_file() and not p.is_symlink() and sha(p)==r[key],(m,key)
            expected.add(p)
    actual={p for ext in ['*.lean','*.olean'] for p in root.rglob(ext)}
    assert actual==expected,'Unexpected or missing frozen module'
    for p,h in evidence_hashes(manifest).items():assert sha(p)==h,p
def read_pass(pointer,module,manifest):
    p=Path(pointer['receipt']);assert p.resolve().is_relative_to((HERE/'compatibility').resolve())
    assert sha(p)==pointer['receipt_sha256']
    j=json.loads(p.read_text());r=manifest['modules'][module]
    assert j['module']==module and j['manifest_sha256']==MANIFEST_SHA
    assert j['runner_sha256']==sha(__file__)
    assert j['source_sha256']==r['source_sha256'] and j['object_sha256']==r['object_sha256']
    assert j['passed'] is True and j['exit_code']==0 and j['closure_unchanged'] is True
    assert j['local_compilation_performed'] is False
    assert j['status']=='PASS_OFFICIAL_REPLAY_ONLY_CANONICAL_FRAME_COMPATIBILITY'
    assert j['command']==[str(CHECKER),module] and sha(j['log'])==j['log_sha256']
    return j
def execute(retry_failed):
    assert sha(HERE/'manifest.json')==MANIFEST_SHA
    manifest=json.loads((HERE/'manifest.json').read_text())
    assert manifest['status']=='PREPARED_NOT_REPLAYED'
    assert manifest['base_module_count']==147 and len(manifest['modules'])==187
    assert len(manifest['replay_modules'])==33 and len(manifest['exact_reuse_modules'])==7
    verify_all(manifest)
    state={'schema':'p196-canonical-frame-replay-only-status/v1','manifest_sha256':MANIFEST_SHA,
        'runner_sha256':sha(__file__),'started_utc':now(),'status':'REPLAY_ONLY_IN_PROGRESS',
        'local_compilation_performed':False,'base_module_replays_requested':False,
        'exact_original_acceptance_reused':manifest['exact_reuse_modules'],
        'completed_compatibility':{},'p196_decided':False}
    atomic_json(HERE/'STATUS.json',state)
    env=dict(os.environ,LEAN_PATH=str(HERE/'lean'),
             LEAN_SYSROOT=str(RUNTIME/'lean-4.19.0-linux'),LEAN_NUM_THREADS='1')
    for module in manifest['replay_modules']:
        rec=manifest['modules'][module]
        folder=HERE/'compatibility'/module.replace('.','_');folder.mkdir(parents=True,exist_ok=True)
        latest=folder/'latest.json'
        if latest.exists():
            prior=json.loads(latest.read_text())
            if prior.get('passed') is True:
                read_pass(prior,module,manifest)
                state['completed_compatibility'][module]=prior
                atomic_json(HERE/'STATUS.json',state);continue
            assert retry_failed,('Explicit --retry-failed required for incomplete attempt',module)
        verify_all(manifest)
        runid=datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
        attempt=folder/runid;attempt.mkdir()
        log=attempt/'official_compatibility_replay.log';rp=attempt/'receipt.json'
        j={'schema':'p196-canonical-frame-replay-only-receipt/v1','module':module,
           'manifest_sha256':MANIFEST_SHA,'runner_sha256':sha(__file__),
           'source_sha256':rec['source_sha256'],'object_sha256':rec['object_sha256'],
           'original_acceptance':rec['acceptance'],'changed_dependencies':rec['changed_dependencies'],
           'transitive_modules':rec['transitive_modules'],
           'lean_sha256':LEAN_SHA,'checker_sha256':CHECKER_SHA,
           'address_space_bytes':LIMIT_AS,'cpu_limit_seconds':LIMIT_CPU,'wall_limit_seconds':LIMIT_WALL,
           'worker_threads':1,'command':[str(CHECKER),module],'cwd':str(HERE/'lean'),
           'LEAN_PATH':str(HERE/'lean'),'started_utc':now(),'passed':False,
           'status':'PREPARED_REPLAY_OUTCOME_UNKNOWN','exit_code':None,'log':str(log),
           'local_compilation_performed':False,'new_axiom_audit_performed':False,
           'axiom_audit_origin':'Exact original accepted receipt for this unchanged object.',
           'closure_unchanged':None}
        atomic_json(rp,j)
        atomic_json(latest,{'receipt':str(rp),'receipt_sha256':sha(rp),'passed':False,'status':j['status']})
        start=time.monotonic();proc=None
        try:
            with log.open('wb') as f:
                proc=subprocess.Popen(j['command'],cwd=HERE/'lean',env=env,stdout=f,
                    stderr=subprocess.STDOUT,start_new_session=True,preexec_fn=limits)
                j['process_id']=proc.pid;j['status']='REPLAY_RUNNING_OUTCOME_UNKNOWN';atomic_json(rp,j)
                try:code=proc.wait(timeout=LIMIT_WALL)
                except subprocess.TimeoutExpired:
                    stop_group(proc);code='WALL_TIMEOUT_1200'
                f.flush();os.fsync(f.fileno())
        except BaseException:
            if proc is not None and proc.poll() is None:stop_group(proc)
            raise
        j['exit_code']=code;j['seconds']=time.monotonic()-start
        j['maxrss_kib_cumulative_children']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
        j['log_sha256']=sha(log);j['finished_utc']=now()
        try:verify_all(manifest);j['closure_unchanged']=True
        except Exception as e:j['closure_unchanged']=False;j['validation_error']=str(e)
        j['passed']=code==0 and j['closure_unchanged'] is True
        j['status']='PASS_OFFICIAL_REPLAY_ONLY_CANONICAL_FRAME_COMPATIBILITY' if j['passed'] else 'FAILED_OR_INCOMPLETE_COMPATIBILITY_NOT_ACCEPTED'
        atomic_json(rp,j)
        pointer={'receipt':str(rp),'receipt_sha256':sha(rp),'passed':j['passed'],'status':j['status']}
        atomic_json(latest,pointer)
        if not j['passed']:
            state['status']='STOPPED_FAILED_OR_INCOMPLETE';state['failed_module']=module
            state['failed_receipt']=pointer;atomic_json(HERE/'STATUS.json',state)
            raise SystemExit(json.dumps({'module':module,'passed':False,'receipt':str(rp)}))
        state['completed_compatibility'][module]=pointer;atomic_json(HERE/'STATUS.json',state)
        print(json.dumps({'module':module,'passed':True,'seconds':j['seconds'],'receipt':str(rp)}),flush=True)
    verify_all(manifest)
    state['status']='COMPLETE_EXACT_ACCEPTANCE_PLUS_OFFICIAL_FRAME_COMPATIBILITY'
    state['finished_utc']=now();state['compatibility_replay_count']=len(state['completed_compatibility'])
    atomic_json(HERE/'STATUS.json',state)
    print(json.dumps({'status':state['status'],'compatibility_count':len(state['completed_compatibility']),
        'exact_reuse_count':len(state['exact_original_acceptance_reused']),'status_path':str(HERE/'STATUS.json')}),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--retry-failed',action='store_true');a=p.parse_args()
    with (HERE/'.exclusive_replay.lock').open('w') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        execute(a.retry_failed)
