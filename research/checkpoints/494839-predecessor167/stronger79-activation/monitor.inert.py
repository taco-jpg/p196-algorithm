from pathlib import Path
import argparse,datetime,hashlib,json,os,re,signal,subprocess,sys,time,traceback,uuid

HERE=Path(__file__).resolve().parent
OUT=Path('/workspace/scratch/494839441414/root_third79_reopening_execution')
BINDINGS_PIN={"git_blob":"79993de4a8580a0fc0b5c8fed274d883b71dba24","bytes":6929,"sha256":"21afa2f4cbb90d40b8786d78b75c1ad6c2a4f35637e64298104a303a87d290e3"}
def utc():return datetime.datetime.now(datetime.timezone.utc).isoformat()
def file_pin(path):
    path=Path(path);size=path.stat().st_size
    a=hashlib.sha1(b'blob '+str(size).encode()+b'\0');b=hashlib.sha256();total=0
    with path.open('rb') as f:
        while True:
            block=f.read(1024*1024)
            if not block:break
            total+=len(block);a.update(block);b.update(block)
    if total!=size:raise RuntimeError('SIZE_CHANGED '+str(path))
    return {'git_blob':a.hexdigest(),'bytes':total,'sha256':b.hexdigest()}
def exact(path,expected):
    actual=file_pin(path)
    if actual!=expected:raise RuntimeError('PIN_MISMATCH '+str(path)+' '+json.dumps(actual))
    return actual
def save(name,value):
    if Path(name).name!=name:raise RuntimeError('nonflat output name')
    with (OUT/name).open('x',encoding='utf8') as f:
        json.dump(value,f,indent=2);f.write('\n');f.flush();os.fsync(f.fileno())
    return {'path':name,**file_pin(OUT/name)}
def child_rss(pid):
    text=Path('/proc',str(pid),'status').read_text()
    rss=re.search(r'^VmRSS:\s+(\d+) kB$',text,re.M)
    hwm=re.search(r'^VmHWM:\s+(\d+) kB$',text,re.M)
    if not rss:raise RuntimeError('RSS_UNAVAILABLE')
    return int(rss.group(1))*1024,int(hwm.group(1))*1024 if hwm else None
def terminate_owned(proc):
    if proc is not None and proc.poll() is None:
        try:os.killpg(proc.pid,signal.SIGKILL)
        except ProcessLookupError:pass
        proc.wait(timeout=5)
def interrupted(signum,frame):raise InterruptedError('HOST_SIGNAL_'+str(signum))

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--driver-review',required=True);args=ap.parse_args()
    if not re.fullmatch(r'[0-9a-f]{40}',args.driver_review) or args.driver_review=='0'*40:
        raise SystemExit('A real immutable parent driver-review pin is required.')
    exact(HERE/'DRIVER_BINDINGS.json',BINDINGS_PIN)
    pending_binding=json.loads((HERE/'DRIVER_BINDINGS.json').read_text())
    if pending_binding.get('ready') is not True:
        raise SystemExit('Inert preparation: independent source and control reviews must be bound before invocation.')
    source_review=pending_binding.get('source_review')
    if not isinstance(source_review,str) or not re.fullmatch(r'[0-9a-f]{40}',source_review) or source_review=='0'*40:
        raise SystemExit('A real immutable parent source-review pin is required.')
    # Exclusive directory creation is the outer no-retry latch. An old output
    # directory is never cleared, reused or modified by another invocation.
    OUT.mkdir(mode=0o700,exist_ok=False)
    started=time.monotonic();deadline=started+60;invocation_id=uuid.uuid4().hex
    proc=None;binding=None;command=None;kill_reason=None;host_error=None;peak=0;peak_hwm=0;samples=0;child_wall=None;terminal_observations=[]
    save('HOST_ATTEMPT_STARTED.json',{'schema':'P196.third79-reopening-host-attempt.v1','invocation_id':invocation_id,
        'started_utc':utc(),'monitor_pid':os.getpid(),'monitor_source':file_pin(__file__),
        'driver_review':args.driver_review,'status':'PREFLIGHT_NO_QUERY_YET','retry_allowed':False})
    signal.signal(signal.SIGTERM,interrupted);signal.signal(signal.SIGINT,interrupted)
    try:
        exact(HERE/'DRIVER_BINDINGS.json',BINDINGS_PIN)
        binding=json.loads((HERE/'DRIVER_BINDINGS.json').read_text())
        expected_limits={'wall_seconds':60,'rss_bytes':2147483648,'node_old_space_mib':1536,'result_bytes':134217728,'sample_seconds':0.05}
        if binding['limits']!=expected_limits or binding['output_root']!=str(OUT):raise RuntimeError('FIXED_LIMIT_OR_OUTPUT_SCOPE')
        for field in ['worker','source','boundary']:
            exact(binding[field+'_path'],binding[field+'_pin'])
        authenticated=[]
        for item in binding['inputs']:
            authenticated.append({'argument':item['argument'],'path':item['path'],'pin':exact(item['path'],item['pin'])})
        node=Path(binding['node_path']);node_realpath=str(node.resolve(strict=True));node_pin=file_pin(node)
        command=[str(node),'--max-old-space-size=1536',binding['worker_path'],'--invocation',invocation_id]
        if time.monotonic()>=deadline:raise TimeoutError('WALL_LIMIT_DURING_PREFLIGHT')
        save('HOST_AUTHENTICATION.json',{'schema':'P196.third79-reopening-host-authentication.v1',
            'bindings':BINDINGS_PIN,'monitor_source':file_pin(__file__),'worker':binding['worker_pin'],
            'source':binding['source_pin'],'boundary':binding['boundary_pin'],'inputs':authenticated,
            'node':{'path':str(node),'realpath':node_realpath,'pin':node_pin},'query_invocations_so_far':0})
        launch={'schema':'P196.third79-reopening-exclusive-invocation.v1','invocation_id':invocation_id,
            'monitor_pid':os.getpid(),'output_root':str(OUT),'worker_path':binding['worker_path'],'worker_pin':binding['worker_pin'],
            'source_review':binding['source_review'],'driver_review':args.driver_review,
            'node_realpath':node_realpath,'node_pin':node_pin,'command':command,'limits':expected_limits,
            'created_utc':utc(),'status':'RESERVED_SINGLE_CHILD_NO_AUTOMATIC_RETRY'}
        save('INVOCATION_LOCK.json',launch)
        save('HOST_COMMAND.json',{'command':command,'cwd':str(HERE),'NODE_OPTIONS_removed':True,
            'new_session':True,'stdin':'DEVNULL','stdout':'STDOUT.txt','stderr':'STDERR.txt','limits':expected_limits})
        env=os.environ.copy();env.pop('NODE_OPTIONS',None)
        with (OUT/'STDOUT.txt').open('xb',buffering=0) as stdout,(OUT/'STDERR.txt').open('xb',buffering=0) as stderr,(OUT/'RSS_SAMPLES.jsonl').open('x',encoding='utf8',buffering=1) as rsslog:
            proc=subprocess.Popen(command,cwd=HERE,env=env,stdin=subprocess.DEVNULL,stdout=stdout,stderr=stderr,start_new_session=True)
            save('HOST_CHILD_STARTED.json',{'pid':proc.pid,'process_group':proc.pid,'started_utc':utc(),'elapsed_from_host_start':time.monotonic()-started})
            while proc.poll() is None:
                now=time.monotonic()
                if now>=deadline:kill_reason='WALL_LIMIT';terminate_owned(proc);break
                try:rss,hwm=child_rss(proc.pid)
                except (OSError,RuntimeError) as rss_error:
                    observation={'elapsed_seconds':time.monotonic()-started,'pid':proc.pid,
                        'rss_error_type':type(rss_error).__name__,'rss_error':str(rss_error)}
                    if proc.poll() is not None:
                        observation.update({'terminal_evidence':'POLL_RETURNED_EXIT','returncode':proc.returncode})
                        terminal_observations.append(observation);break
                    try:
                        terminal_status=Path('/proc',str(proc.pid),'status').read_text()
                        terminal_state=re.search(r'^State:\s+([A-Z])',terminal_status,re.M)
                        state=terminal_state.group(1) if terminal_state else None
                        observation.update({'proc_state':state,'proc_status':terminal_status})
                    except FileNotFoundError:
                        state='MISSING';observation['proc_state']=state
                    except OSError as status_error:
                        state=None;observation['proc_status_error']=repr(status_error)
                    if state in ('Z','X','MISSING'):
                        remaining=deadline-time.monotonic()
                        if remaining<=0:
                            terminal_observations.append(observation)
                            kill_reason='WALL_LIMIT';terminate_owned(proc);break
                        try:
                            proc.wait(timeout=min(0.05,remaining))
                            observation.update({'terminal_evidence':'TERMINAL_PROC_STATE_AND_REAP','returncode':proc.returncode})
                            terminal_observations.append(observation);break
                        except subprocess.TimeoutExpired:
                            observation['reap_timeout']=True
                    terminal_observations.append(observation)
                    kill_reason='RSS_UNOBSERVABLE';terminate_owned(proc);break
                peak=max(peak,rss);peak_hwm=max(peak_hwm,hwm or 0);samples+=1
                rsslog.write(json.dumps({'elapsed_seconds':now-started,'pid':proc.pid,'rss_bytes':rss,'hwm_bytes':hwm})+'\n')
                if max(rss,hwm or 0)>expected_limits['rss_bytes']:kill_reason='RSS_LIMIT';terminate_owned(proc);break
                for name in ['RESULT_DATA.json.partial','RESULT_DATA.json']:
                    f=OUT/name
                    try:size=f.stat().st_size
                    except FileNotFoundError:continue
                    if size>expected_limits['result_bytes']:
                        kill_reason='RESULT_BYTES_LIMIT';terminate_owned(proc);break
                if kill_reason:break
                time.sleep(min(expected_limits['sample_seconds'],max(0,deadline-time.monotonic())))
            proc.wait();child_wall=time.monotonic()-started
            if child_wall>60 and kill_reason is None:kill_reason='WALL_LIMIT_OBSERVED_AFTER_EXIT'
            os.fsync(stdout.fileno());os.fsync(stderr.fileno());rsslog.flush();os.fsync(rsslog.fileno())
    except BaseException as error:
        host_error={'type':type(error).__name__,'message':str(error),'traceback':traceback.format_exc()}
        try:terminate_owned(proc)
        except BaseException as termination_error:host_error['termination_error']=repr(termination_error)
        save('HOST_FAILURE.json',{'schema':'P196.third79-reopening-host-failure.v1','failed_utc':utc(),'error':host_error,
            'query_started_marker_present':(OUT/'QUERY_STARTED.json').exists(),'retry_allowed':False})
    finally:
        terminate_owned(proc)
    raw_verified=False;execution=None;verification_error=None
    try:
        if (OUT/'EXECUTION_RECEIPT.json').exists():
            execution=json.loads((OUT/'EXECUTION_RECEIPT.json').read_text())
            expected=execution['original_result']
            if expected['path']!='RESULT_DATA.json' or expected['bytes']>134217728:raise RuntimeError('RESULT_RECEIPT_SCOPE')
            exact(OUT/'RESULT_DATA.json',{k:expected[k] for k in ['git_blob','bytes','sha256']});raw_verified=True
    except BaseException as error:
        verification_error={'type':type(error).__name__,'message':str(error),'traceback':traceback.format_exc()}
        save('RESULT_VERIFICATION_FAILURE.json',verification_error)
    rc=proc.returncode if proc is not None else None
    success=rc==0 and host_error is None and kill_reason is None and raw_verified
    query_started=(OUT/'QUERY_STARTED.json').exists()
    worker_failure=None
    if (OUT/'EXECUTION_FAILURE.json').exists():
        try:worker_failure=json.loads((OUT/'EXECUTION_FAILURE.json').read_text())
        except (OSError,json.JSONDecodeError):pass
    if success:
        outcome='COMPLETE_COMPUTATIONAL_RESULT_RETAINED' if execution['complete'] else 'PARTIAL_COMPLETED_MEMO_RETAINED'
        invocation_count=1
    elif raw_verified:
        outcome='RAW_RESULT_RETAINED_PROCESS_OR_HOST_FAILURE';invocation_count=1
    elif worker_failure is not None:
        invocation_count=1 if worker_failure['query_call_entered'] else 0
        outcome='INVOKED_FAILED_OR_RESULT_REJECTED_ORIGINAL_ERROR_RETAINED' if invocation_count else 'NOT_INVOKED_WORKER_PREFLIGHT_FAILURE'
    else:
        outcome='STARTED_OUTCOME_UNESTABLISHED' if query_started else 'NOT_INVOKED_PREFLIGHT_FAILURE'
        invocation_count=None if query_started else 0
    artifacts=[]
    for f in sorted(OUT.iterdir()):
        if f.is_file():artifacts.append({'path':f.name,**file_pin(f)})
    receipt={'schema':'P196.third79-reopening-bounded-host-receipt.v1','invocation_id':invocation_id,'outcome':outcome,
        'finished_utc':utc(),'host_wall_seconds':time.monotonic()-started,'through_child_exit_seconds':child_wall,
        'command':command,'exit_code':rc,'kill_reason':kill_reason,'host_error':host_error,'verification_error':verification_error,
        'original_result_raw_verified':raw_verified,'query_started_marker_present':query_started,
        'mathematical_invocations':invocation_count,'mathematical_invocation_upper_bound':1,'retry_allowed':False,
        'limits':{'wall_seconds':60,'node_old_space_mib':1536,'rss_bytes':2147483648,'result_bytes':134217728},
        'rss_observation':{'mode':'SAMPLED_RSS_WATCHDOG','interval_seconds':0.05,'samples':samples,
            'peak_observed_bytes':peak,'maximum_reported_VmHWM_bytes':peak_hwm,'terminal_exit_observations':terminal_observations,
            'qualification':'The owned Node process is sampled; transient RSS between samples is not claimed measured. No RLIMIT_AS is substituted.'},
        'wall_scope':'Before input preflight through child exit, including loading, validation, query and child serialization. Final custody hashing follows child exit.',
        'monitor_source':file_pin(__file__),'driver_review':args.driver_review,'artifacts':artifacts,
        'old_query_replays':0,'native_invocations':0,'qualification':'Original stdout/stderr and partial files are unchanged. Computational output is not a Lean proof.'}
    saved=save('HOST_RECEIPT.json',receipt)
    print(json.dumps({'outcome':outcome,'receipt':saved,'exit_code':rc,'kill_reason':kill_reason,
        'result_raw_verified':raw_verified,'peak_rss_bytes':peak,'output_root':str(OUT)}))
    return 0 if success else 1

if __name__=='__main__':sys.exit(main())
