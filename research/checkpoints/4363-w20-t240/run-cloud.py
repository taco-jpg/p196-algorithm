"""One native continuation, with complete snapshots and isolated Git publication."""
from pathlib import Path
import gzip,hashlib,importlib.util,json,os,re,resource,shutil,signal,subprocess,sys,tempfile,threading,time
import pysat
from pysat.solvers import Glucose4
import epoch_inputs as epoch
from cdcl_encoding import W20Encoding,load_model
HERE=Path(__file__).resolve().parent
MIB=1024**2
GIB=1024**3

class CaptureReserveError(RuntimeError):
    pass

def capture_reserve(raw_bytes,base_gzip_bytes):
    # Conservative new-gzip allowance plus five transport-copy allowances.
    gzip_allowance=2*raw_bytes+64*MIB
    return gzip_allowance+5*(gzip_allowance+base_gzip_bytes+8*MIB)+2*GIB

def publication_reserve(base_gzip_bytes,proof_gzip_bytes):
    return 5*(base_gzip_bytes+proof_gzip_bytes+8*MIB)+2*GIB

def prune_snapshots(directory):
    # All paths belong to this fresh run; retain the latest two complete files.
    for old in sorted(directory.glob('recovered-proof-batch*.drup.gz'))[:-2]:old.unlink()
def main():
    assert os.environ.get('GITHUB_ACTIONS')=='true'
    assert pysat.__version__=='1.9.dev27'
    source_commit=os.environ['GITHUB_SHA']
    run_id=os.environ['GITHUB_RUN_ID']+'-'+os.environ['GITHUB_RUN_ATTEMPT']
    assert re.fullmatch(r'[0-9]+-[0-9]+',run_id) and re.fullmatch(r'[0-9a-f]{40}',source_commit)
    repo=Path(os.environ['P196_SOURCE_CHECKOUT']).resolve()
    work=HERE/'cloud-work'/run_id
    assert not work.exists(),'A run directory cannot be reused.'
    work.mkdir(parents=True)
    spec=importlib.util.spec_from_file_location('reviewed_runner',HERE/'run-recovered.py')
    runner=importlib.util.module_from_spec(spec);spec.loader.exec_module(runner)
    digest,atomic=runner.digest,runner.atomic
    assert digest(HERE/'run-recovered.py')=='104cad2fa53d7b6297c201d9c076e66d8cbe192b2e659f0d8d1439e9fc9ceb7d'
    recovery=json.loads((HERE/'generation4-rup-recovery.json').read_text())
    assert recovery['status']=='RUP_PREFIX_VALIDATED' and recovery['solve_calls']==0
    assert recovery['source_sha256']==digest(HERE/'recover-generation4.py')
    assert recovery['base_sha256']=='163a1cb51855b5fe02dd7426e98cfa9107737f83a77b1959518549daec022afb'
    assert recovery['additions_sha256']==digest(HERE/'generation4-rup-additions.cnf')
    input_controls=json.loads((HERE/'epoch-input-controls.json').read_text())
    assert input_controls['status']=='ALL_CONTROLS_PASSED'
    assert input_controls['native_backend_controls']=='PASSED' and input_controls['solve_calls']==0
    assert input_controls['adapter_sha256']==digest(HERE/'epoch_inputs.py')
    assert input_controls['control_sha256']==digest(HERE/'epoch-input-controls.py')
    basis=json.loads((HERE/'generation4-necessary-binding.json').read_text())
    assert basis['payload_sha256']=='5cce9701b87230035e8c8683986a9a0b2d4f970603bd08c6e39f35021a34f43f'
    assert basis['clauses']==363 and basis['variables']==306606 and basis['new_variables']==0
    encoding=json.loads((HERE/'encoding-receipt.json').read_text())
    for key,basis_key in [('model_sha256','model_sha256'),('mapping_sha256','mapping_sha256'),('cnf_sha256','original_cnf_sha256')]:
        assert encoding[key]==basis[basis_key]
    for name,key in [('cdcl-model.json','model_sha256'),('sat-mapping.json','mapping_sha256')]:
        assert digest(HERE/name)==encoding[key]
    model=load_model();mapping=json.loads((HERE/'sat-mapping.json').read_text())
    decoder=object.__new__(W20Encoding);decoder.model=model;decoder.bits=mapping['bits']
    base_inputs=work/'base-inputs';base_inputs.mkdir()
    with gzip.open(HERE/'recovered-base.cnf.gz','rb') as src,(base_inputs/'remaining.cnf').open('xb') as out:
        shutil.copyfileobj(src,out,1048576)
    assert digest(base_inputs/'remaining.cnf')==recovery['base_sha256']
    composition_started=time.monotonic()
    components=epoch.stage_additions(
        HERE/'generation4-rup-additions.cnf',recovery['additions_sha256'],recovery['additions'],
        HERE/'generation4-necessary-extra.cnf',basis['payload_sha256'],basis['clauses'],
        base_inputs/'recovered-rup-additions.cnf',306606,runner.parse)
    components['necessary_basis']=basis
    components['prior_augmented_cnf_sha256']=recovery['base_sha256']
    runner.HERE=base_inputs
    base,basehash,count,basebytes,basegziphash=runner.compose_base(
        {'additions':components['combined_additions']},{'variables':306606,'clauses':6839555})
    components.update({'augmented_cnf_sha256':basehash,'augmented_cnf_gzip_sha256':basegziphash,
        'augmented_clauses':count,'augmented_raw_bytes':basebytes})
    atomic(work/'base-composition.json',components)
    composition_seconds=time.monotonic()-composition_started
    snapshots=work/'snapshots';snapshots.mkdir();runner.HERE=snapshots
    state={'status':'LOADING','run_id':run_id,'source_commit':source_commit,
        'original_cnf_sha256':encoding['cnf_sha256'],'prior_augmented_cnf_sha256':recovery['base_sha256'],
        'augmented_cnf_sha256':basehash,'augmented_cnf_gzip_sha256':basegziphash,
        'augmented_clauses':count,'augmented_raw_bytes':basebytes,'sat_variables':306606,
        'new_rup_additions':recovery['additions'],'recovery_receipt_sha256':digest(HERE/'generation4-rup-recovery.json'),
        'source_sha256':digest(__file__),'native_state_serialized':False,'new_cuts':True,
        'necessary_basis':basis,'base_composition_sha256':digest(work/'base-composition.json'),
        'timings':{'composition_seconds':composition_seconds,'load_seconds':0.0,'native_solve_seconds':0.0,
            'capture_seconds':0.0,'publication_seconds':0.0},
        'timing_scope':'Completed calls; an immutable publication excludes its own current copy duration.',
        'cadence':{'capture_seconds':300,'publication_seconds':900},
        'proof_scope':'Untrusted prefix relative to this exact augmented base; no Lean verdict.',
        'batches':0,'attempts':0,'checkpoints':[]}
    def measured(key,operation):
        began=time.monotonic()
        try:return operation()
        finally:state['timings'][key]+=time.monotonic()-began
    def git_path(*options):
        value=subprocess.check_output(['git','-C',str(repo),'rev-parse','--path-format=absolute',*options],text=True).strip()
        path=Path(value);return (path if path.is_absolute() else repo/path).resolve()
    space_paths=[('work',work),('git_common',git_path('--git-common-dir')),
        ('git_objects',git_path('--git-path','objects')),('publisher_and_native_temp',Path(tempfile.gettempdir()).resolve())]
    def measure_space():
        volumes=[{'kind':kind,'path':str(path),'device':path.stat().st_dev,
            'free_bytes':shutil.disk_usage(path).free} for kind,path in space_paths]
        return min(v['free_bytes'] for v in volumes),volumes
    startup_free,startup_volumes=measure_space()
    gc_auto=subprocess.check_output(['git','-C',str(repo),'config','--get','gc.auto'],text=True).strip()
    assert gc_auto=='0','Expected checkout auto-GC suppression is absent.'
    raw_cap=min(2*GIB,(startup_free-4*GIB)//12)
    state['storage_policy']={'startup_free_bytes':startup_free,'raw_proof_cap_bytes':raw_cap,
        'cap_max_bytes':2*GIB,'cap_free_divisor':12,'startup_reserved_bytes':4*GIB,
        'fixed_checkpoint_margin_bytes':2*GIB,'next_slice_growth_allowance_bytes':128*MIB,
        'gzip_growth_allowance':'2*raw_bytes+64MiB; operational reservation, not a theorem',
        'existing_files_accounted_by':'actual free space at every check',
        'native_memory_rlimit_bytes':4*GIB,'startup_volumes':startup_volumes,
        'free_space_scope':'minimum across all probed allocation volumes',
        'all_storage_devices_identical':len({v['device'] for v in startup_volumes})==1,'git_gc_auto':gc_auto}
    if raw_cap<100000000:
        state['status']='INSUFFICIENT_INITIAL_STORAGE';atomic(work/'state.json',state)
        raise RuntimeError('Insufficient measured storage for a retained-prefix continuation.')
    atomic(work/'state.json',state)
    expected_head='332ab0c357c683cb2cd480a22edbf884f54d33d5';publish_number=0
    destination='research/checkpoints/4363-w20-cloud-progress/runs/'+run_id+'/'
    def _publish():
        nonlocal expected_head,publish_number
        proof_gzip_bytes=(snapshots/state['proof_path']).stat().st_size if state.get('proof_path') else 0
        required=publication_reserve(base.stat().st_size,proof_gzip_bytes)
        free,volumes=measure_space()
        state['publication_space_check']={'free_bytes':free,'required_bytes':required,
            'base_gzip_bytes':base.stat().st_size,'proof_gzip_bytes':proof_gzip_bytes,'volumes':volumes}
        atomic(work/'state.json',state)
        assert free>=required,'Publication copy reserve unavailable; complete local artifacts are retained.'
        publish_number+=1
        folder=work/('publication-%05d'%publish_number);folder.mkdir()
        files=[]
        def add_file(src,dest):
            src=Path(src)
            files.append({'source':str(src.resolve()),'destination':destination+('checkpoint-%05d/'%publish_number)+dest,
                'sha256':digest(src),'bytes':src.stat().st_size})
        def chunks(src,label):
            parts=[];offset=0
            with Path(src).open('rb') as inp:
                index=0
                while data:=inp.read(3000000):
                    name=label+'.part%05d'%index
                    part=folder/name;part.write_bytes(data)
                    h=hashlib.sha256(data).hexdigest()
                    parts.append({'path':label+'/'+name,'bytes':len(data),'offset':offset,'sha256':h})
                    add_file(part,label+'/'+name);offset+=len(data);index+=1
            return {'parts':parts,'bytes':offset,'sha256':digest(src)}
        transport={'base':chunks(base,'base')}
        if state.get('proof_path'):
            transport['proof']=chunks(snapshots/state['proof_path'],'proof')
        frozen=folder/'state.json';frozen.write_text(json.dumps(state,indent=2)+'\n')
        add_file(frozen,'state.json')
        tr=folder/'transport.json';tr.write_text(json.dumps(transport,indent=2)+'\n');add_file(tr,'transport.json')
        for name in ['generation4-rup-recovery.json','recovery-api-controls.json','recovery-stream-controls.json','publisher-controls.json','cloud-preparation.json','epoch-input-controls.json','generation4-necessary-binding.json','generation4-necessary-extra.cnf','fifth-increment-extra.cnf','outer49-prefix-extra.cnf']:
            copy=folder/name;shutil.copyfile(HERE/name,copy);add_file(copy,'receipts/'+name)
        for name in ['base-composition.json','raw-sat.json','candidate.json']:
            path=work/name
            if path.exists():
                copy=folder/name;shutil.copyfile(path,copy);add_file(copy,name)
        candidate_dir=work/'candidate-lean'
        if candidate_dir.exists():
            for path in candidate_dir.iterdir():
                if path.is_file():
                    copy=folder/path.name;shutil.copyfile(path,copy);add_file(copy,'candidate/'+path.name)
        manifest={'run_id':run_id,'source_commit':source_commit,'status':state['status'],
            'original_cnf_sha256':state['original_cnf_sha256'],'augmented_cnf_sha256':basehash,'files':files}
        mf=folder/'manifest.json';mf.write_text(json.dumps(manifest,indent=2)+'\n')
        command=[sys.executable,str(HERE/'publish_checkpoint.py'),'--repo',str(repo),
            '--manifest',str(mf),'--snapshot-root',str(work),'--expected-head',expected_head]
        if expected_head=='absent':command+=['--base-commit',source_commit]
        def save_publisher_output(stdout,stderr,returncode,status):
            for name,value in [('publisher.stdout',stdout),('publisher.stderr',stderr)]:
                data=value if isinstance(value,bytes) else (value or '').encode()
                (folder/name).write_bytes(data)
            atomic(folder/'publisher-result.json',{'status':status,'returncode':returncode,
                'expected_head':expected_head,'publication':publish_number})
        try:
            result=subprocess.run(command,check=False,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=240)
        except subprocess.TimeoutExpired as error:
            save_publisher_output(error.stdout,error.stderr,None,'TIMEOUT_PUSH_OUTCOME_REQUIRES_INSPECTION')
            raise
        save_publisher_output(result.stdout,result.stderr,result.returncode,'CHILD_EXITED')
        result.check_returncode()
        response=json.loads(result.stdout.strip().splitlines()[-1])
        assert re.fullmatch(r'[0-9a-f]{40}',response['new_head'])
        expected_head=response['new_head']
        atomic(work/'publisher-state.json',{'expected_head':expected_head,'publication':publish_number,'manifest':str(mf)})
        print(json.dumps({'publication':publish_number,'head':expected_head,'status':state['status'],'batches':state['batches']}),flush=True)
        for old in sorted(work.glob('publication-*'))[:-2]:shutil.rmtree(old)
        prune_snapshots(snapshots)
    def publish():
        try:return measured('publication_seconds',_publish)
        finally:atomic(work/'state.json',state)
    resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
    start=time.monotonic();last_snapshot=last_publish=start;stop=False;last_saved_batch=-1
    maximum_seconds=int(os.environ.get('P196_SEARCH_SECONDS','2700'))
    with Glucose4(with_proof=True) as solver:
        state['native_proof_device']=os.fstat(solver.prfile.fileno()).st_dev
        atomic(work/'state.json',state)
        assert state['native_proof_device'] in {v['device'] for v in startup_volumes}
        snapshot_id=0
        def _capture():
            nonlocal snapshot_id
            runner.pysolvers.flushpr(solver.prfp)
            raw_bytes=os.fstat(solver.prfile.fileno()).st_size
            all_volume_free,volumes=measure_space()
            free=shutil.disk_usage(snapshots).free
            required=2*raw_bytes+64*MIB
            check={'free_bytes':free,'required_bytes':required,'raw_bytes':raw_bytes,
                'scope':'snapshot-volume new-gzip write only',
                'status_before_capture':state['status'],'solver_answer':state.get('last_solver_answer'),
                'new_gzip_allowance_bytes':required,'volumes':volumes,
                'all_volume_free_bytes':all_volume_free,
                'all_volume_capture_and_publication_reserve':capture_reserve(raw_bytes,base.stat().st_size)}
            state['capture_space_check']=check
            state['stats']=solver.accum_stats();state['seconds']=time.monotonic()-start
            if free<required:
                state.setdefault('capture_refusals',[]).append(check)
                state['using_older_proof_prefix']=True
                state['unsaved_native_proof_bytes_observed']=raw_bytes
                atomic(work/'state.json',state)
                raise CaptureReserveError('Final capture reserve unavailable; latest complete prefixes preserved.')
            snapshot_id+=1;state['snapshot_id']=snapshot_id
            prune_snapshots(snapshots)
            result=runner.snapshot(solver,snapshot_id)
            prune_snapshots(snapshots)
            state['using_older_proof_prefix']=False
            result['proof_saved_at']={'completed_batches':state['batches'],'attempts':state['attempts'],
                'last_attempt_completed':state.get('last_attempt_completed'),'stats':state['stats'],
                'seconds':state['seconds']}
            return result
        def capture():
            return measured('capture_seconds',_capture)
        def stopping(_signum,_frame):
            nonlocal stop
            stop=True;solver.interrupt()
        signal.signal(signal.SIGTERM,stopping);signal.signal(signal.SIGINT,stopping)
        try:
            assert digest(base)==basegziphash,'Composed base bytes changed before loading.'
            loading=measured('load_seconds',lambda:epoch.load_base(solver,base,count,306606,runner.parse))
            loading['base_raw_sha256']=basehash
            loading['base_gzip_sha256']=basegziphash
            state['loading_receipt']=loading
            if loading['root_conflict']:
                state['status']='UNSAT_ON_LOADING_COMPUTATIONAL_ONLY'
                state['last_solver_answer']='UNSAT'
                state['answer_source']='add_clause_boolean_root_conflict'
                stop=True
            else:state['status']='LOADED_BEFORE_SEARCH'
            state['seconds']=time.monotonic()-start
            state.update(capture());last_saved_batch=0
            atomic(work/'state.json',state)
            publish()  # Claims the dedicated branch before the first search call.
            last_publish=time.monotonic()
            while not stop:
                runner.pysolvers.flushpr(solver.prfp)
                raw_before=os.fstat(solver.prfile.fileno()).st_size
                free,volumes=measure_space()
                required=capture_reserve(raw_before+128*MIB,base.stat().st_size)
                state['pre_solve_space_check']={'free_bytes':free,'required_bytes':required,
                    'raw_bytes':raw_before,'next_slice_growth_allowance_bytes':128*MIB,'volumes':volumes}
                if free<required:
                    state['status']='PAUSED_STORAGE_GUARD';stop=True;break
                solver.conf_budget(20000)
                state['attempts']+=1;state['last_attempt_completed']=False
                timer=threading.Timer(30,solver.interrupt);timer.daemon=True;timer.start()
                solve_started=time.monotonic()
                try:result=solver.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel();timer.join()
                    state['timings']['native_solve_seconds']+=time.monotonic()-solve_started
                solver.clear_interrupt()
                state['batches']+=1;state['last_attempt_completed']=True;state['stats']=solver.accum_stats()
                state['last_solver_answer']='SAT' if result is True else ('UNSAT' if result is False else 'UNKNOWN')
                state['seconds']=time.monotonic()-start
                state['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                state['status']='RUNNING'
                runner.pysolvers.flushpr(solver.prfp)
                state['native_proof_bytes_observed']=os.fstat(solver.prfile.fileno()).st_size
                growth=state['native_proof_bytes_observed']-raw_before
                state['max_native_slice_proof_growth_bytes']=max(growth,state.get('max_native_slice_proof_growth_bytes',0))
                free,volumes=measure_space()
                required=capture_reserve(state['native_proof_bytes_observed']+128*MIB,base.stat().st_size)
                state['post_solve_space_check']={'free_bytes':free,'required_bytes':required,
                    'raw_bytes':state['native_proof_bytes_observed'],'volumes':volumes}
                if result is True:
                    assignment=solver.get_model()
                    atomic(work/'raw-sat.json',{'status':'SAT','assignment':assignment,'base_sha256':basehash,'validation':'PENDING'})
                    try:
                        values=decoder.decode(assignment)
                        assert all(not all(values[v]==x for v,x in prefix) for prefix in model.blockers)
                        fixture=json.loads((HERE.parents[2]/'calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json').read_text())
                        candidate={'status':'SAT','base':10,'period':240,'width':23,'clock':[1,0],
                            'mask':[1,0,0,0],'right_word':[8],'initial_scalar_length':2,
                            'junction':[[values[v] for v in row] for row in model.X],
                            'left_word':fixture['left_rows'][0],'all_original_finite_relations':'PASS',
                            'physical_and_lean':'PENDING'}
                        atomic(work/'candidate.json',candidate)
                        subprocess.run([sys.executable,str(HERE/'emit-caps-candidate.py'),
                            str(work/'candidate.json'),str(work/'candidate-lean'),'--block-certificates'],check=True)
                        state['status']='SAT_ORIGINAL_TABLES_PASS_LEAN_PENDING'
                    except Exception as error:
                        state['status']='SAT_DECODE_OR_EMISSION_FAILED';state['error']=repr(error)
                    stop=True
                elif result is False:
                    state['status']='UNSAT_COMPUTATIONAL_ONLY';stop=True
                elif state['native_proof_bytes_observed']>=raw_cap:
                    state['status']='PAUSED_PROOF_GUARD';stop=True
                elif state['seconds']>=maximum_seconds:
                    state['status']='PAUSED_WALL_BUDGET';stop=True
                elif free<required:
                    state['status']='PAUSED_STORAGE_GUARD';stop=True
                if stop or state['batches']==1 or time.monotonic()-last_snapshot>=300:
                    state.update(capture());last_saved_batch=state['batches']
                    last_snapshot=time.monotonic()
                    state['checkpoints'].append({k:state[k] for k in ['batches','stats','seconds','proof_raw_bytes','proof_raw_sha256']})
                    atomic(work/'state.json',state)
                    print(json.dumps({k:state[k] for k in ['status','batches','stats','seconds','proof_raw_bytes']}),flush=True)
                if stop or time.monotonic()-last_publish>=900:
                    if last_saved_batch!=state['batches']:
                        state.update(capture());last_saved_batch=state['batches']
                        atomic(work/'state.json',state)
                    publish();last_publish=time.monotonic()
        except CaptureReserveError:
            stop=True;state['checkpoint_status']='CAPTURE_RESERVE_REFUSED'
            if state.get('last_solver_answer') not in ('SAT','UNSAT'):
                state['status']='PAUSED_CAPTURE_RESERVE'
        except BaseException as error:
            state['status']='INTERRUPTED_OR_FAILED';state['error']=repr(error)
            raise
        finally:
            try:
                state.update(capture());last_saved_batch=state['batches']
            except CaptureReserveError:
                state['checkpoint_status']='CAPTURE_RESERVE_REFUSED'
                if state.get('last_solver_answer') not in ('SAT','UNSAT'):
                    state['status']='PAUSED_CAPTURE_RESERVE'
            if stop and state['status']=='RUNNING':state['status']='PAUSED_BY_SIGNAL'
            state['native_process_state']=('ENDING_WITH_LAST_COMPLETE_PREFIX' if state.get('using_older_proof_prefix')
                else 'ENDING_AFTER_SAVED_CHECKPOINT')
            atomic(work/'state.json',state)
            publish()
    state['native_process_state']='EXITED';atomic(work/'state.json',state)
if __name__=='__main__':main()
