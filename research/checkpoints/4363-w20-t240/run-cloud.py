"""One native continuation, with complete snapshots and isolated Git publication."""
from pathlib import Path
import gzip,hashlib,importlib.util,json,os,re,resource,shutil,signal,subprocess,sys,threading,time
import pysat
from pysat.solvers import Glucose4
from cdcl_encoding import W20Encoding,load_model
HERE=Path(__file__).resolve().parent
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
    recovery=json.loads((HERE/'generation1-rup-recovery.json').read_text())
    assert recovery['status']=='RUP_PREFIX_VALIDATED' and recovery['solve_calls']==0
    assert recovery['source_sha256']==digest(HERE/'recover-generation1.py')
    assert recovery['base_sha256']=='55ea60145d6069fd72cc0e16a3c755b6b9a8093a595afc98caa69d309a9609a1'
    assert recovery['additions_sha256']==digest(HERE/'generation1-rup-additions.cnf')
    encoding=json.loads((HERE/'encoding-receipt.json').read_text())
    for name,key in [('cdcl-model.json','model_sha256'),('sat-mapping.json','mapping_sha256')]:
        assert digest(HERE/name)==encoding[key]
    model=load_model();mapping=json.loads((HERE/'sat-mapping.json').read_text())
    decoder=object.__new__(W20Encoding);decoder.model=model;decoder.bits=mapping['bits']
    base_inputs=work/'base-inputs';base_inputs.mkdir()
    with gzip.open(HERE/'recovered-base.cnf.gz','rb') as src,(base_inputs/'remaining.cnf').open('xb') as out:
        shutil.copyfileobj(src,out,1048576)
    assert digest(base_inputs/'remaining.cnf')==recovery['base_sha256']
    shutil.copyfile(HERE/'generation1-rup-additions.cnf',base_inputs/'recovered-rup-additions.cnf')
    runner.HERE=base_inputs
    base,basehash,count,basebytes,basegziphash=runner.compose_base(recovery,{'variables':306606,'clauses':1427627})
    snapshots=work/'snapshots';snapshots.mkdir();runner.HERE=snapshots
    state={'status':'LOADING','run_id':run_id,'source_commit':source_commit,
        'original_cnf_sha256':encoding['cnf_sha256'],'prior_augmented_cnf_sha256':recovery['base_sha256'],
        'augmented_cnf_sha256':basehash,'augmented_cnf_gzip_sha256':basegziphash,
        'augmented_clauses':count,'augmented_raw_bytes':basebytes,'sat_variables':306606,
        'new_rup_additions':recovery['additions'],'recovery_receipt_sha256':digest(HERE/'generation1-rup-recovery.json'),
        'source_sha256':digest(__file__),'native_state_serialized':False,'new_cuts':False,
        'proof_scope':'Untrusted prefix relative to this exact augmented base; no Lean verdict.',
        'batches':0,'attempts':0,'checkpoints':[]}
    atomic(work/'state.json',state)
    expected_head='absent';publish_number=0
    destination='research/checkpoints/4363-w20-cloud-progress/runs/'+run_id+'/'
    def publish():
        nonlocal expected_head,publish_number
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
        for name in ['generation1-rup-recovery.json','recovery-api-controls.json','recovery-stream-controls.json','publisher-controls.json','cloud-preparation.json']:
            copy=folder/name;shutil.copyfile(HERE/name,copy);add_file(copy,'receipts/'+name)
        for name in ['raw-sat.json','candidate.json']:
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
        for old in sorted(snapshots.glob('recovered-proof-batch*.drup.gz'))[:-2]:old.unlink()
    resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
    start=time.monotonic();last_snapshot=last_publish=start;stop=False;last_saved_batch=-1
    maximum_seconds=int(os.environ.get('P196_SEARCH_SECONDS','2700'))
    with Glucose4(with_proof=True) as solver:
        snapshot_id=0
        def capture():
            nonlocal snapshot_id
            snapshot_id+=1;state['snapshot_id']=snapshot_id
            state['stats']=solver.accum_stats();state['seconds']=time.monotonic()-start
            return runner.snapshot(solver,snapshot_id)
        def stopping(_signum,_frame):
            nonlocal stop
            stop=True;solver.interrupt()
        signal.signal(signal.SIGTERM,stopping);signal.signal(signal.SIGINT,stopping)
        loaded=0
        with gzip.open(base,'rb') as inp:
            for line in inp:
                if not line.strip() or line[:1] in (b'c',b'p'):continue
                assert solver.add_clause(runner.parse(line,306606),no_return=False) is True
                loaded+=1
        assert loaded==count and solver.nof_vars()==306606
        state['status']='LOADED_BEFORE_SEARCH';state['seconds']=time.monotonic()-start
        state.update(capture());last_saved_batch=0
        atomic(work/'state.json',state)
        publish()  # Claims the dedicated branch before the first search call.
        last_publish=time.monotonic()
        try:
            while not stop:
                solver.conf_budget(20000)
                state['attempts']+=1;state['last_attempt_completed']=False
                timer=threading.Timer(30,solver.interrupt);timer.daemon=True;timer.start()
                try:result=solver.solve_limited(expect_interrupt=True)
                finally:
                    timer.cancel();timer.join()
                solver.clear_interrupt()
                state['batches']+=1;state['last_attempt_completed']=True;state['stats']=solver.accum_stats()
                state['seconds']=time.monotonic()-start
                state['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                state['status']='RUNNING'
                runner.pysolvers.flushpr(solver.prfp)
                state['native_proof_bytes_observed']=os.fstat(solver.prfile.fileno()).st_size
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
                            str(work/'candidate.json'),str(work/'candidate-lean')],check=True)
                        state['status']='SAT_ORIGINAL_TABLES_PASS_LEAN_PENDING'
                    except Exception as error:
                        state['status']='SAT_DECODE_OR_EMISSION_FAILED';state['error']=repr(error)
                    stop=True
                elif result is False:
                    state['status']='UNSAT_COMPUTATIONAL_ONLY';stop=True
                elif state['native_proof_bytes_observed']>=100000000:
                    state['status']='PAUSED_PROOF_GUARD';stop=True
                elif state['seconds']>=maximum_seconds:
                    state['status']='PAUSED_WALL_BUDGET';stop=True
                elif shutil.disk_usage(work).free<1000000000:
                    state['status']='PAUSED_STORAGE_GUARD';stop=True
                if stop or state['batches']==1 or time.monotonic()-last_snapshot>=60:
                    state.update(capture());last_saved_batch=state['batches']
                    last_snapshot=time.monotonic()
                    state['checkpoints'].append({k:state[k] for k in ['batches','stats','seconds','proof_raw_bytes','proof_raw_sha256']})
                    atomic(work/'state.json',state)
                    print(json.dumps({k:state[k] for k in ['status','batches','stats','seconds','proof_raw_bytes']}),flush=True)
                if stop or time.monotonic()-last_publish>=300:
                    if last_saved_batch!=state['batches']:
                        state.update(capture());last_saved_batch=state['batches']
                        atomic(work/'state.json',state)
                    publish();last_publish=time.monotonic()
        except BaseException as error:
            state['status']='INTERRUPTED_OR_FAILED';state['error']=repr(error)
            raise
        finally:
            state.update(capture());last_saved_batch=state['batches']
            if stop and state['status']=='RUNNING':state['status']='PAUSED_BY_SIGNAL'
            state['native_process_state']='ENDING_AFTER_SAVED_CHECKPOINT'
            atomic(work/'state.json',state)
            publish()
    state['native_process_state']='EXITED';atomic(work/'state.json',state)
if __name__=='__main__':main()
