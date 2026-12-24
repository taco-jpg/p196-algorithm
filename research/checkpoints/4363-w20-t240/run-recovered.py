"""Continue the preserved region from RUP-validated learned additions.

The native proof is relative to decoded recovered-base.cnf.gz. No native heuristic/trail
serialization and no concatenation of the deleted old DRUP trace is claimed.
Snapshots stream bounded chunks instead of materializing get_proof().
"""
from pathlib import Path
import gzip, hashlib, json, os, resource, shutil, signal, threading, time
from cdcl_encoding import HERE, W20Encoding, load_model
import pysolvers
from pysat.solvers import Glucose4

def digest(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        while b:=f.read(1048576): h.update(b)
    return h.hexdigest()
def atomic(p,value):
    tmp=p.with_suffix(p.suffix+'.tmp')
    tmp.write_text(json.dumps(value,indent=2)+'\n');tmp.replace(p)
def snapshot(solver,batch):
    pysolvers.flushpr(solver.prfp)
    solver.prfile.seek(0)
    target=HERE/('recovered-proof-batch%05d.drup.gz'%batch)
    assert not target.exists()
    tmp=target.with_suffix('.tmp'); h=hashlib.sha256(); size=lines=0
    with tmp.open('xb') as raw:
        with gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as zipped:
            while b:=solver.prfile.read(1048576):
                h.update(b);size+=len(b);lines+=b.count(b'\n');zipped.write(b)
        raw.flush();os.fsync(raw.fileno())
    tmp.replace(target)
    return {'proof_path':target.name,'proof_raw_bytes':size,'proof_lines':lines,
        'proof_raw_sha256':h.hexdigest(),'proof_gzip_sha256':digest(target),
        'proof_gzip_bytes':target.stat().st_size}
def parse(line,nv):
    row=list(map(int,line.split()))
    assert row and row[-1]==0 and all(0<abs(v)<=nv for v in row[:-1])
    return row[:-1]
def compose_base(recovery,encoding):
    target=HERE/'recovered-base.cnf.gz';assert not target.exists()
    count=0; h=hashlib.sha256(); size=0
    with target.open('xb') as raw:
        with gzip.GzipFile(filename='',fileobj=raw,mode='wb',mtime=0) as out:
            header=('p cnf %d %d\n'%(encoding['variables'],encoding['clauses']+recovery['additions'])).encode()
            out.write(header);h.update(header);size+=len(header)
            for name in ['remaining.cnf','recovered-rup-additions.cnf']:
                with (HERE/name).open('rb') as src:
                    for line in src:
                        if not line.strip() or line[:1] in (b'c',b'p'):continue
                        parse(line,encoding['variables']);out.write(line);h.update(line)
                        size+=len(line);count+=1
        raw.flush();os.fsync(raw.fileno())
    assert count==encoding['clauses']+recovery['additions']
    return target,h.hexdigest(),count,size,digest(target)
def main():
    resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
    rec=HERE/'recovered-search.json'
    assert not rec.exists(),'Existing continuation requires explicit recovery, not overwrite.'
    recovery=json.loads((HERE/'rup-recovery.json').read_text())
    encoding=json.loads((HERE/'encoding-receipt.json').read_text())
    assert recovery['status']=='RUP_PREFIX_VALIDATED' and recovery['solve_calls']==0
    assert recovery['source_sha256']==digest(HERE/'recover-rup.py')
    assert recovery['base_sha256']==encoding['cnf_sha256']==digest(HERE/'remaining.cnf')
    assert recovery['additions_sha256']==digest(HERE/'recovered-rup-additions.cnf')
    assert digest(HERE/'cdcl-model.json')==encoding['model_sha256']
    assert digest(HERE/'sat-mapping.json')==encoding['mapping_sha256']
    model=load_model();mapping=json.loads((HERE/'sat-mapping.json').read_text())
    decoder=object.__new__(W20Encoding);decoder.model=model;decoder.bits=mapping['bits']
    base,basehash,clausecount,basebytes,basegziphash=compose_base(recovery,encoding)
    state={'status':'LOADING','generation':1,'solver':'Glucose4','query':'same W23/T240 remaining region',
        'original_cnf_sha256':encoding['cnf_sha256'],'augmented_cnf_sha256':basehash,
        'augmented_cnf_path':base.name,'augmented_clauses':clausecount,
        'augmented_cnf_raw_bytes':basebytes,'augmented_cnf_gzip_sha256':basegziphash,
        'recovery_receipt_sha256':digest(HERE/'rup-recovery.json'),
        'source_sha256':digest(__file__),'native_state_serialized':False,
        'proof_status':'Untrusted new prefix relative to explicit augmented CNF; no Lean verdict.',
        'ancestor_batch':12,'ancestor_stats':json.loads((HERE/'native-checkpoint.json').read_text())['stats'],
        'batches':0,'checkpoints':[],'retained_proof_paths':[]}
    atomic(rec,state);start=time.monotonic();stop=False
    with Glucose4(with_proof=True) as solver:
        def stopping(_signum,_frame):
            nonlocal stop
            stop=True;solver.interrupt()
        signal.signal(signal.SIGINT,stopping);signal.signal(signal.SIGTERM,stopping)
        count=0
        with gzip.open(base,'rb') as inp:
            for line in inp:
                if line[:1] in (b'c',b'p') or not line.strip():continue
                assert solver.add_clause(parse(line,encoding['variables']),no_return=False) is True
                count+=1
        assert count==clausecount and solver.nof_vars()==encoding['variables']
        state['status']='RUNNING';state['load_seconds']=time.monotonic()-start;atomic(rec,state)
        print(json.dumps({'status':'LOADED_VALIDATED_BASE','clauses':count,'seconds':state['load_seconds']}),flush=True)
        while not stop:
            solver.conf_budget(20000)
            timer=threading.Timer(30,solver.interrupt);timer.daemon=True;timer.start()
            tick=time.monotonic()
            try: result=solver.solve_limited(expect_interrupt=True)
            finally: timer.cancel()
            solver.clear_interrupt()
            state['batches']+=1;state['stats']=solver.accum_stats()
            state['seconds']=time.monotonic()-start;state['last_batch_seconds']=time.monotonic()-tick
            state['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
            if result is True:
                assignment=solver.get_model()
                atomic(HERE/'recovered-sat.raw.json',{'status':'SAT','assignment':assignment,'validation':'PENDING','base':basehash})
                try:
                    values=decoder.decode(assignment)
                    assert all(not all(values[v]==x for v,x in prefix) for prefix in model.blockers)
                    fixture=json.loads((HERE.parents[2]/'calculation/renewal_synthesis_20261221/resume_certificate/w20_scalar_fixture.json').read_text())
                    candidate={'status':'SAT','base':10,'period':240,'width':23,'clock':[1,0],'mask':[1,0,0,0],
                        'right_word':[8],'junction':[[values[v] for v in row] for row in model.X],
                        'left_word':fixture['left_rows'][0],'initial_scalar_length':2,
                        'all_original_finite_relations':'PASS','physical_and_lean':'PENDING'}
                    atomic(HERE/'recovered-candidate.json',candidate);state['status']='SAT_ORIGINAL_TABLES_PASS'
                except Exception as error:
                    state['status']='SAT_DECODE_FAILED';state['decode_error']=repr(error)
            elif result is False: state['status']='UNSAT_COMPUTATIONAL_ONLY'
            else: state['status']='PAUSED_BY_SIGNAL' if stop else 'RUNNING'
            state.update(snapshot(solver,state['batches']))
            state['retained_proof_paths'].append(state['proof_path'])
            old=state['retained_proof_paths'][:-2]
            state['retained_proof_paths']=state['retained_proof_paths'][-2:]
            if result is None and (state['proof_raw_bytes']>=100000000 or shutil.disk_usage(HERE).free<80000000):
                stop=True;state['status']='PAUSED_STORAGE_GUARD'
            state['checkpoints'].append({k:state[k] for k in ['batches','stats','seconds','proof_raw_bytes','proof_raw_sha256']})
            atomic(rec,state)
            for name in old: (HERE/name).unlink()
            print(json.dumps({k:state[k] for k in ['status','batches','stats','seconds','peak_rss_kib','proof_raw_bytes','proof_lines']}),flush=True)
            if result is not None:break
    if stop and state['status']=='RUNNING':state['status']='PAUSED_BY_SIGNAL'
    state['native_process_state']='EXITED_AFTER_SAVED_CHECKPOINT';atomic(rec,state)
if __name__=='__main__':main()
