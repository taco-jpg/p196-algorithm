"""Validate saved additions by existing Glucose4 Boolean propagation only.

Deletion records are ignored. Every retained addition is checked before insertion
against the original CNF plus earlier accepted additions. No solve is called.
The output is an explicitly augmented base, not serialized native state.
"""
from pathlib import Path
import gzip, hashlib, json, os, resource, sys, time
sys.path.insert(0, '/workspace/scratch/3543b220ba5b/runtime_python')
import pysat, pysolvers
import pysat.solvers as wrappers
from pysat.solvers import Glucose4
HERE = Path(__file__).resolve().parent
BASE_SHA = '0c0bd25b053d6a1c235525b49f2e7aaf4c1a1f2df73e5fafbc9307c9304b05ad'
PROOF_SHA = 'a4331c77cc15df5098471be260dbb5ef0f4fba013cf3ed64cd3029e837225a30'
RAW_SHA = 'cbcfd8fa4014eca4aace38c93efdf4559713069509858613c13330a6e92415d6'
def digest(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        while b:=f.read(1048576): h.update(b)
    return h.hexdigest()
def atomic(p, value):
    tmp=p.with_suffix(p.suffix+'.tmp')
    tmp.write_text(json.dumps(value,indent=2)+'\n'); tmp.replace(p)
def parse(line, nv):
    row=list(map(int,line.split()))
    assert row and row[-1]==0 and all(0<abs(x)<=nv for x in row[:-1])
    return row[:-1]
def main():
    resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,4*1024**3))
    base=HERE/'remaining.cnf'; proof=HERE/'native-checkpoint.drup.gz'
    assert digest(base)==BASE_SHA and digest(proof)==PROOF_SHA
    controls=json.loads((HERE/'recovery-api-controls.json').read_text())
    assert controls['status']=='PASS'
    assert controls['source_sha256']==digest(HERE/'recovery-api-controls.py')
    assert controls['wrapper_sha256']==digest(wrappers.__file__)
    assert controls['backend_sha256']==digest(pysolvers.__file__)
    out=HERE/'recovered-rup-additions.cnf'; rec=HERE/'rup-recovery.json'
    assert not out.exists() and not rec.exists(), 'Existing recovery requires inspection, not overwrite.'
    state={'status':'LOADING','base_sha256':BASE_SHA,'proof_gzip_sha256':PROOF_SHA,
        'source_sha256':digest(__file__),'controls_sha256':digest(HERE/'recovery-api-controls.json'),
        'python_sat_version':pysat.__version__,'lines':0,'additions':0,'deletions_ignored':0,
        'solve_calls':0,'proof_status':'Computational RUP replay; no Lean theorem.',
        'native_state_serialized':False,'base_clauses':0,'max_variable':306606}
    atomic(rec,state); start=time.monotonic(); nv=306606
    rawhash=hashlib.sha256(); rawbytes=0
    addhash=hashlib.sha256(); addbytes=0
    try:
        with Glucose4() as solver, out.open('xb') as saved:
            with base.open('rb') as inp:
                for line in inp:
                    if not line.strip() or line[:1]==b'c': continue
                    if line[:1]==b'p':
                        assert line.split()==[b'p',b'cnf',b'306606',b'1181020']; continue
                    assert solver.add_clause(parse(line,nv),no_return=False) is True
                    state['base_clauses']+=1
            assert state['base_clauses']==1181020 and solver.nof_vars()==nv
            state['status']='RUP_REPLAY'; atomic(rec,state)
            with gzip.open(proof,'rb') as inp:
                for line in inp:
                    attempted_line=state['lines']+1
                    if line.startswith(b'd '):
                        parse(line[2:],nv); state['deletions_ignored']+=1
                    else:
                        row=parse(line,nv)
                        status,_props=solver.propagate(assumptions=[-x for x in row],phase_saving=0)
                        if status is not False:
                            state['failure_line']=attempted_line; state['failed_clause']=row
                            raise RuntimeError('Saved addition failed RUP; no recovery search is permitted.')
                        assert solver.add_clause(row,no_return=False) is True, 'Unexpected root contradiction'
                        encoded=(' '.join(map(str,row))+' 0\n').encode()
                        saved.write(encoded); addhash.update(encoded); addbytes+=len(encoded)
                        state['additions']+=1
                    state['lines']=attempted_line
                    rawhash.update(line); rawbytes+=len(line)
                    if state['lines']%10000==0:
                        saved.flush(); os.fsync(saved.fileno())
                        state['last_checkpoint']={'lines':state['lines'],
                            'additions':state['additions'],'deletions_ignored':state['deletions_ignored'],
                            'accepted_raw_prefix_bytes':rawbytes,'accepted_raw_prefix_sha256':rawhash.hexdigest(),
                            'additions_prefix_bytes':addbytes,'additions_prefix_sha256':addhash.hexdigest()}
                        state['seconds']=time.monotonic()-start
                        state['peak_rss_kib']=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
                        atomic(rec,state)
                        print(json.dumps({k:state[k] for k in ['status','lines','additions','deletions_ignored','seconds','peak_rss_kib']}),flush=True)
            saved.flush(); os.fsync(saved.fileno())
            assert state['lines']==424739 and rawbytes==50964625 and rawhash.hexdigest()==RAW_SHA
            state['last_checkpoint']={'lines':state['lines'],
                'additions':state['additions'],'deletions_ignored':state['deletions_ignored'],
                'accepted_raw_prefix_bytes':rawbytes,'accepted_raw_prefix_sha256':rawhash.hexdigest(),
                'additions_prefix_bytes':addbytes,'additions_prefix_sha256':addhash.hexdigest()}
            assert solver.accum_stats()['decisions']==0
            state['stats']=solver.accum_stats()
        state['status']='RUP_PREFIX_VALIDATED'; state['seconds']=time.monotonic()-start
        state['additions_sha256']=digest(out); state['additions_bytes']=out.stat().st_size
        assert state['additions_sha256']==addhash.hexdigest() and state['additions_bytes']==addbytes
        state['proof_raw_sha256']=rawhash.hexdigest(); state['proof_raw_bytes']=rawbytes
        state['root_contradiction']=False
        atomic(rec,state); print(json.dumps(state),flush=True)
    except BaseException as error:
        state['status']='RECOVERY_FAILED'; state['error']=repr(error)
        state['seconds']=time.monotonic()-start; atomic(rec,state)
        raise
if __name__=='__main__': main()
