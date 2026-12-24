"""In-memory emitter controls; no synthetic Lean candidate is written."""
from pathlib import Path
import argparse,contextlib,copy,hashlib,io,json,sys
def digest(x): return hashlib.sha256(x).hexdigest()
def run(source,candidate,blocks=False,existing=False):
    files={'candidate.json':json.dumps(candidate).encode(),'emitter.py':source.encode()}
    dirs={'out'} if existing else set()
    writes=[]
    class MemPath:
        def __init__(self,v): self.v=str(v)
        def __str__(self): return self.v
        def __truediv__(self,v): return MemPath(self.v+'/'+str(v))
        def read_bytes(self):
            x=files[self.v]
            return x.encode() if isinstance(x,str) else x
        def exists(self): return self.v in files or self.v in dirs
        def mkdir(self,parents=False):
            assert self.v not in dirs
            dirs.add(self.v)
        def write_text(self,x):
            files[self.v]=x
            writes.append(self.v)
    ns={'__name__':'control','__file__':'emitter.py'}
    exec(compile(source,'emitter.py','exec'),ns)
    ns['Path']=MemPath
    argv=sys.argv
    sys.argv=['emitter.py','candidate.json','out']+(['--block-certificates'] if blocks else [])
    err=None
    try:
        with contextlib.redirect_stdout(io.StringIO()),contextlib.redirect_stderr(io.StringIO()):
            ns['main']()
    except (AssertionError,SystemExit) as e: err=type(e).__name__
    finally: sys.argv=argv
    return files,writes,err
def main():
    p=argparse.ArgumentParser()
    for a in ['reference','candidate','output']: p.add_argument('--'+a,type=Path,required=True)
    a=p.parse_args()
    old=a.reference.read_text(); new=a.candidate.read_text()
    compile(old,str(a.reference),'exec'); compile(new,str(a.candidate),'exec')
    # Rendering fixture only: never submitted to Lean or asserted to be a cap.
    f={'status':'SAT','base':10,'period':240,'width':23,'clock':[1,0],
       'mask':[1,0,0,0],'right_word':[8],'initial_scalar_length':2,
       'junction':[[(17*t+3*i)%19 for i in range(23)] for t in range(240)]}
    of,_,oe=run(old,f); nf,_,ne=run(new,f); bf,_,be=run(new,f,True)
    assert oe is None and ne is None and be is None
    for n in ['Candidate4363.lean','ExportSeed.lean.txt']: assert of['out/'+n]==nf['out/'+n]
    assert json.loads(nf['out/candidate-source.json'])['acceptance_mode']=='MONOLITHIC'
    r=json.loads(bf['out/candidate-source.json'])
    modules=['Candidate4363Rows']+[f'Candidate4363Block{b:02d}' for b in range(12)]+['Candidate4363']
    assert r['compile_order']==modules and len(r['lean_sources'])==14
    assert r['status']=='EMITTED_PENDING_COMPILATION_AND_OFFICIAL_REPLAY'
    for n,h in r['lean_sources'].items(): assert digest(bf['out/'+n].encode())==h
    covered=[]
    for b in range(12):
        s=bf[f'out/Candidate4363Block{b:02d}.lean']
        assert f'edgeBlockB 23 rows {20*b} 20 = true' in s
        assert 'decide +kernel' in s and 'import Candidate4363Rows' in s
        covered.extend(range(20*b,20*b+20))
    assert covered==list(range(240))
    final=bf['out/Candidate4363.lean']
    assert 'capsB_of_twenty_edge_blocks 23 rows rows_length' in final
    assert 'Assembly.caps_lychrel_min_reserve 23 rows accepted' in final
    assert final.count('simpa only [h')==12
    bad=[]
    for k,v in [('status','UNKNOWN'),('base',11),('period',239),('width',22),
                ('clock',[0,1]),('mask',[0,1,0,0]),('right_word',[16]),('initial_scalar_length',1)]:
        x=copy.deepcopy(f); x[k]=v; bad.append(x)
    x=copy.deepcopy(f); x['junction'].pop(); bad.append(x)
    x=copy.deepcopy(f); x['junction'][10].pop(); bad.append(x)
    for v in [-1,19,1.0,True]:
        x=copy.deepcopy(f); x['junction'][10][12]=v; bad.append(x)
    for mode in [False,True]:
        for x in bad:
            _,w,e=run(new,x,mode)
            assert e=='AssertionError' and not w
        _,w,e=run(new,f,mode,existing=True)
        assert e=='AssertionError' and not w
    # Exact generated selector under explicit premises, no cap/existence claim.
    dispatch=final[final.index('  intro b\n'):final.index('\n\n/-- Direct application')]
    premises='\n'.join(f'    (edge_block_{b:02d} : P {20*b})' for b in range(12))
    lean='''import Std
namespace W20CandidateEmissionControl
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
theorem exact_generated_dispatch (P : Nat → Prop)
'''+premises+''' :
    ∀ b : Fin 12, P (20*b.val) := by
'''+dispatch+'''
#print axioms exact_generated_dispatch
end W20CandidateEmissionControl
'''
    a.output.mkdir(parents=True,exist_ok=True)
    (a.output/'DispatchControl.lean').write_text(lean)
    report={'status':'PASSED_RENDERING_AND_REJECTION_CONTROLS',
      'reference_emitter_sha256':digest(old.encode()),'candidate_emitter_sha256':digest(new.encode()),
      'control_source_sha256':digest(Path(__file__).read_bytes()),
      'default_lean_and_seed_export_byte_identical':True,
      'blocks':12,'edges_per_block':20,'total_edges':240,'source_hashes_checked':14,
      'rejected_cases':2*(len(bad)+1),'synthetic_lean_sources_written_to_disk':0,
      'synthetic_fixture_is_solver_candidate':False,'solver_calls':0,'cap_or_lychrel_claim':False,
      'dispatch_control_sha256':digest(lean.encode()),'dispatch_compile_and_official_replay':'PENDING'}
    (a.output/'controls.json').write_text(json.dumps(report,indent=2)+'\n')
    print(json.dumps(report))
if __name__=='__main__': main()
