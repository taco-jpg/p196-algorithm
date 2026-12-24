"""Composition and loader controls. Native controls call no SAT search."""
from pathlib import Path
import argparse,ast,gzip,hashlib,json,os,tempfile
import epoch_inputs as epoch

def sha(data): return hashlib.sha256(data).hexdigest()
def main():
    p=argparse.ArgumentParser()
    p.add_argument('--runner-ref',type=Path,default=Path(__file__).with_name('run-recovered.py'))
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--pure-only',action='store_true')
    a=p.parse_args();raw=a.runner_ref.read_bytes()
    assert sha(raw)=='104cad2fa53d7b6297c201d9c076e66d8cbe192b2e659f0d8d1439e9fc9ceb7d'
    tree=ast.parse(raw)
    selected=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in {'digest','parse','compose_base'}]
    assert len(selected)==3
    ns={'Path':Path,'gzip':gzip,'hashlib':hashlib,'os':os}
    exec(compile(ast.Module(body=selected,type_ignores=[]),'unchanged_runner_functions','exec'),ns)
    parse=ns['parse'];checks=0
    with tempfile.TemporaryDirectory(prefix='epoch-input-controls-') as tmp:
        d=Path(tmp);rup=d/'rup.cnf';cut=d/'necessary.cnf';combined=d/'recovered-rup-additions.cnf'
        rb=b'1 2 0\n'; cb=b'p cnf 3 2\n-3 0\n-2 0\n'
        rup.write_bytes(rb);cut.write_bytes(cb)
        rec=epoch.stage_additions(rup,sha(rb),1,cut,sha(cb),2,combined,3,parse)
        assert combined.read_bytes()==b'1 2 0\n-3 0\n-2 0\n'
        assert rup.read_bytes()==rb and cut.read_bytes()==cb
        assert rec['checked_rup_additions']==1 and rec['separate_necessary_clauses']==2
        checks+=3
        (d/'remaining.cnf').write_bytes(b'p cnf 3 2\n1 0\n2 3 0\n')
        ns['HERE']=d
        out,rawsha,count,size,gzsha=ns['compose_base']({'additions':3},{'variables':3,'clauses':2})
        expected=b'p cnf 3 5\n1 0\n2 3 0\n1 2 0\n-3 0\n-2 0\n'
        assert gzip.decompress(out.read_bytes())==expected
        assert rawsha==sha(expected) and count==5 and size==len(expected)
        assert gzsha==sha(out.read_bytes());checks+=3
        for label,changed,cut_count,variables,rup_hash in [
            ('wrong_hash',cb,2,3,'0'*64),
            ('wrong_count',cb,3,3,sha(rb)),
            ('wrong_variables',cb,2,4,sha(rb)),
            ('out_of_range',b'p cnf 3 1\n4 0\n',1,3,sha(rb)),
            ('missing_terminator',b'p cnf 3 1\n1 2\n',1,3,sha(rb)),
            ('missing_newline',b'p cnf 3 1\n1 0',1,3,sha(rb)),
            ('duplicate_header',b'p cnf 3 1\np cnf 3 1\n1 0\n',1,3,sha(rb))]:
            cut.write_bytes(changed); target=d/('bad-'+label)
            try: epoch.stage_additions(rup,rup_hash,1,cut,sha(changed),cut_count,target,variables,parse)
            except AssertionError: pass
            else: raise AssertionError('Accepted malformed component '+label)
            assert not target.exists();checks+=1
        cut.write_bytes(cb)
        try: epoch.stage_additions(rup,sha(rb),1,cut,sha(cb),2,combined,3,parse)
        except AssertionError: pass
        else: raise AssertionError('Overwrote existing component')
        checks+=1
        class FakeSolver:
            def __init__(self,answers,nv=3): self.answers=iter(answers);self.nv=nv;self.calls=[]
            def add_clause(self,c,no_return=True):
                assert no_return is False;self.calls.append(c);return next(self.answers)
            def nof_vars(self): return self.nv
            def solve(self,*args,**kwargs): raise AssertionError('Forbidden search call')
            solve_limited=solve
            propagate=solve
        def gz(name,data):
            path=d/name;path.write_bytes(gzip.compress(data,mtime=0));return path
        normal=b'p cnf 3 2\n1 0\n2 -3 0\n'
        conflict=b'p cnf 3 3\n1 0\n-1 0\n3 0\n'
        f=FakeSolver([True,True]);result=epoch.load_base(f,gz('normal.gz',normal),2,3,parse)
        assert result['status']=='LOADED' and len(f.calls)==2;checks+=1
        f=FakeSolver([True,False],1);result=epoch.load_base(f,gz('conflict.gz',conflict),3,3,parse)
        assert result['root_conflict'] and result['first_root_conflict_clause']==2
        assert result['root_conflict_line_sha256']==sha(b'-1 0\n')
        assert result['root_conflict_literals']==[-1]
        assert result['parsed_clause_records']==3 and result['submitted_clause_records']==2
        assert len(f.calls)==2 and result['solve_calls']==0;checks+=4
        for name,data,count in [
            ('bad_after_conflict',b'p cnf 3 3\n1 0\n-1 0\n4 0\n',3),
            ('bad_header_count',b'p cnf 3 4\n1 0\n-1 0\n3 0\n',3),
            ('bad_body_count',b'p cnf 3 4\n1 0\n-1 0\n3 0\n',4),
            ('second_header',b'p cnf 3 3\n1 0\n-1 0\np cnf 3 3\n3 0\n',3)]:
            try: epoch.load_base(FakeSolver([True,False],1),gz(name+'.gz',data),count,3,parse)
            except AssertionError: pass
            else: raise AssertionError('Accepted malformed full input '+name)
            checks+=1
        native=[]
        if not a.pure_only:
            import pysat
            from pysat.solvers import Glucose4
            assert pysat.__version__=='1.9.dev27'
            cases=[('normal',normal,2,None),
                ('root_units',conflict,3,2),
                ('root_binary',b'p cnf 3 4\n1 0\n-1 2 0\n-2 0\n3 0\n',4,3)]
            for name,data,count,first in cases:
                with Glucose4(with_proof=True) as solver:
                    r=epoch.load_base(solver,gz('native-'+name+'.gz',data),count,3,parse)
                    assert r['first_root_conflict_clause']==first
                    assert solver.accum_stats()['decisions']==0
                    proof=solver.get_proof()
                    native.append({'case':name,'receipt':r,'stats':solver.accum_stats(),
                        'actual_native_proof_records':len(proof),'solve_calls':0})
        report={'status':'PURE_CONTROLS_PASSED' if a.pure_only else 'ALL_CONTROLS_PASSED',
            'pure_checks':checks,'native_backend_controls':'NOT_RUN' if a.pure_only else 'PASSED',
            'native':native,'solve_calls':0,'p196_model_loaded':False,
            'adapter_sha256':epoch.sha256(Path(epoch.__file__)),
            'runner_sha256':sha(raw),'control_sha256':epoch.sha256(Path(__file__)),
            'combined_fixture_sha256':rawsha,
            'scope':'Byte composition and complete-input loader behavior only; no P196 verdict.'}
        a.output.write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(report))
if __name__=='__main__':main()
