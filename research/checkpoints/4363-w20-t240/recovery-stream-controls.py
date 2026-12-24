"""Check streaming snapshots on one two-variable toy, never the P196 input."""
import ast, gzip, hashlib, json, os, pathlib, sys, tempfile
sys.path.insert(0,'/workspace/scratch/3543b220ba5b/runtime_python')
import pysolvers
from pysat.solvers import Glucose4
HERE=pathlib.Path(__file__).resolve().parent
def main():
    source=HERE/'run-recovered.py'; tree=ast.parse(source.read_text())
    selected=[n for n in tree.body if isinstance(n,ast.FunctionDef) and n.name in ('digest','snapshot','parse','compose_base')]
    assert len(selected)==4
    ns={'Path':pathlib.Path,'hashlib':hashlib,'gzip':gzip,'os':os,'pysolvers':pysolvers}
    exec(compile(ast.Module(body=selected,type_ignores=[]),str(source),'exec'),ns)
    with tempfile.TemporaryDirectory(prefix='4363-proof-stream-control-') as tmp:
        ns['HERE']=pathlib.Path(tmp)
        with Glucose4(with_proof=True) as solver:
            for row in [[1,2],[-1,2],[1,-2]]:assert solver.add_clause(row,no_return=False)
            assert solver.solve() is True
            first=ns['snapshot'](solver,1)
            old=gzip.decompress((pathlib.Path(tmp)/first['proof_path']).read_bytes())
            lines=solver.get_proof() or []
            assert old==('\n'.join(lines)+('\n' if lines else '')).encode()
            assert solver.add_clause([-1,-2],no_return=False) is False
            assert solver.solve() is False
            second=ns['snapshot'](solver,2)
            new=gzip.decompress((pathlib.Path(tmp)/second['proof_path']).read_bytes())
            lines=solver.get_proof() or []
            expected=('\n'.join(lines)+('\n' if lines else '')).encode()
            assert new==expected and new.startswith(old) and len(new)>len(old)
        (pathlib.Path(tmp)/'remaining.cnf').write_bytes(b'p cnf 3 2\n1 -2 0\n3 0\n')
        (pathlib.Path(tmp)/'recovered-rup-additions.cnf').write_bytes(b'2 0\n')
        path,rawhash,count,size,gzhash=ns['compose_base']({'additions':1},{'variables':3,'clauses':2})
        expected=b'p cnf 3 3\n1 -2 0\n3 0\n2 0\n'
        assert gzip.decompress(path.read_bytes())==expected
        assert rawhash==hashlib.sha256(expected).hexdigest() and count==3 and size==len(expected)
        assert gzhash==hashlib.sha256(path.read_bytes()).hexdigest()
    receipt={'status':'PASS','scope':'two-variable toy snapshot contract; no P196 query',
        'source_sha256':hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        'runner_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'snapshots':[first,second],'matches_installed_get_proof':True,
        'append_after_stream_and_get_proof':True,'gzip_augmented_base_exact':True,
        'toy_solve_calls':2,'p196_solve_calls':0}
    (HERE/'recovery-stream-controls.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
