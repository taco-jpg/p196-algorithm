"""Exact-backend propagation controls; no search or P196 replay."""
from pathlib import Path
import hashlib, itertools, json, sys
sys.path.insert(0, '/workspace/scratch/3543b220ba5b/runtime_python')
import pysat, pysolvers
import pysat.solvers as wrappers
from pysat.solvers import Glucose4
HERE = Path(__file__).resolve().parent
def digest(path): return hashlib.sha256(Path(path).read_bytes()).hexdigest()
def implies(formula, row):
    return all(any(bits[abs(x)-1] == (x>0) for x in row)
        for bits in itertools.product((False,True),repeat=3)
        if all(any(bits[abs(x)-1] == (x>0) for x in c) for c in formula))
def main():
    checked = accepted = rejected = 0
    formulas = [[[1,2],[-1,3],[-2,3]], [[1,2],[-1,2],[3,-3]],
        [[1],[-1,2],[-2,3]], [[1,2,3],[-1,-2],[-2,-3]],
        [[1,-1],[2,-2],[3,-3]]]
    clauses = [[(i+1)*s for i,s in enumerate(signs) if s]
        for signs in itertools.product((0,-1,1),repeat=3)]
    for formula in formulas:
        with Glucose4(bootstrap_with=formula) as solver:
            for row in clauses + list(reversed(clauses)):
                status, _ = solver.propagate(assumptions=[-x for x in row],phase_saving=0)
                assert type(status) is bool
                if not status:
                    assert implies(formula,row), (formula,row,'false RUP acceptance')
                    accepted += 1
                else: rejected += 1
                checked += 1
                assert solver.propagate(assumptions=[],phase_saving=0)[0] is True
            assert solver.accum_stats()['decisions'] == 0
    with Glucose4(bootstrap_with=[[1,2],[-1,3],[-2,3]]) as solver:
        assert solver.propagate(assumptions=[-3],phase_saving=0)[0] is False
        assert solver.propagate(assumptions=[-1],phase_saving=0)[0] is True
        assert solver.propagate(assumptions=[1],phase_saving=0)[0] is True
        assert solver.add_clause([3],no_return=False) is True
        assert solver.propagate(assumptions=[-3],phase_saving=0)[0] is False
        assert solver.propagate(assumptions=[-1],phase_saving=0)[0] is True
    with Glucose4(bootstrap_with=[[1,2],[-1,2]]) as solver:
        assert solver.propagate(assumptions=[-2],phase_saving=0)[0] is False
        assert solver.propagate(assumptions=[2],phase_saving=0)[0] is True
    with Glucose4() as solver:
        assert solver.add_clause([1],no_return=False) is True
        assert solver.add_clause([-1],no_return=False) is False
        assert solver.propagate(assumptions=[],phase_saving=0)[0] is False
    receipt = {'status':'PASS','scope':'API controls only; no P196 proof replay or query',
        'source_sha256':digest(__file__),'python_sat_version':pysat.__version__,
        'wrapper_sha256':digest(wrappers.__file__),'backend_sha256':digest(pysolvers.__file__),
        'propagation_cases':checked,'rup_accepted':accepted,'rup_rejected':rejected,
        'sequential_rollback':True,'invalid_clause_rejected':True,
        'binary_conflict_boolean':True,'immediate_root_conflict':True,
        'solve_calls':0,'status_only_not_props':True}
    (HERE/'recovery-api-controls.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__ == '__main__': main()
