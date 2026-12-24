"""Conflict-budget replay of the exact undecided counter-swap CNF.

This wrapper only replaces the solver policy. The arithmetic generator and
candidate predicate are unchanged; the complete formula hash is compared with
the earlier Glucose run when its configuration matches.
"""
import argparse,json,resource,time
from pathlib import Path
import swap_renewal
from pairword_cnf import Circuit


class BudgetCircuit(Circuit):
    conflict_limit=200000

    def solve(self,seconds):
        self.solver.conf_budget(self.conflict_limit)
        start=time.monotonic()
        status=self.solver.solve_limited()
        out={'status':'sat' if status is True else 'unsat' if status is False else 'unknown',
             'solver_seconds':time.monotonic()-start,'timeout_seconds':None,
             'conflict_budget':self.conflict_limit,'variables':self.nvars,
             'clauses':self.clauses,'formula_sha256':self.digest.hexdigest(),
             'max_rss_kib':resource.getrusage(resource.RUSAGE_SELF).ru_maxrss,
             'solver':self.solver_name,'solver_stats':self.solver.accum_stats()}
        if status is None:out['reason']='conflict budget exhausted'
        if status:out['_model']={abs(x):x>0 for x in self.solver.get_model()}
        return out


if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--conflicts',type=int,default=200000)
    ap.add_argument('--outer',type=int,default=8);ap.add_argument('--grid',default='4,4:4,5:5,4')
    ap.add_argument('--ports',choices=['selected','free'],default='selected')
    ap.add_argument('--output',default='swap_cadical_result.json')
    ar=ap.parse_args()
    BudgetCircuit.conflict_limit=ar.conflicts
    swap_renewal.Circuit=BudgetCircuit
    grid=tuple(tuple(map(int,x.split(','))) for x in ar.grid.split(':'))
    out=swap_renewal.run(outer=ar.outer,grid=grid,ports=ar.ports,solver='cadical195')
    reference=Path('swap_selected_4_5.json')
    if reference.exists():
        old=json.loads(reference.read_text())
        if out['configuration']==old['configuration']:
            out['same_formula_as_glucose_run']=(out['formula_sha256']==old['formula_sha256'])
            assert out['same_formula_as_glucose_run']
    Path(ar.output).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k!='verified_grid_paths'}),flush=True)
