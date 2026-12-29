"""Verify the preserved model implications and state inequalities by ordinary arithmetic."""
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'power-refinement'))
from audit_models import first_pal, fold, ordinary, run, step

def audit(model_dir):
    orbit = [196]
    for _ in range(125):
        orbit.append(step(orbit[-1]))
    trials = set()
    count = 0
    inequalities = set()
    for path in sorted(Path(model_dir).glob('sparse*/*.json')):
        data = json.loads(path.read_text())
        table, finals = data['transition'],data['terminal']
        k = int(path.parent.name.removeprefix('sparse'))
        assert len(table)==len(finals)==k
        assert all(len(row)==19 and all(type(x)==int and 0<=x<k for x in row) for row in table)
        assert all(len(row)==11 and all(type(x)==bool for x in row) for row in finals)
        sig = tuple(map(tuple,table))
        assert sig not in trials
        trials.add(sig)
        def accept(w):
            a,b = run(table,w)
            return finals[a][b]
        assert all(accept(fold(n)) for n in orbit[:64])
        failures = data['counterexamples']
        assert len(failures)==36
        for w,v in failures:
            assert fold(step(ordinary(w)))==v and accept(w) and not accept(v)
        details = path.with_suffix('.cuts').read_text().splitlines()
        assert details
        for line in details:
            t,d,w = line.split()
            t,d = int(t),int(d)
            assert 0<=t<=125 and 0<=d<=96
            u = fold(orbit[t])
            assert run(table,u)==run(table,w)
            first_pal(ordinary(w),d)
            p,q = u[:-1],w[:-1]
            while p and q and p[-1]==q[-1]:
                p,q = p[:-1],q[:-1]
            assert p!=q
            inequalities.add(tuple(sorted((p,q))))
            count += 1
    assert len(trials)==14
    print(f'PASS: {len(trials)} distinct trial tables, {36*len(trials)} failed implications, '
          f'{count} checked cuts, {len(inequalities)} distinct across the runs.')

if __name__=='__main__':
    audit(sys.argv[1])
