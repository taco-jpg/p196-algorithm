
# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys
sys.path.insert(0, str(_p196_migration_root / 'calculation/periodic/lattice-search/symbolic-cones'))
from symfwd import loops_of
b = 10
done = set()
for fn in sys.argv[2:]:
    for ln in open(fn):
        if ln.startswith('TARGET') and (' CLOSED ' in ln):
            f = dict(x.split('=') for x in ln.split() if '=' in x)
            done.add((f['g'], int(f['loop0']), int(f['ph'])))
def partner(lp, ph, ell):
    # CS maps u -> 18-u : doubling loop phase ph -> ph+3 ; {6,12}: ph -> ph+1
    return (ph + ell // 2) % ell
for w in open(sys.argv[1]).read().split():
    p = len(w)
    for lp in loops_of(b):
        ell = len(lp)
        if p % ell or ell == 1: continue
        for ph in range(ell // 2):
            q = partner(lp, ph, ell)
            if (w, lp[0], ph) in done and (w, lp[0], q) in done: continue
            print(w, lp[0], ph)
