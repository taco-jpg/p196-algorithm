
# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys
sys.path.insert(0,str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/window-model'))
from lib7 import *
recs=parse_scc(str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/data/p8_scc.txt'))
ri=int(sys.argv[1]); n0=int(sys.argv[2]); steps=int(sys.argv[3])
L=Lattice(recs[ri])
h=(n0+1)//2
P=[L.cell(0,x) for x in range(h)]
P=P+P[:n0//2][::-1]
for t in range(steps):
    P,gam=pairword_step(P)
n=len(P); h=(n+1)//2
lat=[L.cell(steps,x) for x in range(h)]
w=min(x for x in range(h) if P[x]!=lat[x])
print('n',n,'h',h,'wall',w,'core cells (lower half):',h-w)
print(' '.join(f'{v:2d}' for v in P[w-4:h]))
print(' '.join(f'{v:2d}' for v in lat[w-4:h]))
