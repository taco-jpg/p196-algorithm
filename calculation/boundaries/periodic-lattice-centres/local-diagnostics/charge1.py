
# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys
sys.path.insert(0,str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/local-diagnostics'))
_p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/window-model')); from lib7 import *
recs=parse_scc(str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/data/p8_scc.txt'))
for ri,rec in enumerate(recs):
    L=Lattice(rec)
    lam=[sum(L.Wt[t]) for t in range(L.p)]
    bs=[sum(L.Bt[t]) for t in range(L.p)]
    print('rec',ri,'m',L.m,'S',L.S,'Lambda_t',lam,'mod3',[x%3 for x in lam],'mod9',[x%9 for x in lam],'sumB',bs)
