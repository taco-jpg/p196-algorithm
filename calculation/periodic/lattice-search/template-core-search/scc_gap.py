
# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys
sys.path.insert(0,str(_p196_migration_root / 'calculation/periodic/lattice-search/template-core-search'))
_p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/periodic/lattice-search/template-dynamics')); from gt import *
from scc_to_tmpl import *
recs=parse(sys.argv[1]); ri=int(sys.argv[2]); periods=int(sys.argv[3])
rec=recs[ri]; p=rec['p']
cur=templates(rec,core=())[0]; tot=0; hist=[]
for t in range(p*periods):
    cur,gm,info=step(cur)
    tot+=gm[0][2]
    if (t+1)%p==0: hist.append(tot)
print('cumulative gap change after each period:',hist)
