
# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys, time
sys.path.insert(0,str(_p196_migration_root / 'calculation/periodic/lattice-search/template-core-search'))
_p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/periodic/lattice-search/template-dynamics')); from gt import *
from scc_to_tmpl import *
recs=parse(sys.argv[1]); ri=int(sys.argv[2]); steps=int(sys.argv[3])
rec=recs[ri]
T=templates(rec,core=())[0]
cur=T; seen={}
t0=time.time()
for t in range(steps):
    key=cur
    if key in seen:
        print('CYCLE: template at step',t,'equals step',seen[key]); break
    seen[key]=t
    cur,gm,info=step(cur)
    if t%rec['p']==rec['p']-1:
        print(t+1,'|B|',len(cur.Hs[0][1]) if cur.Hs[0][0]=='L' else 0,'core',len(cur.core),'lit',cur.lit_size(),'items',[(it[0],len(it[1])) for it in cur.Hs],flush=True)
    if time.time()-t0>15: print('time cut'); break
