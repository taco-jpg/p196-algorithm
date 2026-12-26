#!/usr/bin/env python3
"""max survival horizon L(w,o) by SAT (hor mode) : largest H with SAT.  usage: lifet.py lat w o [Hstart]"""

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys, time
sys.path.insert(0,str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/search-engines'))
from sat_kink import *
lat=load_lat(sys.argv[1]); w=int(sys.argv[2]); o=int(sys.argv[3]); H=int(sys.argv[4]) if len(sys.argv)>4 else 4*w
# find first UNSAT H, from H upward (assume monotone: SAT at H implies SAT at H-1)
while True:
    E,layers,K,ns=build(lat,w,o,'hor',H)
    r,model,dt=solve(E)
    print(f'w={w} o={o} H={H} {"SAT" if r else "UNSAT"} {dt:.1f}s',flush=True)
    if not r: break
    H+=1
print(f'LIFETIME w={w} o={o}: max SAT horizon = {H-1}',flush=True)
