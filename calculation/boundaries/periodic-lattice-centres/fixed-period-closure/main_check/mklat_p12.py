#!/usr/bin/env python3

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[5]

import os
src=str(_p196_migration_root / 'calculation/boundaries/periodic-lattice-centres/data/lat_p12m9.txt')
L=[l.split() for l in open(src) if l.strip()]
tp,nB,m,base=map(int,L[0]); clk=L[1]
assert len(L)==2+3*tp
W=L[2:2+tp]; B=L[2+2*tp:2+3*tp]
assert all(len(r)==m for r in W) and all(len(r)==nB for r in B)
with open('lat/p12m9.txt','w') as f:
    f.write(f'{base} {tp} {nB} {m}\n'+' '.join(clk)+'\n')
    for r in B: f.write(' '.join(r)+'\n')
    for r in W: f.write(' '.join(r)+'\n')
print('p12m9 written: base',base,'tp',tp,'nB',nB,'m',m,'clock',''.join(clk))
