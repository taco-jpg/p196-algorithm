#!/usr/bin/env python3
"""Periods of the B- and C-sequences of all known certificates (mirror selftest certs + PR #356 base 20), streams E,G and lengths."""

# Resolve relocated research dependencies from this repository.
import sys as _p196_migration_sys
from pathlib import Path as _p196_migration_Path
_p196_migration_root = _p196_migration_Path(__file__).resolve().parents[4]

import sys; sys.path.insert(0,str(_p196_migration_root / 'calculation/bands/neutral-template-theory'))
_p196_migration_sys.path.insert(0, str(_p196_migration_root / 'calculation/bands/neutral-template-theory')); import lib, mirror as m
certs=list(m._lean_certs())
certs.append((20,lib.parse_lean_certs(str(_p196_migration_root / 'lean/P196/Nondecimal/NeutralBands/Base20/Certificate.lean'))))
for b,es in certs:
    p=len(es); Bs=[tuple(e[0]) for e in es]; Cs=[tuple(e[1]) for e in es]
    G=''.join(str(m.gam(b,e[0],e[1])) for e in es); E=''.join(str(m.e1(b,e[0])) for e in es)
    per=lambda X:[d for d in range(1,p+1) if p%d==0 and all(X[i]==X[(i+d)%p] for i in range(p))][0]
    print(f"b={b:2d} p={p:2d} E={E} G={G} sumgam={G.count('1')} B-period={per(Bs)} C-period={per(Cs)} |B|={[len(x) for x in Bs]} |C|={[len(x) for x in Cs]}")
