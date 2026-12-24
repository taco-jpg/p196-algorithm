#!/usr/bin/env python3
"""Least nonnegative (7,17) potential with the actual singleton charge.

Exact monotone propagation of integer lower bounds. This refines only
endpoint constants, retaining the existing full finite graph and coefficient.
"""
from collections import deque
from pathlib import Path
import hashlib,json
from front_pair_potential_search import graph
from front_pair_zero_slack import encode

ROOT=Path(__file__).resolve().parent
old=json.loads((ROOT/'front_pair_potential_search.json').read_text())
old_table=old['potential_outer_near_far']
n=18*19*19
old_flat=[old_table[a-1][p][f] for a in range(1,19) for p in range(19) for f in range(19)]
edges=graph()
incoming=[[] for _ in range(n)]
for u,v,g,er,d,e in edges:
    incoming[v].append((u,7*er-17*g))
H=[0]*n
seed=[]
for a in range(1,10):
    for p in range(19):
        for f in range(19):
            if any((p+(f+e)//10)//10==1 for e in (0,1)):
                u=encode(a,p,f)
                H[u]=14
                seed.append(u)
assert all(x<=y for x,y in zip(H,old_flat))
q=deque(range(n));pending=[True]*n;changes=0
while q:
    v=q.popleft();pending[v]=False
    for u,c in incoming[v]:
        if H[u]<H[v]+c:
            H[u]=H[v]+c
            assert H[u]<=old_flat[u]
            changes+=1
            if not pending[u]:
                q.append(u);pending[u]=True
assert all(7*er+H[v]<=H[u]+17*g for u,v,g,er,d,e in edges)
assert all(H[u]>=14 for u in seed)
out={
  'status':'EXACT INTEGER CHECKS; new Lean table not yet generated or verified',
  'scope':'Same6498 states25992edges, coefficient7/17, additional consuming-singleton lower bound14',
  'w':7,'A':17,'state_count':n,'edge_count':len(edges),
  'potential_range':[min(H),max(H)],
  'potential_outer_near_far':[[[H[encode(a,p,f)] for f in range(19)] for p in range(19)] for a in range(1,19)],
  'initial_left':H[encode(8,3,8)],'initial_right':H[encode(8,5,13)],
  'lower_bound_seed_count':len(seed),'strict_lowerings':sum(x<y for x,y in zip(H,old_flat)),
  'updates':changes,
  'source_pins':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in
    [Path(__file__),ROOT/'front_pair_potential_search.py',ROOT/'front_pair_potential_search.json']},
  'limitations':['Finite-model endpoint optimization only; no new ordinary-orbit theorem without its Lean certificate.']
}
(ROOT/'front_pair_minimal_potential.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k not in ['potential_outer_near_far','source_pins','limitations']}))
