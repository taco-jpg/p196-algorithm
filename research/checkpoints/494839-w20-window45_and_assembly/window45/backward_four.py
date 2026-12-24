#!/usr/bin/env python3
"""Finite backwards certificate data from all19 possible terminal second cells.
This uses only existing head restrictions, never computed three-column support.
"""
from window import ROOT,PORTS,partial
import itertools,json,hashlib
D={53:set((12,z) for z in range(19))};E={}
for t in range(52,44,-1):
 k=4 if t<=48 else 3
 heads=[4,9] if t==45 else [PORTS[t]['head']]
 srcs=set();edges=[]
 for h in heads:
  for tail in itertools.product(range(19),repeat=k-1):
   src=(h,)+tail
   for c in range(2):
    dst=partial(t,src,c)
    if dst in D[t+1]:srcs.add(src);edges.append((src,c,dst))
 D[t]=srcs;E[t]=edges
 print(json.dumps({'t':t,'sources':len(srcs),'edges':len(edges)}),flush=True)
R={'status':'COMPUTED_BACKWARDS_DOMAIN_CERTIFICATE; LEAN_PENDING',
 'terminal':'all [12,z],z=0..18','scope':'4 cells45..48,3 cells49..52,2 cells53; original ports/head constraints',
 'domains':{t:sorted(s) for t,s in D.items()},'edges':E,
 'initial_triples':sorted(set(s[:3] for s in D[45]))}
p=ROOT/'backward_four.json';p.write_text(json.dumps(R,separators=(',',':'))+'\n')
print(json.dumps({'initial_triples':R['initial_triples'],'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}),flush=True)
