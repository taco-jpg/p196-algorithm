"""Exact finite outer-prefix relation for the guarded X07 quotient map.

Research scratch. This necessary-condition graph is not a decimal certificate.
Unlike the existing viable.py, it covers all width-four signed prefixes and
computes arbitrary-depth ancestry, rather than probing selected prefixes.
"""
from collections import deque
from itertools import product
from pathlib import Path
import json
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components


def build(w=4):
    states = list(product(range(-9, 10), repeat=w))
    index = {r:i for i,r in enumerate(states)}
    outgoing = [[] for _ in states]
    incoming = [[] for _ in states]
    base=10**w
    for i,r in enumerate(states):
        if r[0] == -9:
            continue
        low = (sum(v*10**j for j,v in enumerate(r))-1)%base
        high = -sum(v*10**(w-1-j) for j,v in enumerate(r))
        lowdigits = [low//10**j%10 for j in range(w)]
        for inner in (0,1):
            q,head=divmod(high-inner,base)
            g=-q
            assert g in (0,1)
            if g:
                head=8*10**(w-1)+head//10
            hd=[head//10**(w-1-j)%10 for j in range(w)]
            target=tuple(a-b for a,b in zip(lowdigits,hd))
            assert target[0] != -9
            j=index[target]
            edge=(j,g,inner)
            if edge not in outgoing[i]:
                outgoing[i].append(edge)
                incoming[j].append((i,g,inner))
    indegree=[len(e) for e in incoming]
    todo=deque(i for i,d in enumerate(indegree) if not d)
    alive=[True]*len(states)
    depth=[0]*len(states)
    while todo:
        i=todo.popleft()
        alive[i]=False
        for j,_,_ in outgoing[i]:
            depth[j]=max(depth[j],depth[i]+1)
            indegree[j]-=1
            if not indegree[j]:
                todo.append(j)
    keep=[i for i,a in enumerate(alive) if a]
    edges=[(i,j) for i in keep for j,_,_ in outgoing[i] if alive[j]]
    rows,cols=zip(*edges)
    graph=csr_matrix((np.ones(len(edges),dtype=np.int8),(rows,cols)),shape=(len(states),len(states)))
    count,labels=connected_components(graph,directed=True,connection='strong')
    groups={}
    for i in keep: groups.setdefault(int(labels[i]),[]).append(i)
    groups=[g for g in groups.values() if len(g)>1 or any(j==g[0] for j,_,_ in outgoing[g[0]])]
    output={
        'scope':'outer signed difference prefixes; independent unseen inner borrow; necessary condition only',
        'width':w,'valid_states':18*19**(w-1),'edge_count':sum(map(len,outgoing)),
        'survivor_count':len(keep),'max_finite_ancestry':max(depth[i] for i in range(len(states)) if not alive[i]),
        'cyclic_scc_sizes':sorted(map(len,groups),reverse=True),
        'survivors':[list(states[i]) for i in keep],
        'sccs':[[list(states[i]) for i in g] for g in sorted(groups,key=len,reverse=True)],
        'survivor_edges':[[list(states[i]),list(states[j]),g,b] for i in keep for j,g,b in outgoing[i]],
    }
    Path(__file__).with_suffix('.json').write_text(json.dumps(output,indent=2)+'\n')
    print({k:v for k,v in output.items() if k not in ('survivors','sccs','survivor_edges')},flush=True)
    for g in sorted(groups,key=len,reverse=True)[:10]:
        print('SCC',len(g),[states[i] for i in g][:25])


if __name__=='__main__':
    build()
