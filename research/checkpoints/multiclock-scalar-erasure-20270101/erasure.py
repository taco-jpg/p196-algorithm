"""Exact F^j -> G binary-erasure bulk graph. Cut state (low-in, high-out) for each F layer.
The source column is outer-to-inner; every edge enforces both actual carries.
"""
from collections import defaultdict, Counter
from itertools import product
import json

def scalar(s): return 2*((s+s//10)%10)
def dval(s): return (s+s//10)%10

def inverse_edges():
    e=defaultdict(list)
    for a,l,h in product(range(19),range(2),range(2)):
        b,u=divmod(a+l,10); c,v=divmod(a+h,10)
        e[u+v].append((a,2*l+c,2*b+h))
    return e
INV=inverse_edges()

def graph(s,j):
    z=s
    for _ in range(j): z=scalar(z)
    target=(dval(z),dval(z)+9)
    # edge (input symbol, left cut vector, right cut vector, complete F row symbols)
    E=[(a,0,0,(a,)) for a in target]
    for _ in range(j):
        E=[(a,4*l0+l,4*r0+r,(a,)+qs) for y,l0,r0,qs in E for a,l,r in INV[y]]
    return target,E

def core(E):
    # Directed bi-infinite-path core; may include edges between cyclic SCCs.
    while True:
        ins={r for _,l,r,_ in E}; outs={l for _,l,r,_ in E}; keep=ins&outs
        N=[e for e in E if e[1] in keep and e[2] in keep]
        if len(N)==len(E): return E
        E=N

def sccs(E):
    import networkx as nx
    g=nx.DiGraph(); g.add_edges_from((l,r) for _,l,r,_ in E)
    return [set(c) for c in nx.strongly_connected_components(g) if len(c)>1 or g.has_edge(next(iter(c)),next(iter(c)))]

def scalar_cut(s,j):
    cut=0
    for _ in range(j):
        cut+= (3*(s//10))*4**_; s=scalar(s)
    # encoding above prepends earliest row at least significant digit
    return cut

if __name__=='__main__':
    for s in (2,4,6,8,10,12,14,16):
        for j in range(1,8):
            target,E=graph(s,j); C=core(E); sc=sccs(C); r=scalar_cut(s,j)
            adj=defaultdict(list)
            for a,l,h,qs in C: adj[l].append((a,h,qs))
            root=next((c for c in sc if r in c),set())
            print(s,j,'raw',len(E),'core',len(C),'scc',sorted(map(len,sc)), 'root',len(root),'root degree',Counter(sum(h in root for a,h,qs in adj[l]) for l in root),flush=True)
            if len(E)>1000000: break
