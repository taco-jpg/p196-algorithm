#!/usr/bin/env python3
"""Exact bounded p3 center reachability, then all-width stationary head peeling.
Python 3 + networkx. Arithmetic check, not Lean certification.
The bound applies to center collars, not the stationary exterior width.
"""
import itertools,collections,functools,networkx as nx
W=list(dict.fromkeys(w for a in range(9) for w in itertools.permutations((a,9,18-a))))
@functools.lru_cache(None)
def ring(r,g):
    q=r*5;l=[0];h=[0]*(len(q)+1)
    for x in q:l.append((x+l[-1])//10)
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    return tuple((q[i]+l[i])%10+((q[i-1]+h[i])%10 if g else (q[i]+h[i+1])%10) for i in range(6,9))
def center_step(s,g):
    r,C,c=s;k=len(C);lo=-k-9
    q=[r[i%3] if i< -k else C[i+k] for i in range(lo,0)]
    l=[next(r[j%3]//10 for j in (lo-1,lo-2) if r[j%3]!=9)];h=[0]*(len(q)+1)
    for x in q:l.append((x+l[-1])//10)
    h[-1]=l[-1] if c is None else (c+l[-1])//10
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    delay=(r[(lo-1)%3]+h[0])%10;z=[]
    for i,x in enumerate(q):
        hi=(x+h[i+1])%10
        z.append((x+l[i])%10+(delay if g else hi));delay=hi
    e=0
    if not g:cn=None if c is None else 2*((c+l[-1])%10)
    elif c is None:cn=2*delay
    else:cn=None;e=1;z.append((c+l[-1])%10+delay)
    R=ring(r,g);R=tuple(R[(i+e)%3] for i in range(3));lo2=lo-e
    j=next((j for j,x in enumerate(z) if x!=R[(lo2+j)%3]),len(z));assert j>=3
    return (R,tuple(z[j:]),cn)
K=4
starts={(r,(),c) for r in W for c in [None,*range(0,19,2)]}
Q=collections.deque(starts);seen=set(starts);E={}
while Q:
    s=Q.popleft();es=[]
    for g in (0,1):
        t=center_step(s,g)
        if len(t[1])>K:continue
        es.append((g,t))
        if t not in seen:seen.add(t);Q.append(t)
    E[s]=es
D=nx.DiGraph();D.add_nodes_from(E)
D.add_edges_from((s,t) for s,es in E.items() for g,t in es)
cs=[c for c in nx.strongly_connected_components(D) if any(g and t in c for s in c for g,t in E[s]) and (len(c)>1 or any(D.has_edge(v,v) for v in c))]
print('center',len(E),sum(map(len,E.values())),'growth SCCs',sorted(map(len,cs)))
# Each vertex is a genuine center edge, with distance from stationary
# body cut to actual center mod 3. It labels the original carry port at cut.
V=[]
for c in cs:
    for s in sorted(c,key=repr):
        for g,t in E[s]:
            if t in c:
                for d in range(3):V.append((s,g,t,d))
ix={v:i for i,v in enumerate(V)}
labels=[];edges=[]
for s,g,t,d in V:
    r=s[0];q=lambda i:r[(i-d)%3]
    l=next(q(i)//10 for i in (-1,-2) if q(i)!=9)
    h=next(q(i)//10 for i in (0,1) if q(i)!=9)
    labels.append((g,l,h,(q(-1)+h)%10 if g else -1))
    dd=(d+int(g and s[2] is not None))%3
    edges.append({ix[t,gg,u,dd] for gg,u in E[t] if (t,gg,u,dd) in ix})
def prune(L,E):
    D=nx.DiGraph();D.add_nodes_from(range(len(L)))
    D.add_edges_from((i,j) for i,e in enumerate(E) for j in e)
    cs=[c for c in nx.strongly_connected_components(D) if any(L[i][0] for i in c) and (len(c)>1 or any(D.has_edge(i,i) for i in c))]
    keep=sorted(set().union(*cs));I={i:j for j,i in enumerate(keep)}
    C={i:j for j,c in enumerate(cs) for i in c}
    return [L[i] for i in keep],[{I[j] for j in E[i] if j in I and C[i]==C[j]} for i in keep]
def quotient(L,E):
    a={};c=[a.setdefault(x,len(a)) for x in L]
    while True:
        a={};d=[a.setdefault((c[i],tuple(sorted({c[j] for j in e}))),len(a)) for i,e in enumerate(E)]
        if len(a)==len(set(c)):c=d;break
        c=d
    A=[None]*len(set(c));B=[set() for _ in A]
    for i,k in enumerate(c):A[k]=L[i];B[k].update(c[j] for j in E[i])
    return A,B
def graph(L,E):
    D=nx.DiGraph();D.add_nodes_from((i,{'p':p}) for i,p in enumerate(L))
    D.add_edges_from((i,j) for i,e in enumerate(E) for j in e);return D
@functools.lru_cache(None)
def options(p):
    g,ln,hn,dn=p;out=[]
    for x in range(19):
        if g and dn!=(x+hn)%10:continue
        for a in (0,1):
            if (x+a)//10!=ln:continue
            for d in range(10) if g else [-1]:
                out.append(((g,a,(x+hn)//10,d),x,(x+a)%10+(d if g else (x+hn)%10)))
    return tuple(out)
L,E=quotient(*prune(labels,edges));print('initial',len(L),sum(map(len,E)))
for k in range(1,30):
    N=[];G=[]
    for i,p in enumerate(L):
        m=collections.defaultdict(list)
        for q,x,y in options(p):m[x].append(len(N));N.append((i,q,x,y))
        G.append(m)
    H=[{v for j in E[i] for v in G[j].get(y,[])} for i,p,x,y in N]
    gate={v for v,(i,(g,a,b,d),x,y) in enumerate(N) if x>0 and (a,b,d)==(0,g,1 if g else -1)}
    D=nx.DiGraph();D.add_nodes_from(gate)
    D.add_edges_from((i,j) for i in gate for j in H[i] if j in gate)
    wins=[c for c in nx.strongly_connected_components(D) if any(N[i][1][0] for i in c) and (len(c)>1 or any(D.has_edge(i,i) for i in c))]
    assert not wins,('actual head found',k)
    A,B=quotient(*prune([n[1] for n in N],H))
    print(k,'raw',len(N),'quotient',len(A),sum(map(len,B)),'gate',len(gate))
    if nx.is_isomorphic(graph(L,E),graph(A,B),node_match=lambda a,b:a['p']==b['p']):
        print('EXACT FIXED POINT',k);break
    L,E=A,B
    if not L:break
else:raise RuntimeError('No fixed point')
