from itertools import product, groupby
from collections import Counter, deque
from random import Random
import networkx as nx

def successors(q):
    a=[]; l=0
    for x in q:
        l,d=divmod(x+l,10); a.append(d)
    for h in (0,1):
        b=[]
        for x in reversed(q):
            h,d=divmod(x+h,10); b.append(d)
        b=b[::-1]
        if h: yield (1+a[0],)+tuple(a[i]+b[i-1] for i in range(1,len(q))),1
        else: yield tuple(x+y for x,y in zip(a,b)),0

def graph(k):
    g=nx.DiGraph()
    for q0 in range(1,19):
        for tail in product(range(19),repeat=k-1):
            q=(q0,)+tail
            for v,w in successors(q):g.add_edge(q,v,w=w)
    return g

def potential(g,a,b):
    d=dict.fromkeys(g,0); q=deque(g); waiting=set(g); depth=dict.fromkeys(g,0)
    while q:
        u=q.popleft();waiting.remove(u)
        for v,z in g[u].items():
            cost=a*z['w']+b
            if d[v]>d[u]+cost:
                d[v]=d[u]+cost;depth[v]=depth[u]+1
                if depth[v]>=len(g):return None
                if v not in waiting:q.append(v);waiting.add(v)
    assert all(d[v]<=d[u]+a*z['w']+b for u,v,z in g.edges(data=True))
    return d

def tight(g,d,a,b):
    z=nx.DiGraph();z.add_nodes_from(g)
    z.add_edges_from((u,v) for u,v,x in g.edges(data=True) if d[v]==d[u]+a*x['w']+b)
    return [s for s in nx.strongly_connected_components(z) if len(s)>1 or any(z.has_edge(v,v) for v in s)]

def head_tests():
    for k in range(1,5):
        g=graph(k)
        for a,b in [(4,-1),(-2,1)]:
            d=potential(g,a,b);assert d is not None
            ss=tight(g,d,a,b)
            print('bound',k,len(g),g.number_of_edges(),a,b,min(d.values()),max(d.values()),Counter(map(len,ss)))
    rng=Random(196)
    for j in range(50000):
        s=str(rng.randrange(10**7,10**80));n=int(s);m=n+int(s[::-1]);t=str(m)
        q=tuple(int(a)+int(b) for a,b in zip(s,s[::-1]));r=tuple(int(a)+int(b) for a,b in zip(t,t[::-1]));w=len(t)-len(s)
        for k in range(1,5):assert (r[:k],w) in list(successors(q[:k]))
    print('physical prefix checks',50000*4)
    g=graph(2);z=g.subgraph([v for v in g if v[0] in (9,18)])
    assert nx.is_directed_acyclic_graph(z);assert nx.dag_longest_path_length(z)==4
    g=graph(3);d=potential(g,-2,1);ss=tight(g,d,-2,1);assert len(ss)==1 and len(ss[0])==8
    cyc=[(8,12,9),(17,5,0),(8,13,5),(17,6,11),(8,14,8),(17,8,17),(8,16,16),(17,13,14)]
    assert set(cyc)==ss[0]
    assert {(u,v) for u,v,x in g.subgraph(ss[0]).edges(data=True) if d[v]==d[u]-2*x['w']+1}==set(zip(cyc,cyc[1:]+cyc[:1]))
    print('extremal head certificate PASS')

A=(6,6,12,12); C=(6,6,4,6,12,14,12,12)
P=(14,9,13,10,0,11,0,2,5,2,18,14,4,12,12)
S=(6,6,10,16,15,9,3,6,18,7)

def step(q):
    d=[]; c=0
    for x in q:
        c,a=divmod(x+c,10);d.append(a)
    if c:d.append(c)
    return tuple(a+b for a,b in zip(d,reversed(d))),d!=d[::-1]

def real(q):
    h=len(q)//2
    ds=[min(9,x) for x in q[:h]]
    tail=[x-a for x,a in zip(q[:h],ds)]
    if len(q)%2:ds.append(q[h]//2)
    ds+=tail[::-1]
    return int(''.join(map(str,ds[::-1])))

def shape(q):
    r=[(a,len(list(g))) for a,g in groupby(q)]
    return tuple(a for a,b in r),tuple(b for a,b in r)

def source(tiles,gaps,head=P,tail=S):
    h=head+tuple(x for tile,gap in zip(tiles,gaps) for x in (9,)*gap+tile)+(9,)*gaps[-1]+tail
    return h+h[::-1]

def trace(q,limit=240):
    seen={};flags=Counter();n=real(q)
    assert n!=int(str(n)[::-1])
    assert tuple(int(a)+int(b) for a,b in zip(str(n),str(n)[::-1]))==q
    for t in range(limit+1):
        key,r=shape(q)
        for t0,r0,q0 in seen.get(key,()):
            if all(x>=y for x,y in zip(r,r0)) and len(q)>len(q0):
                return t,('candidate',t0,q0,q),flags
        seen.setdefault(key,[]).append((t,r,q))
        qq,safe=step(q)
        if t<12:
            n+=int(str(n)[::-1]);assert (str(n)!=str(n)[::-1])==safe
            assert tuple(int(a)+int(b) for a,b in zip(str(n),str(n)[::-1]))==qq
        flags['G' if len(qq)>len(q) else 'F']+=1
        if not safe:return t+1,None,flags
        q=qq
    return limit+1,None,flags

def contact_tests():
    rng=Random(196);rows=Counter();longest=0;cases=[]
    for tiles in product((A,C),repeat=4):
        for gap in range(1,17):
            for offsets in [(0,0,0,0,0),(0,1,0,1,0),(1,0,1,0,1)]:
                cases.append((tiles,tuple(gap+x for x in offsets),P,S))
    for _ in range(500):
        tiles=tuple(rng.choice((A,C)) for _ in range(rng.randrange(2,8)))
        gaps=tuple(rng.randrange(1,17) for _ in range(len(tiles)+1))
        cases.append((tiles,gaps,P,S))
    for tiles,gaps,p,s in cases:
        t,hit,flags=trace(source(tiles,gaps,p,s))
        rows['cases']+=1;rows['checked_steps']+=sum(flags.values())
        rows['G']+=flags['G'];rows['F']+=flags['F'];longest=max(longest,t)
        if hit:rows['candidates']+=1;print('HIT',tiles,gaps,t,hit)
    print(dict(rows),'max_clock',longest)

if __name__=='__main__':
    head_tests()
    contact_tests()
