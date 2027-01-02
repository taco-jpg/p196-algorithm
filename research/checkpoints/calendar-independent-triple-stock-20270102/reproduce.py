"""Paper/computational reproduction; not a Lean certificate.
Python 3, networkx. Core equations from the independently executed run scripts.
"""
from itertools import product
from collections import deque, Counter
from random import Random
from math import gcd
from functools import reduce
import networkx as nx

def emit(q,l,h):
    u=[];v=[]
    for z in q:l,d=divmod(z+l,10);u.append(d)
    for z in q[::-1]:h,d=divmod(z+h,10);v.append(d)
    return tuple(u),tuple(v[::-1]),l,h

def bulk(w,g):
    good=[]
    for l,h in product(range(2),repeat=2):
        u,v,ll,hh=emit(w,l,h)
        if (ll,hh)==(l,h):
            b=v[-1:]+v[:-1] if g else v
            good.append((tuple(a+b for a,b in zip(u,b)),l,h,v[-1],u!=b))
    assert len(good)==1
    return good[0]

def rot(w,n):
    n%=len(w);return w[n:]+w[:n]

def tiles():
    return sorted({rot(w,r) for a in range(9) for w in ((a,9,18-a),(a,18-a,9)) for r in range(3)})

def center_step(st,g):
    w,b,c=st;w1,l,h,prev,safe=bulk(w,g);assert safe
    q=w*2+b
    low=[];x=l
    for z in q:x,d=divmod(z+x,10);low.append(d)
    mid=None
    if c is not None:x,mid=divmod(2*c+x,10)
    high=[]
    for z in q[::-1]:x,d=divmod(z+x,10);high.append(d)
    high=high[::-1]
    if g:
        out=tuple(a+b for a,b in zip(low,[prev]+high[:-1]))
        if c is None:c1=high[-1]
        else:out+=(mid+high[-1],);c1=None
    else:out=tuple(a+b for a,b in zip(low,high));c1=mid
    assert out[:3]==w1
    j=0
    while j<len(out) and out[j]==w1[j%3]:j+=1
    return (rot(w1,j),out[j:],c1),j-6

def center_graph():
    W=tiles()
    assert len(W)==54
    for w in W:
        for g in (0,1):
            v,l,h,prev,safe=bulk(w,g);assert v in W and l+h==1 and safe
    for st in [((0,18,9),(),1),((18,9,0),(13,),None)]:
        orig=st;gain=0
        for g in (1,0,1,0):
            nxt,d=center_step(st,g);print('center cycle',st,g,nxt,d);gain+=d;st=nxt
        assert st==orig and gain==1
    roots={(w,(),c) for w in W for c in (None,*range(10))}
    Q=set(roots);todo=deque(sorted(roots,key=str));E={};outside=0
    while todo:
        st=todo.popleft();ee=[]
        for g in (0,1):
            s,d=center_step(st,g);ee.append((s,d))
            if len(s[1])>3:outside+=1;continue
            if s not in Q:Q.add(s);todo.append(s)
        E[st]=ee
    print('center graph',len(Q),len(E),outside)
    assert (len(Q),len(E),outside)==(42774,42774,38360)
    graph=nx.DiGraph();graph.add_nodes_from(E)
    for st,ee in E.items():
        for g,(v,d) in enumerate(ee):
            if v in E:graph.add_edge(st,v,g=g,d=d)
    comps=[s for s in nx.strongly_connected_components(graph) if len(s)>1 or graph.has_edge(next(iter(s)),next(iter(s)))]
    assert sorted(map(len,comps))==[4,4,10,10,10]
    print('center recurrent sizes',sorted(map(len,comps)))

def canonical(q,c,rng):
    a=[];b=[]
    for i,x in enumerate(q):
        j=rng.randint(max(int(i==0),x-9),min(x,9));a.append(j);b.append(x-j)
    return int(''.join(map(str,a+([] if c is None else [c])+b[::-1])))

def fold(n):
    s=str(n);m=len(s)//2
    return tuple(int(s[i])+int(s[-1-i]) for i in range(m)),int(s[m]) if len(s)%2 else None

def integer_checks():
    rng=Random(19620270102);checks=0
    for w in tiles():
        for g in (0,1):
            for _ in range(100):
                b=tuple(rng.randrange(19) for _ in range(rng.randrange(0,10)));c=rng.choice([None,*range(10)])
                k=rng.randint(3,15);a=(rng.choice(range(10,19) if g else range(1,9)),)+tuple(rng.randrange(19) for _ in range(rng.randrange(0,12)))
                n=canonical(a+w*k+b,c,rng);z=n+int(str(n)[::-1]);assert len(str(z))-len(str(n))==g
                (v,b1,c1),d=center_step((w,b,c),g);q,cactual=fold(z)
                m=3*k+d-3;tail=tuple(v[(i-m)%3] for i in range(m))+b1
                assert q[-len(tail):]==tail and cactual==c1
                assert str(z)!=str(z)[::-1];checks+=1
    assert checks==10800
    print('actual integer checks',checks)

T=12
G=tuple(1-t%2 for t in range(T))
root=((0,)*T,G,tuple(1 if g else 0 for g in G))

def target(w):
    L=[];H=[];V=[]
    for g in G:
        w1,l,h,v,safe=bulk(w,g);L.append(l);H.append(h);V.append(v if g else 0);w=w1
    return tuple(L),tuple(H),tuple(V)

def edges(st,first=False):
    L,H,V=st
    lo=[];hi=[];vs=[];qs=[]
    def dfs(t,q,q0):
        if t==T:
            if q==q0:yield ((tuple(lo),tuple(hi),tuple(vs)),tuple(qs))
            return
        if first and q==0:return
        l,u=divmod(q+L[t],10)
        for h in (0,1):
            ho,v=divmod(q+h,10)
            if ho!=H[t]:continue
            q1=u+(V[t] if G[t] else v)
            lo.append(l);hi.append(h);vs.append(v if G[t] else 0);qs.append(q)
            yield from dfs(t+1,q1,q0)
            lo.pop();hi.pop();vs.pop();qs.pop()
    for q in range(1 if first else 0,19):yield from dfs(0,q,q)

def head_graph():
    targets={target(rot(w,r)) for w in [(0,18,9),(0,9,18)] for r in range(3)}
    Q={root:0};todo=deque([root]);arc=0
    while todo:
        st=todo.popleft()
        for nxt,q in edges(st,st==root):
            arc+=1
            assert nxt!=root
            if nxt not in Q:
                Q[nxt]=Q[st]+1;todo.append(nxt)
    assert (len(Q),arc,max(Q.values()))==(641,640,2)
    assert not targets.intersection(Q)
    print('head graph',len(Q),arc,max(Q.values()),'target hits',len(targets.intersection(Q)))

def prefix(q,h):
    u=[];v=[];l=0
    for a in q:l,d=divmod(a+l,10);u.append(d)
    for a in q[::-1]:h,d=divmod(a+h,10);v.append(d)
    v=v[::-1]
    g=h
    return tuple(a+b for a,b in zip(u,[1]+v[:-1] if g else v)),g

def prefix_graph(m):
    Q={q for q in product(range(19),repeat=m) if q[0]};E={}
    for q in Q:
        s=set()
        for h in (0,1):
            p,g=prefix(q,h)
            if not g:continue
            for k in (0,1):
                r,f=prefix(p,k)
                if not f:s.add(r)
        E[q]=s
    graph=nx.DiGraph(E)
    comps=[s for s in nx.strongly_connected_components(graph) if len(s)>1 or graph.has_edge(next(iter(s)),next(iter(s)))]
    assert len(comps)==1
    component=comps[0]
    g=graph.subgraph(component);r=next(iter(component));d=nx.single_source_shortest_path_length(g,r)
    p=reduce(gcd,(abs(d[a]+1-d[b]) for a,b in g.edges()),0)
    assert p==4
    assert (len(Q),graph.number_of_edges(),len(component))=={3:(6498,6155,4),4:(123462,116929,39)}[m]
    if m==3:
        a,b,c,d=(17,5,0),(17,6,11),(17,8,17),(17,13,14)
        assert set(g.edges())=={(a,b),(b,c),(c,d),(d,a)}
    print('prefix graph',m,len(Q),graph.number_of_edges(),len(component),'period',p)
    for k in (6,12,18,24,30,36):
        n=0
        for q in component:
            live={q}
            for _ in range(k):live={b for a in live for b in E[a] if b in component}
            n+=q in live
        assert n==(len(component) if k%4==0 else 0)
        print('closed returns',2*k,n)

if __name__=='__main__':
    center_graph()
    integer_checks()
    head_graph()
    prefix_graph(3)
    prefix_graph(4)
