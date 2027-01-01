#!/usr/bin/env python3
"""Exact integer graph replay, not Lean kernel verification."""
from functools import lru_cache
from hashlib import sha256
from collections import deque, Counter

T=24
L=(1,0,0,1,0,1,0,1,1,0,1,0)*2
G=tuple(int(t%4==0) for t in range(T))
def stock(s):
    return tuple((l,1-l,(9*(1-l) if s[t] else 9*l) if G[t] else -1) for t,l in enumerate(L))

@lru_cache(None)
def local(a,g,s):
    l,h,z=a;out=[[] for _ in range(19)]
    for q in range(19):
        u,A=divmod(q+l,10)
        for v in (0,1):
            B=q+v-10*h
            if not 0<=B<=9:continue
            if not g:out[q].append((A+B,(u,v,-1)))
            elif not s:out[q].append((A+z,(u,v,B)))
            elif A==z:out[q].extend((B+w,(u,v,w)) for w in range(10))
    return out

def successors(x,s):
    opts=[local(x[t],G[t],s[t]) for t in range(T)]
    i=min(range(T),key=lambda t:sum(bool(v) for v in opts[t]))
    opts=opts[i:]+opts[:i]
    for root in range(19):
        if not opts[0][root]:continue
        reach=[0]*T+[1<<root]
        for t in range(T-1,-1,-1):
            reach[t]=sum(1<<q for q in range(19) if any(reach[t+1]&(1<<k) for k,_ in opts[t][q]))
        if not reach[0]&(1<<root):continue
        path=[];qs=[]
        def visit(t,q):
            if t==T:
                assert q==root
                yield tuple(path[-i:]+path[:-i] if i else path),tuple(qs[-i:]+qs[:-i] if i else qs)
                return
            for k,b in opts[t][q]:
                if reach[t+1]&(1<<k):
                    path.append(b);qs.append(q)
                    yield from visit(t+1,k);path.pop();qs.pop()
        yield from visit(0,root)

def calendar(p0):
    p=p0;par=[];s=[]
    for g in G:
        par.append(p);s.append(g*p);p^=g
    assert p==p0
    return par,tuple(s)

def terminal(x,par):
    for c0 in range(0,19,2) if par[0] else [None]:
        c=c0
        for t,(l,h,z) in enumerate(x):
            if par[t]:
                assert c is not None
                h1,d=divmod(c+l,10)
                if h1!=h:break
                if G[t]:
                    if z!=d:break
                    c=None
                else:c=2*d
            else:
                assert c is None
                if l!=h:break
                if G[t]:c=2*z
        else:
            if c==c0:return True
    return False

def closure(s,par=None):
    start=stock(s);depth={start:0};queue=deque([start]);edges=0
    incoming=Counter();loops=[];layers=Counter();hits=0
    while queue:
        x=queue.popleft();layers[depth[x]]+=1
        if par is not None:hits+=terminal(x,par)
        for y,col in set(successors(x,s)):
            edges+=1;incoming[y]+=1
            if x==y:loops.append((x,col))
            if y not in depth:
                depth[y]=depth[x]+1;queue.append(y)
    digest=sha256(b''.join(bytes(v for l,h,z in x for v in (l,h,z+1)) for x in sorted(depth))).hexdigest()
    print(len(depth),edges,dict(layers),hits,digest)
    # Every reachable vertex has one incoming labeled edge, including the
    # root loop. Thus a second cycle would contradict reachability from root:
    # its first vertex reached from outside would have two incoming edges.
    assert edges==len(depth) and all(incoming[x]==1 for x in depth)
    assert loops==[(start,(9,)*T)]
    return len(depth),hits,digest

if __name__=='__main__':
    s=tuple(int(G[t] and t//4<3) for t in range(T))
    assert closure(s)==(30298,0,'4c95966f9e0bf6e83a92d417d835dd800ca9b697f05328bd34e75a298c74cde3')
    for p0,digest in enumerate(('111170aba4dd9f401b5943d4729529fc2b69d6ec34c57296a0c47846b004bbae','06e9a69898127e861f7d08c64bae246d0e22da3097e9b062e3efcbabb488995a')):
        par,s=calendar(p0)
        assert closure(s,par)==(19608,0,digest)
