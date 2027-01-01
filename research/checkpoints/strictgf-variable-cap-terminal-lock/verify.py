"""Exact original-decimal checks, no third-party packages. Python 3."""
from itertools import product
G=(1,0,1,0)
L=(1,0,25,10); H=(38,30,14,20)
gates={L:1,(3,20,17,10):3,(5,30,29,10):5,(34,0,10,20):13,(36,10,22,20):15,H:17}
W=(1,15,4,15,1)
PORTS=(L,(12,0,15,30),(25,10,25,20),(15,30,1,0),(25,20,12,0),L)
ROWS=(W,(2,7,10,10,7),(4,15,1,1,15),(10,10,7,2,7),(1,1,15,4,15))

def packed_step(g,s,q,t):
    l,h,d=s//20,s//10%2,s%10
    L0,b,D=t//20,t//10%2,t%10
    assert 0<=q<=18 and (q+b)//10==h
    assert L0==(q+l)//10 and D==((q+b)%10 if g else 0)
    return (q+l)%10+(d if g else (q+b)%10)

def complement(s,g):
    return (39-s) if g else (30-s)

def check_loop(rows,ports,a):
    for i in range(5):
        for r,g in enumerate(G):
            assert packed_step(g,ports[i][r],rows[r][i],ports[i+1][r])==rows[r+1][i]
    assert rows[-1]+(a,)==(a,)+rows[0]
    assert all(any(q%2 for q in row) for row in rows)
check_loop(ROWS,PORTS,1)
RH=tuple(tuple(18-q for q in row) for row in ROWS)
PH=tuple(tuple(complement(s,g) for s,g in zip(p,G)) for p in PORTS)
assert PH[0]==H
check_loop(RH,PH,17)

def seed(w):
    digits=tuple(q//2 for q in w)+tuple((q+1)//2 for q in w[::-1])
    return int(''.join(map(str,digits[::-1])))

def step(w,c):
    full=w+(() if c is None else (c,))+w[::-1]
    n=len(full); carry=[0]; d=[]
    for q in full:
        b,a=divmod(q+carry[-1],10);carry.append(b);d.append(a)
    g=carry[-1]
    d.append(g)
    ports=tuple(20*carry[i]+10*carry[n-i]+(d[n-i] if g else 0) for i in range(len(w)+1))
    if not g:d.pop()
    out=tuple(d[i]+d[-1-i] for i in range(len(d)//2))
    nc=2*d[len(d)//2] if len(d)%2 else None
    return out,nc,g,ports,tuple(d)

def macro(w,n=None):
    if n is None:n=seed(w)
    m=len(w);c=None;p=[];rows=[w]
    assert str(n)!=str(n)[::-1]
    for g in G:
        w,c,a,ports,d=step(w,c)
        assert a==g
        p.append(ports[m]);rows.append(w)
        n+=int(str(n)[::-1])
        assert tuple(map(int,str(n)[::-1]))==d
        assert str(n)!=str(n)[::-1]
    assert c is None and len(w)==m+1
    return w,tuple(p),n,rows

# Complete physical examples; every intermediate step checked as an integer.
for w,expected in [
    ((17,5,10,9,6,1),(L,(1,20,2,20),H)),
    ((17,4,4,3,17),(H,(38,10,37,10),L))]:
    n=seed(w); print('seed',n)
    for e in expected:
        w,p,n,rows=macro(w,n)
        assert p==e
        print('gate',p,'new folded word',w,'integer',n)

# Tail attachment property, arbitrary repetition proven by loop concatenation;
# these finite controls use independent integer normalization.
for w,T,stock in [((14,6,1),L,W),((14,3,17),H,RH[0])]:
    v,p,_,_=macro(w)
    assert p==T
    for j in range(1,8):
        out,p,_,_=macro(w+stock*j)
        assert p==T and out==v+stock*j

# Last-pair identity is exhaustive in the actual legal local carry domain.
for q,l in product(range(19),range(2)):
    e=(q+l)//10;d=(q+e)%10
    assert q==d+9*e
for p,a in gates.items():
    e=p[0]//20; h=p[0]//10%2; d=p[0]%10
    assert e==h and d+9*e==a
assert len(set(gates.values()))==6

# Exact longest strictGF example from the bounded root experiment.
w=(17,8,4,4,8,9,15); n=seed(w); c=None
assert n==94224587442248
for t in range(130):
    w,c,g,ports,d=step(w,c)
    assert g==1-t%2
    n+=int(str(n)[::-1])
    assert tuple(map(int,str(n)[::-1]))==d and str(n)!=str(n)[::-1]
_,_,g,_,_=step(w,c)
assert g!=1-130%2
print('All exact bridge, terminal, and 130-clock controls PASS.')
