"""Exact local obstruction to repeated GFFFG; no assumption of cap period.
A fixed finite prefix of physical columns projects to this nondeterministic
carry relation, regardless of width or terminal. No finite orbit cutoff.
"""
from itertools import product
from random import Random
CAL='GFFFG'

def head(q,e,g):
    if (q+e>=10)!=g:return None
    return 1+q%10 if g else 2*q+e

def head_edges():
    E={}
    for x in range(1,19):
        paths=[(x,())]
        for s in CAL:
            paths=[(y,P+((q,e),)) for q,P in paths for e in (0,1)
                   if (y:=head(q,e,s=='G')) is not None]
        E[x]=paths
    return E

def prune(E):
    S=set(E);hist=[len(S)]
    while True:
        U={q for q in S if any(x in S for x,_ in E[q])}
        hist.append(len(U))
        if S==U:return S,hist
        S=U

def column_edges(left,req):
    E={}
    for x in range(19):
        paths=[(x,())]
        for t,s in enumerate(CAL):
            p,a,w=left[t]; nxt=[]
            for q,P in paths:
                u=int(q+a>=10)
                for b in (0,1):
                    v=int(q+b>=10)
                    if v not in req[t] or w!=int(p+v>=10):continue
                    y=q-10*u+v+p-10*w+a if s=='G' else 2*q+a+b-10*(u+v)
                    if 0<=y<=18:nxt.append((y,P+((q,u,v,b),)))
            paths=nxt
        E[x]=paths
    return E

def next_column(x,left,s,b,req=(0,1)):
    p,a,w=left;up=[a];v=[b]
    for q in x:up.append(int(q+up[-1]>=10))
    for q in x[::-1]:v.append(int(q+v[-1]>=10))
    v=v[::-1]
    if v[0] not in req or w!=int(p+v[0]>=10):return None
    if s=='F':y=tuple(2*q+up[i]+v[i+1]-10*(up[i+1]+v[i]) for i,q in enumerate(x))
    else:y=tuple(q-10*up[i+1]+v[i]+(p-10*w+a if i==0 else x[i-1]-10*v[i-1]+up[i]) for i,q in enumerate(x))
    return y if all(0<=q<=18 for q in y) else None

HEAD=[(10,1,1),(1,0,0),(2,0,0),(4,0,0),(9,0,1)]
REQ0=[(0,1),(0,),(0,),(1,),(1,)]
C1=[(3,0,0),(4,0,0),(8,0,0),(16,1,1),(13,1,1)]
REQ1=[(0,1),(0,),(0,),(1,),(0,1)]
C2=[(10,1,1),(4,0,0),(8,0,0),(17,1,1),(15,1,1)]
REQ2=[(0,1),(0,),(1,),(0,),(0,1)]

def stable_check(E,S0,dest,prof,req):
    S,hist=prune(E);assert S==set(S0)
    assert {x for q in S for x,_ in E[q] if x in S}=={dest}
    P=[p for x,p in E[dest] if x==dest]
    assert set(tuple(z[:3] for z in p) for p in P)=={tuple(prof)}
    assert [tuple(sorted({p[t][3] for p in P})) for t in range(5)]==req
    return hist

def certificate():
    E=head_edges();S,hist=prune(E);assert S=={10}
    assert {p for x,p in E[10] if x==10}=={((10,0),(1,0),(2,0),(4,1),(9,1)),((10,1),(1,0),(2,0),(4,1),(9,1))}
    print('head pruning',hist,'recurrent',S)
    print('col1 pruning',stable_check(column_edges(HEAD,REQ0),{3,12},3,C1,REQ1))
    print('col2 pruning',stable_check(column_edges(C1,REQ1),{0,1,10},10,C2,REQ2))
    S=set(product(range(19),repeat=3));hist=[len(S)];perclock=[]
    for j in range(5):
        for t,s in enumerate(CAL):
            S={y for x in S for b in (0,1) if (y:=next_column(x,C2[t],s,b,REQ2[t])) is not None}
            perclock.append(len(S))
        hist.append(len(S))
    assert hist==[6859,785,264,123,89,0] and not S
    print('three-column universal image counts',hist,'per-clock',perclock)

def literal_check():
    rng=Random(196)
    for j in range(5000):
        W=rng.randint(12,80);n=rng.randrange(10**(W-1),10**W)
        q=tuple(a+b for a,b in zip(map(int,str(n)),map(int,str(n)[::-1])))
        up=[0]
        for a in q:up.append(int(a+up[-1]>=10))
        v=[0]
        for a in q[::-1]:v.append(int(a+v[-1]>=10))
        v=v[::-1]
        nn=n+int(str(n)[::-1]);r=tuple(a+b for a,b in zip(map(int,str(nn)),map(int,str(nn)[::-1])))
        s='G' if len(r)==W+1 else 'F'
        assert head(q[0],v[1],s=='G')==r[0]
        for i in (1,2,3,4,5,W//2-1,W//2,W//2+1,W-3):
            k=min(3,W-i)
            assert next_column(q[i:i+k],(q[i-1],up[i],v[i-1]),s,v[i+k])==r[i:i+k]
    print('PASS 5000 literal original-decimal clocks, 45000 local prefix/center/interior relations')

def cyclic_ports(q):
    n=len(q)
    for a,b in product((0,1),repeat=2):
        u=[a];v=[b]
        for x in q:u.append(int(x+u[-1]>=10))
        for x in q[::-1]:v.append(int(x+v[-1]>=10))
        v=v[::-1]
        if u[0]==u[-1] and v[0]==v[-1]:yield u,v

def cyclic_step(q,s):
    n=len(q)
    for u,v in cyclic_ports(q):
        if s=='G':r=tuple(q[i]-10*u[i+1]+v[i]+q[i-1]-10*v[(i-1)%n]+u[i] for i in range(n))
        else:r=tuple(2*q[i]+u[i]+v[i+1]-10*(u[i+1]+v[i]) for i in range(n))
        if all(0<=x<=18 for x in r):yield r

def bulk_check():
    q=(6,9,12,9);W=101;rows=[q]
    for s in 'GF'*4:
        (r,)=set(cyclic_step(q,s));W+=int(s=='G')
        assert all(r[i]==r[(W-1-i)%4] for i in range(4))
        if W%2:assert r[((W-1)//2)%4]%2==0
        if s=='G':assert any(x not in (0,11) for x in q)
        else:assert max(q)>=10
        q=r;rows.append(q)
    assert q==rows[0] and W==105
    print('alternative GF bulk rows',rows)

if __name__=='__main__':
    certificate();literal_check();bulk_check()
