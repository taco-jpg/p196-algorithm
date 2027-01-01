#!/usr/bin/env python3
"""P196: exact pure spatial-body / cyclic exterior search, 2026-12-31.
Research checkpoint only; not a decimal Lychrel proof or Lean replay.
Original semantics: Agent107.FoldedTransducer in
lean/P196/FoldedCarryTransducer/Definitions.lean; center/body interface:
Recovery962P53Chiral3Center (blob 4072b899501e5cc247eeab5e4ad8f4da42806a40).

Usage: python3 p196_periodic_body_search.py 1000 24
       python3 p196_periodic_body_search.py 1000 12
       python3 p196_periodic_body_search.py 100 18
The first two enumerate safe spatial period-three bodies over the full
24-clock physical center period, then search exteriors of the specified
period. Third uses GFF instead. A resource stop is UNKNOWN, not exclusion.
"""
from itertools import product
from functools import lru_cache
from hashlib import sha256
import sys


def ports(q,g):
    n=len(q)
    if all(a==9 for a in q):
        for l,h in product(range(2),repeat=2):
            yield tuple((l,h,9*(1-h) if g else -1) for _ in q)
        return
    start=next(i for i,a in enumerate(q) if a!=9)
    lo=[None]*n; hi=[None]*n
    c=int(q[start]>9)
    for j in range(1,n+1):
        i=(start+j)%n;lo[i]=c;c=(q[i]+c)//10
    c=int(q[start]>9)
    for j in range(1,n+1):
        i=(start-j)%n;hi[(i+1)%n]=c;c=(q[i]+c)//10
    for i in range(n):
        assert (q[i]+lo[i])//10==lo[(i+1)%n]
        assert (q[i]+hi[(i+1)%n])//10==hi[i]
    yield tuple((lo[i],hi[i],(q[(i-1)%n]+hi[i])%10 if g else -1) for i in range(n))


def update(q,p,g):
    n=len(q)
    return tuple((q[i]+p[i][0])%10+(p[i][2] if g else (q[i]+p[(i+1)%n][1])%10) for i in range(n))


def safe(q):
    return max(q)>9 and any(a not in (0,11) for a in q)


def temporal(q,T,clock):
    states=[(q,[],[])]
    for t in range(T):
        nstates=[];g=clock[t%len(clock)]
        for r,rows,ps in states:
            if not safe(r):continue
            for p in ports(r,g):
                nstates.append((update(r,p,g),rows+[r],ps+[p]))
        states=nstates
    for r,rows,ps in states:
        if r==q:yield rows,ps


def center(rows,ps,clock,c0,j0):
    n=len(rows[0]);c=c0;j=j0
    for t,r in enumerate(rows):
        g=clock[t%len(clock)];l,h,z=ps[t][j]
        if c is None:
            if l!=h:return False
        elif (c+l)//10!=h:return False
        if g:
            if c is None:c=2*z
            else:
                e=(c+l)%10+z
                if e!=rows[(t+1)%len(rows)][j]:return False
                c=None;j=(j+1)%n
        elif c is not None:c=2*((c+l)%10)
    return c==c0 and j==j0


def catalog(clock,T):
    cand={};periodic=0
    for q in product(range(19),repeat=3):
        for rows,ps in temporal(q,T,clock):
            periodic+=1
            cc=[(c,j) for c in [None,*range(0,19,2)] for j in range(3) if center(rows,ps,clock,c,j)]
            if cc:cand[q]=(tuple(p[0] for p in ps),cc)
    print('safe periodic paths',periodic,'true-center bodies',len(cand),flush=True)
    for q,(p,cc) in cand.items():print('body',q,'centers',cc,flush=True)
    return cand


@lru_cache(None)
def local_forward(a,g):
    l,h,z=a;out=[[] for _ in range(19)]
    for q in range(19):
        u,A=divmod(q+l,10)
        for v in (0,1):
            B=q+v-10*h
            if 0<=B<=9:
                out[q].append((A+z if g else A+B,(u,v,B if g else -1)))
    return tuple(tuple(v) for v in out)


@lru_cache(None)
def local_inverse(a,g):
    # Right port a=(u,v,w). Enumerate every old coefficient q, old
    # left port (l,h,z), and its actual emitted next-row coefficient k.
    u,v,w=a;out=[[] for _ in range(19)]
    for q in range(19):
        h,B=divmod(q+v,10)
        if g and B!=w:continue
        for l in (0,1):
            uu,A=divmod(q+l,10)
            if uu!=u:continue
            if g:
                for z in range(10):out[q].append((A+z,(l,h,z)))
            else:out[q].append((A+B,(l,h,-1)))
    return tuple(tuple(v) for v in out)


def predecessors(x,G,forward=False,head=False):
    local=local_forward if forward else local_inverse
    T=len(G);opts=[local(x[t],G[t]) for t in range(T)]
    i=min(range(T),key=lambda t:sum(bool(v) for v in opts[t]));opts=opts[i:]+opts[:i]
    for root in range(int(head),19):
        if not opts[0][root]:continue
        reach=[0]*T+[1<<root]
        for t in range(T-1,-1,-1):
            reach[t]=sum(1<<q for q in range(int(head),19) if any(reach[t+1]&(1<<k) for k,_ in opts[t][q]))
        if not reach[0]&(1<<root):continue
        path=[];col=[]
        def visit(t,q):
            if t==T:
                assert q==root
                yield (tuple(path[-i:]+path[:-i] if i else path),tuple(col[-i:]+col[:-i] if i else col))
                return
            for k,b in opts[t][q]:
                if reach[t+1]&(1<<k):
                    path.append(b);col.append(q)
                    yield from visit(t+1,k)
                    path.pop();col.pop()
        yield from visit(0,root)


def closure(target,G,limit=500000):
    head=tuple((0,g,1 if g else -1) for g in G)
    seen={target:None};front={target};layers=[]
    while front:
        nxt=set()
        for x in front:
            for y,col in predecessors(x,G):
                if y==head and all(col):
                    cols=[col];cur=x
                    while seen[cur] is not None:cur,c=seen[cur];cols.append(c)
                    rows=list(map(list,zip(*cols)))
                    print('EXTERIOR HIT',len(cols),rows,flush=True)
                    return True
                if y not in seen:seen[y]=(x,col);nxt.add(y)
        layers.append(len(nxt));front=nxt
        print('layer',len(layers),'new',len(nxt),'visited',len(seen),flush=True)
        if len(seen)>limit:print('RESOURCE STOP UNKNOWN',flush=True);return None
    encode=lambda x:bytes(a for l,h,z in x for a in (l,h,z+1))
    print('EMPTY FRONTIER',layers,'size',len(seen),'head',head in seen,'digest',sha256(b''.join(sorted(map(encode,seen)))).hexdigest(),flush=True)
    return False


def forward_closure(targets,G,limit=250000):
    head=tuple((0,g,1 if g else -1) for g in G)
    seen=set();front={head};layers=[]
    while front:
        nxt=set()
        for x in front:
            for y,col in predecessors(x,G,forward=True,head=not layers):
                if y in targets:
                    print('TARGET PORT HIT (recover full path before proof)',targets[y],flush=True);return True
                nxt.add(y)
        nxt-=seen;seen|=nxt;front=nxt;layers.append(len(nxt))
        print('forward layer',len(layers),'new',len(nxt),'visited',len(seen),flush=True)
        if len(seen)>limit:print('RESOURCE STOP UNKNOWN',flush=True);return None
    encode=lambda x:bytes(a for l,h,z in x for a in (l,h,z+1))
    print('EMPTY FORWARD FRONTIER',layers,'size',len(seen),'digest',sha256(b''.join(sorted(map(encode,seen)))).hexdigest(),flush=True)
    return False


def run(clock,T):
    # Six growths give +3 pairs and preserve parity; for GF use twelve
    # growths so the exterior period can be 24 rather than 12.
    baseT=24 if clock==(1,0) else 6*len(clock)
    assert sum(clock)==1 and baseT%T==0
    cand=catalog(clock,baseT)
    G=tuple(clock[t%len(clock)] for t in range(T))
    if clock!=(1,0,0,0):
        targets={p[:T]:q for q,(p,cc) in cand.items() if p==p[:T]*(baseT//T)}
        forward_closure(targets,G)
        return
    # Deduplicate exact temporal rotations preserving the actual clock.
    covered=set()
    for q,(p,cc) in cand.items():
        if p!=p[:T]*(baseT//T):continue
        p=p[:T]
        if p in covered:continue
        covered.update(p[i:]+p[:i] for i in range(0,T,len(clock)))
        print('SEARCH',q,'T',T,flush=True)
        closure(p,G)

if __name__=='__main__':
    run(tuple(map(int,sys.argv[1])),int(sys.argv[2]))
