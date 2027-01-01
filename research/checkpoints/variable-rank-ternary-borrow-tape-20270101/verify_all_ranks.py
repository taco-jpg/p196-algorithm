#!/usr/bin/env python3
"""Finite endpoint certificate, not a bounded seed search.
State = (rank category, first three quotient digits, last two digits).
Rank category 3 means any rank >=3. All lengths >=3 are covered.
See ALL_RANKS.md for algebra and actual-width proof.
"""
from itertools import product
from collections import Counter
from random import Random

D = 3

def widths(m,h,p,c):
    if h != 1: return [0]
    if m == 1:
        if p != 1: return [int(p == 0)]
        if c != 1: return [int(c == 0)]
        return [0,1]
    if p: return [0]
    if m == 2:
        if c != 1: return [int(c == 0)]
        return [0,1]
    return [0] if c else [0,1]

def edges(st):
    m,h,p,c,t,q = st
    for d,s,b,r in product(widths(m,h,p,c),range(D+1),range(2),range(1,4)):
        e1 = int(t > 0)
        e2 = int((t if m == 1 else 0)-q-e1 < 0)
        e3 = int((q if m == 1 else t if m == 2 else 0)-s-e2 < 0)
        # b=e_(L-3); a2=e_(L-2); a1=e_(L-1)
        a2 = int(c-(p if m == 1 else h if m == 2 else 0)-b < 0)
        a1 = int(p-(h if m == 1 else 0)-a2 < 0)
        if not d:
            if not t: continue
            H = 1
            P0 = h-t+e2+(r == 1)
            T = t-h+a1
            Q0 = q-p+a2-(m == 1)*(t-h)+(r == 1)*T
        else:
            if a1 != 1: continue
            H = 1+e1
            P0 = p-t+e2-(m == 1)*h+(r == 1)*H
            T = t-p+a2+(m == 1)*h
            Q0 = q-c-a1+b-(m == 1)*(t-p)+(m == 2)*h+(r == 1)*T
        if not 0 <= T <= D: continue
        for zhi,zprev,Q in product(range(-1,2),range(-1,2),range(D+1)):
            # m=r=1: dividing the numerical equation by 9 gives
            # coefficient bound 6; thus every difference coefficient is zero.
            if m == r == 1 and (zhi or zprev): continue
            if (Q-Q0)%10: continue
            P = P0+zhi
            if not 0 <= P <= D: continue
            if not d:
                C0 = p-q+e3-1-(h-t)*(m == 1)+(r == 1)*P+(r == 2)
            else:
                C0 = c-q+e3-e1+(m == 1)*(t-p)-(m == 2)*h+(r == 1)*P+(r == 2)*H
            C = C0+zprev-10*zhi
            if 0 <= C <= D:
                yield (r,H,P,C,T,Q)

states = list(product(range(1,4),range(1,D+1),range(D+1),range(D+1),range(D+1),range(D+1)))
graph = {s:set(edges(s)) for s in states}
assert all(v in graph for vs in graph.values() for v in vs)
assert len(graph)==2304
assert sum(map(len,graph.values()))==5996
remaining=set(states)
heights={}
for height,expected in enumerate([1334,495,83,26,251,15,90,10]):
    sinks={s for s in remaining if not graph[s].intersection(remaining)}
    assert len(sinks)==expected
    heights.update((s,height) for s in sinks)
    remaining-=sinks
assert not remaining
assert all(heights[u]>heights[v] for u,vs in graph.items() for v in vs)
print("CERTIFICATE PASS",len(states),sum(map(len,graph.values())),sorted(Counter(heights.values()).items()))

# Literal arithmetic sanity checks, not used in the arbitrary-length proof.
def state(m,u):
    w=str(u)
    return (min(m,3),int(w[0]),int(w[1]),int(w[2]),int(w[-1]),int(w[-2]))

def check(m,u):
    n=(10**m-1)*u
    nn=n+int(str(n)[::-1])
    count=0
    for r in range(1,len(str(nn))+1):
        v,rem=divmod(nn,10**r-1)
        if not rem and v>=100 and set(str(v))<=set('0123'):
            assert state(r,v) in graph[state(m,u)],(m,u,r,v)
            count+=1
    return count

if __name__=='__main__':
    rng=Random(9651003)
    ncheck=0
    nedges=0
    for k in range(3,8):
        for h in range(1,4):
            for tail in product('0123',repeat=k-1):
                u=int(str(h)+''.join(tail))
                for m in range(1,10):
                    nedges+=check(m,u)
                    ncheck+=1
    for _ in range(10000):
        k=rng.randrange(3,80)
        m=rng.randrange(1,80)
        u=int(str(rng.randrange(1,4))+''.join(str(rng.randrange(4)) for i in range(k-1)))
        nedges+=check(m,u)
        ncheck+=1
    assert (ncheck,nedges)==(157312,44219)
    print("ACTUAL SANITY PASS",ncheck,nedges)
