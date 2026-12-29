#!/usr/bin/env python3
"""Bounded *diagnostic only*: normalized uniform-core left-cap trajectories.
The separately kernel-checked LiteralNormalizedLeft.lean establishes the
exact autonomous projection, not correctness/completeness of this Python scan.
No all-width exclusion or positive Lychrel claim is made."""
from collections import Counter

def advance(p, x, s=(), c=None):
    a = list(p) + [x]*3 + list(s)
    q = a + ([] if c is None else [c]) + a[::-1]
    ds=[]; b=0
    for z in q:
        b,d=divmod(z+b,10); ds.append(d)
    g=b
    if b: ds.append(b)
    q2=[u+v for u,v in zip(ds,ds[::-1])]
    out=q2[:len(q2)//2]
    c2=q2[len(out)] if len(q2)%2 else None
    i=len(p)+1; y=out[i]
    assert y==18-x, (p,x,s,c,out,i,y)
    l=out[:i]; r=out[i+1:]
    while l and l[-1]==y: l.pop()
    while r and r[0]==y: r.pop(0)
    return tuple(l),y,tuple(r),c2,g

def init(h,x): return (() if h==x else (h,),x)

stats=Counter(); cycles=[]
for h in range(1,19):
    for x0 in [6,12]:
        p,x=init(h,x0); seen={}
        for t in range(101):
            if (p,x) in seen:
                print(h,x0,'cycle',seen[p,x],t,(p,x))
                cycles.append((p,x,t-seen[p,x])); stats['repeat']+=1; break
            if len(p)>50:
                print(h,x0,'width',t,len(p)); stats['width']+=1; break
            if t==100:
                print(h,x0,'time',t,len(p)); stats['time']+=1; break
            seen[p,x]=t
            p,x,_,_,g=advance(p,x)
print('SUMMARY',stats)
print('unique cycles',set(cycles))
