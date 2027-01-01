"""Exact alternative 16-clock cap and all-width same-period head reachability."""
from collections import deque
from functools import lru_cache

CAP=[((10,11),0),((0,3,2),-1),((1,6,4),-1),((3,12,8),-1),
     ((8,4,17),-1),((18,12,12),16),((17,6,6),14),((14,13,13),8),
     ((8,7),18),((18,15,16),-1),((17,12,14),-1),((15,6,10),-1),
     ((10,14,1),-1),((0,6,6),2),((1,12,12),4),((4,5,5),10)]
L=(0,1,1,1,1,0,0,0,1,0,0,0,0,1,1,1)
G=(1,0,0,0)*4
T=16

def capstep(t,q,c):
    a=(9,)+q+(() if c<0 else (c,))+q[::-1]+(9,)
    z=[]; l=L[t]
    for x in a: l,d=divmod(x+l,10); z.append(d)
    assert l==1-L[t]
    if G[t]: z.append(z[-1])
    m=len(z)//2; v=tuple(z[i]+z[-1-i] for i in range(m))
    cc=2*z[m] if len(z)%2 else -1
    while v and v[0]==9: v=v[1:]
    return v,cc

for t,(q,c) in enumerate(CAP): assert capstep(t,q,c)==CAP[(t+1)%T]
# Safety flags still needed from head. A nine connector provides the second flag.
need=sum(1<<t for t,(q,c) in enumerate(CAP) if not any(x>9 for x in q) and c<=9)
assert need==8198
start=tuple((0,g,g) for g in G)
target=tuple((l,1-l,(9+1-l)%10 if g else 0) for l,g in zip(L,G))

@lru_cache(None)
def edges(s,first=False):
    out=set()
    def rec(t,q,a,ns,m):
        if t==T:
            if q==a: out.add((tuple(ns),m&need))
            return
        if not 0<=q<=18 or (first and q==0): return
        l,h,d=s[t]; ll,v=divmod(q+l,10)
        for b in (0,1):
            hh,w=divmod(q+b,10)
            if hh==h:
                rec(t+1,v+(d if G[t] else w),a,ns+[(ll,b,w if G[t] else 0)],m|((q>9)<<t))
    for a in range(int(first),19): rec(0,a,a,[],0)
    return out

seen=set(edges(start,True)); todo=deque(seen); expanded=0
while todo:
    s,m=todo.popleft(); expanded+=1
    for ns,u in edges(s):
        z=(ns,m|u)
        if z not in seen: seen.add(z); todo.append(z)
assert expanded==len(seen)==13169
visits=sum(s==target for s,m in seen)
assert visits==0
print('16 exact cap transitions verified; missing high flags',need)
print('same-period head closure: states',len(seen),'expanded',expanded,'target visits',visits)
print('No matching head at period 16, at any finite head width. Higher multiples not tested.')
