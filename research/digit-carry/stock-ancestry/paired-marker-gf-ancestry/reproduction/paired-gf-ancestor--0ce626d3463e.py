#!/usr/bin/env python3
"""Exact all-parameter GF antecedent to paired-marker localized repunit defect family."""
from itertools import product
def row(t,p,r):
    u=2*p+1;v=2*r+2
    if t==0:return [11,5,2,2]+[7,2]*p+[9,11]+[7,2]*r+[16],16
    if t==1:return [2,7,7,4]+[9]*(u-1)+[12,1]+[9]*(v-1)+[14],None
    if t==2:return [4,14,14]+[9]*u+[4,4]+[9]*v,None
    raise ValueError(t)
def physical(q,c):
    m=len(q);l=[0];h=[0]*(m+1)
    for x in q:l.append((x+l[-1])//10)
    h[m]=l[m] if c is None else (c+l[m])//10
    for i in reversed(range(m)):h[i]=(q[i]+h[i+1])//10
    g=h[0];a=[(x+h[i+1])%10 for i,x in enumerate(q)];b=[(x+l[i])%10 for i,x in enumerate(q)]
    d=[g]+a;Q=[b[i]+(d[i] if g else a[i]) for i in range(m)]
    if g:
        if c is None:C=2*d[m]
        else: Q.append(d[m]+(c+l[m])%10);C=None
    else:C=None if c is None else 2*((c+l[m])%10)
    return (Q,C),list(zip(l,h,d)),g
def canonical(q,c):
    A=[max(0,x-9) for x in q];B=[x-y for x,y in zip(q,A)]
    assert A[0]>0
    return int(''.join(map(str,A))+('' if c is None else str(c//2))+''.join(map(str,reversed(B))))
def folded(n):
    s=str(n);m=len(s)//2
    return [int(s[i])+int(s[-1-i]) for i in range(m)],(2*int(s[m]) if len(s)%2 else None)
def literal(p,r):
    n=canonical(*row(0,p,r))
    for t in range(3):
        q,c=row(t,p,r);assert folded(n)==(q,c) and n!=int(str(n)[::-1])
        Q,P,g=physical(q,c)
        if t<2: assert Q==row(t+1,p,r) and g==[1,0][t]
        # For p,r>=3, choose an interior two-cell loop away from either boundary.
        # If the other exponent is 0,1,2,3 the same full chronological loop holds.
        if p==3:
            i=6
            assert P[i]==P[i+2]
            Q0=q[:i]+q[i:i+2]+q[i:]
            assert (Q0,c)==row(t,p+1,r)
        if r==3:
            i=8+2*p
            assert P[i]==P[i+2]
            Q0=q[:i]+q[i:i+2]+q[i:]
            assert (Q0,c)==row(t,p,r+1)
        n+=int(str(n)[::-1])
def main():
    for p,r in product(range(4),repeat=2):literal(p,r)
    for p,r in ((4,0),(0,4),(4,4),(8,9)):literal(p,r)
    # Each fixed base p,r in {0,1,2,3} is exact. Every exponent >3
    # is obtained from base3 by repeating its interior two-cell full cut loop.
    # The two loops are disjoint and independent; the true endpoint/clock unchanged.
    # Therefore all p,r naturals by chronological Walk insertion, no finite-only extrapolation.
    print('PASS 60 original literal rows; all base cases and exact independent 2-cell full-port loops; GF antecedent, not recurrence')
if __name__=='__main__':main()
