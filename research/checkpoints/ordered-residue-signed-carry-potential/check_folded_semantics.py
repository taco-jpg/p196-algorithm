#!/usr/bin/env python3
"""Finite implementation crosscheck; NOT an all-time orbit proof."""
from collections import Counter
from carry_cocycle_lp import f

def fold(n):
    d=list(map(int,str(n)));L=len(d);m=L//2
    return tuple(d[i]+d[L-1-i] for i in range(m)),d[m] if L%2 else 10

def quotient(q,c):
    m=len(q);l=[0]*(m+1);h=[0]*(m+1);a=[];b=[0]*m
    for i,x in enumerate(q):a.append((x+l[i])%10);l[i+1]=f(x,l[i])
    h[m]=l[m] if c==10 else f(2*c,l[m])
    ac=10 if c==10 else (2*c+l[m])%10
    for i in range(m-1,-1,-1):b[i]=(q[i]+h[i+1])%10;h[i]=f(q[i],h[i+1])
    g=h[0]
    if g==0:
        out=tuple(x+y for x,y in zip(a,b));center=ac
        bad=all(x<=9 for x in q) and (c==10 or c<=4)
    else:
        out=(a[0]+1,)+tuple(a[i]+b[i-1] for i in range(1,m))
        if c==10:center=b[-1]
        else:out+=(ac+b[-1],);center=10
        bad=q[0]==11 and all(x in (0,11) for x in q) and c in (0,10)
    return (out,center),g,bad

if __name__=='__main__':
    counts=Counter()
    for n in range(10,100000):
        m=n+int(str(n)[::-1]);q,c=fold(n);pred,g,bad=quotient(q,c)
        assert pred==fold(m),(n,m,q,c,pred,fold(m))
        assert g==len(str(m))-len(str(n)),(n,m,g)
        assert bad==(str(m)==str(m)[::-1]),(n,m,q,c,g,bad)
        counts[(c!=10,g)]+=1
    print('Verified 99,990 individual one-step arithmetic comparisons, not an orbit certificate.')
    print(dict(sorted(counts.items())))
