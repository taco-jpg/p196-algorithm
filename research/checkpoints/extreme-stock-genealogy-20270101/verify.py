#!/usr/bin/env python3
"""Exact extreme-stock ancestry, genuine decimal addition, true center. Python 3."""
from itertools import groupby, product
from random import Random
from collections import Counter

def fold(n):
    a=list(map(int,str(n)));m=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(m)), a[m] if len(a)%2 else None

def realize(q,d):
    a=[min(x,9) for x in q]; b=[x-y for x,y in zip(q,a)]
    return int(''.join(map(str,a+([] if d is None else [d])+b[::-1])))

def step(q,d):
    m=len(q);raw=q+(() if d is None else (2*d,))+q[::-1]
    c=0;digits=[];carries=[0]
    for x in raw:
        c,y=divmod(x+c,10);digits.append(y);carries.append(c)
    g=c
    if g:digits.append(1)
    a=digits[::-1];k=len(a)//2
    return tuple(a[i]+a[-1-i] for i in range(k)),a[k] if len(a)%2 else None,g,tuple(digits[:len(raw)]),carries

def runs(q):
    a=0;out=[]
    for v,G in groupby(q):
        n=len(list(G));out.append((a,a+n-1,v));a+=n
    return out

def mass(R):return sum(max(0,b-a-1) for a,b,v in R if v in (0,18))

def check(n,C):
    q,d=fold(n);z=n+int(str(n)[::-1]);Q,D,g,ds,cs=step(q,d);assert (Q,D)==fold(z)
    assert g==len(str(z))-len(str(n));C['integer_steps']+=1
    R=runs(q);S=runs(Q);m=len(q);L=2*m+(d is not None);parent={i:j for j,(a,b,v) in enumerate(R) for i in range(a,b+1)}
    used=set();birth=0;desc={}
    for a,b,s in S:
        k=b-a+1
        if s not in (0,18) or k<3:continue
        # Actual output pair i uses low digit i and old high digit i-g.
        # The overlap [a,b-g] has both raw emissions equal s/2.
        assert a>=g and b-g<m and b-g-a+1>=2
        ids={parent[i] for i in range(a,b-g+1)};assert len(ids)==1
        j=ids.pop();assert j not in used;used.add(j)
        l,r,v=R[j];h=r-l+1;assert v in (s,9)
        for i in range(a,b-g+1):
            assert ds[i]==ds[L-1-i]==s//2
            assert cs[i]==cs[L-1-i]==cs[i+1]==cs[L-i]
        if v==9:
            assert k<=h+g and k>=h-g
            if not g:assert (a,b)==(l,r)
            birth+=k-2;C['births']+=1;C[f'birth_{s}']+=1
        else:
            if g:
                assert a==l+1
                assert b==r or (r==m-1 and d is not None and b==r+1)
                assert k<=h-1+int(r==m-1 and d is not None)
            else:assert l<=a<=b<=r
            desc[j]=k;C['inherited']+=1
        C['long_descendants']+=1
    # Sharp bound using every long extreme parent (including those with no child).
    loss=0
    for j,(l,r,s) in enumerate(R):
        if s not in (0,18) or r-l+1<3:continue
        if g and not (r==m-1 and d is not None):loss+=1
        if j not in desc:C['extinct_or_short']+=1
    assert mass(S)<=mass(R)-loss+birth
    C['mass_checks']+=1;C['forced_loss']+=loss;C['birth_mass']+=birth
    C['growth']+=g;C['growth_even']+=g and d is None
    return z

def main():
    C=Counter();rng=Random(202701011603)
    # Exhaust double-emission triples and all adjacent compatible pairs.
    for digit in (0,9):
        T=[]
        for q,l,h in product(range(19),range(2),range(2)):
            lo,x=divmod(q+l,10);ho,y=divmod(q+h,10)
            if x==y==digit:T.append((q,l,h,lo,ho))
        assert len(T)==3
        pairs=[(a,b) for a,b in product(T,repeat=2) if a[3]==b[1] and b[4]==a[2]]
        assert len(pairs)==2 and all(a==b and a[1]==a[2]==a[3]==a[4] for a,b in pairs)
        print('double-emission digit',digit,'triples',T,'compatible pairs',pairs)
        C['local_pair_cases']+=len(T)**2
    # Random arbitrary canonical integers; structured coefficients heavily sample stocks.
    for _ in range(12000):
        L=rng.randrange(1,151);n=int(str(rng.randrange(1,10))+''.join(str(rng.randrange(10)) for _ in range(L-1)));check(n,C)
    for _ in range(12000):
        q=[rng.randrange(1,19)]
        for j in range(rng.randrange(1,13)):
            q.extend([rng.choice([0,18,9,2,4,8,10,12,14,16])]*rng.randrange(1,21))
        d=rng.choice([None]+list(range(10)));n=realize(q,d)
        for j in range(4):n=check(n,C)
    # Two genuinely safe clocks create an arbitrary-length NEW extreme reserve.
    # q = (1,10) (4,4,14,14)^k (0), true center 4.
    for k in [1,2,3,4,5,10,20,40,100,200,400]:
        q=(1,10)+(4,4,14,14)*k+(0,);n=realize(q,4)
        n=check(n,C);assert fold(n)==((3,0)+(9,)*(4*k)+(1,),8);assert str(n)!=str(n)[::-1]
        n=check(n,C);assert fold(n)==((6,0)+(18,)*(4*k)+(3,),6);assert str(n)!=str(n)[::-1];C['birth_families']+=1
    print(dict(sorted(C.items())))
if __name__=='__main__':main()
