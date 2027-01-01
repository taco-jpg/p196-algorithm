#!/usr/bin/env python3
"""Exact integer checks of radix polynomial laws, not an infinite emitter certificate."""
from fractions import Fraction
from random import Random
from collections import defaultdict

CLOCK = 'FFFGFFGFFFGG'
P = [10,10,9,8,10,14,6,2,6,8,6,2,6,14,10,8,9,10,10]

def val(a,x):
    return sum(Fraction(v)*x**i for i,v in a.items())

def add(*terms):
    d=defaultdict(int)
    for a in terms:
        for i,v in a.items(): d[i]+=v
    return {i:v for i,v in d.items() if v}

def mul(a,b):
    d=defaultdict(int)
    for i,v in a.items():
        for j,w in b.items(): d[i+j]+=v*w
    return {i:v for i,v in d.items() if v}

def coeffs(q,s):
    return {i:v-s for i,v in enumerate(q) if v!=s}

def step(q,k,physical=True,force=None):
    n=len(q);s=6+6*k;b=s-9*k
    L=[0 if physical else k];H=[0]*(n+1);H[n]=k
    u=[];v=[0]*n
    for a in q:
        z=a+L[-1];L.append(z//10);u.append(z%10)
    for i in range(n-1,-1,-1):
        z=q[i]+H[i+1];H[i]=z//10;v[i]=z%10
    g=H[0] if physical else force
    if physical:
        assert q[0]>0 and (g or v[0]>0)
    w=v if g==0 else [1 if physical else b]+v[:-1]
    out=[a+c for a,c in zip(u,w)]
    assert all(z==s for z in q[-3:]) and all(z==2*b for z in out[-2:])
    A=coeffs(q,s);A1=coeffs(out,2*b)
    B=coeffs(L[1:],k);C=coeffs(H[:-1],k)
    D=({-1:k,0:-k} if g==0 else {0:-b}) if physical else {}
    M={0:2} if not g else {0:1,1:1}
    R=add(mul(M,A),mul({1:1,0:-10},B),mul({g-1:1,g:-10},C),D)
    assert R==A1,(g,R,A1)
    for x in (Fraction(10),Fraction(1,10)):
        assert val(A1,x)==(1+x**g)*val(A,x)+(x-10)*val(B,x)+x**(g-1)*(1-10*x)*val(C,x)+val(D,x)
    return out,g,A,B,C,D

rng=Random(196)
for trial in range(300):
    k=rng.randrange(2);s=6+6*k;m=rng.randrange(2,25)
    head=[rng.randrange(1,19)]+[rng.randrange(19) for _ in range(m-1)]
    q=head+[s]*25
    n=2*len(q)+trial%2
    digits=[0]*n
    for i,a in enumerate(q):
        digits[n-1-i]=min(a,9);digits[i]=a-digits[n-1-i]
    if n%2: digits[n//2]=s//2
    N=int(''.join(map(str,reversed(digits))))
    A,g,*_=step(q,k)
    M=N+int(str(N)[::-1]);r=list(map(int,str(M)[::-1]))
    assert len(r)==n+g
    assert [r[i]+r[-1-i] for i in range(len(q))]==A
    if len(r)%2:assert 2*r[len(r)//2]==18-s

a=[6]*25+P+[6]*35;initial=a[:];odd=[];bounds=[]
for t,ch in enumerate(CLOCK):
    k=t%2;s=6+6*k
    odd.append(sum(v%2 for v in a))
    support=[i for i,v in enumerate(a) if v!=s]
    bounds.append((min(support)-34,max(support)-34))
    assert odd[-1]>0
    if max(support)-min(support)+1==22:
        assert a[min(support)]==a[max(support)]!=9
    a,*_=step(a,k,False,int(ch=='G'))
assert a==[6]*2+initial[:-2]
assert max(y-x+1 for x,y in bounds)==22

D={};M={0:1};phase=[]
for t,ch in enumerate(CLOCK):
    k=t%2;g=int(ch=='G');b=6-3*k
    mt={0:2} if not g else {0:1,1:1}
    dt={-1:k,0:-k} if not g else {0:-b}
    D=add(mul(mt,D),dt);M=mul(mt,M)
    phase.append((sum(v*pow(10,i,99) for i,v in M.items())%99,sum(v*pow(10,i,99) for i,v in D.items())%99))
assert D=={-1:77,0:60,1:-267,2:-485,3:-296,4:-64}
assert phase[-1]==(55,96)
assert [((33*r-44)%99) for r in (11,11,12)]==[22,22,55]

for k in (0,1):
    s=6+6*k;b=s-9*k
    for q in range(19):
        if q==s:continue
        for ell in (0,1):
            lo=(q+ell)//10;hi=(q+k)//10
            Fedge=lo-k
            if Fedge==0:
                assert hi==k and 2*(q-s)+ell-k!=0
            Gedge=lo-k+(q+k)%10-b
            assert (Gedge==0)==(q==15 if k==0 else q==3)

for gap in (22,23,24,26):
    a=[6]*100;b=a[:];c=a[:]
    a[20:39]=P;b[20+gap:39+gap]=P
    c[20:39]=P;c[20+gap:39+gap]=P
    for t,ch in enumerate(CLOCK):
        k=t%2;s=6+6*k
        assert c==[x+y-s for x,y in zip(a,b)]
        a,*_=step(a,k,False,int(ch=='G'))
        b,*_=step(b,k,False,int(ch=='G'))
        c,*_=step(c,k,False,int(ch=='G'))
    assert c==[x+y-6 for x,y in zip(a,b)]

print('PASS: 300 genuine decimal comparisons; polynomial recurrence; 12 pulse phases; edge law; two-pulse gaps 22,23,24,26')
print('odd pair coefficients per phase:',odd)
print('pulse support relative to initial center:',bounds)
print('macro boundary polynomial:',D)
print('mod99 phase multipliers/constants:',phase)
