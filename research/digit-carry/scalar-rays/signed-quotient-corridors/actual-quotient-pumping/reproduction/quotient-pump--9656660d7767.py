"""Exact padded-quotient periodic pair pumping, arbitrary widths (paper proof in README)."""
from collections import Counter
from random import Random
from itertools import product
R=25; H=12
# a pair code 10*low+high; center=-1 for even padded quotient width.
def decode(P,B,S,c,r):
    W=P+B*r+S
    a=[x//10 for x in W]+([] if c<0 else [c])+[x%10 for x in W[::-1]]
    return int(''.join(map(str,a[::-1]))),len(a)
def physical(P,B,S,c,r):
    K,M=decode(P,B,S,c,r); N=11*K
    if not K or len(str(N))!=M+1:return None
    a=list(map(int,str(K).zfill(M)[::-1])); C=[0];prev=0
    for x in a+[0]:C.append((x+prev+C[-1])//10);prev=x
    k=C[M:0:-1];b=[0];d=[]
    for x,y,z in zip(a,a[::-1],k):
        s=x+y-9*z+b[-1];b.append(s//10);d.append(s%10)
    T=[x+y for x,y in zip(b,b[::-1])]
    K1=(N+int(str(N)[::-1]))//11;N1=11*K1
    assert K1==int(''.join(map(str,[b[-1]]+d[::-1])))
    M1=len(str(N1))-1;g=M1-M;assert g in (0,1)
    d=list(map(int,str(K1).zfill(M1)[::-1]));W=tuple(10*d[i]+d[M1-1-i] for i in range(M1//2));c1=d[M1//2] if M1%2 else -1
    return W,c1,g,min(T)>=0,any(C),str(N1)!=str(N1)[::-1]
def canon(P,B,S):
    # Absorb exact complete copies from each side, without rotations.
    p=len(B);gain=0
    while len(P)>=p and P[-p:]==B:P=P[:-p];gain+=1
    while len(S)>=p and S[:p]==B:S=S[p:];gain+=1
    return P,B,S,gain
def edge(P,B,S,c):
    f=physical(P,B,S,c,R)
    if f is None:return None
    W,c1,g,ok,charge,safe=f; p=len(B);a=len(P)+H*p
    Q,D,U=W[:a],W[a:a+p],W[a+p:]
    Q,D,U,absorb=canon(Q,D,U)
    return (Q,D,U,c1),absorb-2*H,g,ok,charge,safe
def audits(n=10000):
    rng=Random(19620270101); valid=0;hist=Counter();gate=0
    for _ in range(n):
        def word(m):return tuple(rng.randrange(100) for i in range(m))
        P,B,S,c=word(rng.randrange(5)),word(rng.randrange(1,7)),word(rng.randrange(5)),rng.randrange(-1,10)
        st=edge(P,B,S,c)
        if st is None:continue
        valid+=1;(Q,D,U,c1),gain,g,ok,charge,safe=st
        gate+=ok and charge and safe
        for r in (R+1,R+3,R+11):
            f=physical(P,B,S,c,r)
            assert f==(Q+D*(r+gain)+U,c1,g,ok,charge,safe),(P,B,S,c,r,st,f)
        hist[(c>=0,g,c1>=0)]+=1
    print('audits',valid,'gate',gate,'width classes',dict(hist))

if __name__=='__main__':audits()
