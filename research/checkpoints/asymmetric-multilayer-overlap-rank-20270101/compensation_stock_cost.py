"""Exact physical replay of efficient signed rank compensation; not closure."""
from itertools import pairwise
from math import gcd
from compensated_rank import S,A,B,C,D,H,normalize,step,split,pad

def counts(m):
    if m%2:return [1]*m
    if m%4==2:return [int(i%2==0) for i in range(m)]
    c=[10*(i%2) for i in range(m)];c[0]=101;c[1]-=10;c[-1]-=10;return c

def plan(m):
    c=counts(m);Q=10**m-1;R=Q//gcd(Q,99)
    assert sum(a*10**i for i,a in enumerate(c))%R==0
    assert c[0]%2==1 and all(c[i]==c[-i%m] for i in range(m))
    wanted=[0]*m;wanted[0]=(c[0]-1)//2
    for e in range(1,(m+1)//2):wanted[e]=c[e]
    if m%2==0:assert c[m//2]%2==0;wanted[m//2]=c[m//2]//2
    if m%4:L=32;mult=1
    else:L=1+((25+m-1)//m)*m;mult=6
    g=gcd(L,m);copies=mult*(10**g-1)*(m//g)
    base=C+B+A+A+B+H+pad(L-23);assert len(base)==L
    slotsD=[[] for _ in range(m)];slotsH=[[] for _ in range(m)]
    for j in range(copies):
        slotsD[(j*L+12)%m].append(j)
        slotsH[(j*L+20)%m].append(j)
    ds=set();hs=set()
    for e,n in enumerate(wanted):
        assert len(slotsD[e])>=n and len(slotsH[e])>=n
        ds.update(slotsD[e][:n]);hs.update(slotsH[e][:n])
    P=[]
    for j in range(copies):
        P.extend(C+B+(D if j in ds else A+A)+B+(B+B if j in hs else H)+pad(L-23))
    assert len(P)==L*copies and len(ds)==len(hs)==sum(wanted)
    return P,sum(wanted)

def check(m):
    P,k=plan(m);q=bytearray(s[0] for s in P);r=bytearray()
    for s,t in pairwise(P+[S]):
        x=s[0]+s[1]-10*t[1];assert 0<=x<=18 and x==t[0]+t[2]-10*s[2];r.append(x)
    assert r[-1]==P[-1][0]+P[-1][1]-10*P[-1][2]==0
    N=normalize(q+q[::-1]);W=len(N);assert W==2*len(P)
    assert N==normalize(r+r[-2::-1]);Q=10**m-1
    for short,word in [(False,q),(True,r)]:
        source=split(word,short)
        assert source[-1] and source!=source[::-1] and len(source)==W-int(short) and step(source)==N
    widths=[]
    for t in range(7):
        assert N!=N[::-1]
        c=[0]*m
        for i,d in enumerate(N):c[i%m]+=d
        assert sum(d*10**i for i,d in enumerate(c))%Q==0,(m,t)
        widths.append(len(N)-W)
        if t<6:N=step(N)
    assert widths==[0,0,0,0,1,1,2]
    print('PASS',m,W,k,flush=True)

if __name__=='__main__':
    for m in range(3,33):check(m)
