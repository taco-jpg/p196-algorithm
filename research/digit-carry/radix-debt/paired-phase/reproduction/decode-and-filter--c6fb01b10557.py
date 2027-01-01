"""Exact rational source reader, finite raw-profile decoder and rate sieve."""
from fractions import Fraction as Q
from math import gcd, prod
from random import Random


def read_profile(X,Y,n):
    X,Y=Q(X),Q(Y)
    if X.denominator!=1 or (Y*10**n).denominator!=1:
        return None
    X=int(X); out=[]
    for _ in range(n):
        z=[d for d in range(-9,10) if (X-d)%10==0 and abs(10*Y-d)<1]
        if len(z)!=1:return None
        d=z[0];out.append(d+9);X=(X-d)//10;Y=10*Y-d
    return tuple(out) if X==0 and Y==0 else None


def recover(clock,u,v,s):
    assert len(clock)==len(u)==len(v) and all(g in (0,1) for g in clock)
    M,H,U,V=Q(1),Q(1),Q(0),Q(0)
    for g,a,b in zip(clock,u,v):
        A,B=(11,Q(11,10)) if g else (2,Q(2))
        M,H,U,V=A*M,B*H,A*U+a,B*V+b
    return -U/(M-Q(10)**s),-V/(H-Q(10)**(-s))


def unit10(n):
    n=abs(n);assert n
    for p in (2,5):
        while n%p==0:n//=p
    return n


def filters(T,G,rates=None):
    assert 0<=G<=T and T>0
    rates=list(range(G//2+1)) if rates is None else sorted(set(rates))
    assert all(0<=2*s<=G for s in rates)
    M=2**(T-G)*11**G
    out=[]
    for s in rates:
        dL,dR=M-10**s,M-10**(G-s)
        W=prod(abs(10**s-10**r) for r in rates if r!=s)
        out.append((s,dL,dR,dL//gcd(dL,W),unit10(dR)//gcd(unit10(dR),unit10(W))))
    return M,out


def controls():
    rng=Random(196);n=0
    for _ in range(12000):
        m=rng.randrange(1,81);q=tuple(rng.randrange(19) for _ in range(m))
        X=sum((z-9)*10**i for i,z in enumerate(q));Y=sum(Q(z-9,10**(i+1)) for i,z in enumerate(q))
        assert read_profile(X,Y,m)==q;n+=1
        # A half-integer left residue is invalid regardless of reciprocal value.
        assert read_profile(X+Q(1,2),Y,m) is None
    print('paired decoder controls',n)
    X=-54995353768271463757702442268
    Y=Q(-17244883937347085435369050011,20000000000000000000000000000)
    q=read_profile(X,Y,32)
    assert q==(1,3,7,7,5,5,7,9,12,11,3,2,6,3,15,7,2,7,11,12,11,5,4,6,14,9,9,4,4,9,9,9)
    print('P29 exact inverse profile',q)
    M,out=filters(11,4)
    assert M==1874048 and [z[3] for z in out]==[1874047,937019,936974] and [z[4] for z in out]==[116503,234131,468487]
    print('T11 G4 rate divisors',out)
    M,out=filters(24,6)
    print('T24 G6 rate divisors',out)

if __name__=='__main__':
    import sys
    if len(sys.argv)==3:print(filters(int(sys.argv[1]),int(sys.argv[2])))
    else:controls()
