"""Exact physical cross-width coalescence with rank gain; no all-time claim."""
from math import gcd
import sys
if hasattr(sys, 'set_int_max_str_digits'): sys.set_int_max_str_digits(0)

S=(1,0,-1)
C=(S,(2,-1,-1),(1,-1,0),(9,-1,1),(18,0,0),(9,1,-1),(0,0,0))
A=(S,(1,-1,0))
B=(S,(2,-1,-1),(1,-1,0))

def value(ds):
    v=0
    for d in reversed(ds): v=10*v+d
    return v

def rev(v): return int(str(v)[::-1])

def split(p,short):
    lo=[x//2 for x in p]; hi=[x-y for x,y in zip(p,lo)]
    if short:
        assert lo[-1]==hi[-1]==0
        return lo+hi[-2::-1]
    return lo+hi[::-1]

def family(m,d):
    assert 1<=d<m and m%d==0
    l=1+((8+m-1)//m)*m
    z=l-7
    P=C+(B if z%2 else ())+A*((z-3*(z%2))//2)
    assert len(P)==l and gcd(l,m)==1
    Q=[];R=[]
    for (q,a,b),(p,u,v) in zip(P,P[1:]+P[:1]):
        r=q+a-10*u
        assert 0<=q<=18 and 0<=r<=18 and r==p+v-10*b
        Q.append(q);R.append(r)
    assert R[-1]==0 and P[-1][0]+P[-1][1]-10*P[-1][2]==0
    n=9*m; h=l*n; W=2*h
    states=P*n
    q=Q*n; r=R*n
    fullq=q+q[::-1]; fullr=r+r[-2::-1]
    c=[x[1] for x in states]+[x[2] for x in states[::-1]]+[0]
    assert len(c)==W+1 and c[0]==c[W]==0
    assert all(fullq[i]+c[i]-10*c[i+1]==(fullr[i] if i<W-1 else 0) for i in range(W))
    M=value(fullq); assert M==value(fullr)
    mod=10**m-1; small=10**d-1
    assert M%mod==0 and len(str(M))==W
    assert str(M)[:5]=='12208' and str(M)[-5:]=='89121'
    M1=M+rev(M); assert M!=rev(M) and M1!=rev(M1) and len(str(M1))==W
    out=[]
    for short,p,i in [(False,q,1),(True,r,0)]:
        ds=split(p,short); L=len(ds); base=value(ds)
        assert len(str(base))==L and base%mod==0
        s=d*l; j=L-1-i
        assert i+s<h-1 and p[i]==p[i+s]
        # Opposite pair perturbations preserve the exact folded word.
        for k,delta in [(i,1),(i+s,-1)]:
            ds[k]+=delta;ds[L-1-k]-=delta
        assert all(0<=x<=9 for x in ds) and ds[-1]>0
        N=value(ds)
        assert N-base==(1-10**s)*(10**i+10**(j-s))
        assert N%small==0 and N!=rev(N) and N+rev(N)==M
        if short and m==2:
            assert N%mod==0 # odd-width forced rank two in this case
        else:
            assert N%mod!=0
        out.append(N)
    return out,M,M1

if __name__=='__main__':
    cases=0
    for m in range(2,25):
        for d in range(1,m):
            if m%d==0:
                family(m,d);cases+=1
    print('PASS',cases,'rank pairs; exact signed carries, both physical widths, original step twice, rank and safety')
