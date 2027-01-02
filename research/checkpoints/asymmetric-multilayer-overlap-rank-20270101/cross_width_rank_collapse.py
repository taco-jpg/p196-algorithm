"""Exact block algebra for the entire cross_width_rank family. No all-time claim."""
from math import gcd
import sys
if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
def val(s): return int(s[::-1])
def rev(n): return int(str(n)[::-1])
def R(n,l): return int(str(n).zfill(l)[::-1])
def check(m,l,n):
    z=l-7;b=z%2;a=(z-3*b)//2
    assert a>=0 and l>=9 and gcd(l,m)==1 and n%(9*m)==0
    x=10**l;H=x**n;S=(H-1)//(x-1);Q=10**m-1
    assert S%Q==0 and H%Q==1
    P=[1,2,1,9,18,9,0]+[1,2,1]*b+[1,1]*a
    q=P*n;N=0
    for c in reversed(q+q[::-1]): N=10*N+c
    W=2*l*n
    U=['1219801','2439602','4879204','8660597']
    V=['0980221','1960442','3920884','7949579']
    T=['121','242','484','869']; D=['1','2','4','8']
    for t in range(4):
        u=val(U[t]+T[t]*b+D[t]*(2*a));v=val(D[t]*(2*a)+T[t]*b+V[t])
        assert N==(u+H*v)*S and N%Q==0
        assert len(str(N))==W and N!=rev(N)
        N+=rev(N)
    u=val('8420095'+'838'*b+'7'*(2*a));v=R(u,l)
    assert N==(u+H*v)*S+H*H-1 and len(str(N))==W+1 and N!=rev(N) and N%Q==0
    alpha=11*u//x;beta=11*v//x
    assert alpha==(8 if a else 9) and beta==9
    u5=11*u-alpha*(x-1);v5=11*v-9*(x-1)
    N+=rev(N)
    assert N==(u5+H*v5)*S+9*H*H-alpha+(alpha-9)*H
    assert N%Q==0 and len(str(N))==W+1 and N!=rev(N)
    assert R(u5-alpha,l)-R(u5,l)==(99-10*alpha)*10**(l-2)
    assert R(v5+alpha-9,l)-R(v5,l)==(alpha-9)*10**(l-1)
    K=u5+10*R(v5,l)+H*(v5+10*R(u5,l))
    N+=rev(N)
    assert 10*N==10*K*S+(189-10*alpha)*H*H+90-10*alpha+20*(alpha-9)*H
    assert (10*N-99)%Q==0 and gcd(N,Q)==gcd(99,Q)
    assert len(str(N))==W+2 and N!=rev(N)
if __name__=='__main__':
    cases=0
    for m in range(3,16):
        for l in range(9,16):
            if gcd(l,m)==1:
                check(m,l,9*m);cases+=1
    print('PASS',cases,'coprime rank/block pairs, exact original six steps and rank-collapse identity')
