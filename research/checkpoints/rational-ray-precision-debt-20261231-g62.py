"""Deterministic exact checks of ray splice and precision debt. Not an existence search."""
from fractions import Fraction as F
from random import Random

def rev(x,w):
    assert 0<=x<10**w
    return int(str(x).zfill(w)[::-1]) if w else 0

def rho(q,n):
    D=10**n+1
    if q in (0,D): return q
    assert 0<q<D
    return 10**n-rev(q-1,n)

def high(U,h,q,D): return F(D*U+q,D*10**h)
def low(u,k,q,D): return F(D*u-10**k*q,D)

def minimal_high(X,D):
    h=0
    while (X*D*10**h).denominator!=1: h+=1
    return h

def minimal_low(Y,D):
    B=Y*D
    assert B.denominator==1 and B%D!=0
    B=int(B); k=0
    while True:
        a=10**k; q=(-pow(10,-k,D)*B)%D
        if 0<=B+a*q<D*a: return k,(B+a*q)//D,q
        k+=1

def J(X,n):
    D=10**n+1; h=minimal_high(X,D)
    A=int(X*D*10**h); U,q=divmod(A,D)
    assert q!=0
    return low(rev(U,h),h,rho(q,n),D)

def Jinv(Y,n):
    D=10**n+1; k,u,q=minimal_low(Y,D)
    return high(rev(u,k),k,rho(q,n),D)

def check():
    rng=Random(1961226); blocks=splices=endpoints=steps=0
    for n in range(1,4):
        D=10**n+1
        for q in range(1,D):
            assert rho(rho(q,n),n)==q
            for m in range(2*n+1):
                q2=q*10**m%D; M=(q*10**m-q2)//D
                assert rho(q2,n)==rho(q,n)*pow(10,-m,D)%D
                assert rev(M,m)==(rho(q2,n)*10**m-rho(q,n))//D
                blocks+=1
    for _ in range(25000):
        n=rng.randrange(1,7); D=10**n+1
        h,k,m=(rng.randrange(0,15) for _ in range(3)); L=h+k+m
        U=rng.randrange(10**h); u=rng.randrange(10**k)
        q=rng.randrange(1,D); q2=q*10**m%D
        X=high(U,h,q,D); Y=low(u,k,q2,D); N=X*10**L+Y
        assert N.denominator==1 and 0<=N<10**L
        Z=high(rev(u,k),k,rho(q2,n),D)
        W=low(rev(U,h),h,rho(q,n),D)
        assert J(X,n)==W and Jinv(Y,n)==Z
        assert Z*10**L+W==rev(int(N),L)
        H=max(minimal_high(X,D),minimal_low(Y,D)[0])
        if L>=2*H+n:
            assert (int(N)==rev(int(N),L))==(X==Z)
        splices+=1
        if N>=10**(L-1) and L>0:
            N2=int(N)+rev(int(N),L); g=len(str(N2))-L
            X2=(X+Z)/10**g; Y2=Y+W
            assert N2==X2*10**(L+g)+Y2
            if (Y2*D)%D!=0 and (X2*D*10**(H+g))%D!=0:
                h0=minimal_high(X,D); k0=minimal_low(Y,D)[0]
                h1=minimal_high(X2,D); k1=minimal_low(Y2,D)[0]
                A=int((X+Z)*D*10**H); c=0
                while c<H+g and A%10==0: A//=10; c+=1
                assert h1==H+g-c
                assert (L+g-h1-k1)-(L-h0-k0)==min(h0,k0)-k1+c
                if h0!=k0: assert c==0
                assert h0<=max(k0,k1)+n+1
                if L>=h0+k0 and L+g>=h1+k1:
                    assert 2*h0<=L+n+1+c
                steps+=1
    for _ in range(5000):
        n=rng.randrange(1,7); D=10**n+1
        h,k,m=(rng.randrange(1,10) for _ in range(3)); L=h+k+m
        U=rng.randrange(1,10**h-1); u=rng.randrange(10**k)
        q=rng.choice((0,D)); q2=D-q
        V=U+(1 if q==D else -1)
        X=high(U,h,q,D); Y=low(u,k,q2,D)
        assert X==high(V,h,q2,D)
        N=X*10**L+Y
        Z=high(rev(u,k),k,rho(q2,n),D)
        W=low(rev(V,h),h,rho(q2,n),D)
        assert N.denominator==1 and 0<=N<10**L
        assert Z*10**L+W==rev(int(N),L)
        endpoints+=1
    print(f'PASS: {blocks} pure-block identities; {splices} nondegenerate splices; {endpoints} endpoint retags; {steps} actual-step precision-debt identities.')

if __name__=='__main__': check()
