"""Exact regression of separated reciprocal cyclotomic role/debt transport.
No infinite orbit avoidance is inferred from these tests.
"""
from math import lcm
import sys
sys.set_int_max_str_digits(0)

def rev(n, width=None):
    s = str(n)
    if width is not None:
        assert len(s) <= width
        s = s.zfill(width)
    return int(s[::-1])

def step(n):
    return n + rev(n)

def width(n):
    return len(str(n))

def raw(n):
    s = str(n)
    return tuple(int(x)+int(y) for x,y in zip(s,s[::-1]))

def phi(p):
    q=10**p
    return q*q-q+1

def params(p,r,pad):
    s=lcm(p,r)
    assert s//p%2==s//r%2==1
    L=3*s-1
    while (L-1-3*(p+r))//2<pad:
        s+=2*lcm(p,r); L=3*s-1
    return L

def transport(A,C,a,L,p,r):
    X=10**L; h=3*(p+r); G=(1+10**(3*p))*(1+10**(3*r))
    k=width(A-1); c=width(C); ap=L+k-a-h-c
    assert min(a,ap)>=k
    assert max(a,ap)+c-1+h<L
    assert c+abs(a-ap)<=min(3*p,3*(r-p))
    D=C*10**a*G; Dr=rev(C)*10**ap*G
    N=A*(X-1)-D
    assert width(N)==L+k
    At=A+10**k-rev(A-1)
    a2=min(a,ap); C2=C*10**(a-a2)+rev(C)*10**(ap-a2)
    assert rev(N)==(At-A)*(X-1)-Dr
    assert step(N)==At*(X-1)-C2*10**a2*G
    assert (A-1)%9==1
    assert rev(N)!=N
    return At,C2,a2

def run():
    bridges=clocks=partial=reb=post=0
    for p in range(2,27,2):
      for r in range(p+2,p+23,2):
        s=lcm(p,r)
        if s//p%2!=1 or s//r%2!=1 or r%p==0:continue
        for pad in (12,19):
          L=params(p,r,pad); X=10**L; h=3*(p+r); P=10**(3*p); R=10**(3*r); G=(1+P)*(1+R)
          for A0 in (1,12):
            k0=0 if A0==1 else width(A0-1)
            a=(L+k0-1-h)//2; assert 2*a+h==L+k0-1
            U=10**a
            n=A0*(X-1)-U*(1+P); m=A0*(X-1)-U*(1+R)
            assert width(n)==width(m)==L+k0
            assert raw(n)==raw(m) and step(n)==step(m)
            assert rev(n)!=n and rev(m)!=m
            assert (10*n+11*A0)%phi(p)==(10*m+11*A0)%phi(r)==0
            assert (10*n+11*A0)%phi(r)!=0 and (10*m+11*A0)%phi(p)!=0
            A=2 if A0==1 else 101; C=1
            N=step(n); assert N==A*(X-1)-U*G
            bridges+=1
            limit=3 if A0==1 else 12
            for t in range(1,limit+1):
                k=width(A-1);c=width(C);ap=L+k-a-h-c
                D=C*10**a*G
                assert N==A*(X-1)-D and rev(N)!=N
                assert (10*N+11*A)%phi(p)==(10*N+11*A)%phi(r)==0
                for j in range(min(a,ap),max(a,ap)+c):
                    jstar=L+k-1-j-h
                    if jstar<0:continue
                    cj=C*10**a//10**j%10; cs=C*10**a//10**jstar%10
                    if cj and cs<9:
                        V=N-(1+P)*(10**jstar-10**(j+3*r))
                        assert width(V)==width(N) and raw(V)==raw(N) and step(V)==step(N)
                        assert (10*V+11*A)%phi(p)==0
                        partial+=1
                if A0==1:
                    assert ap==a+1
                    for rank,F,other in [(p,1+P,r),(r,1+R,p)]:
                        V=A*(X-1)-11*C*10**a*F
                        assert raw(V)==raw(N) and step(V)==step(N) and rev(V)!=V
                        assert (10*V+11*A)%phi(rank)==0 and (10*V+11*A)%phi(other)!=0
                if t<limit:
                    A,C,a=transport(A,C,a,L,p,r); N=step(N);clocks+=1
            if A0==12:
                assert (A,C)==(5000006,907808)
                D=C*10**a*G; L2=L+5; X2=10**L2
                V=12*(X2-1)-D-(10**7-100)
                assert width(V)==width(N)==L+7
                assert raw(V)==raw(N) and step(V)==step(N) and rev(V)!=V
                Dr=100*rev(D,L2)
                W=step(V)
                assert W==101*(X2-1)-D-Dr-(10**7-100)-(X2-X)
                assert rev(W)!=W
                assert str(W)[0:8]=='10000000' and str(W)[-8:]=='89999999'
                reb+=1
                assert all((10*V+101199120)%phi(rank)==0 for rank in (p,r))
                assert all((10*W+110000011)%phi(rank)==0 for rank in (p,r))
                if min(3*p,3*(r-p))>=7:
                    assert D+Dr==1716517*10**a*G
                    for rank,F,other in [(p,1+P,r),(r,1+R,p)]:
                        Z=W-F*10**(a+3)*(1-10**(3*other))
                        assert width(Z)==width(W) and raw(Z)==raw(W) and step(Z)==step(W)
                        assert rev(Z)!=Z
                        assert (10*Z+110000011)%phi(rank)==0 and (10*Z+110000011)%phi(other)!=0
                        post+=1
    print(f'PASS {bridges} cross-rank births, {clocks} separated physical transitions, {partial} digit-row transfers, {reb} exact 12-clock reblocks and signed collar returns, {post} post-reblock reciprocal role transfers')
if __name__=='__main__':run()
