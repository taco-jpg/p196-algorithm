#!/usr/bin/env python3
"""Independent finite literal checks of paper formulas (not an all-time proof)."""
def rev(n):
    return int(str(n)[::-1])

def step(n):
    return n + rev(n)

def check(p,u,w):
    q=10**p
    h=q//10
    x=q**u
    t=x//q
    z=q**w
    d=int("35"+"45"*((p-3)//2)+"6")
    l=11*q//10-rev(d)
    s=(x-1)//(q-1)
    n0=(q-1)*(d*x*z*s+1)
    n1=(q-1)*(x*x*z+d*x*z*s+l*s+1)
    n=11*((q-1)*x*x*z+(d-q)*x*z*(x-1)+l*(x-1))
    assert step(n0)==n1 and step(n1)==n
    assert n==(39*h+5)*x*x*z+(71*h-16)*x*z+(49*h+17)*(x-1)
    m=(38*h+2)*x*x*z+(q*q-3*q+2*h-12)*x*z+(9*h+6)*x+10*t-19*h-7
    W=(78*h-89)*x*x*z+(32*h+78)*x*z+(98*h-76)*x+h+76
    assert len(str(n))==len(str(m))==(2*u+w+1)*p+1
    assert step(n)==step(m)==W
    assert all(v!=rev(v) for v in (n0,n1,n,m,W))
    assert sum(map(int,str(W)))==18*(p+1)
    assert len(str(step(W)))==len(str(W))+1 and step(W)%10==3
    assert (m%(x-1)==0)==((w+1)%u==0)
    assert m==(x-1)*((38*h+2)*z*(x+1)+(q*q-3*q+2*h-12)*z+9*h+6+q+1)+(z-t)*(q*q+q-10)
    if (w+1)%u==0:
        k=(w+1)//u
        A=(38*h+2)*t+q-3
        B=(2*h-12)*t
        C=9*h+6
        K=A*sum(x**i for i in range(k+1))+B*sum(x**i for i in range(k))+C+4
        assert m==(x-1)*K

if __name__=="__main__":
    count=0
    for p in range(3,20,2):
        for u in range(3,16,2):
            for w in range(2,24,2):
                check(p,u,w)
                count+=1
    print(f"{count} exact literal cases PASS")
