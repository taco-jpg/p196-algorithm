#!/usr/bin/env python3
"""Literal independent integer controls; all-width proof in README."""
import random,sys
sys.set_int_max_str_digits(0)
def U(a,B): return 11*a*B+100-11*a
def construct(r,a,b):
    B=10**r;Y=10*B*B;m=len(b)
    return U(a[-1],B)*Y**m+sum((U(a[k],B)+B*U(b[k],B))*Y**k for k in range(m))
def transfer(r,a,b):
    B=10**r;Y=10*B*B;m=len(b);D=[];prev=0
    for k in range(m):
        j=m-1-k
        A=int(a[j]>=b[j]);C=int(b[j]>=a[j+1]);delta=a[k]-a[m-k]
        alpha=11*b[k]+1090-110*b[j]-1089*A
        beta=209+11*delta-11*b[k]+110*b[j]-99*C
        gamma=100-11*delta
        t,d=divmod(alpha,10)
        v=d*B*B+beta*B+gamma+prev
        assert 0<=v<Y
        D.append(v);prev=t
    delta=a[-1]-a[0]
    H=(109+11*delta)*B+100-11*delta+prev
    return H*Y**m+sum(v*Y**k for k,v in enumerate(D))
def audit(r,a,b):
    n=construct(r,a,b);v=transfer(r,a,b)
    assert n+int(str(n)[::-1])==v
    assert len(str(n))==(2*r+1)*len(b)+r+2
    assert len(str(v))==len(str(n))+int(a[-1]>=a[0])
    assert str(n)!=str(n)[::-1]
    if a[-1]>=a[0]: assert str(v)!=str(v)[::-1]
    if len(set(a))==len(set(b))==1:
        aa,bb=a[0],b[0];B=10**r;Y=10*B*B;G=(Y**len(b)-1)//(Y-1)
        alpha=1090-99*bb-1089*int(aa>=bb)
        beta=209+99*bb-99*int(bb>=aa)
        t,d=divmod(alpha,10);D=d*B*B+beta*B+100+t
        assert v==(109*B+100+t)*Y**len(b)+D*G-t
def collapse(k,m,delta):
    X=1000**(k-1);B=10000*X;Y=10*B*B
    P=28+28400*(X-1)//999;Q=48+41900*(X-1)//999
    U=lambda a,p:11*a*B+100*p+100-11*a
    n=(U(2,P)+B*U(1,Q))*((Y**m-1)//(Y-1))+U(2+delta,P)*Y**m
    v=(1099990000*X*Y**m+8900)//999+11*delta*(B-1)*(Y**m-1)
    assert n+int(str(n)[::-1])==v
    assert len(str(v))==len(str(n))+1 and str(n)!=str(n)[::-1] and str(v)!=str(v)[::-1]
    if delta==0:
        e=k-1+(2*k+1)*m
        assert str(v)=="110"+"109"*e+"1100"
        w=v+int(str(v)[::-1]);assert str(w)=="111"+"299"*e+"2111" and str(w)==str(w)[::-1]
if __name__=="__main__":
    count=0
    for r in (4,7,13):
      for m in (1,2,5):
        for a in range(1,10):
          for b in range(1,10):
            audit(r,[a]*(m+1),[b]*m);count+=1
    rng=random.Random(196)
    for _ in range(1000):
        r=rng.randrange(4,24);m=rng.randrange(1,14)
        a=[rng.randrange(1,10) for _ in range(m+1)];b=[rng.randrange(1,10) for _ in range(m)]
        audit(r,a,b);count+=1
    print(count,"general literal controls PASS")
    for k in (1,2,5,12):
      for m in (1,2,5):
        for d in range(8):collapse(k,m,d)
    print("96 rank-three collapse literal controls")
