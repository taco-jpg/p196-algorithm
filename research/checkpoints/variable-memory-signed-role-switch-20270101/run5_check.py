#!/usr/bin/env python3
"""Representative original-integer checks for full-cap alternating spill; no grid."""
def val(d):
    return sum(x*10**i for i,x in enumerate(d))
def rev(n):
    return int(str(n)[::-1])
def T(n):
    return n+rev(n)
def digs(n,m):
    return [n//10**i%10 for i in range(m)]
def borrows(D,a,m):
    f=0; out=[]
    for d,b in zip(digs(D,m),digs(a,m)):
        f=int(d-b-f<0);out.append(f)
    return out

def example(m,mode):
    Q=10**m; M=10*Q+1
    u=[0]+[-5 if i%2==0 else 0 for i in range(1,m)]
    for j in range(1,m//2,2):
        u[j]=-2 if j==1 else ((j//2+mode)%6)-2
        u[m-j]=1-u[j]
    U=val(u); V=val(u[::-1]); assert U+10*V==10
    ad=[1 if i%2==0 else 7 for i in range(m)]
    dd=[ad[m-1-i]-u[m-1-i] for i in range(m)]
    assert all(0<=d<=9 for d in dd)
    a,D=val(ad),val(dd)
    assert D<a and borrows(D,a,m)==[i%2 for i in range(m)]
    n=(Q-1)*(a*Q+D+1)
    K=(Q+U)//10; A=K-1
    assert K%10==8 and A//10**(m-1)==1 and A%100==47
    H=(Q-1)*K; z=T(n); w=T(z)
    assert z==M*H and len(str(n))==3*m and len(str(z))==3*m+1
    assert z//(Q-1)-1>=Q**2
    b=digs(A,m); f=0; fs=[]
    for j in range(m-1):
        f=int(9+b[j+1]-b[j]+f>=10);fs.append(f)
    C=val(fs[::-1]); assert w==M*(Q-1)*(K+Q-rev(A))-99*Q*C
    assert all(x!=rev(x) for x in (n,z,w))
    assert (w%M==0)==(C==0)
    assert (w%(Q-1)==0)==(C==0)
    assert (C==0)==(m==4)
    print(f'm={m}, mode={mode}: alternating full cap, exact dual-rank birth, quotient growth, safe 3 rows, carry exit={C!=0}: PASS')

for m,mode in [(4,0),(8,1),(12,4),(20,0),(40,3),(80,5)]:
    example(m,mode)
