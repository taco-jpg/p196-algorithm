#!/usr/bin/env python3
"""Exact integer representative checks for a variable overlap signed switch, not a rank search."""
from hashlib import sha256

def val(ds): return sum(d*10**i for i,d in enumerate(ds))
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def palindrome(n): return n==rev(n)

def cap(k,p):
    assert k%2==0 and 1<=p<=k//2-1
    e=[int(1<=i<=p)-int(k-p<=i<k) for i in range(k)]
    m=[0]*k; m[0]=m[p]=1; m[-1]=-2
    a=[0]*k; d=[0]*k
    a[0],a[-1]=8,6
    for i in range(1,k//2):
        j=k-1-i; v=e[i]-m[j]
        a[i]=4+max(v,0);a[j]=4+max(-v,0)
    for i in range(k): d[i]=9+m[i]-a[i]
    assert all(0<=x<=9 for x in a+d)
    assert [a[i]+d[k-1-i] for i in range(k)]==[9+x for x in e]
    c=[]; prev=0
    for i in range(k):
        prev=(a[i]+d[i]+prev)//10;c.append(prev)
    assert c==[1]*(k-1)+[0]
    return val(a),val(d),c

def case(r,k,p,low_half):
    assert r%2==k%2==0 and r>=k+2
    assert len(low_half)==(r-k)//2
    mid=low_half+[9-x for x in low_half[::-1]]
    M=val(mid); R=10**r; X=10**k; P=10**p; J=10**(k-p-1); A=X//10
    assert P*J==A
    V=(P-1)*(J-1)//9
    vr=int(str(V-1).zfill(k-1)[::-1]); L=vr-V
    assert 90*L==70*A+20*J-79*P-20
    alpha,beta,c=cap(k,p); H=alpha*R+X*M+beta; n=(R+1)*H
    S=step(H); assert S==10*(A-V)*R+V-1
    B=val(c[::-1]); assert B==(X-10)//9
    N=(10*R-1)*((A-V)*R-V+1)
    assert step(n)==N==(R+1)*S-99*(R//10)*B
    # target canonical width, carry and safety; the rank changes literally.
    assert len(str(n))==len(str(N))==2*r+k
    assert n%(R+1)==0 and N%(10*R-1)==0
    assert N%(R+1)!=0 and N%(10*R+1)!=0
    assert all(not palindrome(x) for x in (n,N,step(N)))
    Z=step(N); z2=10*(A+L); z1=7*A+2*(P+J)+18; z0=-L-A//10-2
    assert Z==z2*R*R+z1*R+z0
    assert z2+10*z1+100*z0==99*P
    assert z2-10*z1+100*z0==-140*A-40*J+59*P-360
    assert Z%(10*R-1)!=0
    q=[int(x)+int(y) for x,y in zip(str(N),str(N)[::-1])]
    assert q[r]==17 and q[0] in (16,17)
    assert str(Z)[0]=='1' and str(Z)[-1] in '67'
    residue=z2-10*z1+100*z0
    assert -10*R-1 < residue-990*((10**(k-2)-1)//9)<=residue<0
    print(f'r={r} k={k} p={p} carries={sum(c)} width={len(str(n))} safe 3 rows, physical rank switch and residuals PASS')
    return n,N,Z

if __name__=='__main__':
    case(6,4,1,[4])
    case(12,8,3,[0,9])
    case(38,20,7,[i%10 for i in range(9)])
    case(102,80,39,[9,0,5,1,8,4,6,2,7,3,1])
    print('all exact representative checks passed')
