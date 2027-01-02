"""Exact physical checks for compensated cross-width rank retention (not closure)."""
from itertools import pairwise
S=(1,0,-1); J=(2,-1,-1); K=(1,-1,0)
A=(S,K); B=(S,J,K); D=(S,J,J,K); H=(S,J,J,J,J,K)
C=(S,J,(1,-1,0),(9,-1,1),(18,0,0),(9,1,-1),(0,0,0))
def normalize(q):
    a=bytearray(); c=0
    for x in q:
        c,d=divmod(x+c,10);a.append(d)
    if c:a.append(c)
    return a
def step(a):return normalize(x+y for x,y in zip(a,reversed(a)))
def residue(a,Q):
    v=0
    for d in reversed(a):v=(10*v+d)%Q
    return v
def split(q,short):
    a=bytearray(x//2 for x in q);b=bytearray(x-y for x,y in zip(q,a))
    if short:assert a[-1]==b[-1]==0;return a+b[-2::-1]
    return a+b[::-1]
def pad(n):
    b=n%2;assert n>=3 or n in (0,2)
    return B*b+A*((n-3*b)//2)
def block(m,p,tile):
    L=6*m;return pad(p)+tile+pad(L-p-len(tile))
def check(m):
    Q=10**m-1; Qp=Q//(99 if m%2==0 else 9);k=(Qp-1)//2;L=6*m
    c=block(m,0,C);d=block(m,2*m-2,D);a=block(m,2*m-2,A+A)
    h=block(m,2*m-3,H);b=block(m,2*m-3,B+B)
    P=c*Q+d*k+a*(Q-k)+b*k+h*(Q-k)
    q=bytearray(x[0] for x in P);r=bytearray()
    for s,t in pairwise(P+(S,)):
        x=s[0]+s[1]-10*t[1]
        assert 0<=x<=18 and x==t[0]+t[2]-10*s[2];r.append(x)
    assert r[-1]==P[-1][0]+P[-1][1]-10*P[-1][2]==0
    N=normalize(q+q[::-1]);W=len(N);assert W==6*Q*L
    assert N==normalize(r+r[-2::-1])
    for short,word in [(False,q),(True,r)]:
        source=split(word,short);assert source[-1] and source!=source[::-1]
        assert len(source)==W-int(short) and step(source)==N
    widths=[]
    for t in range(7):
        assert N!=N[::-1] and residue(N,Q)==0,(m,t,residue(N,Q))
        widths.append(len(N)-W)
        if t<6:N=step(N)
    assert widths==[0,0,0,0,1,1,2]
    print('PASS',m,'width',W,'replacements',k,flush=True)
if __name__=='__main__':
    for m in (3,4):check(m)
