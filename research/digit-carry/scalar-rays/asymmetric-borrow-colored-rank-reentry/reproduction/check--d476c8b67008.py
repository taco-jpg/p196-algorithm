"""Exact polynomial/carry verification; no solver or third-party dependencies.
All assertions of disjointness and width are affine in H and verified for H>=100.
Finite literal replay is a separate check, not an existence certificate.
"""
from fractions import Fraction as F
from collections import Counter
import json
from pathlib import Path

H0 = 100
CERT = json.loads(Path(__file__).with_name('certificates.json').read_text())

def p10(k): return F(10**k) if k >= 0 else F(1, 10**(-k))
def rr(x,r):
    assert 0 <= x < 10**r
    return int(str(x).zfill(r)[::-1]) if r else 0

def split(c):
    if not c: return 0,0
    v=0
    while c.denominator != 1:
        c *= 10; v -= 1
    u=int(c)
    while u%10==0: u//=10; v+=1
    return u,v

def ge(a,b): # affine integer positions (slope, offset)
    return a[0]>=b[0] and a[0]*H0+a[1]>=b[0]*H0+b[1]
def plus(a,b):return (a[0]+b[0],a[1]+b[1])
def minus(a,b):return (a[0]-b[0],a[1]-b[1])
def evalpos(a,H):return a[0]*H+a[1]
def value(cs,H):
    n=sum(c*10**(i*H) for i,c in enumerate(cs));assert n.denominator==1
    return int(n)
def poly(terms):
    out=[F(0)]*6
    for (j,k),a in terms:
        assert 0<=j<6
        out[j]+=a*p10(k)
    return tuple(out)

def signed_step(cs):
    chunks=[]; b=0
    for i,c in enumerate(cs):
        u,v=(int(c),0) if i==0 else split(c)
        if i==0:assert c==u
        t=u-b; out=int(t<0)
        r=len(str(t)) if i==5 and t>0 else max(1,len(str(abs(t))))
        assert i!=5 or t>0
        assert -10**r <= t < 10**r
        rho=rr(t+10**r*out,r)+out-10**r*b
        chunks.append(((i,v),r,u,b,out,rho)); b=out
    assert b==0 and chunks[0][0]==(0,0)
    for z,w in zip(chunks,chunks[1:]):assert ge(w[0],plus(z[0],(0,z[1])))
    W=plus(chunks[-1][0],(0,chunks[-1][1]))
    assert W[0]==5
    reversed_terms=[(minus(W,plus(e,(0,r))),rho) for e,r,u,b,d,rho in chunks]
    assert reversed_terms[-1][0]==(0,0)
    x=chunks[0][2]; y=chunks[-1][-1]
    assert x!=y
    g=max(1,len(str(abs(x)+abs(y))))
    assert all(ge(e,(0,g)) for e,r,u,b,d,rho in chunks[1:])
    assert all(ge(e,(0,g)) for e,a in reversed_terms[:-1])
    assert 0<abs(x-y)<10**g
    R=poly(reversed_terms)
    return tuple(a+b for a,b in zip(cs,R)),W

def check_reentry(t,cs,W,cert):
    B=(5,cert['B_offset']); e=(3,cert['e_offset']); S=cert['S']; p=cert['p']
    assert p==2 and W==plus(B,(0,2))
    h,x=divmod(S,10);x=-x
    assert 1<=h<=9 and -9<=x<0
    words=cert['words']; terms=[((0,0),x),((0,1),-h), (B,-x),(plus(B,(0,1)),h)]
    colors=[]
    for idx,w in enumerate(words):
        b=1;hist=Counter(); lo,hi=((0,2),e) if idx==0 else (e,B)
        prev=lo
        for j,k,a,inc in w:
            pos=(j,k)
            assert ge(pos,prev) and ge(hi,plus(pos,(0,1)))
            assert -9<=a<=9 and a!=0 and inc==b
            d=int(a<0)
            assert 0<=a-b+10*d<=9
            hist[a,b]+=1;b=d;prev=plus(pos,(0,1))
            terms.append((pos,a if idx==0 else -a))
        assert b==0
        colors.append(hist)
    assert colors[0]==colors[1]
    assert poly(terms)==cs
    terms.sort(key=lambda z:evalpos(z[0],H0));b=0;R=[];rhos=[];prev=(0,0)
    for pos,a in terms:
        assert ge(pos,prev);prev=plus(pos,(0,1))
        d=int(a-b<0);digit=a-b+10*d
        assert 0<=digit<=9
        rho=digit+d-10*b
        R.append((minus(W,plus(pos,(0,1))),rho));rhos.append((a,b,rho));b=d
    assert b==0 and prev==W and 1<=h<=9
    assert Counter(a for a,b,rho in rhos)==Counter(-a for a,b,rho in rhos)
    assert Counter(rho for a,b,rho in rhos)==Counter(-rho for a,b,rho in rhos)
    cs_next,W_again=signed_step(cs)
    assert W_again==W
    assert tuple(a+b for a,b in zip(cs,poly(R)))==cs_next
    assert ge(B,(4,-1))
    print(f" t={t}: B=5H+{B[1]}, e=3H{e[1]:+d}, S={S}, paired markers={sum(colors[0].values())}; exact polynomial and reversal PASS")

cs=(F(0),F(-1100),F(169400),F(-847,5000),F(0),F(11));states=[cs]
for t in range(70):
    nxt,W=signed_step(cs)
    if str(t) in CERT:check_reentry(t,cs,W,CERT[str(t)])
    cs=nxt;states.append(cs)
for H in (100,101,123,150,200):
    n=11*(10**(5*H)-10**(H+2))+169400*(10**(2*H)-10**(3*H-6))
    for t,cs in enumerate(states):
        assert n==value(cs,H)
        r=int(str(n)[::-1]);assert n!=r
        n+=r
print('PASS: symbolic disjoint/true-width/low-isolation proof for every H>=100, clocks 0..69; four exact rank re-entries; 355 independent literal states.')
