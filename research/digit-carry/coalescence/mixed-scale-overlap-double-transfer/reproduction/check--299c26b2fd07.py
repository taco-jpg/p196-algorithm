"""Literal guarded overlap and synchronized finite orbit regression checks."""
from random import Random

def R(n,w=None):
    if w is None: return int(str(n)[::-1])
    assert 0<=n<10**w
    return int(str(n).zfill(w)[::-1])

def correction(b,ks):
    B=10**b; r=len(ks); D=ks[0]-1
    assert r>=2 and ks[0]>=1 and all(k>=0 for k in ks[1:]) and sum(ks)<=B
    P=sum(k*(B**j-1) for j,k in enumerate(ks,1))
    e=R(D,b)-D
    s=R(D,b)+sum(R(k,b) for k in ks[1:])-R(sum(ks)-1,b)
    rhs=B**(r-1)*(B**2-1)+sum((B**j-1)*(B**(r-1)*k-B**(r-j)*R(k,b)) for j,k in enumerate(ks[1:],2))+B**r*s-B**(r-1)*(B-1)*e
    assert B**(r-1)*P+R(P,(r+1)*b)==rhs
    return P,e,s

def packet(b):
    assert b>=1 and b%2==1
    B=10**b
    c=lambda i: int(i%4 in (0,1))
    X=sum((7 if c(i+1) else 2)*10**i for i in range(2*b))
    H=X//B
    D=1 if b==1 else 10**(b-1)+1
    P,e,s=correction(b,[D+1,H]); assert e==s==0
    assert X==B*H+B-1-R(H,b)
    assert R(X,2*b)==B**2-1-X
    Y=2*X+1
    assert R(Y,2*b)==Y
    Q=[B*P,(B**2-1)*(X+1),(B**2-1)*(Y+1),B**4-1]
    for t in range(3): assert Q[t]+R(Q[t],4*b)==Q[t+1]
    assert all(0<=v<B**4 for v in Q)
    return Q

CAPS=[(129880,198701),(237771,287622),(464553,465354),(918117,820818)]

def orbit(bs):
    assert bs and all(b%2 and b>=1 for b in bs)
    starts=[]; a=6
    for b in bs:
        starts.append(a); a+=4*b+1
    L=2*a+1; ns=[]
    for t,(u,v) in enumerate(CAPS):
        assert u!=R(v,6)
        n=u*10**(L-6)+v
        for b,p in zip(bs,starts):
            q=L-4*b-p
            assert p>=6 and p+4*b<=q and q+4*b<=L-6
            n+=packet(b)[t]*(10**p+10**q)
        assert len(str(n))==L and n!=R(n)
        ns.append(n)
    for t in range(3): assert ns[t]+R(ns[t])==ns[t+1]
    return ns

if __name__=='__main__':
    rng=Random(196)
    for _ in range(1200):
        b=rng.randrange(1,8); B=10**b; r=rng.randrange(2,8)
        cuts=sorted([0,B]+[rng.randrange(B+1) for _ in range(r-1)])
        ks=[y-x for x,y in zip(cuts,cuts[1:])]
        if not ks[0]:
            ks[0]=1; j=next(i for i in range(1,r) if ks[i]); ks[j]-=1
        correction(b,ks)
    families=[[b] for b in range(1,40,2)]+[[1,3],[1,3,5],[3,7,11],[1,3,5,7,9,11],[1,5,13,21]]
    for bs in families: orbit(bs)
    print('PASS: 1200 guarded identities; %d synchronized families; %d literal clocks.'%(len(families),3*len(families)))
    for t,n in enumerate(orbit([1,3])): print(t,n)
