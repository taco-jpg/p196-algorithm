"""Cross-check the exact carry-defect formula and borrow-pair locking.
Tests corroborate the proofs; they do not certify infinite avoidance.
"""
from random import Random
from check import rev, advance, value, literal


def bits(c):
    e=[0]
    for x in c:
        e.append(int(x<e[-1]))
    return e


def normalize(c):
    e=bits(c)
    if e[-1] or c[-1]-e[-2]<=0:
        return None
    a=len(str(c[-1]-e[-2]));P=10**a
    t=[x-e[j]+P*e[j+1] for j,x in enumerate(c)]
    return (a,t,e) if all(0<=x<P for x in t) else None


def v10(x):
    assert x>0
    r=0
    while x%10==0:x//=10;r+=1
    return r


def defects(k,s,x):
    Q=10**k
    y=Q-x-s
    assert 0<=x<Q and 0<=y<Q
    delta=rev(x,k)+rev(y,k)-(Q-1)*s
    r=k-1-v10(x if s==0 else x+1)
    assert delta==(1 if s==0 else -1)*(11*10**r-1)
    assert abs(delta)>=10


def run():
    for k in range(1,5):
        Q=10**k
        for x in range(1,Q):defects(k,0,x)
        for x in range(Q-1):defects(k,2,x)
    rng=Random(962031);count=0;ng=0;valid=0;invalid_defect=0;zero_count=0
    for _ in range(16000):
        d=rng.randrange(3,10);K=rng.randrange(1,6);m=rng.randrange(0,5)
        if d%2==0 and K%2:K+=1
        k=[0]*(d+1);k[-1]=K
        for j in range(1,(d+1)//2):
            k[j]=rng.randrange(K+1);k[d-j]=K-k[j]
        if d%2==0:k[d//2]=K//2
        a=m+K;P=10**a;M=10**m
        e=[0]+[rng.randrange(2) for _ in range(d)]+[0]
        s=[e[j]+e[d-j+1] for j in range(d+1)]
        H=[0]*(d+1);L=[0]*(d+1)
        for j in range(d+1):
            Q=10**k[j]
            H[d-j]=0 if s[j]==0 else Q-1 if s[j]==2 else rng.randrange(Q)
            L[j]=(Q-1)*s[j]-rev(H[d-j],k[j])
        bad=[j for j in range(d+1) if k[j] and s[j]!=1]
        introduced=bool(bad and rng.randrange(2))
        if introduced:
            j=rng.choice(bad);Q=10**k[j]
            x=rng.randrange(1,Q) if s[j]==0 else rng.randrange(Q-1)
            L[j]=x;H[d-j]=rev(Q-x-s[j],k[j])
        w=[rng.randrange(M) for _ in range(d+1)]
        if introduced and rng.randrange(2):
            w[j]=w[d-j]=0 if s[j]==0 else M-1
        t=[(H[j]*M+w[j])*10**k[j]+L[j] for j in range(d+1)]
        if not P//10<=t[-1]<P:continue
        p=[j*(a+K+3) for j in range(d+1)]
        n,u,_=advance(t,e,a,p)
        assert all(x%10**y==0 for x,y in zip(u,k))
        v=[x//10**y for x,y in zip(u,k)];ep=bits(v)
        assert all(ep[j]==s[j]//2 for j in range(d+1) if s[j]!=1)
        pp=[x+y for x,y in zip(p,k)]
        assert value(v,pp)==n+literal(n)
        count+=1;ng+=introduced;zero_count+=int(0 in v)
        z=normalize(v)
        if z:
            ap,tp,ep=z
            assert min(y-x for x,y in zip(pp,pp[1:]))>ap
            assert len(str(value(v,pp)))==pp[-1]+ap
            assert K+ap-a in (0,1)
            assert not introduced
            valid+=1
        elif introduced:
            invalid_defect+=1
    print('PASS',2*sum(10**k-1 for k in range(1,5)), 'exact low-window defect sums')
    print('PASS',count,'whole-number adaptive transitions; forced defect cases',ng)
    print('valid renormalizations',valid,'defect rejections',invalid_defect,'zero-containing',zero_count)

if __name__=='__main__':run()
