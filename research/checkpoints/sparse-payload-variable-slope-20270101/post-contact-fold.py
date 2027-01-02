"""Exact integer corroboration of a parametric post-contact rank theorem.
No finite regression is an existence proof."""
import random

def rev(n,h=None):
    s=str(n) if h is None else str(n).zfill(h)
    return int(s[::-1])

def digs(n,e):
    return list(map(int,str(n).zfill(e)[::-1]))

def nocarry(a,b,e):
    return all(x+y<=9 for x,y in zip(digs(a,e),digs(b,e)))

def classify(e,D):
    Q=10**e; R=Q-1; n=D*R
    h=len(str(n))-2*e
    assert 1<=h<=e-2
    k,u=divmod(D,Q)
    A,B,C=n//Q**2,n//Q%Q,n%Q
    assert A>0 and len(str(A))==h
    if u>k:
        assert (A,B,C)==(k,u-k-1,Q-u)
        s=1; ok=nocarry(u-k-1,k,e)
    elif u>0:
        assert (A,B,C)==(k-1,Q+u-k-1,Q-u)
        s=2; ok=nocarry(k-u,u-1,e)
    else:
        assert (A,B,C)==(k-1,Q-k,0)
        s=1; ok=True
    t=[a+b+c for a,b,c in zip(digs(A,e),digs(B,e),digs(C,e))]
    assert ok==(t==[9*s]*e)
    v=rev(n); actual=n+v
    assert ok==(actual%R==0)
    if ok:
        V=10**h*(rev(C,e)+s)-rev(A,h)
        assert v==V*R and actual==(D+V)*R
        assert (n==v)==(D==V)
    return ok

def main():
    rng=random.Random(70102); count=ret=clock=0
    for e in range(3,6):
        Q=10**e
        for k in range(1, min(10**(e-2),20)):
            us=set(range(0,min(Q,2*k+10))) | set(range(Q-20,Q)) | {rng.randrange(Q) for _ in range(50)}
            for u in us:
                D=k*Q+u
                if 2*e<len(str(D*(Q-1)))<=3*e-2:
                    ret+=classify(e,D);count+=1
    for _ in range(12000):
        e=rng.randrange(3,100);Q=10**e
        k=rng.randrange(1,10**rng.randrange(1,e-1));u=rng.choice([rng.randrange(Q),rng.randrange(k+1),0,min(Q-1,k+rng.randrange(1,100))])
        D=k*Q+u
        if 2*e<len(str(D*(Q-1)))<=3*e-2:
            ret+=classify(e,D);count+=1
    for e in range(8,202,2):
        Q=10**e;R=Q-1;n=308*R
        while n%R==0 and len(str(n))<=3*e-2:
            if len(str(n))>2*e:
                classify(e,n//R);clock+=1
            if n==rev(n):break
            n+=rev(n)
    print('post-contact states',count,'retained',ret,'actual nested-family post-contact clocks',clock)

def nested(e,h,K):
    assert e>2*h and 1<=K<=10**h
    Q=10**e;P=10**(e+h)+1;R=Q-1
    A=K-1;d=len(str(A)) if A else 0
    r=rev(A,d) if d else 0
    S=10**d-r
    n=K*P*R
    assert len(str(n))==2*e+h+d
    assert rev(n)==S*P*R
    assert n+rev(n)==(K+S)*P*R
    assert (n==rev(n))==(K==S)
    if K%9!=1: assert n!=rev(n)
    return K+S

if __name__=='__main__':
    main()
    rng=random.Random(270102);count=clocks=0
    for h in range(1,5):
        for K in range(1,10**h+1):
            nested(2*h+1,h,K);count+=1
    for _ in range(5000):
        h=rng.randrange(1,60);e=2*h+rng.randrange(1,20)
        nested(e,h,rng.randrange(1,10**h+1));count+=1
    for h in range(3,80):
        K=308;e=2*h+1
        while K<=10**h:
            assert K%9==2
            K=nested(e,h,K);clocks+=1
    print('nested arbitrary scalar states',count,'nested safe epoch clocks from 308',clocks)
