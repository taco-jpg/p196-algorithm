"""Literal checks of the signed-packet identity, not an existence proof."""
from random import Random


def rev(x, a):
    assert 0 <= x < 10**a
    return int(str(x).zfill(a)[::-1]) if a else 0


def value(c, p):
    return sum(x * 10**j for x, j in zip(c, p))


def build(t, e, P):
    return [x + e[j] - P * e[j+1] for j, x in enumerate(t)]


def literal(n):
    return int(str(n)[::-1])


def advance(t, e, a, p):
    d = len(t)-1
    P = 10**a
    assert e[0] == e[-1] == 0
    assert all(x in (0, 1) for x in e)
    assert all(0 <= x < P for x in t)
    assert t[-1] >= P//10
    assert p[0] == 0 and all(p[j]+p[d-j] == p[-1] for j in range(d+1))
    assert all(y-x > a for x,y in zip(p,p[1:]))
    c = build(t,e,P)
    s = [e[j]+e[d-j+1] for j in range(d+1)]
    q = [rev(t[d-j],a)+e[d-j+1]-P*e[d-j] for j in range(d+1)]
    u = [t[j]+rev(t[d-j],a)+s[j]-P*s[d-j] for j in range(d+1)]
    n = value(c,p)
    assert len(str(n)) == p[-1]+a
    assert value(q,p) == literal(n)
    assert u == [x+y for x,y in zip(c,q)]
    assert value(u,p) == n+literal(n)
    assert (n == literal(n)) == (c == q)
    if s[-1] == 1:
        assert n != literal(n)
    if d%2:
        h=d//2
        if c[h] and c[h+1]:
            assert c[h]*q[h] > 0
            assert abs(u[h]) >= abs(c[h])+1
    return n,u,s


def lift(w,e,m,k,p,rng):
    d=len(w)-1; K=k[-1]; a=m+K; M=10**m
    assert all(k[j]+k[d-j]==K for j in range(d+1))
    assert all(x<=y for x,y in zip(k,k[1:]))
    s=[e[j]+e[d-j+1] for j in range(d+1)]
    H=[0]*(d+1); L=[0]*(d+1)
    for j in range(d+1):
        Q=10**k[j]
        H[d-j]=0 if s[j]==0 else Q-1 if s[j]==2 else rng.randrange(Q)
        L[j]=(Q-1)*s[j]-rev(H[d-j],k[j])
    t=[(H[j]*M+w[j])*10**k[j]+L[j] for j in range(d+1)]
    n,u,_=advance(t,e,a,p)
    v=[w[j]+rev(w[d-j],m)+s[j]-M*s[d-j] for j in range(d+1)]
    assert u==[v[j]*10**k[j] for j in range(d+1)]
    pp=[x+y for x,y in zip(p,k)]
    assert value(v,pp)==n+literal(n)
    return n,t,v,pp


def run():
    rng=Random(196031)
    counts=[0,0]
    for _ in range(1800):
        d=rng.randrange(3,10); a=rng.randrange(1,9); P=10**a
        e=[0]+[rng.randrange(2) for _ in range(d)]+[0]
        t=[rng.randrange(P) for _ in range(d)]+[rng.randrange(P//10,P)]
        g=[rng.randrange(a+1,a+7) for _ in range((d+1)//2)]
        g=g+g[:d//2][::-1]; p=[0]
        for x in g:p.append(p[-1]+x)
        advance(t,e,a,p);counts[0]+=1
    for _ in range(1800):
        d=rng.randrange(3,10); m=rng.randrange(1,6); M=10**m
        e=[0]+[rng.randrange(2) for _ in range(d)]+[0]
        w=[rng.randrange(M) for _ in range(d)]+[rng.randrange(M//10,M)]
        inc=[rng.randrange(4) for _ in range((d+1)//2)]
        inc=inc+inc[:d//2][::-1];k=[0]
        for x in inc:k.append(k[-1]+x)
        p=[j*(m+k[-1]+2) for j in range(d+1)]
        lift(w,e,m,k,p,rng);counts[1]+=1
    e=[0,0,1,1,0];w=[12,56,81,84];m=2;k=[0,1,3,4];p=[0,8,16,24]
    n,t,v,pp=lift(w,e,m,k,p,Random(196))
    nn=value(v,pp)
    assert len(str(nn))==len(str(n))+1
    assert n!=literal(n) and nn!=literal(nn)
    print('PASS',counts,'literal transitions and gate lifts')
    print('degree3 growth witness: t=',t,'c=',build(t,e,10**(m+k[-1])))
    print('p=',p,'new coefficients=',v,'new positions=',pp)
    print(n,'->',nn)
    print('widths',len(str(n)),len(str(nn)))

if __name__=='__main__':run()
