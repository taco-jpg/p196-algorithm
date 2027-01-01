"""Exact arithmetic replay for rank-one ratio / marked 0-or-9 collar notes.
This is a differential check, not the all-time proof or a Lean certificate.
"""
from random import Random

def rev(n):
    return int(str(n)[::-1])

def rv(n, w):
    assert 0 <= n < 10**w
    return int(str(n).zfill(w)[::-1]) if w else 0

def digits(n):
    return len(str(n)) if n else 0

def v10(n):
    assert n > 0
    j = 0
    while n % 10 == 0:
        n //= 10; j += 1
    return j

def carry_check(n):
    a = list(map(int, str(n)[::-1])); L = len(a)
    c = [0]
    for i in range(L):
        c.append((a[i]+a[L-1-i]+c[-1])//10)
    y = n+rev(n); gamma = digits(y)-L
    assert c[-1] == gamma
    C = sum(c[j]*10**(L+gamma-1-j) for j in range(1,L+gamma))
    assert 10**gamma*y-rev(y) == 99*C

def init(n, e, start, end):
    L = digits(n)
    w = n if not e else 10**L-1-n
    ds = str(w).zfill(L)
    assert all(x=='0' for x in ds[start:end])
    assert not start or ds[start-1]!='0'
    assert end==L or ds[end]!='0'
    return n,e,start,end-start,L-end

def step(st):
    n,e,l,g,m = st
    L=digits(n); assert l+g+m==L
    w=n if not e else 10**L-1-n
    if w==0: return None
    A=w//10**(g+m); B=w%10**m
    assert w==A*10**(g+m)+B
    assert 0<=A<10**l and (not l or A%10)
    assert digits(B)==m
    y=n+rev(n); gamma=digits(y)-L
    s=min(l,m); M=max(l,m); E=g+s
    H=A*10**(m-s)+rv(B,m)*10**(l-s)+e*(10**gamma-2)*10**M
    B1=B+rv(A,l)+e
    w1=y if not e else 10**(L+gamma)-1-y
    assert w1==H*10**E+B1
    m1=digits(B1); assert m1 in (M,M+1)
    if H<0: return None
    if H==0:
        assert e==1 and gamma==0 and l==m and m1==m+1
        l1=0; g1=L+gamma-m1
    else:
        j=v10(H); l1=M+gamma-j; g1=E+j-m1
        if l!=m: assert j==0 and g1<=g-abs(l-m)
        if l==m and j: assert m1==m+1 and m1-l1>=j and g1==g+j-1
        if g1<0: return None
    assert g1>=0
    if w1==0: return None
    return init(y,e,l1,l1+g1)

def block(st):
    g=st[3]
    for t in range(1,11):
        st=step(st)
        if st is None or st[3]<g: return t
    raise AssertionError(st)

def check():
    rng=Random(196962)
    count=0; blocks=0; maxdrop=0
    for n in range(1,10001): carry_check(n)
    for _ in range(50000):
        L=rng.randrange(2,180)
        n=rng.randrange(10**(L-1),10**L)
        carry_check(n)
        e=rng.randrange(2); digit='9' if e else '0'
        a=rng.randrange(0 if e else 1,L); b=rng.randrange(a+1,L+1)
        ds=list(str(n)); ds[a:b]=[digit]*(b-a)
        while a and ds[a-1]==digit: a-=1
        while b<L and ds[b]==digit: b+=1
        n=int(''.join(ds)); assert digits(n)==L
        if e and a==0 and b==L: continue
        st=init(n,e,a,b); count+=1
        maxdrop=max(maxdrop,block(st)); blocks+=1
        for t in range(1,10*(b-a+1)+1):
            st=step(st)
            if st is None: break
        else: raise AssertionError(('lifetime',n,e,a,b))
    print('PASS: 60000 carry identities;',count,'random marked collars;',blocks,'ten-clock descent checks; maximum observed first descent/collision:',maxdrop)

if __name__=='__main__': check()
