"""Independent regression only; universal proofs are in README.md and second-clock-capacity.md."""
from math import gcd

def R(n,t=None):
    s=str(n)
    return int((s if t is None else s.zfill(t))[::-1])

def P(k,t):
    q=10**t
    return (q**k-1)//(q-1)

def train_reps(n):
    w=len(str(n))
    for u in range(1,w):
        l=(w+u-1)//u
        if l<2: continue
        c,rem=divmod(n,P(l,u))
        if not rem and 0<c<10**u:
            yield c,l,u

cnt=exits=0
for t in range(1,4):
    q=10**t
    for k in range(2,9):
        for b in range(1,q):
            n=b*P(k,t)
            assert R(n)==R(b)*P(k,t)
            assert (n==R(n))==(b==R(b))
            for c,l,u in train_reps(n):
                assert k*t==l*u
                g=gcd(t,u)
                j,rem=divmod(b,P(t//g,g))
                assert not rem and c==j*P(u//g,g)
            cnt+=1
        for b in range(q-1):
            y=(q+b)*P(k,t)
            assert len(str(y))==k*t+1
            assert not list(train_reps(y))
            r=0; a=b+1
            while a%10==0:
                a//=10; r+=1
            assert R(b+1,t)-R(b,t)==11*10**(t-r-1)-q
            assert y+R(y)==(q+b+10*R(b+1,t))*P(k,t)+1+10*q**k-11*10**(k*t-r)
            exits+=1
print('PASS separated states',cnt,'overflow integers',exits)
