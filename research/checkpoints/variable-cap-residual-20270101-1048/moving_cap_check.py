"""Exact integer scout, not a formal certificate. Python 3."""
from functools import lru_cache
import random

@lru_cache(100000)
def rev(x,a):
    return int(str(x).zfill(a)[::-1])

def advance(s):
    a,A,B,u=s
    D=10**a
    e=int(u>=5); v=2*u-9*e
    H=A+rev(B,a)+e
    c,C=divmod(B+rev(A,a),D)
    w=v-e+c
    g=int(H>=D)
    if g:
        P,k=divmod(H,10)
    else:
        P,k=H,v
    if k!=v or w!=v:
        return (a+1,10*P+k,w*D+C,v),g-2
    r=0
    while a and P%10==v and C//(D//10)==v:
        P//=10; C%=D//10; D//=10; a-=1; r+=1
    return (a,P,C,v),g+2*r

def direct(s,n):
    a,A,B,u=s; D=10**a
    N=A*D*10**n+u*(10**n-1)//9*D+B
    t=str(N+int(str(N)[::-1]))
    l=(len(t)-1)//2; r=len(t)//2
    assert t[l]==t[r]
    v=t[l]
    while l>0 and t[l-1]==t[r+1]==v:
        l-=1; r+=1
    return (l,int(t[:l] or 0),int(t[r+1:] or 0),int(v)),r-l+1-n

def signed(s):
    a,A,B,u=s;D=10**a
    return u,9*B-u*D,9*rev(A,a)-u*D

def signed_step(s):
    a,A,B,u=s;D=10**a
    e=int(u>=5);v=2*u-9*e
    H=A+rev(B,a)+e;g=int(H>=D)
    _,J,K=signed(s)
    return (v,J+K,9*rev(H,a+g)-v*10**(a+g)),g

def pad(s):
    a,A,B,u=s
    return a+1,10*A+u,u*10**a+B,u

def check(digits):
    random.seed(1048)
    for i in range(20000):
        a=random.randint(1,30)
        s=(a,random.randrange(10**(a-1),10**a),random.randrange(10**a),random.choice(digits))
        n=random.randint(5,30)
        t,d=advance(s)
        assert (t,d)==direct(s,n)
        assert signed_step(s)==signed_step(pad(s))
        if t[0]:
            assert signed_step(s)[0]==signed(t)
            assert d==signed_step(s)[1]-2*(t[0]-s[0])
    print("20000 checks passed:",digits)

if __name__=="__main__":
    check(list(range(1,9)))
    check(list(range(10)))
