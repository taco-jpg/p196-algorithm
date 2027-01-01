"""Exact integer diagnostics only; not Lean evidence or an all-time proof."""
from itertools import product
import sys
sys.set_int_max_str_digits(0)
def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def pal(n): return n==rev(n)
def selectors():
    ne=no=0
    for k in range(1,5):
        Q=10**k; w=[10**i for i in range(k)]
        for q in product(range(19),repeat=k):
            if not q[0]: continue
            S=sum(x*y for x,y in zip(q,w)); T=sum(x*y for x,y in zip(q,w[::-1]))
            t=tuple(x+y for x,y in zip(q,q[::-1]))
            N=Q*T+S
            assert (N%(Q+1)==0)==(q==q[::-1])
            assert (N%(Q-1)==0)==(len(set(t))==1 and t[0] in (9,18,27,36))
            ne+=1
            for d in range(10):
                N=10*Q*T+S+2*d*Q
                assert (N%(10*Q+1)==0)==(d==0 and q==q[::-1])
                b=(d==9 and all(x==18 for x in t)) or (d==4 and k%4==3 and all(x==(19 if i%2==0 else 8) for i,x in enumerate(t)))
                assert (N%(10*Q-1)==0)==b
                no+=1
    print('exhaustive algebraic folded rows: even',ne,'odd',no)
def bridge(h):
    assert h>=2 and h%2==0
    A=10**h; Q=A**3; P=A**4
    B=(A-1)*A*A+(10**(h//2)-1)*A+(A-1)
    X=(Q+1)*B; u=Q-A*A+A-2; C=Q+u
    Y=11*(A*A-A+1)*(P-1)
    assert rev(B)+B==C
    assert step(X)==C*(Q+1)
    assert step(step(X))==Y
    assert not any(map(pal,(X,step(X),Y)))
    return X,Y,P
def disjoint(h,follow=250):
    X,n,P=bridge(h); H=n//(P-1)-1; t=0
    while H<P:
        assert H%99==10 and n==(H+1)*(P-1) and not pal(n)
        H=H+10**len(str(H))-rev(H); n=step(n); t+=1
    assert H%99==10 and P<H<2*P and n==(H+1)*(P-1) and not pal(n)
    assert (H-P)%99==9
    hits=[]; first_pal=None
    for j in range(follow):
        s=str(n)
        if s==s[::-1]: first_pal=j; break
        for r in range(4*h+1,len(s)):
            for sign in (-1,1):
                if n%(10**r+sign)==0: hits.append((j,r,sign))
        n=step(n)
    return t,hits,first_pal
def overlap_small():
    P=10**4; count=traps=0
    for K in range(1,10):
        for V in range(P):
            H=K*P+V
            if H%99!=10: continue
            n=(P-1)*(H+1)
            assert pal(n)==(V<K and K+V==10)
            count+=1; traps+=pal(n)
    print('one-digit overlap p=4:',count,'rows,',traps,'palindromic traps')
if __name__=='__main__':
    selectors(); overlap_small()
    for h in range(2,42,2):
        t,hits,p=disjoint(h,250)
        print('h',h,'minus clocks to first overlap',t,'post-overlap higher-rank literal factors',hits,'first palindrome',p)
    for h in (42,60,80,100,200):
        t,_,_=disjoint(h,0)
        print('h',h,'minus clocks to first overlap',t,'exact bridge and safety checks passed')
