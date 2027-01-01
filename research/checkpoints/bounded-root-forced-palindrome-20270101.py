from itertools import product
from collections import defaultdict
from functools import lru_cache

def f(n): return n+int(str(n)[::-1])
def pal(n): return str(n)==str(n)[::-1]
def width(n): return len(str(n))

def raw(y,m):
    if m==0: return () if y==0 else None
    if m==1: return (y,) if 0<=y<=18 and y%2==0 else None
    if y<0: return None
    Q=10**(m-1)+1
    bound=2*10**(m-1)-20
    for d in (y%10,y%10+10):
        t=y-d*Q
        if d<=18 and 0<=t<=bound and t%10==0:
            a=raw(t//10,m-2)
            if a is not None: return (d,)+a+(d,)
    return None

def preimages(y):
    if y<=0: return
    L=width(y)
    for m in (L-1,L):
        if m<1: continue
        q=raw(y,m)
        if q is None or q[0]==0: continue
        ranges=[]
        for i in range(m//2):
            s=q[i]
            ranges.append(range(max(0,s-9),min(9,s-int(i==0))+1))
        for low in product(*ranges):
            ds=[0]*m
            for i,d in enumerate(low): ds[i],ds[m-1-i]=d,q[i]-d
            if m%2: ds[m//2]=q[m//2]//2
            n=sum(d*10**i for i,d in enumerate(ds))
            assert width(n)==m and f(n)==y
            yield n

def reachable(y,B,C):
    # Clocks from the root up to, but not including, y.
    @lru_cache(None)
    def rec(v,c):
        if c<0:return False
        if 1<=v<=B:return True
        return any(rec(x,c-int(pal(x))) for x in preimages(v))
    return rec(y,C)

if __name__=='__main__':
    N=50000
    expected=defaultdict(set)
    for n in range(1,N+1):
        y=f(n)
        if y<=N: expected[y].add(n)
    for y in range(1,N+1):
        got=set(preimages(y)); assert got==expected[y],(y,got,expected[y])
        if y%2==0: assert len({width(n) for n in got})<=1
    print('Exact inverse differential checks:',N)
    M=300000; bypass=0
    for z in range(1,M+1):
        x=f(z); y=f(x)
        if y%2 or not pal(y//2) or pal(x):continue
        p=y//2;s=str(p);a=int(s[0]);b=int(s[1]) if len(s)>1 else -1
        assert width(x)==width(z)+1 and x%2==1 and s[0]!='0' and str(x)[0]=='1' and x%10==2*a-1 and a<=5
        assert not (a<=4 and len(s)>=3 and b<a)
        if all(c=='0' for c in s[1:-1]):assert (a,len(s),x)==(5,4,1009)
        bypass+=1
    print('Two-clock source checks:',M,'; nonpalindrome bypasses:',bypass)
    for k in range(1,25):
        p=9*10**(2*k)+10**k+9
        assert list(preimages(2*p))==[p] and not list(preimages(p))
    print('Explicit depth-one obstruction checked at k=1..24')
