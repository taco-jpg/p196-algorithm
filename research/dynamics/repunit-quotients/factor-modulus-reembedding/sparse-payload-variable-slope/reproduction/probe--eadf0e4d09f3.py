"""Exact integer regression and arbitrary superadjacent rank alias test.
No finite test is an all-time proof. Python 3 standard library only."""
from itertools import product
from math import gcd
from collections import Counter
import random

def reverse(n):
    return int(str(n)[::-1])

def raw_sums(target, w):
    y = list(map(int, str(target)[::-1]))
    g = len(y)-w
    if g not in (0,1) or (g == 1 and y[-1] != 1):
        return None
    y = y[:w]
    c = [None]*(w+1)
    c[0], c[w] = 0, g
    for i in range((w+1)//2):
        j = w-1-i
        u = y[j]-y[i]+10*c[j+1]+c[i]
        if u not in (0,1,10,11):
            return None
        a,b = divmod(u,10)
        if c[i+1] not in (None,a) or c[j] not in (None,b):
            return None
        c[i+1],c[j] = a,b
    q = [y[i]+10*c[i+1]-c[i] for i in range(w)]
    return q if q == q[::-1] and all(0<=s<=18 for s in q) else None

def alias_rank(q,e):
    """Exact for even symmetric q with q[0]=18 and ceil(w/e)<=4."""
    w=len(q); r=(w+e-1)//e; k=(w-1)%e
    assert w%2 == 0 and q==q[::-1] and q[0]==18 and r<=4
    Q=[0]*e; lo=[0]*e; hi=[0]*e
    for i,s in enumerate(q):
        j=i%e
        Q[j]+=s; lo[j]+=max(0,s-9); hi[j]+=min(9,s)
    u=[(s+9)//10 for s in Q]; v=[10*a-s for a,s in zip(u,Q)]
    if any(x>2*r for x in v+u) or sum(u)!=sum(Q)//9:
        return None
    for start in product(range(r+1),repeat=gcd(e,2)):
        c=[None]*e; good=True
        for j0,c0 in enumerate(start):
            j=j0; c[j]=c0
            while True:
                jp=(j+2)%e; cp=c[j]+u[jp]-v[(j+1)%e]
                if not 0<=cp<=r:
                    good=False; break
                if c[jp] is not None:
                    if c[jp]!=cp: good=False
                    break
                c[jp]=cp; j=jp
            if not good: break
        if not good or any(c[j]+c[(k-j)%e]!=u[j] for j in range(e)):
            continue
        t=[10*c[j]-c[(j-1)%e] for j in range(e)]
        if any(not lo[j]<=t[j]<=hi[j] or t[j]+t[(k-j)%e]!=Q[j]
               for j in range(e)):
            continue
        digits=[None]*w
        for j in range(e):
            jj=(k-j)%e
            if j>jj: continue
            inds=range(j,w,e)
            if j==jj:
                for i in inds:
                    h=w-1-i
                    if i>h: continue
                    digits[i]=max(0,q[i]-9); digits[h]=q[i]-digits[i]
            else:
                slack=t[j]-lo[j]
                for i in inds:
                    a=max(0,q[i]-9); b=min(9,q[i]); x=min(slack,b-a); slack-=x
                    digits[i]=a+x; digits[w-1-i]=q[i]-digits[i]
                assert slack==0
        assert digits[-1]==9
        n=sum(x*10**i for i,x in enumerate(digits))
        assert n%(10**e-1)==0
        assert n+reverse(n)==sum(x*10**i for i,x in enumerate(q))
        return n
    return None

def target(m,B):
    L=4*m+8
    ix=[i for i,x in enumerate(B) if x]
    a,b=ix[0],ix[-1]; d=b-a
    assert B==[-x for x in B[::-1]] and B[b]<0 and d<m-3
    assert all(y-x>=3 for x,y in zip(ix,ix[1:]))
    assert max(map(abs,B))<=9
    F=(10**m-1)*(10**(m+1)-1)*(10**(m+2)-1)
    M=10**L-1+F*sum(x*10**i for i,x in enumerate(B))
    assert len(str(M))==L and str(M)[0]==str(M)[-1]=='9'
    T=M+reverse(M); q=raw_sums(T,L)
    assert q==[int(x)+int(y) for x,y in zip(str(M),str(M)[::-1])]
    assert raw_sums(T,L+1) is None
    assert sum(map(int,str(M)))==9*(2*m+6)
    K=0
    while q[L//2-1-K]==18 and q[L//2+K]==18: K+=1
    assert 2*K==m-2-d
    e=2*m+6; h=L-e
    assert not (all(x==18 for x in q[h:e]) and
                all(q[i]+q[h-1-i]==18 for i in range(h)))
    assert M!=reverse(M) and T!=reverse(T)
    return q,T

def main():
    rng=random.Random(141115); counts=Counter(); tested=0
    for m in range(9,82,2):
        for trial in range(100):
            a=rng.randrange(4,(m+1)//2); mid=(m+4)//2; indices=[a]
            for i in range(a+3,mid):
                if i-indices[-1]>=3 and m+4-2*i>=3 and rng.random()<.5:
                    indices.append(i)
            B=[0]*(m+5)
            for j in indices:
                B[j]=rng.randrange(1,10)*(1 if j==a else rng.choice([-1,1]))
                B[m+4-j]=-B[j]
            q,T=target(m,B); tested+=1
            for e in range(m+4,len(q)//2+1):
                n=alias_rank(q,e)
                if n is not None: counts[(m,e)]+=1
    print("targets",tested,"new alias counts",counts)

if __name__=='__main__':
    main()
