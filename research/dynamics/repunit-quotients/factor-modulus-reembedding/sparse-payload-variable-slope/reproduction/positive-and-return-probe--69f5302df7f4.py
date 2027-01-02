"""Exact regression for positive sparse branch and physical multi-clock return.
Python 3 standard library. Finite evidence only; no Lean verification.
Usage: python positive_and_return_probe.py
"""
from random import Random
from collections import Counter
from itertools import product
from math import gcd

def reverse(n): return int(str(n)[::-1])
def digits(n): return list(map(int,str(n)[::-1]))
def qword(n):
    s=digits(n)
    return [a+b for a,b in zip(s,s[::-1])]

def raw_sums(target,w):
    z=digits(target); g=len(z)-w
    if g not in (0,1) or (g==1 and z[-1]!=1):return None
    y=z[:w];c=[None]*(w+1);c[0]=0;c[w]=g
    for i in range((w+1)//2):
        j=w-1-i;u=y[j]-y[i]+10*c[j+1]+c[i]
        if u not in (0,1,10,11):return None
        x,v=divmod(u,10)
        if c[i+1] not in (None,x) or c[j] not in (None,v):return None
        c[i+1]=x;c[j]=v
    q=[y[i]+10*c[i+1]-c[i] for i in range(w)]
    return q if q==q[::-1] and all(0<=x<=18 for x in q) else None

def alias_rank(q,e):
    """Exact cyclic stride reconstruction for r<=4; odd center enforced."""
    w=len(q);r=(w+e-1)//e;k=(w-1)%e
    assert 2*r<10 and q==q[::-1] and q[0]>=10
    Q=[0]*e;lo=[0]*e;hi=[0]*e
    for i,s in enumerate(q):
        j=i%e;Q[j]+=s;lo[j]+=max(0,s-9);hi[j]+=min(9,s)
    u=[(x+9)//10 for x in Q];v=[10*a-x for a,x in zip(u,Q)]
    if any(x>2*r for x in v+u):return None
    for start in product(range(r+1),repeat=gcd(e,2)):
        c=[None]*e;good=True
        for j0,c0 in enumerate(start):
            j=j0;c[j]=c0
            while True:
                jp=(j+2)%e;cp=c[j]+u[jp]-v[(j+1)%e]
                if not 0<=cp<=r:good=False;break
                if c[jp] is not None:
                    if c[jp]!=cp:good=False
                    break
                c[jp]=cp;j=jp
            if not good:break
        if not good or any(c[j]+c[(k-j)%e]!=u[j] for j in range(e)):continue
        t=[10*c[j]-c[(j-1)%e] for j in range(e)]
        if any(not lo[j]<=t[j]<=hi[j] or t[j]+t[(k-j)%e]!=Q[j] for j in range(e)):continue
        ds=[None]*w
        for j in range(e):
            jj=(k-j)%e
            if j>jj:continue
            inds=range(j,w,e)
            if j==jj:
                for i in inds:
                    h=w-1-i
                    if i>h:continue
                    if i==h:
                        if q[i]%2:good=False;break
                        ds[i]=q[i]//2
                    else:
                        ds[i]=max(0,q[i]-9);ds[h]=q[i]-ds[i]
            else:
                slack=t[j]-lo[j]
                for i in inds:
                    a=max(0,q[i]-9);b=min(9,q[i]);x=min(slack,b-a);slack-=x
                    ds[i]=a+x;ds[w-1-i]=q[i]-ds[i]
                assert slack==0
            if not good:break
        if not good or ds[-1]==0:continue
        n=sum(x*10**i for i,x in enumerate(ds))
        assert n%(10**e-1)==0 and n+reverse(n)==sum(x*10**i for i,x in enumerate(q))
        return n
    return None

def sparse_target(m,B):
    L=4*m+8
    F=(10**m-1)*(10**(m+1)-1)*(10**(m+2)-1)
    return 10**L-1+F*sum(x*10**i for i,x in enumerate(B))

def check_positive(m,B):
    L=4*m+8;w=L+1;a=next(i for i,x in enumerate(B) if x);b=m+4-a;d=b-a
    assert m%2==1 and a>=4 and d>=3 and d<m-3 and B==[-x for x in B[::-1]]
    ix=[i for i,x in enumerate(B) if x]
    assert B[a]<0 and all(j-i>=3 for i,j in zip(ix,ix[1:]))
    M=sparse_target(m,B);D=2*m+2+a;s=digits(M);q=qword(M)
    assert len(s)==w and sum(s)==9*D and q[w//2]==0
    assert s[:a]==[9]*a and s[-a-1:]==[0]*a+[1]
    T=M+reverse(M);u=digits(T);A=-B[a]
    assert len(u)==w+1 and u[:a+1]==[0]*a+[A]
    assert u[-a-1:]==[9]*(a-1)+[0,1]
    assert raw_sums(T,w)==q
    r=raw_sums(T,w+1);assert r is None or r[0]==0
    U=T+reverse(T);v=digits(U)
    assert len(v)==w+1 and v[:a]==[1,0]+[9]*(a-2)
    assert v[-a:]==[0]*(a-2)+[1,1]
    assert M!=reverse(M) and T!=reverse(T) and U!=reverse(U)
    assert M%(10**(m+2)-1)==0 and T%(10**(m+2)-1)!=0
    if a%2==0:
        e=D//2;Q=[sum(q[j::e]) for j in range(e)]
        assert any(x!=36 for x in Q)
    hits=[]
    for e in range(m+3,w//2+1):
        n=alias_rank(q,e)
        if n is not None:
            assert n+reverse(n)==T;hits.append((e,n))
    return hits

def fold(p,k):
    out=[0]*k
    for i,x in enumerate(p):out[i%k]+=x
    return out

def divide_zk_minus1(p,k):
    if len(p)<=k:return None
    p=p.copy();b=[0]*(len(p)-k)
    for i in range(len(p)-1,k-1,-1):
        x=p[i];b[i-k]=x;p[i]=0;p[i-k]+=x
    return b if not any(p) else None

def recognize(n):
    """Exact membership of actual step(n) in both-sign sparse family."""
    q=qword(n);w=len(q)
    if w%8!=4 or w<28:return None,0
    e=w//4;m=e-2;p=[x-9 for x in q]
    for i,k in enumerate((e,e-1,e-2)):
        if any(fold(p,k)):return None,i
        p=divide_zk_minus1(p,k);assert p is not None
    B=p;idx=[i for i,x in enumerate(B) if x]
    if len(B)!=m+5 or not idx or B!=[-x for x in B[::-1]] or max(map(abs,B))>9 or idx[-1]-idx[0]>=m-3 or any(j-i<3 for i,j in zip(idx,idx[1:])):
        return None,3
    assert sparse_target(m,B)==n+reverse(n)
    return (m,B),4

def sample(m,rng,positive):
    a=rng.randrange(4,(m+1)//2+1);idx=[a]
    for j in range(a+3,(m+4)//2+1):
        if j-idx[-1]>=3 and m+4-2*j>=3 and rng.random()<.5:idx.append(j)
    B=[0]*(m+5)
    for i in idx:
        B[i]=rng.randrange(1,10)*(-1 if positive and i==a else rng.choice([-1,1]));B[m+4-i]=-B[i]
    return a,B

def main():
    rng=Random(111501);counts=Counter();total=0
    for m in range(7,62,2):
        for trial in range(80):
            a,B=sample(m,rng,True)
            hits=check_positive(m,B);total+=1
            for e,n in hits:
                counts[(m,e)]+=1
                if sum(counts.values())<=5:print('ALIAS',m,a,e,B,n)
    print('positive targets',total,'alias counts',dict(counts))
    rng=Random(11150102);counts=Counter();returns=[];total=0;first_hits=[]
    for m in range(7,48,2):
        for trial in range(24):
            a,B=sample(m,rng,False)
            n=sparse_target(m,B);total+=1
            for t in range(600):
                if n==reverse(n):counts['palindrome_before_return']+=1;break
                if len(str(n))%8==4:
                    out,stage=recognize(n);counts[f'stage_{stage}']+=1
                    if stage>=1 and len(first_hits)<5:first_hits.append((m,t,len(str(n)),stage))
                    if out is not None:
                        returns.append((m,t+1,out[0],B,out[1]));break
                n+=reverse(n)
    print('seeds',total,'counts',dict(counts),'first_hits',first_hits,'returns',len(returns))
    for r in returns[:3]:print(r)

if __name__=='__main__':main()
