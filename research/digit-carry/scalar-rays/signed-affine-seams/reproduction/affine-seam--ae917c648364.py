"""Exact eventual affine run transduction for original decimal reverse-and-add.

Runs (digit,a,b) represent digit repeated a*n+b times, LOW end first.
All results apply for every integer n >= returned lower bound. No numeric
simulation is used to infer a symbolic identity.
"""
from itertools import product
from collections import Counter

def positive(a,b,N):
    if a<0 or (a==0 and b<=0): raise ValueError((a,b))
    return max(N,(1-b+a-1)//a) if a else N

def add(w,d,a,b,N):
    if not a and not b: return N
    N=positive(a,b,N)
    if w and w[-1][0]==d:
        e,x,y=w[-1];w[-1]=(e,x+a,y+b)
    else: w.append((d,a,b))
    return N

def canonical(w,N=0):
    v=[]
    for d,a,b in w:
        assert 0<=d<=9
        N=add(v,d,a,b,N)
    assert v and v[-1][0]>0
    return tuple(v),N

def paired(w,N):
    """Partition w and rev(w) at the union of their affine cuts."""
    v=w[::-1]; i=j=0
    d,a,b=w[0]; e,c,f=v[0]
    while i<len(w):
        x,y=min((a,b),(c,f)) # eventual order
        N=positive(x,y,N)
        if (a,b)!=(x,y): N=positive(a-x,b-y,N)
        if (c,f)!=(x,y): N=positive(c-x,f-y,N)
        yield d+e,x,y,N
        a-=x;b-=y;c-=x;f-=y
        if (a,b)==(0,0):
            i+=1
            if i<len(w): d,a,b=w[i]
        if (c,f)==(0,0):
            j+=1
            if j<len(v): e,c,f=v[j]
    assert j==len(v)

def step(w,N):
    out=[]; carry=0
    for q,a,b,M in paired(w,N):
        N=max(N,M)
        new=(q+carry)//10
        N=add(out,(q+carry)%10,0,1,N)
        # q=9 preserves carry, q<9 resets to 0, q>9 sets 1.
        # Thus the carry stabilizes after the first column.
        N=add(out,(q+new)%10,a,b-1,N)
        carry=new
    if carry: N=add(out,carry,0,1,N)
    assert out[-1][0]>0
    return tuple(out),N,carry

def nonpal(w,N):
    """Canonical run lists unique; certify asymmetry for n>=N."""
    for (d,a,b),(e,c,f) in zip(w,w[::-1]):
        if d!=e:return N
        if a!=c:
            # Beyond the (possible) single zero, the affine difference is nonzero.
            return max(N,(f-b)//(a-c)+1)
        if b!=f:return N
    return None

def key(w):
    D=sum(a for d,a,b in w);E=sum(b for d,a,b in w)
    assert D>0
    k=E//D
    return tuple((d,a,b-a*k) for d,a,b in w),k

def expand(w,n):
    return ''.join(str(d)*(a*n+b) for d,a,b in w)[::-1]

def orbit(root,limit=200,maxruns=120):
    w,N=canonical(root); seen={}; start=w; grows=0
    for t in range(limit+1):
        safe=nonpal(w,N)
        if safe is None:return 'pal',t,N,len(w),None
        N=safe
        k,h=key(w)
        if k in seen:
            s,j,old=seen[k]; delta=h-j
            assert w==tuple((d,a,b+a*delta) for d,a,b in old)
            if delta>0:
                return 'cycle',t,N,len(w),(s,delta,old,w)
            return 'nongrowing',t,N,len(w),(s,delta,old,w)
        seen[k]=(t,h,w)
        if len(w)>maxruns:return 'runs',t,N,len(w),None
        if t==limit:break
        w,N,g=step(w,N);grows+=g
    return 'horizon',limit,N,len(w),None

def selftest():
    import random
    rng=random.Random(196)
    checks=0
    for _ in range(6000):
        raw=[(rng.randrange(10),rng.randrange(4),rng.randrange(-4,7)) for j in range(rng.randrange(1,10))]
        raw=[(d,a,b if a else max(1,b)) for d,a,b in raw]
        d,a,b=raw[-1];raw[-1]=(max(1,d),a,b)
        w,N=canonical(raw)
        v,M,g=step(w,N)
        for n in (M,M+1,M+7):
            old=expand(w,n); out=expand(v,n)
            assert int(out)==int(old)+int(old[::-1]),(w,v,n,old,out)
            assert len(out)==len(old)+g
            checks+=1
        B=nonpal(w,N)
        if B is not None:
            for n in (B,B+1,B+9):
                x=expand(w,n);assert x!=x[::-1]
    print('exact-arithmetic cross-checks',checks,flush=True)

def roots():
    # Two independently valued stock species, correlated affine lengths.
    # All possible single-digit interfaces; noncentral and central slope splits.
    for a,b in ((1,1),(1,2),(2,1),(1,3),(3,1),(2,3),(3,2)):
        for d,e in product(range(10),range(1,10)):
            if d==e:continue
            yield ((d,a,1),(e,b,1))
            for c in range(10):
                if c not in (d,e):yield ((d,a,1),(c,0,1),(e,b,1))
    # Complementary virtual seam: three positive runs; reflection creates
    # four cuts when the outer rates differ. No arbitrary numeric seed scan.
    for a,b,c in ((1,1,1),(1,2,1),(1,1,2),(2,1,1),(1,2,3),(3,2,1)):
        for d,e,f in product(range(10),range(10),range(1,10)):
            if d!=e and e!=f:yield ((d,a,1),(e,b,1),(f,c,1))

def scout():
    counts=Counter();best=[];num=0
    for r in roots():
        ans=orbit(r,limit=160,maxruns=100);num+=1
        typ,t,N,k,data=ans;counts[typ]+=1
        if typ=='cycle':
            print('PHYSICAL CYCLE',r,ans,flush=True);return
        if not best or t>best[-1][0]:
            best.append((t,r,typ,N,k));best.sort(reverse=True);best=best[:8]
        if num%1000==0:print(num,dict(counts),'best',best[0],flush=True)
    print('complete',num,dict(counts),'best',best,flush=True)
if __name__=='__main__':
    selftest();scout()
