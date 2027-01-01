from random import Random

def rev(n): return int(str(n)[::-1])
def step(n): return n+rev(n)
def raw(n):
    d=list(map(int,str(n)[::-1])); return [a+b for a,b in zip(d,d[::-1])]
def radius(q,k):
    return max([min(i,len(q)-1-i)+1 for i,v in enumerate(q) if v!=k],default=0)
def check(n,k):
    q=raw(n); W=len(q); r=radius(q,k); s=W-2*r
    if r==0 or s<=0:return None
    e=[v if k==0 else 18-v for v in q[:r]]
    S=sum(v*10**i for i,v in enumerate(e)); H=sum(v*10**(r-1-i) for i,v in enumerate(e)); X=10**r
    assert 10**(r-1)<=S<2*X and 0<=H<2*X
    f=step(n); g=len(str(f))-W
    assert g==(H>=X if k==0 else H<X)
    if k==0: A,B=S,H
    else:A,B=S+1,H+(10**g-2)*X
    assert A<10**(W-r) and 0<=B<10**(r+g)
    D=A+B*10**(W-r)
    assert D==(f if k==0 else 10**(W+g)-1-f)
    q1=raw(f); r1=radius(q1,k); stock=W+g-2*r1
    predicted=s-g-2*int(g==0 and A>=X)
    assert stock==predicted,(n,k,W,r,s,S,H,g,r1,stock,predicted)
    assert r1==r+(g or A>=X)
    return g,stock

def run():
    rng=Random(196); ct=0; counts={}
    for k in (0,18):
        for _ in range(20000):
            r=rng.randrange(1,35); s=rng.randrange(1,70); W=2*r+s
            d=[rng.randrange(10) for _ in range(r)]+[k//2]*s+[rng.randrange(10) for _ in range(r)]
            d[-1]=rng.randrange(1,10)
            n=sum(v*10**i for i,v in enumerate(d))
            ans=check(n,k)
            if ans is not None:
                ct+=1; counts[(k,ans[0],ans[1]>0)]=counts.get((k,ans[0],ans[1]>0),0)+1
    print('PASS',ct,'literal decimal edges with exact central extreme stock identity',counts)
    for n in range(10,10000):
        for k in (0,18):
            if check(n,k) is not None:ct+=1
    print('PASS additional small actual numbers; total',ct)
if __name__=='__main__':run()
