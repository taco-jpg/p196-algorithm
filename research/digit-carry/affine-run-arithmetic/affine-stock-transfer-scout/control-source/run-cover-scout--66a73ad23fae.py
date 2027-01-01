#!/usr/bin/env python3
"""Exact compressed folded digit-sum evolution for original decimal reverse-add.
No finite run is treated as an all-time proof. See certify() for the symbolic
return criterion (mathematical proof in README, not Lean-verified).
"""
from itertools import groupby
from random import Random
from collections import defaultdict

def pack(xs):
    return tuple((a,sum(1 for _ in g)) for a,g in groupby(xs))

def expand(r): return [a for a,n in r for _ in range(n)]

def raw(r,c):
    p=expand(r); q=p+([] if c is None else [c])+p[::-1]
    carry=0; s=[]
    for a in q:
        d=a+carry;s.append(d%10);carry=d//10
    if carry:s.append(carry)
    m=len(s)//2
    return pack(s[i]+s[-1-i] for i in range(m)), (2*s[m] if len(s)%2 else None)

def add(out,a,n):
    if not n:return
    if out and out[-1][0]==a:out[-1]=(a,out[-1][1]+n)
    else:out.append((a,n))

def step(r,c):
    # All runs have positive length. For any fixed a, carry map is idempotent.
    lows=[]; l=0
    for a,n in r:
        lows.append(l);l=(a+l)//10
    mid=None if c is None else (c+l)%10
    h=l if c is None else (c+l)//10
    highs=[]
    for a,n in r[::-1]:
        highs.append(h);h=(a+h)//10
    overflow=h; highs.reverse();out=[];delay=1
    for (a,n),l,h in zip(r,lows,highs):
        ll=(a+l)//10; hh=(a+h)//10
        ld=(a+l)%10; ld2=(a+ll)%10
        hd=(a+h)%10; hd2=(a+hh)%10
        if overflow:
            add(out,ld+delay,1)
            add(out,ld2+hd2,n-1)
            delay=hd
        elif n==1:add(out,ld+hd,1)
        else:
            add(out,ld+hd2,1)
            add(out,ld2+hd2,n-2)
            add(out,ld2+hd,1)
    if overflow:
        if c is None:return tuple(out),2*delay
        add(out,mid+delay,1);return tuple(out),None
    return tuple(out),None if c is None else 2*mid

def safe(r,c):
    q=[a for a,n in r]+([] if c is None else [c])
    return bool(q) and max(q)>9 and not (q[0]==11 and all(a in (0,11) for a in q))

# Run lengths are affine forms (constant, coefficient vector). Their coefficients
# stay nonnegative. A subtraction is allowed only if the constant stays >=0;
# branches on run length are accepted only if valid over the whole orthant.
def symstep(r,c):
    k=len(r[0][1])-1 if r else 0
    zero=(0,)*k
    def const(x):return (x,)+zero
    def sub(v,x):
        assert v[0]>=x
        return (v[0]-x,)+v[1:]
    out=[]
    def emit(a,v):
        if v[0]==0 and not any(v[1:]):return
        if out and out[-1][0]==a:
            out[-1]=(a,tuple(x+y for x,y in zip(out[-1][1],v)))
        else:out.append((a,v))
    lows=[];l=0
    for a,v in r:lows.append(l);l=(a+l)//10
    mid=None if c is None else (c+l)%10
    h=l if c is None else (c+l)//10
    highs=[]
    for a,v in r[::-1]:highs.append(h);h=(a+h)//10
    overflow=h;highs.reverse();delay=1
    for (a,v),l,h in zip(r,lows,highs):
        ll=(a+l)//10;hh=(a+h)//10
        ld=(a+l)%10;ld2=(a+ll)%10;hd=(a+h)%10;hd2=(a+hh)%10
        if overflow:
            emit(ld+delay,const(1));emit(ld2+hd2,sub(v,1));delay=hd
        elif ld==ld2:
            emit(ld2+hd2,sub(v,1));emit(ld+hd,const(1))
        elif hd==hd2:
            emit(ld+hd,const(1));emit(ld2+hd2,sub(v,1))
        elif v[0]==1:
            if any(v[1:]):raise ValueError('length one is not uniform')
            emit(ld+hd,const(1))
        else:
            emit(ld+hd2,const(1));emit(ld2+hd2,sub(v,2));emit(ld2+hd,const(1))
    def finish(center):
        if any(v[0]==0 for a,v in out):raise ValueError('run may vanish')
        return tuple(out),center
    if overflow:
        if c is None:return finish(2*delay)
        emit(mid+delay,const(1));return finish(None)
    return finish(None if c is None else 2*mid)

def certify(r,c,t,end):
    """Certify a run-cover return for all independent enlargements of growing runs.
    Returns affine end map or None. Conservative on potentially vanishing runs.
    """
    if not r or len(r)!=len(end):return None
    if any(a!=b or n>m for (a,n),(b,m) in zip(r,end)):return None
    grow=[i for i,((a,n),(b,m)) in enumerate(zip(r,end)) if m>n]
    if not grow:return None
    sr=tuple((a,(n,)+tuple(int(i==j) for j in grow)) for i,(a,n) in enumerate(r))
    sc=c
    try:
        for _ in range(t):
            if not safe(sr,sc):return None
            sr,sc=symstep(sr,sc)
    except (ValueError,AssertionError,IndexError):return None
    if sc!=c or len(sr)!=len(r):return None
    for i,((a,n),(b,v)) in enumerate(zip(r,sr)):
        if a!=b or v[0]!=end[i][1] or v[0]<n:return None
        if i not in grow and (v[0]!=n or any(v[1:])):return None
    return grow,sr

def selftest(n=10000):
    g=Random(196)
    for j in range(n):
        q=[g.randrange(19) for _ in range(g.randrange(1,15))];q[0]=g.randrange(1,19)
        if j%2:q=[v for v in q for _ in range(g.randrange(1,8))]
        r=pack(q);c=g.choice([None]+list(range(0,19,2)))
        assert raw(r,c)==step(r,c),(r,c,raw(r,c),step(r,c))
        x=tuple((a,(m,)) for a,m in r)
        y,cc=symstep(x,c)
        assert (tuple((a,v[0]) for a,v in y),cc)==step(r,c)
    print('oracle/symbolic baseline checks:',n)

if __name__=='__main__':selftest()

# The following generalizes coordinatewise monotone growth: affine stock
# transfers may have negative individual drift and may merge or permute stocks.
def affine_offset(dst,d):
    """Find z>=0 with z<=M z+d, M[dst[i],i]=1, or prove no such z.
    A result None excludes this orthant certificate, not the physical orbit.
    """
    k=len(d);incoming=[[] for _ in d]
    for i,j in enumerate(dst):incoming[j].append(i)
    indeg=list(map(len,incoming));z=[0]*k;done=[False]*k
    queue=[i for i,x in enumerate(indeg) if x==0]
    while queue:
        i=queue.pop();z[i]=d[i]+sum(z[j] for j in incoming[i]);done[i]=True
        if z[i]<0:return None
        j=dst[i];indeg[j]-=1
        if not indeg[j]:queue.append(j)
    for i in range(k):
        if done[i]:continue
        cyc=[i];j=dst[i]
        while j!=i:cyc.append(j);j=dst[j]
        w=[d[j]+sum(z[a] for a in incoming[j] if done[a]) for j in cyc]
        if sum(w)<0:return None
        # Along cycle, z[j] <= z[pred]+w[j]. Choose equality except closing edge.
        rel=[0]
        for a in w[1:]:rel.append(rel[-1]+a)
        shift=-min(rel)
        for j,a in zip(cyc,rel):z[j]=a+shift
        for j in cyc:done[j]=True
    assert all(0<=z[j]<=d[j]+sum(z[i] for i in incoming[j]) for j in range(k))
    return z

def certify_transfer(r,c,t,end):
    if not r or len(r)!=len(end) or any(a!=b for (a,_),(b,_) in zip(r,end)):return None,'shape'
    grow={i for i,((a,n),(b,m)) in enumerate(zip(r,end)) if m!=n}
    if not grow:return None,'no drift'
    while True:
        inds=sorted(grow);k=len(inds)
        sr=tuple((a,(n,)+tuple(int(i==j) for j in inds)) for i,(a,n) in enumerate(r));sc=c
        try:
            for _ in range(t):
                if not safe(sr,sc):return None,'bad'
                sr,sc=symstep(sr,sc)
        except (ValueError,AssertionError,IndexError):return None,'nonuniform intermediate run'
        if sc!=c or len(sr)!=len(r):return None,'symbolic shape'
        extra=set()
        for i,((a,n),(b,v)) in enumerate(zip(r,sr)):
            if a!=b or v[0]!=end[i][1]:return None,'symbolic mismatch'
            if i not in grow and (v[0]!=n or any(v[1:])):extra.add(i)
        if extra:grow|=extra;continue
        break
    dst=[]
    for j in range(k):
        col=[sr[i][1][j+1] for i in inds]
        if sum(col)!=1:return None,'not functional'
        dst.append(col.index(1))
    d=[sr[i][1][0]-r[i][1] for i in inds]
    z=affine_offset(dst,d)
    if z is None:return None,('negative stock component',inds,dst,d)
    return (inds,dst,d,z),'certificate'

P0=[10,4,6,6,7,12,9,16,16,13,0,2,10,17,7,0,18,6,5,18,4,18,14,9,14,16,9,5,10,6,5,7,1,12,10,17,8,0,2,8,16,6,6,15,5,7,9,14,0,13,12,9,9]
W0=[6,5,18,4,9,11,13,3,12,12,2,10,16,18,10,1,8,6,17,11,13,12,8,13,9,2,4,9,4,0,14,0,13,12,0,18,11,1,8,16,18,5,2,2,9,6,11,12,12,14,8]
Wr=W0[::-1]; Wc=[18-i for i in W0]

def multiwall(m,a,n,b):return pack(P0+[9]*m+W0+[18]*a+Wr+[9]*n+Wc+[0]*b),None

def search_orbit(r,c,T,stats):
    seen={};initial=(r,c)
    for t in range(T+1):
        if not safe(r,c):stats['bad']+=1;break
        key=(tuple(a for a,n in r),c)
        prev=seen.get(key)
        if prev:
            for t0,r0 in prev[-3:]:
                stats['repeats']+=1
                cert,why=certify_transfer(r0,c,t-t0,r)
                if cert:return (initial,t0,t,r0,c,r,cert)
                stats[str(why[0] if isinstance(why,tuple) else why)]+=1
            prev.append((t,r))
        else:seen[key]=[(t,r)]
        r,c=step(r,c)
    stats['seeds']+=1
    return None
