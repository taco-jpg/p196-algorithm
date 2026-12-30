"""Replay round 3 refutations using ordinary decimal addition. Pass the extracted round 2 directory and a directory of expanded learned tables."""
from pathlib import Path
import hashlib,json,sys
import numpy as np
from context import fold,value,orbit
from functools import lru_cache
assert __debug__
previous=Path(sys.argv[1]).resolve()
sys.path.insert(0,str(previous))
import verify as dec
folder=Path(sys.argv[2]).resolve()
base=Path(__file__).resolve().parent
@lru_cache(None)
def negative(w,k):
    assert dec.value(w)==value(w)
    n=value(w)
    for j in range(k+1):
        s=str(n)
        if s==s[::-1]:return j==k
        n+=int(s[::-1])
    return False
def digest(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
results=[]
for family,h,ct in [('long192','d9684e79435434006f1b60a7fd893672dfcecee662f8b798f4dd6a54be376673',64),('long289','082c188e8a8f7958275eb1fd6ac964f61fbaa015d5de8cf81a6936d916bbd299',195)]:
    name=folder/(family+'.dfa')
    assert digest(name)==h
    rows=lambda s:dec.parse(base/'runs'/(family+'.'+s))
    proofs=rows('refutations');co=rows('cofinal');logs=rows('log');hits=rows('hits')
    assert len(proofs)==len(co)==len(logs)==len(hits)==ct
    count=0
    for r,d in enumerate(dec.load(name)):
        t,dist,w=proofs[r];t=int(t);dist=int(dist)
        assert dec.address(d,dec.real[t])==dec.address(d,w) and negative(w,dist)
        ix,n,_,left=map(int,co[r]);assert (ix,n,left)==(r,len(d),0)
        ix,_,n,span,bad,broken,_,_,_,_=map(int,logs[r])
        assert (ix,n,bad)==(r,len(d),0) and broken==len(hits[r])-int(hits[r][-1][0]=='+')-1
        assert int(hits[r][0])==r and all(dec.accepts(d,w) for w in dec.real[:span])
        if span<1201:assert not dec.accepts(d,dec.real[span])
        for pair in hits[r][1:]:
            if pair[0]=='+':continue
            u,v,k=pair.split(':')
            assert dec.accepts(d,u) and not dec.accepts(d,v) and fold(value(u))==v
            if int(k)>=0:assert negative(u,int(k))
        results.append((family,r,len(d),span,broken,hashlib.sha256(d[:,1:].tobytes()).hexdigest()))
        count+=1
    assert count==ct
print('Learned',len(results),'distinct arrays',len({x[-1] for x in results}),'largest',max(x[2] for x in results),'failed implications',sum(x[4] for x in results),flush=True)
filters={i:next(dec.load(previous/('filter%d.dfa'%i))) for i in range(1,4)}
def key(x,m):
    return (x,0 if x<9 else 1 if x==9 else 2,x%2+2*(x>=10),x%10,x//3,int(x>=10),x%3*2+(x>=10),x%2,x//5)[m]
def check_graph(T,p,k,m):
    # Build the observed labeled graph without product minimization or the C++ state numbers.
    edges={};root=();failed=None
    for w in dec.real[:T+1]:
        s=root
        for c in w[:-1]:
            x=ord(c)-97
            y=s+(x,) if len(s)<p else s[:p]+(s[p:]+(key(x,m),))[-k:]
            if (s,c) in edges:assert edges[s,c]==y
            edges[s,c]=y;s=y
    def name(w):
        q=root
        for c in w[:-1]:q=edges.get((q,c),failed)
        return (q,w[-1])
    return name
count=mx=0
for pth in sorted((base/'fits').glob('f*.log')):
    params=None
    for row in dec.parse(pth):
        T,p,k,m,j,n,size,span,t,r=map(int,row[:10]);w,=row[10:];u=dec.real[t]
        if params!=(T,p,k,m):
            graph=check_graph(T,p,k,m);params=(T,p,k,m)
        assert graph(w)==graph(u)
        if j:assert dec.address(filters[j],u)==dec.address(filters[j],w)
        assert negative(w,r)
        count+=1;mx=max(mx,size)
assert count==1116
print('Context tables',count,'largest',mx,'all substitutions verified')
