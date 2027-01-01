#!/usr/bin/env python3
"""Exact reverse normalized-centre edges, rec0. No solver assumptions."""
from pathlib import Path
from collections import defaultdict, Counter
from functools import lru_cache
import itertools, random, json, argparse
table=Path(__file__).with_name('rec0.tbl')
if not table.exists():
    table=Path(__file__).resolve().parents[3]/'calculation/decimal_frontier/period-eight-centres/stack-and-fixed-centre-returns/rec0.tbl'
A=list(map(int,table.read_text().split()))
p,b,m=A[:3]; G=A[3:3+p]; B=[bytes(A[3+p+i*b:3+p+(i+1)*b]) for i in range(p)]; W=[bytes(A[3+p+p*b+i*m:3+p+p*b+(i+1)*m]) for i in range(p)]
assert (p,b,m)==(8,39,20)
def template(t,q,c):
    x=B[t]+W[t]*q; return x+c+x[::-1]
def norm(x):
    y=bytearray(); c=0
    for v in x: c,d=divmod(v+c,10); y.append(d)
    if c: y.append(c)
    assert y[-1]!=0
    return bytes(y)
def step(x):
    d=norm(x); return bytes(a+b for a,b in zip(d,d[::-1]))
def advance(t,c):
    j=(t+1)%8; z=step(template(t,1,c)); assert z[:b]==B[j] and z[-b:]==B[j][::-1]; z=z[b:-b]; k=0
    while z.startswith(W[j]) and z.endswith(W[j][::-1]) and len(z)>=2*m:
        z=z[m:-m]; k+=1
    return j,z,k-1
def reduced(t,c): return not (len(c)>=2*m and c.startswith(W[t]) and c.endswith(W[t][::-1]))
@lru_cache(None)
def arcs(g,a,b,h,y,qfixed):
    out=[]
    for q in range(19) if qfixed<0 else (qfixed,):
        aa,l=divmod(q+a,10)
        for bb in (0,1):
            cb,r=divmod(q+bb,10)
            if cb==b and l+(h if g else r)==y: out.append((aa,bb,r if g else 0,q))
    return tuple(out)
def inverses(t,target,k):
    """target is reduced at phase t+1; k output reserve from input reserve one.
    Yield every possible source centre, including nonreduced sources."""
    j=(t+1)%8; g=G[t]; y=template(j,k,target); N=len(y)-g; pre=B[t]+W[t]; H=N//2
    if H<len(pre): return
    def terminals(a,b,h):
        if N%2==0:
            if a==b and (not g or y[H]==2*h): yield None
        else:
            for q in range(0,19,2):
                bb,d=divmod(q+a,10)
                if bb==b and y[H]==(d+h if g else 2*d): yield q
    @lru_cache(None)
    def viable(i,a,b,h):
        if i==H: return any(True for _ in terminals(a,b,h))
        q=pre[i] if i<len(pre) else -1
        return any(viable(i+1,aa,bb,hh) for aa,bb,hh,_ in arcs(g,a,b,h,y[i],q))
    def walk(i,a,b,h,left):
        if i==H:
            for mid in terminals(a,b,h): yield left+(b'' if mid is None else bytes([mid]))+left[::-1]
            return
        q=pre[i] if i<len(pre) else -1
        for aa,bb,hh,v in arcs(g,a,b,h,y[i],q):
            if viable(i+1,aa,bb,hh): yield from walk(i+1,aa,bb,hh,left+(bytes([v]) if i>=len(pre) else b''))
    if viable(0,0,g,g): yield from walk(0,0,g,g,b'')
def predecessors(j,d,width):
    t=(j-1)%8
    for k in range((width+40+G[t]-len(d))//40+1):
        n=len(d)+40*(k-1)-G[t]
        if 0<=n<=width:
            for c in inverses(t,d,k):
                if reduced(t,c):
                    assert len(c)==n and advance(t,c)==(j,d,k-1)
                    yield t,c,k-1
def controls():
    rng=random.Random(248701); cnt=0
    for t in range(8):
        for n in range(30):
            for trial in range(3):
                x=bytes(rng.randrange(19) for _ in range(n//2)); c=x+(bytes([2*rng.randrange(10)]) if n%2 else b'')+x[::-1]
                j,d,gain=advance(t,c)
                assert c in inverses(t,d,gain+1)
                cnt+=1
    return cnt
def search(width,maxdepth,limit):
    roots=[]
    for t in range(8):
        roots.append((t,b'')); roots.extend((t,bytes([v])) for v in range(0,19,2))
    seen=set(roots); front=roots; edges=0
    for depth in range(1,maxdepth+1):
        nxt=[]; repeats=0
        for j,d in front:
            for t,c,gain in predecessors(j,d,width):
                edges+=1; v=(t,c)
                if v in seen:
                    repeats+=1
                    z=v; path={}; total=0
                    while z in seen:
                        if z in path:
                            h,s=path[z]; print('CYCLE',z[0],list(z[1]),len(path)-h,total-s,flush=True); return
                        path[z]=(len(path),total); a,b,r=advance(*z); z=(a,b); total+=r
                else:
                    seen.add(v); nxt.append(v)
                    if len(seen)>=limit:
                        print('VERTEX_LIMIT',depth,len(seen),edges,flush=True); return
        print(json.dumps(dict(depth=depth,front=len(front),new=len(nxt),seen=len(seen),edges=edges,repeats=repeats)),flush=True)
        if not nxt: print('EXHAUSTED',flush=True); return
        front=nxt
    print('DEPTH_LIMIT',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser(); p.add_argument('--width',type=int,default=240); p.add_argument('--depth',type=int,default=100); p.add_argument('--limit',type=int,default=100000); a=p.parse_args()
    print('inverse controls',controls(),flush=True); search(a.width,a.depth,a.limit)

def count_reduced(t,d,k):
    j=(t+1)%8; g=G[t]; y=template(j,k,d); N=len(y)-g; H=N//2; pre=B[t]+W[t]; n=N-2*len(pre)
    if n<0:return 0
    states={(0,g,g,False):1}
    for i in range(H):
        ns=defaultdict(int); q=pre[i] if i<len(pre) else -1
        for (a,b,h,diff),v in states.items():
            for aa,bb,hh,qq in arcs(g,a,b,h,y[i],q):
                diff2=diff or (len(pre)<=i<len(pre)+m and qq!=W[t][i-len(pre)])
                ns[aa,bb,hh,diff2]+=v
        states=ns
    out=0
    for (a,b,h,diff),v in states.items():
        if n>=40 and not diff:continue
        if N%2==0:
            out+=v*(a==b and (not g or y[H]==2*h))
        else:
            out+=v*sum(divmod(q+a,10)[0]==b and y[H]==(divmod(q+a,10)[1]+h if g else 2*divmod(q+a,10)[1]) for q in range(0,19,2))
    return out
