"""Exact multi-period stock quotient and affine renewal decision.
Only literal physical reverse-and-add; no finite simulation is an existence proof.
A marker is (start,end,primitive_period), covering 3 copies plus a partial copy.
Raw center is -1 (even) or twice the actual center digit.
"""
from stock_quotient import step, fold_digits, realize, bad, runs
from collections import defaultdict, deque
from random import Random
from itertools import accumulate
from dataclasses import dataclass
import re

NEW_PERIOD=0

def new_regions(q,birth):
    """Optional discovery of *new* primitive periods in previously unmarked material.
    This is heuristic discovery only; each retained region is physically exact.
    """
    fixed=[(a,b,1) for a,b,v in runs(q) if b-a>=birth]
    if NEW_PERIOD<2:return fixed
    pat=re.compile(rb"(.{2,"+str(NEW_PERIOD).encode()+rb"}?)\1{3,}",re.S)
    out=[];prev=0
    for a,b,p in [*fixed,(len(q),len(q),0)]:
        raw=bytes(q[prev:a]);pos=0
        while pos<len(raw):
            m=pat.search(raw,pos)
            if m is None:break
            l,r=m.span();d=primitive(tuple(m.group(1)))
            if d>1 and r-l>=max(4*d,birth):
                while r<len(raw) and raw[r]==raw[l+(r-l)%d]:r+=1
                out.append((prev+l,prev+r,d));pos=r
            else:pos=l+1
        if p:out.append((a,b,p))
        prev=b
    return out

@dataclass(frozen=True)
class State:
    q: tuple
    c: int
    marks: tuple=()

@dataclass(frozen=True)
class Edge:
    state: State
    dest: tuple
    delta: tuple
    growth: int


def primitive(w):
    n=len(w)
    for d in range(1,n+1):
        if n%d==0 and w[:d]*(n//d)==w:return d
    raise AssertionError


def check_state(s):
    q=s.q
    assert q and 0<q[0]<=18 and all(0<=x<=18 for x in q)
    assert s.c in (-1,*range(0,19,2))
    k=0
    for a,b,p in s.marks:
        assert k<=a<b<=len(q) and 3*p<=b-a<4*p
        assert primitive(q[a:a+p])==p
        assert all(q[i]==q[i-p] for i in range(a+p,b));k=b


def expand(s,x):
    assert len(s.marks)==len(x)
    out=[];prev=0
    for (a,b,p),n in zip(s.marks,x):
        assert n>=0 and n%p==0
        out.extend(s.q[prev:a]);out.extend(s.q[a:a+p]*(n//p));prev=a
    out.extend(s.q[prev:]);return tuple(out)


def affine(dest,delta,x):
    y=list(delta)
    for j,n in zip(dest,x):y[j]+=n
    return tuple(y)


def normalize_regions(q,c,regions,birth=32):
    """regions: sorted disjoint (a,b,p,source owner list); real q is unmodified.
    Add optional new homogeneous markers in unmarked gaps. Exact size offsets.
    """
    allreg=[];prev=0
    for a,b,p,owners in [*regions,(len(q),len(q),0,())]:
        for l,r,v in new_regions(q[prev:a],birth):
            allreg.append((prev+l,prev+r,v,()))
        if p:allreg.append((a,b,p,owners))
        prev=b
    out=[];marks=[];delta=[];dest={};prev=0
    for a,b,p,owners in allreg:
        assert prev<=a<b<=len(q)
        motif=q[a:a+p];assert primitive(motif)==p
        assert all(q[i]==q[a+(i-a)%p] for i in range(a,b))
        out.extend(q[prev:a]);start=len(out);n=3*p+(b-a)%p
        out.extend(motif*3+motif[:(b-a)%p]);marks.append((start,start+n,p))
        for owner in owners:
            assert owner not in dest;dest[owner]=len(delta)
        delta.append(b-a-n);prev=b
    out.extend(q[prev:]);s=State(tuple(out),c,tuple(marks));check_state(s)
    assert set(dest)==set(range(len(dest)))
    return s,tuple(dest[i] for i in range(len(dest))),tuple(delta)


def edge(s,birth=32):
    """Map every source variable to one target marker (never duplicate cells)."""
    q,c=s.q,s.c;z,c2,g=step(q,c)
    groups=[]
    for j,(a,b,p) in enumerate(s.marks):
        cut=a+p;end=cut+p;v=z[cut:end];d=primitive(v);u=v[:d]
        # All existing source periods are multiples of their output period.
        if groups:
            x,y,e,ids=groups[-1]
            if e==d and all(z[k]==z[x+(k-x)%e] for k in range(y,end)):
                groups[-1]=(x,end,e,ids+(j,));continue
        groups.append((cut,end,d,(j,)))
    # Expand each image into the surrounding real periodic material. Midpoint
    # separators keep distinct regions disjoint, even when motifs overlap.
    regions=[]
    for j,(a,b,p,owners) in enumerate(groups):
        L=0 if j==0 else (groups[j-1][1]+a)//2
        R=len(z) if j+1==len(groups) else (b+groups[j+1][0])//2
        l=a;r=b
        while l>L and z[l-1]==z[a+(l-1-a)%p]:l-=1
        while r<R and z[r]==z[a+(r-a)%p]:r+=1
        regions.append((l,r,p,owners))
    s2,d,e=normalize_regions(z,c2,regions,birth)
    assert list(d)==sorted(d)
    for j,k in enumerate(d):assert s.marks[j][2]%s2.marks[k][2]==0
    return Edge(s2,d,e,g)


def make(parts,c,birth=32):
    """parts: explicit tuples or (tuple motif, repeat count) for a marked region.
    Returns normalized seed, and concrete padding vector if all original markers
    had >=3 copies. Neighboring parts may be arbitrary (no artificial carries).
    """
    q=[];regions=[]
    for part in parts:
        if len(part)==2 and isinstance(part[0],tuple):
            u,n=part;p=primitive(u);assert p==len(u) and n>=3
            a=len(q);q.extend(u*n);regions.append((a,len(q),p,()))
        else:q.extend(part)
    s,_,x=normalize_regions(tuple(q),c,regions,birth)
    assert all(v>=0 for v in x) and expand(s,x)==tuple(q)
    return s,x


def compose(start,edges):
    """Each phase x_t = (ordered map f_t, additive d_t) of root x.
    Includes start and every intermediate physical/nonnegative constraint.
    """
    f=tuple(range(len(start.marks)));d=(0,)*len(f);phases=[(f,d)]
    s=start;G=0
    for e in edges:
        f=tuple(e.dest[j] for j in f);d=affine(e.dest,e.delta,d)
        assert len(d)==len(e.state.marks);assert list(f)==sorted(f)
        assert sum(d)==len(start.q)+((int(start.c>=0)+G+e.growth)//2)-len(e.state.q)
        phases.append((f,d));s=e.state;G+=e.growth
    return s,phases,G


def solve_flow(p,phases):
    """Exact necessary/sufficient feasibility of *any* infinite padding orbit.
    Return a componentwise nondecreasing root for induction, or obstruction.
    No floating point or LP. All x are EXTRA CELL counts, not copy counts.
    The caller certifies phase divisibility by its physical target periods.
    """
    f,d=phases[-1];n=len(f);assert len(p)==n
    assert len(d)==n and list(f)==sorted(f)
    for i,j in enumerate(f):assert p[i]%p[j]==0
    if not n:
        return ((),None) if all(v>=0 for _,a in phases for v in a) else (None,'negative empty-root phase')
    anchors={i for i,j in enumerate(f) if i==j};assert anchors
    # Non-fixed nodes form a DAG because f is order-preserving.
    indeg=[0]*n
    for i,j in enumerate(f):
        if i!=j:indeg[j]+=1
    todo=deque(i for i in range(n) if indeg[i]==0 and i not in anchors)
    x=list(d);done=set()
    while todo:
        i=todo.popleft();j=f[i];done.add(i)
        assert x[i]%p[i]==0
        if x[i]<0:return None,('negative transient',i,x[i])
        x[j]+=x[i];indeg[j]-=1
        if not indeg[j] and j not in anchors:todo.append(j)
    assert done|anchors==set(range(n))
    for i in anchors:
        if x[i]<0:return None,('negative anchor drift',i,x[i])
        x[i]=0
    # All phases whose slot lacks an anchor ancestor must satisfy nonnegativity
    # at the eventual forced transient vector. Others are fixed by increasing
    # any one participating anchor by a suitable multiple of its own period.
    for f0,d0 in phases:
        y=affine(f0,d0,x)
        for j,v in enumerate(y):
            if v>=0:continue
            a=next((i for i in anchors if f0[i]==j),None)
            if a is None:return None,('negative anchor-free phase',j,v)
            x[a]+=((-v+p[a]-1)//p[a])*p[a]
    assert all(v>=0 and v%u==0 for v,u in zip(x,p))
    assert all(v>=0 for f0,d0 in phases for v in affine(f0,d0,x))
    assert all(v>=u for u,v in zip(x,affine(f,d,x)))
    return tuple(x),None


def decide_cycle(start,edges):
    s,phases,G=compose(start,edges)
    assert s==start and edges and not bad(start.q,start.c)
    assert all(not bad(e.state.q,e.state.c) for e in edges)
    assert G%2==0
    x,err=solve_flow([m[2] for m in start.marks],phases)
    if x is not None:
        assert G>0, "a positive integer cannot return without width growth"
        for e,(f,d) in zip(edges,phases[1:]):
            assert all(v%p==0 for v,(_,_,p) in zip(affine(f,d,x),e.state.marks))
    return x,err


def selfcheck(N=2500):
    rng=Random(19620261231);checked=0;merges=0;shrinks=0;births=0;debt=0;loops=0
    for _ in range(N):
        parts=[tuple([rng.randrange(1,19)]+[rng.randrange(19) for _ in range(rng.randrange(8))])]
        for j in range(rng.randrange(1,6)):
            u=tuple(rng.randrange(19) for _ in range(rng.randrange(1,10)));u=u[:primitive(u)]
            parts.extend(((u,3+rng.randrange(5)),tuple(rng.randrange(19) for _ in range(rng.randrange(7)))))
        s,_=make(parts,rng.choice([-1]+list(range(0,19,2))),birth=12)
        e=edge(s,birth=12);x=tuple(p*rng.randrange(4,14) for a,b,p in s.marks)
        raw=s.q+(() if s.c<0 else (s.c,))+s.q[::-1];L=len(raw)
        cs=[0];ds=[]
        for v in raw:
            carry,digit=divmod(v+cs[-1],10);cs.append(carry);ds.append(digit)
        for a,b,p in s.marks:
            i=a+p;j=i+p
            assert cs[i]==cs[j] and cs[L-i]==cs[L-j]
            if e.growth:assert ds[L-i]==ds[L-j]
            loops+=1
        y=affine(e.dest,e.delta,x)
        assert all(v>=0 for v in y)
        actual=expand(s,x);expected=expand(e.state,y)
        assert step(actual,s.c)==(expected,e.state.c,e.growth)
        n=realize(actual,s.c);z=n+int(str(n)[::-1]);assert fold_digits(tuple(map(int,str(z))))==(expected,e.state.c)
        assert bad(s.q,s.c)==(str(z)==str(z)[::-1])
        merges+=len(e.dest)-len(set(e.dest));births+=len(e.delta)-len(set(e.dest))
        shrinks+=sum(s.marks[i][2]>e.state.marks[j][2] for i,j in enumerate(e.dest));debt+=sum(a<0 for a in e.delta)
        checked+=1
    print(f'{checked} exact multi-period integer steps, merges={merges}, births={births}, period reductions={shrinks}, negative offsets={debt}, exact transducer loops={loops}, new-period bound={NEW_PERIOD}')

if __name__=='__main__':selfcheck()
