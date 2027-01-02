"""Standalone reproducer of the all-width one-site potential obstruction.

Python 3, SciPy. Floating LP chooses support; exact Fraction elimination and
an exact coordinate check certify each bound. This consolidated version uses
the same equations as the independently executed multi-file checkpoint.
"""
import collections, itertools, heapq
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def graph(mode,e,g,bad):
    # start and end have fixed zero node potential
    start=(0,g,1 if g else -1,-1,-1)
    end='end'
    seen={start}; todo=collections.deque([start]); edges=[]
    while todo:
        s=todo.popleft()
        l,h,p,mi,mo=s
        for q in range(1 if mi<0 else 0,19):
            ln,u=divmod(q+l,10)
            for hn in (0,1):
                hh,v=divmod(q+hn,10)
                if hh!=h: continue
                vp=p if g else v
                if bad and u!=vp: continue
                z=u+vp
                ii=(int(q>=10) if mode else 0) if mi<0 else mi
                oo=(int(z>=10) if mode else 0) if mi<0 else mo
                t=(ln,hn,v if g else -1,ii,oo)
                kind='H' if mi<0 else 'W'
                edges.append((s,t,[(kind,ii,q)],[] if bad else [(kind,oo,z)]))
                if t not in seen: seen.add(t); todo.append(t)
        if mi<0: continue
        for c in range(10) if e else (-1,):
            if e:
                hh,d=divmod(2*c+l,10)
                if hh!=h: continue
            elif l!=h: continue
            else: d=-1
            if not g: outs=[('E',mo,d)]
            elif not e: outs=[('E',mo,p)]
            else:
                if bad and d!=p: continue
                outs=[('W',mo,d+p),('E',mo,-1)]
            edges.append((s,end,[('E',mi,c)],[] if bad else outs))
    rev=collections.defaultdict(list)
    for s,t,*_ in edges: rev[t].append(s)
    keep={end};todo=collections.deque([end])
    while todo:
        for s in rev[todo.popleft()]:
            if s not in keep:keep.add(s);todo.append(s)
    return start,end,[x for x in edges if x[0] in keep and x[1] in keep]

def matrix(mode):
    ids={}
    def var(x):
        if x not in ids:ids[x]=len(ids)
        return ids[x]
    for m in range(2 if mode else 1):
        for a in range(1,19):var(('H',m,a))
        for a in range(19):var(('W',m,a))
        for c in range(-1,10):var(('E',m,c))
    nfeat=len(ids)
    rows=[];cols=[];vals=[];nr=0
    for e,g,bad in itertools.product((0,1),repeat=3):
        start,end,edges=graph(mode,e,g,bad)
        for s,t,ins,outs in edges:
            k=collections.Counter()
            for x in ins:k[var(x)]+=1
            for x in outs:k[var(x)]-=1
            if t not in (start,end):k[var(('pi',e,g,bad,t))]+=1
            if s not in (start,end):k[var(('pi',e,g,bad,s))]-=1
            for j,v in k.items():
                if v:rows.append(nr);cols.append(j);vals.append(v)
            nr+=1
    A=coo_matrix((vals,(rows,cols)),shape=(nr,len(ids))).tocsr()
    return ids,nfeat,A

def exact(A,target,ans):
    support=[i for i,v in enumerate(ans.ineqlin.marginals) if v < -1e-10]
    N=A.shape[1]
    R=[{} for _ in range(N)]
    rhs=[F(target.get(i,0)) for i in range(N)]
    C={i:set() for i in support}
    for i in support:
        for j,v in zip(A.indices[A.indptr[i]:A.indptr[i+1]],A.data[A.indptr[i]:A.indptr[i+1]]):
            j=int(j);R[j][i]=F(int(v));C[i].add(j)
    heap=[(len(r),j) for j,r in enumerate(R) if r]
    heapq.heapify(heap);order=[]
    while heap:
        k,j=heapq.heappop(heap);r=R[j]
        if not r or len(r)!=k:continue
        i=min(r,key=lambda x:len(C[x]));a=r[i]
        base={x:v/a for x,v in r.items() if x!=i};b=rhs[j]/a
        order.append((i,base,b))
        for jj in list(C[i]):
            if jj==j:continue
            t=R[jj];v=t.pop(i);rhs[jj]-=v*b
            for x,z in base.items():
                new=t.get(x,0)-v*z
                if new:t[x]=new;C[x].add(jj)
                elif x in t:del t[x];C[x].discard(jj)
            if t:heapq.heappush(heap,(len(t),jj))
            elif rhs[jj]:raise ValueError('inconsistent')
        for x in r:C[x].discard(j)
        R[j]={};rhs[j]=F(0)
    assert not any(rhs)
    y={i:F(0) for i in support}
    for i,base,b in reversed(order):y[i]=b-sum(v*y[x] for x,v in base.items())
    assert all(v>=0 for v in y.values())
    # Independent exact check of all coordinates, including node potentials.
    check=collections.defaultdict(F)
    for i,v in y.items():
        for j,z in zip(A.indices[A.indptr[i]:A.indptr[i+1]],A.data[A.indptr[i]:A.indptr[i+1]]):
            check[int(j)]+=v*int(z)
    assert all(check[j]==target.get(j,0) for j in range(N))
    return {i:v for i,v in y.items() if v}

def run(mode):
    ids,nfeat,A=matrix(mode)
    b=np.zeros(A.shape[0])
    bounds=[(-1,1)]*nfeat+[(None,None)]*(A.shape[1]-nfeat)
    targets=[]
    for m in range(2 if mode else 1):
        for q in range(19):targets.append({ids[('W',m,q)]:1})
    for a in range(1,19):
        m=int(a>=10) if mode else 0
        for c in range(-1,10):targets.append({ids[('H',m,a)]:1,ids[('E',m,c)]:1})
    n=0
    for target in targets:
        obj=np.zeros(A.shape[1])
        for j,v in target.items():obj[j]=-v
        ans=linprog(obj,A_ub=A,b_ub=b,bounds=bounds,method='highs')
        assert ans.success and -ans.fun<1e-8
        exact(A,target,ans)
        n+=1
        if n%25==0:print('checked',n,flush=True)
    print('mode',mode,'constraints',A.shape,'exact objectives',n,flush=True)

if __name__=='__main__':
    run(False)
    run(True)
