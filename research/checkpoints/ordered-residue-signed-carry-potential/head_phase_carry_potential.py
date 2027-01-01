#!/usr/bin/env python3
"""Head-and-parity-indexed additive potential for exact original folded dynamics.
P(q0,q1,...,c) = C[q0,p,c] + sum_i>=1 W[q0,p,qi].
A numerical optimum is exploratory; any positive solution must be exact-checked.
"""
import itertools as it
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
from carry_cocycle_lp import edge,f

def graph(q0,h1):
    g=f(q0,h1);lp,hp,a,b=edge(0,g,q0,h1)
    qp=a+(1 if g else b)
    start=(lp,hp,b) if g else (lp,hp)
    seen={start};todo=[start];es=[];ts=[]
    while todo:
        s=todo.pop();l,h=s[:2]
        for q,hp in it.product(range(19),range(2)):
            e=edge(l,h,q,hp)
            if e:
                lp,hp,a,b=e
                t=(lp,hp,b) if g else (lp,hp)
                es.append((s,t,q,a+(s[2] if g else b)))
                if t not in seen:seen.add(t);todo.append(t)
        if l==h:ts.append((s,10,s[2] if g else 10,None))
        for c in range(10):
            if f(2*c,l)==h:
                cp=(2*c+l)%10
                ts.append((s,c,10 if g else cp,cp+s[2] if g else None))
    return g,qp,start,sorted(seen),es,ts

def W(h,p,q):return ((h-1)*2+p)*30+q
def C(h,p,c):return ((h-1)*2+p)*30+19+c
Gs={(h,e):graph(h,e) for h,e in it.product(range(1,19),range(2))}
N=1080;ps={};n=N
for p,h,e in it.product(range(2),range(1,19),range(2)):
    for s in Gs[h,e][3]:ps[p,h,e,s]=n;n+=1
print('variables',n,flush=True)

def build(lf,lg):
    ri=[];ci=[];data=[];rhs=[]
    def r(*pairs):
        for i,v in pairs:ri.append(len(rhs));ci.append(i);data.append(v)
        rhs.append(0)
    for p in range(2):
        for h in range(1,10):
            for q in range(10):r((W(h,p,q),1))
            for c in ([10] if p==0 else range(5)):r((C(h,p,c),1))
        for q in (0,11):r((W(11,p,q),1))
        for c in ([10] if p==0 else [0]):r((C(11,p,c),1))
    for p,h,e in it.product(range(2),range(1,19),range(2)):
        g,hp,start,S,es,ts=Gs[h,e];pp=p^g;lm=[lf,lg][g]
        r((ps[p,h,e,start],1))
        for s,t,q,qp in es:r((ps[p,h,e,t],1),(ps[p,h,e,s],-1),(W(h,p,q),lm),(W(hp,pp,qp),-1))
        for s,c,cp,qp in ts:
            if (c!=10)!=bool(p):continue
            a=[(ps[p,h,e,s],-1),(C(h,p,c),lm),(C(hp,pp,cp),-1)]
            if qp is not None:a.append((W(hp,pp,qp),-1))
            r(*a)
    return coo_matrix((data,(ri,ci)),shape=(len(rhs),n)).tocsr(),np.array(rhs)

def fold(seed):
    d=list(map(int,str(seed)));L=len(d);q=[d[i]+d[L-1-i] for i in range(L//2)];c=d[L//2] if L%2 else 10;p=L%2
    return [C(q[0],p,c)]+[W(q[0],p,x) for x in q[1:]]

def run():
    lf,lg=map(float,sys.argv[1:3]) if len(sys.argv)>2 else (1,1)
    M,b=build(lf,lg);bounds=[(-1,1)]*N+[(None,None)]*(n-N)
    print('constraints',M.shape,flush=True)
    seeds=tuple(map(int,sys.argv[3:])) or (19170,196,879,1997,10677,99999,189,689,187,199,10199)
    for seed in seeds:
        ob=fold(seed);o=np.zeros(n)
        for i in ob:o[i]-=1
        res=linprog(o,A_ub=M,b_ub=b,bounds=bounds,method='highs-ipm',options={'time_limit':6.0})
        print('seed',seed,'value',-res.fun if res.success else res.message,flush=True)
        if res.success and -res.fun>1e-7:
            print('POTENTIAL',lf,lg,seed,[str(Fraction(x).limit_denominator(10000)) for x in res.x],flush=True);return
if __name__=='__main__':run()
