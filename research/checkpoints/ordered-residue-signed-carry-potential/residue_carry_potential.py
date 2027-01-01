#!/usr/bin/env python3
"""Ordered prefix-residue potentials on the genuine decimal residue-zero subsystem.
An LP positive result requires exact rational verification, not numerical trust.
"""
import itertools as it
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
from carry_cocycle_lp import Gs,f
# A(q0), W(r,q), C(r,c) for each parity. r is prefix digit mass modulo 9.
N=18+9*19+9*11
P=2*N
A=lambda p,q:p*N+q-1
W=lambda p,r,q:p*N+18+19*r+q
C=lambda p,r,c:p*N+18+9*19+11*r+c
ps={};bad={};n=P
for p,g in it.product(range(2),repeat=2):
    for s,r in it.product(Gs[g][0],range(9)):ps[p,g,s,r]=n;n+=1
    for r in range(9):bad[p,g,r]=n;n+=1

def outres(g,s,r):
    l,h=s[:2]
    return (2*r-l+h-(s[2] if g else 0))%9

def build(lf,lg):
    ri=[];ci=[];data=[];rhs=[]
    def row(*pairs):
        for i,v in pairs:ri.append(len(rhs));ci.append(i);data.append(v)
        rhs.append(0)
    for p,g in it.product(range(2),repeat=2):
        qs=range(10) if not g else (0,11)
        heads=range(1,10) if not g else (11,)
        cs=(10,) if p==0 else (range(5) if not g else (0,))
        for q in heads:row((A(p,q),1),(bad[p,g,q%9],-1))
        for r,q in it.product(range(9),qs):row((bad[p,g,r],1),(W(p,r,q),1),(bad[p,g,(r+q)%9],-1))
        for r,c in it.product(range(9),cs):
            if (r+(c if c!=10 else 0))%9==0:row((bad[p,g,r],1),(C(p,r,c),1))
    for p,g in it.product(range(2),repeat=2):
        S,starts,es,ts=Gs[g];pp=p^g;lm=[lf,lg][g]
        for s,q,qp in starts:
            assert outres(g,s,q%9)==qp%9
            row((ps[p,g,s,q%9],1),(A(p,q),lm),(A(pp,qp),-1))
        for (s,t,q,qp),r in it.product(es,range(9)):
            r2=(r+q)%9;rp=outres(g,s,r)
            assert outres(g,t,r2)==(rp+qp)%9
            row((ps[p,g,t,r2],1),(ps[p,g,s,r],-1),(W(p,r,q),lm),(W(pp,rp,qp),-1))
        for (s,c,cp,qp),r in it.product(ts,range(9)):
            if (c!=10)!=bool(p) or (r+(0 if c==10 else c))%9:continue
            rp=outres(g,s,r);rp2=(rp+(0 if qp is None else qp))%9
            assert (rp2+(0 if cp==10 else cp))%9==0
            a=[(ps[p,g,s,r],-1),(C(p,r,c),lm),(C(pp,rp2,cp),-1)]
            if qp is not None:a.append((W(pp,rp,qp),-1))
            row(*a)
    return coo_matrix((data,(ri,ci)),shape=(len(rhs),n)).tocsr(),np.array(rhs)

def fold(seed):
    d=list(map(int,str(seed)));assert sum(d)%9==0;L=len(d);q=[d[i]+d[L-1-i] for i in range(L//2)];c=d[L//2] if L%2 else 10;p=L%2
    r=q[0]%9;ob=[A(p,q[0])]
    for x in q[1:]:ob.append(W(p,r,x));r=(r+x)%9
    return ob+[C(p,r,c)]

def run():
    lf,lg=map(float,sys.argv[1:3]) if len(sys.argv)>2 else (1,1)
    M,b=build(lf,lg);bounds=[(-1,1)]*P+[(None,None)]*(n-P)
    print('constraints',M.shape,flush=True)
    seeds=tuple(map(int,sys.argv[3:])) or (19170,189,198,279,999,1998,1098,99999,10989)
    for seed in seeds:
        ob=fold(seed);o=np.zeros(n)
        for i in ob:o[i]-=1
        res=linprog(o,A_ub=M,b_ub=b,bounds=bounds,method='highs-ipm',options={'time_limit':6.0})
        print('seed',seed,'value',-res.fun if res.success else res.message,flush=True)
        if res.success and -res.fun>1e-7:
            print('POTENTIAL',lf,lg,seed,[str(Fraction(x).limit_denominator(10000)) for x in res.x],flush=True);return
if __name__=='__main__':run()
