#!/usr/bin/env python3
"""Combine head phase and ordered prefix residue in one exact carry potential.
Exploratory LP; no certificate unless all constraints are checked rationally.
"""
import itertools as it
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
from head_phase_carry_potential import Gs
from residue_carry_potential import outres
import sys
N=9*30
P=18*2*N
W=lambda h,p,r,q:((h-1)*2+p)*N+r*30+q
C=lambda h,p,r,c:((h-1)*2+p)*N+r*30+19+c
ps={};bad={};n=P
for p,h,e in it.product(range(2),range(1,19),range(2)):
    for s,r in it.product(Gs[h,e][3],range(9)):ps[p,h,e,s,r]=n;n+=1
for p,h in it.product(range(2),list(range(1,10))+[11]):
    for r in range(9):bad[p,h,r]=n;n+=1

def build(lf,lg):
    ri=[];ci=[];data=[];rhs=[]
    def row(*pairs):
        for i,v in pairs:ri.append(len(rhs));ci.append(i);data.append(v)
        rhs.append(0)
    for p,h in it.product(range(2),list(range(1,10))+[11]):
        qs=range(10) if h<10 else (0,11)
        cs=(10,) if p==0 else (range(5) if h<10 else (0,))
        row((bad[p,h,h%9],-1))
        for r,q in it.product(range(9),qs):row((bad[p,h,r],1),(W(h,p,r,q),1),(bad[p,h,(r+q)%9],-1))
        for r,c in it.product(range(9),cs):
            if (r+(c if c!=10 else 0))%9==0:row((bad[p,h,r],1),(C(h,p,r,c),1))
    for p,h,e in it.product(range(2),range(1,19),range(2)):
        g,hp,start,S,es,ts=Gs[h,e];pp=p^g;lm=[lf,lg][g]
        assert outres(g,start,h%9)==hp%9
        row((ps[p,h,e,start,h%9],1))
        for (s,t,q,qp),r in it.product(es,range(9)):
            r2=(r+q)%9;rp=outres(g,s,r)
            assert outres(g,t,r2)==(rp+qp)%9
            row((ps[p,h,e,t,r2],1),(ps[p,h,e,s,r],-1),(W(h,p,r,q),lm),(W(hp,pp,rp,qp),-1))
        for (s,c,cp,qp),r in it.product(ts,range(9)):
            if (c!=10)!=bool(p) or (r+(0 if c==10 else c))%9:continue
            rp=outres(g,s,r);rp2=(rp+(0 if qp is None else qp))%9
            assert (rp2+(0 if cp==10 else cp))%9==0
            a=[(ps[p,h,e,s,r],-1),(C(h,p,r,c),lm),(C(hp,pp,rp2,cp),-1)]
            if qp is not None:a.append((W(hp,pp,rp,qp),-1))
            row(*a)
    return coo_matrix((data,(ri,ci)),shape=(len(rhs),n)).tocsr(),np.array(rhs)

def fold(seed):
    d=list(map(int,str(seed)));assert sum(d)%9==0;L=len(d);q=[d[i]+d[L-1-i] for i in range(L//2)];c=d[L//2] if L%2 else 10;p=L%2;h=q[0]
    r=h%9;ob=[]
    for x in q[1:]:ob.append(W(h,p,r,x));r=(r+x)%9
    return ob+[C(h,p,r,c)]

if __name__=='__main__':
    lf,lg=map(float,sys.argv[1:3]) if len(sys.argv)>2 else (1,1)
    M,b=build(lf,lg);print('constraints',M.shape,flush=True);bounds=[(-1,1)]*P+[(None,None)]*(n-P)
    seed=19170;ob=fold(seed);o=np.zeros(n)
    for i in ob:o[i]-=1
    res=linprog(o,A_ub=M,b_ub=b,bounds=bounds,method='highs-ipm',options={'time_limit':12.0})
    print('seed',seed,'value',-res.fun if res.success else res.message,flush=True)
    if res.success and -res.fun>1e-7:print('POTENTIAL',[str(Fraction(x).limit_denominator(10000)) for x in res.x],flush=True)
