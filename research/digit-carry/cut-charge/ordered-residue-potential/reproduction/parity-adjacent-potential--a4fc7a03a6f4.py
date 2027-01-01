#!/usr/bin/env python3
"""Parity-dependent adjacent-pair potential with exact bad-language duals.
All numerical LP outputs exploratory only. A positive result needs exact rational verification.
"""
import itertools as it
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
import sys
from fractions import Fraction
from adjacent_carry_potential import Gs,W,A,C,N
P=2*N
ps={};n=P
for parity,g in it.product(range(2),repeat=2):
    for s in Gs[g][0]:ps[parity,g,s]=n;n+=1
bad={}
for p,g in it.product(range(2),repeat=2):
    for q in (range(10) if g==0 else (0,11)):
        bad[p,g,q]=n;n+=1
print('variables',n,flush=True)

def build(lf,lg):
    ri=[];ci=[];data=[];rhs=[]
    def r(*pairs):
        for i,v in pairs:ri.append(len(rhs));ci.append(i);data.append(v)
        rhs.append(0)
    for p,g in it.product(range(2),repeat=2):
        qs=range(10) if g==0 else (0,11)
        hs=range(1,10) if g==0 else (11,)
        cs=(10,) if p==0 else (range(5) if g==0 else (0,))
        z=p*N
        for q in hs:r((z+A(q),1),(bad[p,g,q],-1))
        for q,t in it.product(qs,repeat=2):r((bad[p,g,q],1),(z+W(q,t),1),(bad[p,g,t],-1))
        for q,c in it.product(qs,cs):r((bad[p,g,q],1),(z+C(q,c),1))
    for p,g in it.product(range(2),repeat=2):
        S,starts,es,ts=Gs[g];z=p*N;zp=(p^g)*N;lm=[lf,lg][g]
        for s,q,qp in starts:r((ps[p,g,s],1),(z+A(q),lm),(zp+A(qp),-1))
        for s,t,q,qp in es:r((ps[p,g,t],1),(ps[p,g,s],-1),(z+W(s[3],q),lm),(zp+W(s[4],qp),-1))
        for s,c,cp,qp in ts:
            if (c!=10)!=bool(p):continue
            a=[(ps[p,g,s],-1),(z+C(s[3],c),lm),(zp+C(s[4] if qp is None else qp,cp),-1)]
            if qp is not None:a.append((zp+W(s[4],qp),-1))
            r(*a)
    return coo_matrix((data,(ri,ci)),shape=(len(rhs),n)).tocsr(),np.array(rhs)

def fold(seed):
    d=list(map(int,str(seed)));L=len(d);q=[d[i]+d[L-1-i] for i in range(L//2)];c=d[L//2] if L%2 else 10;z=(L%2)*N
    return [z+A(q[0]),z+C(q[-1],c)]+[z+W(a,b) for a,b in zip(q,q[1:])]

def run():
    lf,lg=map(float,sys.argv[1:3]) if len(sys.argv)>2 else (1,1)
    M,b=build(lf,lg);bounds=[(-1,1)]*P+[(None,None)]*(n-P)
    print('constraints',M.shape,flush=True)
    seeds=tuple(map(int,sys.argv[3:])) or (19170,196,879,1997,10677,99999,189,689,187,199,10199)
    for seed in seeds:
        ob=fold(seed);o=np.zeros(n)
        for i in ob:o[i]-=1
        res=linprog(o,A_ub=M,b_ub=b,bounds=bounds,method='highs-ipm',options={'time_limit':8.0})
        print('seed',seed,'value',-res.fun if res.success else res.message,flush=True)
        if res.success and -res.fun>1e-7:
            print('POTENTIAL',lf,lg,seed,[str(Fraction(x).limit_denominator(10000)) for x in res.x],flush=True);return
if __name__=='__main__':run()
