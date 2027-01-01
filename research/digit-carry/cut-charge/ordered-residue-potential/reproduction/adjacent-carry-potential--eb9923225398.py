#!/usr/bin/env python3
"""Search exact additive adjacent-pair potentials via carry-transducer shortest-path duals.
Not a certificate unless a rational solution is extracted and independently checked.
"""
import itertools as it
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from fractions import Fraction
import sys
from carry_cocycle_lp import edge,f

def graph(g):
    starts=[]
    for q,hp in it.product(range(1,19),range(2)):
        e=edge(0,g,q,hp)
        if e:
            lp,hp,a,b=e;qp=a+(1 if g else b)
            starts.append(((lp,hp,b if g else -1,q,qp),q,qp))
    seen=set(s for s,_,_ in starts);todo=list(seen);es=[];ts=[]
    while todo:
        s=todo.pop();l,h,pb,last,lastp=s
        for q,hp in it.product(range(19),range(2)):
            e=edge(l,h,q,hp)
            if not e:continue
            lp,hp,a,b=e;qp=a+(pb if g else b)
            t=(lp,hp,b if g else -1,q,qp)
            es.append((s,t,q,qp))
            if t not in seen:seen.add(t);todo.append(t)
        if l==h:ts.append((s,10,pb if g else 10,None))
        for c in range(10):
            if f(2*c,l)==h:
                cp=(2*c+l)%10
                ts.append((s,c,10 if g else cp,cp+pb if g else None))
    return sorted(seen),starts,es,ts
W=lambda a,b:19*a+b
A=lambda q:361+q-1
C=lambda q,c:379+11*q+c
N=588
Gs=[graph(g) for g in range(2)]
ps={};n=N
for g,(S,*_) in enumerate(Gs):
    for s in S:ps[g,s]=n;n+=1
print('variables',n,'graphs',[(len(s),len(a),len(e),len(t)) for s,a,e,t in Gs],flush=True)

def build(lf,lg):
    ri=[];ci=[];data=[];rhs=[]
    def r(*pairs):
        for i,v in pairs:ri.append(len(rhs));ci.append(i);data.append(v)
        rhs.append(0)
    for qs,heads,cs in [(range(10),range(1,10),(0,1,2,3,4,10)),((0,11),(11,),(0,10))]:
        for q,t in it.product(qs,repeat=2):r((W(q,t),1))
        for h,q,c in it.product(heads,qs,cs):r((A(h),1),(C(q,c),1))
    for g,(S,starts,es,ts) in enumerate(Gs):
        lm=[lf,lg][g]
        for s,q,qp in starts:r((ps[g,s],1),(A(q),lm),(A(qp),-1))
        for s,t,q,qp in es:r((ps[g,t],1),(ps[g,s],-1),(W(s[3],q),lm),(W(s[4],qp),-1))
        for s,c,cp,qp in ts:
            a=[(ps[g,s],-1),(C(s[3],c),lm),(C(s[4] if qp is None else qp,cp),-1)]
            if qp is not None:a.append((W(s[4],qp),-1))
            r(*a)
    return coo_matrix((data,(ri,ci)),shape=(len(rhs),n)).tocsr(),np.array(rhs)

def fold(seed):
    d=list(map(int,str(seed)));L=len(d);q=[d[i]+d[L-1-i] for i in range(L//2)];c=d[L//2] if L%2 else 10
    return [A(q[0]),C(q[-1],c)]+[W(a,b) for a,b in zip(q,q[1:])]

def run():
    lf,lg=map(float,sys.argv[1:3]) if len(sys.argv)>2 else (1,1)
    M,b=build(lf,lg);bounds=[(-1,1)]*N+[(None,None)]*(n-N)
    print('constraints',M.shape,flush=True)
    for seed in (19170,196,879,1997,10677,99999,189,689,187,199,10199):
        ob=fold(seed);o=np.zeros(n)
        for i in ob:o[i]-=1
        res=linprog(o,A_ub=M,b_ub=b,bounds=bounds,method='highs',options={'time_limit':4.0})
        print('seed',seed,'value',-res.fun if res.success else res.message,flush=True)
        if res.success and -res.fun>1e-7:
            print('POTENTIAL',lf,lg,seed,[str(Fraction(x).limit_denominator(10000)) for x in res.x],flush=True);return
if __name__=='__main__':run()
