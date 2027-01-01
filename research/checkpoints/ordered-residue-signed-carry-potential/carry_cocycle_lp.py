#!/usr/bin/env python3
"""Search additive folded pair potentials with exact F/G carry transducers.
P = A(q0) + sum W(q_i) [i>=1] + C(center), center=10 if even.
Sufficient conditions: P<=0 on exact bad inputs; P(step)>=lam_mode*P.
All edge inequalities use a transducer potential at each reachable state.
LP numerical feasibility is exploratory only, not a certificate.
"""
import itertools as it
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import lil_matrix
from fractions import Fraction

def f(q,l):return (q+l)//10

def edge(l,h,q,hp):
    if f(q,hp)!=h:return None
    return f(q,l),hp,(q+l)%10,(q+hp)%10

def graph(g):
    def succ(s):
        l,h=s[:2]
        for q,hp in it.product(range(19),range(2)):
            e=edge(l,h,q,hp)
            if e:
                lp,hp,a,b=e
                yield ((lp,hp,b) if g else (lp,hp),q,a+(s[2] if g else b))
    starts=[]
    for q,hp in it.product(range(1,19),range(2)):
        e=edge(0,g,q,hp)
        if e:
            lp,hp,a,b=e
            starts.append(((lp,hp,b) if g else (lp,hp),q,a+(1 if g else b)))
    seen=set(s for s,q,qp in starts);todo=list(seen);es=[];ts=[]
    while todo:
        s=todo.pop();l,h=s[:2]
        for t,q,qp in succ(s):
            es.append((s,t,q,qp))
            if t not in seen:seen.add(t);todo.append(t)
        if l==h:ts.append((s,10,s[2] if g else 10,None))
        for c in range(10):
            if f(2*c,l)==h:
                cp=(2*c+l)%10
                ts.append((s,c,10 if g else cp,cp+s[2] if g else None))
    return sorted(seen),starts,es,ts

W=lambda q:q
A=lambda q:19+q-1
C=lambda c:37+c
Gs=[graph(g) for g in range(2)]
ps={};n=48
for g,(S,*_) in enumerate(Gs):
    for s in S:ps[g,s]=n;n+=1
print('variables',n,'graphs',[(len(s),len(a),len(e),len(t)) for s,a,e,t in Gs],flush=True)

def build(lf,lg):
    rows=[]
    def r(*pairs):
        d={}
        for i,v in pairs:d[i]=d.get(i,0)+v
        rows.append(d)
    for q in list(range(10))+[11]:r((W(q),1))
    for q,c in it.product(range(1,10),[0,1,2,3,4,10]):r((A(q),1),(C(c),1))
    for c in (0,10):r((A(11),1),(C(c),1))
    for g,(S,starts,es,ts) in enumerate(Gs):
        lm=[lf,lg][g]
        for s,q,qp in starts:r((ps[g,s],1),(A(q),lm),(A(qp),-1))
        for s,t,q,qp in es:r((ps[g,t],1),(ps[g,s],-1),(W(q),lm),(W(qp),-1))
        for s,c,cp,qp in ts:
            a=[(ps[g,s],-1),(C(c),lm),(C(cp),-1)]
            if qp is not None:a.append((W(qp),-1))
            r(*a)
    M=lil_matrix((len(rows),n))
    for j,d in enumerate(rows):
        for i,v in d.items():M[j,i]=v
    return M.tocsr(),np.zeros(len(rows))

def run():
    objectives=[(W(q),) for q in range(10,19) if q!=11]+[(A(q),C(c)) for q in range(1,19) for c in range(11)]
    for lf,lg in it.product((0.25,0.5,1,2,4),repeat=2):
        M,b=build(lf,lg);bounds=[(-1,1)]*48+[(None,None)]*(n-48)
        for ob in objectives:
            o=np.zeros(n)
            for i in ob:o[i]=-1
            res=linprog(o,A_ub=M,b_ub=b,bounds=bounds,method='highs')
            if res.success and -res.fun>1e-7:
                print('POTENTIAL',lf,lg,ob,-res.fun,flush=True)
                print([str(Fraction(x).limit_denominator(10000)) for x in res.x],flush=True)
                return
        print('NO positive objective',lf,lg,flush=True)
if __name__=='__main__':run()
