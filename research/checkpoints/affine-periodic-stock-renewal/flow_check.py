"""Independent integer-program crosscheck of synthetic ordered affine maps.
These are NOT physical orbit cycles or Lychrel witnesses.
"""
from periodic_stock import solve_flow,affine
from random import Random
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint

def independent(p,phases):
    n=len(p);rows=[];lower=[]
    for f,d in phases:
        for j,a in enumerate(d):
            rows.append([p[i]*int(f[i]==j) for i in range(n)]);lower.append(-a)
    f,d=phases[-1]
    for j,a in enumerate(d):
        rows.append([p[i]*(int(f[i]==j)-int(i==j)) for i in range(n)]);lower.append(-a)
    r=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),np.full(n,np.inf)),constraints=LinearConstraint(np.array(rows),np.array(lower),np.full(len(rows),np.inf)))
    assert r.status in (0,2),(r.status,r.message)
    return r.status==0

def test():
    print('synthetic one-way resource flow example:',solve_flow([1,1],[((0,1),(0,0)),((0,1),(-2,-3)),((1,1),(2,-1))]))
    print('synthetic depleting anchor with positive total growth:',solve_flow([1,1],[((0,1),(0,0)),((0,1),(-1,2))]))
    print('synthetic anchor-free intermediate violation:',solve_flow([1,1],[((0,1),(0,0)),((0,1),(-3,0)),((1,1),(2,-1))]))
    rng=Random(196);cnt=[0,0]
    for _ in range(1000):
        n=rng.randrange(1,8);f=tuple(range(n));d=(0,)*n;phases=[(f,d)]
        for t in range(rng.randrange(1,7)):
            m=n if t==0 else rng.randrange(1,8)
            # arbitrary intermediate dimensions and physical order (synthetic)
            g=tuple(sorted(rng.randrange(m) for _ in range(len(d))))
            e=tuple(rng.randrange(-5,6) for _ in range(m));f=tuple(g[i] for i in f);d=affine(g,e,d);phases.append((f,d))
        g=tuple(sorted(rng.randrange(n) for _ in range(len(d))));e=tuple(rng.randrange(-5,6) for _ in range(n));f=tuple(g[i] for i in f);d=affine(g,e,d);phases.append((f,d))
        p=[1]*n;x,err=solve_flow(p,phases);expected=independent(p,phases)
        assert (x is not None)==expected,(phases,x,err,expected)
        cnt[expected]+=1
    print('1000 independent synthetic integer programs agree:',cnt[1],'feasible,',cnt[0],'infeasible')
if __name__=='__main__':test()
