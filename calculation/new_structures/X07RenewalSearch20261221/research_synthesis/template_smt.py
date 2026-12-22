"""Exact synthesis of complementary X07 words with linked pumping sizes.

No finite search is a proof of an infinite orbit. Any model must be separately
lifted through all lengths using the repository's uniform carry identities.
"""
from __future__ import annotations
import argparse, json, time
from pathlib import Path
import z3 as Z

def synth(a=3,b=3,p=3,steps=24,sizes=(1,2),timeout=60000):
    solver=Z.Solver()
    solver.set(timeout=timeout)
    # A,U,B are MSB first digits of x=q-1. N=x ++ nineComplement(x).
    names=[Z.Int(f'v_{i}') for i in range(a+p+b)]
    A,U,B=names[:a],names[a:a+p],names[a+p:]
    for d in names: solver.add(d>=0,d<=9)
    solver.add(A[0]>=1)
    # Restrict the search to a primitive block of the requested period.
    for proper in range(1,p):
        if p%proper==0:
            solver.add(Z.Or([U[i]!=U[i%proper] for i in range(p)]))
    records=[]
    for sz in sizes:
        x=A+U*sz+B
        xp=A+U*(sz+1)+B
        h=len(x); k=len(xp)
        D=2*k
        row=[[Z.Int(f'd_{sz}_{t}_{i}') for i in range(D)] for t in range(steps+1)]
        lengths=[Z.Int(f'n_{sz}_{t}') for t in range(steps+1)]
        solver.add(lengths[0]==2*h,lengths[-1]==2*k)
        solver.add(Z.Sum(x)%9==1,Z.Sum(xp)%9==1)
        for t in range(steps+1):
            lo=2*h; hi=min(D,2*h+t)
            solver.add(lengths[t]>=lo,lengths[t]<=hi)
            for i,d in enumerate(row[t]):
                solver.add(d>=0,d<=9)
                solver.add(Z.Implies(i>=lengths[t],d==0))
                solver.add(Z.Implies(i+1==lengths[t],d>0))
            # True unpadded reversal, every intermediate source nonpalindromic.
            for ell in range(lo,hi+1):
                solver.add(Z.Implies(lengths[t]==ell,
                    Z.Or([row[t][i]!=row[t][ell-1-i] for i in range(ell//2)])))
        initial=list(reversed(x+[9-d for d in x]))
        final=list(reversed(xp+[9-d for d in xp]))
        for i in range(D):
            solver.add(row[0][i]==(initial[i] if i<len(initial) else 0))
            solver.add(row[-1][i]==final[i])
        # Start at an exit, eliminating a mere guarded initial prefix.
        solver.add(lengths[1]==lengths[0]+1)
        for t in range(steps):
            solver.add(lengths[t+1]>=lengths[t],lengths[t+1]<=lengths[t]+1)
            carry=[Z.Int(f'c_{sz}_{t}_{i}') for i in range(D+1)]
            solver.add(carry[0]==0,carry[-1]==0)
            for c in carry[1:-1]:solver.add(c>=0,c<=1)
            for i in range(D):
                reverse=Z.Sum([Z.If(lengths[t]==ell,row[t][ell-1-i],0)
                    for ell in range(max(2*h,i+1),min(D,2*h+t)+1)])
                solver.add(row[t][i]+reverse+carry[i]==row[t+1][i]+10*carry[i+1])
        records.append((sz,row,lengths))
    start=time.time();answer=solver.check();elapsed=time.time()-start
    result=dict(a=a,b=b,p=p,steps=steps,sizes=list(sizes),status=str(answer),seconds=elapsed)
    if answer==Z.sat:
        model=solver.model();ev=lambda d:model.eval(d).as_long()
        result['A']=''.join(str(ev(v)) for v in A)
        result['U']=''.join(str(ev(v)) for v in U)
        result['B']=''.join(str(ev(v)) for v in B)
        result['orbits']=[]
        for sz,rows,ll in records:
            ns=[''.join(str(ev(v)) for v in reversed(r[:ev(l)])) for r,l in zip(rows,ll)]
            assert all(int(y)==int(x)+int(x[::-1]) for x,y in zip(ns,ns[1:]))
            assert all(x!=x[::-1] for x in ns)
            result['orbits'].append(dict(size=sz,numbers=ns))
    elif answer==Z.unknown:result['reason']=solver.reason_unknown()
    return result

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--a',type=int,default=3)
    ap.add_argument('--b',type=int,default=3);ap.add_argument('--p',type=int,default=3)
    ap.add_argument('--steps',type=int,default=24);ap.add_argument('--seconds',type=int,default=60)
    ap.add_argument('--sizes',default='1,2');args=ap.parse_args()
    r=synth(args.a,args.b,args.p,args.steps,tuple(map(int,args.sizes.split(','))),args.seconds*1000)
    print(json.dumps(r),flush=True)
