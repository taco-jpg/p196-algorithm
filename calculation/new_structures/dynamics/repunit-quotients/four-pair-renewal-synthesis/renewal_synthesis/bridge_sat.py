"""Local positive synthesis: exact decimal bridges with guarded ancestry.

No exclusion or infinite-orbit assertion follows from this exploratory program.
"""
import argparse
import json
import time
from pathlib import Path
import z3


def build(h, bridge_steps, ancestry, jump, timeout_ms=45000, seed=17):
    # The last pre-exit input has exactly 2h digits.  Each preceding quotient
    # gains at most one digit, so these are complete length bounds for ancestry.
    total = ancestry + bridge_steps
    width = 2*h + bridge_steps + 1
    lo = max(h+1, 2*h-ancestry)
    s=z3.Solver()
    s.set(timeout=timeout_ms, random_seed=seed)
    d=[[z3.Int(f'd_{t}_{i}') for i in range(width)] for t in range(total+1)]
    lens=[z3.Int(f'l_{t}') for t in range(total+1)]
    for t in range(total+1):
        minlen=max(lo,2*h-(ancestry-t)) if t<=ancestry else 2*h+1
        maxlen=2*h if t<=ancestry else 2*h+(t-ancestry)
        s.add(lens[t]>=minlen,lens[t]<=maxlen)
        s.add(*[z3.And(x>=0,x<=9) for x in d[t]])
        for i in range(width):
            s.add(z3.Implies(lens[t]<=i,d[t][i]==0))
        s.add(z3.Or(*[z3.And(lens[t]==ll,d[t][ll-1]>0)
                         for ll in range(minlen,maxlen+1)]))
        # A palindrome at any of these actual orbit states is forbidden.
        s.add(z3.Or(*[z3.And(lens[t]==ll,
                         z3.Or(*[d[t][i]!=d[t][ll-1-i] for i in range(ll//2)]))
                         for ll in range(minlen,maxlen+1)]))
    s.add(lens[ancestry]==2*h,lens[ancestry+1]==2*h+1)
    for t in range(total):
        c=[z3.Int(f'c_{t}_{i}') for i in range(width+1)]
        s.add(c[0]==0,c[-1]==0)
        s.add(*[z3.Or(x==0,x==1) for x in c[1:-1]])
        minlen=max(lo,2*h-(ancestry-t)) if t<=ancestry else 2*h+1
        maxlen=2*h if t<=ancestry else 2*h+(t-ancestry)
        for ll in range(minlen,maxlen+1):
            eqs=[d[t+1][i]+10*c[i+1] == d[t][i]+(d[t][ll-1-i] if i<ll else 0)+c[i]
                 for i in range(width)]
            eqs.append(lens[t+1]==ll+c[ll])
            s.add(z3.Implies(lens[t]==ll,z3.And(*eqs)))
    def guard(t,k):
        m=lens[t]-k
        s.add(m>=1,m<=k)
        for i in range(k):
            s.add(z3.If(i<m,d[t][i]+d[t][i+k]==9,d[t][i]==9))
        s.add(z3.Sum(d[t][k:])%9==1)
    for t in range(ancestry+1):guard(t,h)
    guard(total,h+jump)
    # Return should be genuinely new, not a known three-step landing followed
    # by additional guarded steps at the same new exponent.
    for t in range(ancestry+1,total):
        k=h+jump
        m=lens[t]-k
        terms=[m>=1,m<=k,z3.Sum(d[t][k:])%9==1]
        for i in range(k):terms.append(z3.If(i<m,d[t][i]+d[t][i+k]==9,d[t][i]==9))
        s.add(z3.Not(z3.And(*terms)))
    return s,d,lens


def solve(h, bridge, ancestry, jump, timeout, seed):
    start=time.monotonic()
    s,ds,ls=build(h,bridge,ancestry,jump,timeout,seed)
    built=time.monotonic()
    status=s.check()
    out=dict(h=h,bridge=bridge,ancestry=ancestry,jump=jump,status=str(status),
             build_seconds=round(built-start,3),solve_seconds=round(time.monotonic()-built,3))
    if status==z3.sat:
        m=s.model()
        ns=[]
        for d,l in zip(ds,ls):
            ll=m.eval(l).as_long()
            n=sum(m.eval(d[i]).as_long()*10**i for i in range(ll))
            assert len(str(n))==ll and str(n)!=str(n)[::-1]
            ns.append(n)
        assert all(a+int(str(a)[::-1])==b for a,b in zip(ns,ns[1:]))
        for n in ns[:ancestry+1]:
            q,r=divmod(n,10**h-1)
            assert r==0 and 0<q<10**h and q%9==2
        q,r=divmod(ns[-1],10**(h+jump)-1)
        assert r==0 and 0<q<10**(h+jump) and q%9==2
        out.update(numbers=[str(n) for n in ns],exit_q=str(ns[ancestry]//(10**h-1)),return_q=str(q))
    elif status==z3.unknown:out['reason']=s.reason_unknown()
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--h',type=int,default=14)
    p.add_argument('--steps',type=int,nargs='+',default=[7,8,9,10,11,12])
    p.add_argument('--ancestry',type=int,default=3)
    p.add_argument('--jump',type=int,default=1)
    p.add_argument('--timeout',type=int,default=45000)
    p.add_argument('--seed',type=int,default=17)
    p.add_argument('--output',default='bridge_results.jsonl')
    args=p.parse_args()
    for t in args.steps:
        ans=solve(args.h,t,args.ancestry,args.jump,args.timeout,args.seed)
        print(json.dumps(ans),flush=True)
        with open(args.output,'a') as f:f.write(json.dumps(ans)+'\n')
