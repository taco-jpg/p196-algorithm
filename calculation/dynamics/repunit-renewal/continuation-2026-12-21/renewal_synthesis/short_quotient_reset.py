"""Positive exact-reset search; no finite-survival conclusion is reported."""
import argparse
from collections import defaultdict
import json
import time


def f(q):
    m=len(str(q))
    return q+1+int(str(10**m-q).zfill(m)[::-1])


def run(h,maximum,bridge):
    H=10**h
    memo={}
    sources=defaultdict(list)
    for q0 in range(2,maximum+1,9):
        path=[];q=q0
        while q<H and q not in memo:
            path.append(q);q=f(q)
        exitq=q if q>=H else memo[q]
        for x in path:memo[x]=exitq
        sources[exitq].append(q0)
    print(json.dumps(dict(h=h,positive_target='short-quotient reset',
                         distinct_exit_states=len(sources),memo_states=len(memo))),flush=True)
    hits=[]
    for exitq,starts in sources.items():
        n=(H-1)*exitq
        for t in range(1,bridge+1):
            sn=str(n)
            if sn==sn[::-1]:break
            width=len(sn)
            for k in range(max(h+1,width-len(str(maximum))),width):
                Q,r=divmod(n,10**k-1)
                if r==0 and 0<Q<=maximum and Q%9==2:
                    hit=dict(h=h,bridge=t,k=k,return_q=Q,exact_reset=Q in starts,
                             source_quotients=starts,exit_q=str(exitq),endpoint=sn)
                    hits.append(hit);print(json.dumps(hit),flush=True)
            n+=int(sn[::-1])
    return hits


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--widths',nargs='+',type=int,default=[14,16])
    p.add_argument('--max-q',type=int,default=99999)
    p.add_argument('--bridge',type=int,default=60)
    p.add_argument('--output',default='short_reset_positive.json')
    a=p.parse_args();hits=[]
    for h in a.widths:hits+=run(h,a.max_q,a.bridge)
    with open(a.output,'w')as f0:json.dump(hits,f0,indent=2)
    print(json.dumps({'exact_positive_resets':[x for x in hits if x['exact_reset']],
                      'other_positive_short_returns':len(hits)}),flush=True)
