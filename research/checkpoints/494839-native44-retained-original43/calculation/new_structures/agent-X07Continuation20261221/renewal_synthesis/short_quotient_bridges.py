"""Positive bridge discovery after genuine long guarded ancestry.

Unlike short_quotient_reset, the new returned quotient may have any legal
length.  Existing shortest-return descendants are explicitly discarded.
"""
import argparse
from collections import defaultdict
import json
from short_quotient_reset import f


def old_tail(Q,k):
    L=10**(k-2)
    return Q in {11*L,*[11*a*(L-1)+110 for a in (1,2,4,8)]}


def run(h,maximum,steps):
    H=10**h;memo={};sources=defaultdict(list)
    for q0 in range(2,maximum+1,9):
        path=[];q=q0
        while q<H and q not in memo:
            path.append(q);q=f(q)
        exitq=q if q>=H else memo[q]
        for x in path:memo[x]=exitq
        sources[exitq].append(q0)
    out=[]
    for eq,starts in sources.items():
        n=(H-1)*eq
        for t in range(1,steps+1):
            sn=str(n)
            if sn==sn[::-1]:break
            width=len(sn);hit=None
            for k in range(max(h+1,(width+1)//2),width):
                Q,r=divmod(n,10**k-1)
                if r or Q%9!=2 or Q>=10**k:continue
                if not old_tail(Q,k):
                    hit=dict(h=h,k=k,steps=t,source_q=min(starts),
                             source_count=len(starts),return_q=str(Q),
                             exit_q=str(eq),endpoint=sn)
                    out.append(hit);print(json.dumps(hit),flush=True)
                break
            else:
                n+=int(sn[::-1]);continue
            # A known guard tail is already covered by prior work.  Every
            # genuinely new first return is retained for symbolic analysis.
            break
    print(json.dumps(dict(h=h,positive_bridges=len(out))),flush=True)
    return out


if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--widths',type=int,nargs='+',default=[29,30,32])
    p.add_argument('--max-q',type=int,default=999999)
    p.add_argument('--steps',type=int,default=80)
    p.add_argument('--output',default='long_ancestry_positive.json')
    a=p.parse_args();out=[]
    for h in a.widths:out+=run(h,a.max_q,a.steps)
    with open(a.output,'w')as f0:json.dump(out,f0,indent=2)
