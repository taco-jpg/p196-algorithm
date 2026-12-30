"""Exact outer-prefix necessary ports for the new two-phase synthesis.

Inner carries are universally overapproximated. This is clock/port pruning,
not a full-word return or an all-time claim. The CLI explores at most32
steps with cumulative digit growth at most16; printed depths are16,24,32.
"""
from functools import cache

PREFIXES=((7,4,5,6,-1),(7,4,5,-3,-5),(7,4,5,6,4),
          (7,9,-9,-1,-9),(7,4,5,-1,5),(7,4,-4,8,5),
          (7,9,-9,8,0),(7,4,5,-3,8))
STARTS=tuple(tuple(x+9 for x in r) for r in PREFIXES)

@cache
def forward(p):
    lo=[];c=0
    for x in p:
        c,d=divmod(x+c,10);lo.append(d)
    out=set()
    for c in (0,1):
        hi=[0]*len(p)
        for i in range(len(p)-1,-1,-1):
            c,hi[i]=divmod(p[i]+c,10)
        g=c
        if g:hi=[1]+hi[:-1]
        out.add((tuple(x+y for x,y in zip(lo,hi)),g))
    return out

def main():
    for idx,start in enumerate(STARTS):
        cur={(start,0):''}
        for t in range(1,33):
            nxt={}
            for (state,ng),word in cur.items():
                for out,g in forward(state):
                    if ng+g>16:continue
                    nxt.setdefault((out,ng+g),word+str(g))
            cur=nxt
            if t in (16,24,32):
                hits=[]
                for j,target in enumerate(STARTS):
                    for ng in range(1,17):
                        if (target,ng) in cur:hits.append((j,ng,cur[target,ng]))
                print(idx,t,len(cur),hits,flush=True)

if __name__=='__main__':main()
