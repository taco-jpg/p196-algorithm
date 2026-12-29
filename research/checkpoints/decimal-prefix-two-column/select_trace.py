"""Inspect original 7/8-column cycles for a trace requiring two extra columns.
Run from the sparse repository root. The search selects a witness only.
"""
import ast, re, functools
from pathlib import Path
from itertools import product

def forward(p,e):
    l=[0]
    for a in p:
        l.append((a+l[-1])//10)
    hi=[]
    for a in reversed(p):
        hi.append((a+e)%10)
        e=(a+e)//10
    h=([1] if e else [])+hi[::-1]
    return tuple((a+x)%10+y for a,x,y in zip(p,l,h)),l[-1],e,h[len(p)] if e else 0

@functools.lru_cache(None)
def table(spec,depth):
    rows={}
    for u in product(range(19),repeat=depth):
        out=set()
        for e in (0,1):
            hi=[]
            for z in u[::-1]:
                hi.append((z+e)%10)
                e=(z+e)//10
            if spec[e] is None:continue
            x,g,h=spec[e]
            h=([h] if g else [])+hi[::-1]
            v=[]
            for a,y in zip(u,h):
                v.append((a+x)%10+y)
                x=(a+x)//10
            out.add(tuple(v))
        rows[u]=out
    return rows

def edge(p,q):
    return tuple(r[1:] if r[0]==q else None for r in [forward(p,i) for i in (0,1)])

def find(path,maxlength):
    k=int(path.stem[-1])
    U=ast.literal_eval(re.search(r'def cycleData .*? := (\[.*?\])',path.read_text())[1])
    R=[tuple((x//2//(19**i))%19 for i in range(k)) for x in U]
    E=[edge(p,q) for p,q in zip(R[1:],R)]
    assert all(any(t) for t in E)
    for j in range(len(R)-1):
        pool1=table(E[j],1).keys()
        pool2=table(E[j],2).keys()
        for a in range(j,max(j-maxlength,-1),-1):
            d1=table(E[a],1)
            pool1={v for u in pool1 for v in d1[u]}
            if not pool1:break
            d2=table(E[a],2)
            pool2={v for u in pool2 for v in d2[u]}
            if not pool2:
                yield j-a+1,j+1,R[a:j+2][::-1],E[a:j+1][::-1]
                break

if __name__=="__main__":
    for p in sorted(Path("lean/P196/Agent117RemainingCycles").glob("Cycle*.lean")):
        s=min(find(p,10),default=None)
        print(p.stem,s and s[:2])
        if s and s[0]<=6:
            print(s[2],s[3])

