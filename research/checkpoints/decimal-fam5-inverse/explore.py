"""Experiment with exact folded pair-word inverses of 55 0^(2r) 55.
This code is a discovery aid. All theorems are proved separately in Lean.
Run with python3 explore.py DEPTH. Each row is a complete regular language.
"""
from collections import defaultdict, deque, Counter
import sys
centers = [-1,*range(0,19,2)]
digits = range(19)
def ok_end(s,c,accept,edges):
    x,y,d,b=s
    if c<0:
        return x==y and (2*d if d>=0 else -1) in accept[b]
    if (c+x)//10!=y: return False
    l=(c+x)%10
    if d<0: return 2*l in accept[b]
    return any(-1 in accept[v] for v in edges[b][d+l])
def nxt(s,edges):
    x,y,d,b=s
    for q in digits:
        for z in (0,1):
            if (q+z)//10!=y:continue
            h=(q+z)%10
            for v in edges[b][(q+x)%10+(d if d>=0 else h)]:
                yield q,((q+x)//10,z,h if d>=0 else -1,v)
def pre(m):
    start,e,a=m
    init={(0,0,-1,i) for i in start}|{(0,1,1,i) for i in start}
    seen=set(init);queue=deque(init);rev=defaultdict(set);end={};edges=defaultdict(lambda:defaultdict(set));ids={k:j for j,k in enumerate(init)}
    while queue:
        u=queue.popleft()
        # Start vertex is not re-entered.
        if u not in init:
            end[u]={c for c in centers if ok_end(u,c,a,e)}
        for q,v in nxt(u,e):
            if u in init and q==0:continue
            assert v not in init
            if v not in seen:
                seen.add(v);queue.append(v);ids[v]=len(ids)
            rev[v].add(u)
            edges[u][q].add(v)
    good={u for u,z in end.items() if z};queue=deque(good)
    while queue:
        u=queue.popleft()
        for v in rev[u]-good:
            good.add(v);queue.append(v)
    out=defaultdict(lambda:defaultdict(set)); acc=defaultdict(set)
    for u in sorted(good,key=ids.get):
        i=ids[u]
        acc[i]=end.get(u,set())
        for q,V in edges[u].items():
            for v in V & good: out[i][q].add(ids[v])
    return {ids[u] for u in init&good},out,acc
def report(m,i,show=False):
    start,e,a=m
    final=[(u,z) for u,z in a.items() if z]
    print('depth',i,'states',len(a),'arcs',sum(len(y) for x in e.values() for y in x.values()),'initial',sorted(start),'finals',len(final),Counter(c for u,z in final for c in z),flush=True)
    v=start
    for j in range(90):
        if any(a[u] for u in v):
            print('first hit',j,'pairs, term',sorted({c for u in v for c in a[u]}))
            break
        v={w for u in v for z in e[u].values() for w in z}
    if show or len(a)<=25:
        for u in a:print(u,sorted(a[u]), sorted((q,v) for q,z in e[u].items() for v in z))
def seed():
    e=defaultdict(lambda:defaultdict(set));a=defaultdict(set)
    e[0][2]={1};e[1][12]={2};e[2][9]={2};a[2]={-1}
    return {0},e,a
if __name__=='__main__':
    m=seed()
    for i in range(3,int(sys.argv[1])+1):
        m=pre(m)
        report(m,i)
        if not m[0] or len(m[2])>20000:break
