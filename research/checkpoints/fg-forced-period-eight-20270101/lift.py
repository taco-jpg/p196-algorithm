from collections import defaultdict,deque
from itertools import product

def step(q,g,h):
    L=0; lo=[]; hi=[]
    for a in q:
        L,d=divmod(a+L,10);lo.append(d)
    for a in reversed(q):
        h,d=divmod(a+h,10);hi.append(d)
    if h!=g:return None
    hi.reverse()
    return tuple(x+y for x,y in zip(lo,([1]+hi[:-1]) if g else hi))

def core(nodes,edges):
    out=defaultdict(set);inc=defaultdict(set)
    for u,v in edges:out[u].add(v);inc[v].add(u)
    live=set(nodes);q=deque(u for u in nodes if not out[u] or not inc[u])
    while q:
        u=q.popleft()
        if u not in live:continue
        live.remove(u)
        for v in out[u]:
            inc[v].discard(u)
            if v in live and not inc[v]:q.append(v)
        for v in inc[u]:
            out[v].discard(u)
            if v in live and not out[v]:q.append(v)
    return live,{(u,v) for u,v in edges if u in live and v in live}

def lift(limit=12,cap=1000000):
    live={(a,) for a in range(1,19)}
    for k in range(1,limit+1):
        nodes=live if k==1 else {p+(a,) for p in live for a in range(19)}
        if len(nodes)>cap:print('cap',k,len(nodes),flush=True);break
        edges=set()
        for p in nodes:
            for h in (0,1):
                f=step(p,0,h)
                if f is None:continue
                for j in (0,1):
                    g=step(f,1,j)
                    if g in nodes:edges.add((p,g))
        live,e=core(nodes,edges)
        print(k,'nodes',len(nodes),'edges',len(edges),'core',len(live),'core edges',len(e),flush=True)
        if len(live)<=100:print('core nodes',sorted(live),flush=True)
        if not live:return k
    return None
if __name__=='__main__':lift()
