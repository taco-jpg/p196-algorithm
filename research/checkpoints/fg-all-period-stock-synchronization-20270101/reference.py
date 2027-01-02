"""Independent compact reproduction of all-period head/bulk synchronization.
Usage: python reference.py 5 (all p<=4, and Opp9, through head width 5).
For larger widths the optimized C++ files in the execution archive are preferable.
"""
from collections import defaultdict, deque
from itertools import product
import sys

def step(q,g,h):
    L=0; lo=[]; hi=[]
    for a in q:
        L,d=divmod(a+L,10);lo.append(d)
    for a in reversed(q):
        h,d=divmod(a+h,10);hi.append(d)
    if h!=g:return None
    hi.reverse()
    return tuple(x+y for x,y in zip(lo,([1]+hi[:-1]) if g else hi)),L,hi[-1]

def ring(q,g):
    if all(a==9 for a in q):return None
    p=len(q);j=next(i for i,a in enumerate(q) if a!=9)
    L=[0]*p;H=[0]*p;l=[0]*p;v=[0]*p
    c=q[j]//10
    for k in range(1,p+1):
        i=(j+k)%p;L[i]=c;c,l[i]=divmod(q[i]+c,10)
    c=q[j]//10
    for k in range(1,p+1):
        i=(j-k)%p;v0=q[i]+c;c,v[i]=divmod(v0,10);H[i]=c
    return tuple(l[i]+v[(i-g)%p] for i in range(p)),L,H,v

def round_ring(q):
    a=ring(q,0)
    if a is None:return None
    b=ring(a[0],1)
    if b is None:return None
    return b[0],tuple((a[1][i],a[2][i],b[1][i],b[2][i],b[3][(i-1)%len(q)]) for i in range(len(q)))

def schedules():
    all_s=set()
    for p in range(1,5):
        done=set();count=0
        for q in product(range(19),repeat=p):
            path=[];pos={};labels=[];u=q
            while u is not None and u not in done and u not in pos:
                pos[u]=len(path);path.append(u);r=round_ring(u)
                if r is None:u=None;break
                u,s=r;labels.append(s)
            if u in pos:
                count+=1
                for i in range(p):
                    s=tuple(row[i] for row in labels[pos[u]:]);all_s.add(min(s[j:]+s[:j] for j in range(len(s))))
            done.update(path)
        print('ring',p,count,flush=True)
    return sorted(all_s)

def prune(nodes,arcs):
    out=defaultdict(list);inc=defaultdict(list)
    for u,v,l in arcs:out[u].append((v,l));inc[v].append(u)
    od={u:len(out[u]) for u in nodes};idg={u:len(inc[u]) for u in nodes}
    live=set(nodes);todo=deque(u for u in nodes if not od[u] or not idg[u])
    while todo:
        u=todo.popleft()
        if u not in live:continue
        live.remove(u)
        for v,l in out[u]:
            if v in live:
                idg[v]-=1
                if not idg[v]:todo.append(v)
        for v in inc[u]:
            if v in live:
                od[v]-=1
                if not od[v]:todo.append(v)
    return live,[(u,v,l) for u in live for v,l in out[u] if v in live]

def graph(prev):
    nodes={u+(a,) for u in prev for a in range(19) if u or a}
    arcs=[]
    for u in nodes:
        for hf,hg in product(range(2),repeat=2):
            a=step(u,0,hf)
            if a is None:continue
            b=step(a[0],1,hg)
            if b is not None and b[0] in nodes:arcs.append((u,b[0],(a[1],hf,b[1],hg,b[2])))
    return prune(nodes,arcs)

def has_cycle(succ):
    done=set()
    for u in succ:
        path=set()
        while u in succ and u not in done and u not in path:
            path.add(u);u=succ[u]
        if u in path:return True
        done.update(path)
    return False

def main(wmax):
    sc=schedules();print('unique schedules',len(sc),flush=True);assert len(sc)==83
    prev={()}
    for w in range(1,wmax+1):
        prev,arcs=graph(prev)
        by=defaultdict(list)
        for u,v,l in arcs:by[l].append((u,v))
        if w<3:continue
        ne=0
        for s in sc:
            succ={(u,r):(v,(r+1)%len(s)) for r,l in enumerate(s) for u,v in by[l]};ne+=len(succ)
            assert not has_cycle(succ),(w,s)
        o=[(u,v,l) for u,v,l in arcs if l[0]+l[1]==1 and l[2]+l[3]==1 and l[4]==(0 if l[3] else 9)]
        live,_=prune(prev,o);assert not live
        print(w,len(prev),ne,len(o),'no cycles',flush=True)
if __name__=='__main__':main(int(sys.argv[1]) if len(sys.argv)>1 else 5)
