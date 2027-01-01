from collections import deque
from itertools import product
def rot(q):return min(q[i:]+q[:i] for i in range(len(q)))
def safe(q):return any(v>=10 for v in q) and any(v not in (0,11) for v in q)
def adv(q,g):
    p=len(q);a=next(int(v>=10) for v in q[::-1] if v!=9);b=next(int(v>=10) for v in q if v!=9)
    l=[];r=[]
    for v in q:l.append((v+a)%10);a=(v+a)//10
    for v in q[::-1]:r.append((v+b)%10);b=(v+b)//10
    r=r[::-1];return rot(tuple(l[i]+r[(i-g)%p] for i in range(p)))
def complete():
    roots={(rot((a,9,18-a,b,9,18-b)),h) for a,b in product(range(9),repeat=2) for h in range(1,19)}
    Q=deque(roots);seen=set(roots);bad=set();edges={};rev={}
    while Q:
        v=Q.popleft();q,h=v
        if not safe(q):bad.add(v);continue
        ns=[]
        for b in range(2):
            g=(h+b)//10;w=(adv(q,g),h%10+1 if g else 2*h+b);ns.append(w);rev.setdefault(w,set()).add(v)
            if w not in seen:seen.add(w);Q.append(w)
        edges[v]=ns
    initial_bad=len(bad);Q=deque(bad)
    while Q:
        w=Q.popleft()
        for v in rev.get(w,()):
            if v not in bad:bad.add(v);Q.append(v)
    good=seen-bad
    mixed={v for v in good if v[0][:3]!=v[0][3:]};degree={v:0 for v in mixed}
    for v in mixed:
        for w in edges[v]:
            if w in mixed:degree[w]+=1
    Q=deque(v for v,d in degree.items() if not d);deleted=0
    while Q:
        v=Q.popleft();deleted+=1
        for w in edges[v]:
            if w in mixed:
                degree[w]-=1
                if not degree[w]:Q.append(w)
    print('roots',len(roots),'seen',len(seen),'initial bad',initial_bad,'safe',len(good),'safe roots',len(good&roots),'mixed',len(mixed),'mixed deleted',deleted)
    assert (len(roots),len(seen),initial_bad,len(good),len(good&roots),len(mixed),deleted)==(810,5757,18,637,183,313,313)
    assert all(w[0][:3]==w[0][3:] for v in good-mixed for w in edges[v])
    import networkx as nx
    G=nx.DiGraph();G.add_nodes_from(good);G.add_edges_from((v,w) for v in good for w in edges[v]);s=[len(C) for C in nx.strongly_connected_components(G) if len(C)>1 or any(G.has_edge(v,v) for v in C)];print('cyclic SCC sizes',sorted(s));assert s==[180]
if __name__=='__main__':complete()
