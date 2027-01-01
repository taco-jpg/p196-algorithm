"""Exact finite-graph arithmetic, not Lean-kernel checked.
Scope: co-moving local returns with (FG)^2 or (FG)^4 and displacement
1 or 2, eventually equal to a genuine chiral p3 body on the right.
The actual initial gate is absent at every finite stationary head width.
This does NOT rule out other calendars, drift speeds, longer temporal
returns, unbounded head collars, or general decimal Lychrel existence.

Construction: reverse spatial graph has a queue of the previous d phase-0
coefficients. A column's final output equals the oldest queue coefficient
at the source; the current coefficient is the newest queue coefficient at
the target. All transition equations are those of the original folded
carry transducer. For head peeling, temporal edges are reversed spatial
paths of length d. A peeled-column vertex records a full local time trace,
both boundary ports, and start/end coefficients. Macro edges enforce exact
start/end equality, not a projection-only compatibility test. Cyclic SCC
pruning preserves all periodic solutions. A labeled strong forward
bisimulation quotient preserves every infinite labeled path. The head
gate requires the real initial ports AND every leading coefficient >0.
The exact labeled fixed point, not merely equal graph sizes, proves the
all-width scope. Requires Python 3 and networkx.
"""
import collections,itertools,functools,networkx as nx
def ring(r,g):
    q=r*5;l=[0];h=[0]*(len(q)+1)
    for x in q:l.append((x+l[-1])//10)
    for i in range(len(q)-1,-1,-1):h[i]=(q[i]+h[i+1])//10
    return tuple((q[i]+l[i])%10+((q[i-1]+h[i])%10 if g else (q[i]+h[i+1])%10) for i in range(6,9))
def port(r,g,i):
    l=next(r[j%3]//10 for j in (i-1,i-2) if r[j%3]!=9)
    h=next(r[j%3]//10 for j in (i,i+1) if r[j%3]!=9)
    return (l,h,(r[(i-1)%3]+h)%10 if g else -1)
@functools.lru_cache(None)
def opts(p,g,x):
    ln,hn,dn=p;b=(x+hn)//10;hi=(x+hn)%10
    if g and dn!=hi:return ()
    return tuple(((a,b,d),(x+a)%10+(d if g else hi))
        for a in (0,1) if (x+a)//10==ln
        for d in (range(10) if g else [-1]))
def run(T):
    d=T//4;G=tuple(i%2 for i in range(T))
    def target(r):
        rs=[r]
        for g in G:rs.append(ring(rs[-1],g))
        assert rs[-1]==tuple(r[(i-d)%3] for i in range(3))
        return (tuple(port(rs[t],g,0) for t,g in enumerate(G)),tuple(r[j%3] for j in range(-d,0)))
    def pred(dst):
        ps,Q=dst
        def rec(t,x,P):
            if t==T:
                yield (tuple(P),(x,)+Q[:-1]);return
            for p,y in opts(ps[t],G[t],x):yield from rec(t+1,y,P+[p])
        yield from rec(0,Q[-1],[])
    starts=set(target(r) for r in itertools.permutations((8,9,10)))
    todo=collections.deque(starts);seen=set(starts);D=nx.DiGraph()
    D.add_nodes_from(starts)
    while todo:
        v=todo.popleft()
        for u in pred(v):
            D.add_edge(u,v)
            if u not in seen:seen.add(u);todo.append(u)
    cyc=[c for c in nx.strongly_connected_components(D) if len(c)>1 or any(D.has_edge(v,v) for v in c)]
    print("T",T,"reverse states",len(D),"arcs",D.number_of_edges(),"cyclic SCC sizes",sorted(map(len,cyc)))
    assert len(cyc)==1
    w=cyc[0];vs=sorted(w);ids={v:i for i,v in enumerate(vs)}
    labels=[v[0] for v in vs];edges=[]
    for v in vs:
        s={v}
        for _ in range(d):s={u for v0 in s for u in D.predecessors(v0) if u in w}
        edges.append({ids[u] for u in s})
    INIT=tuple((0,g,1 if g else -1) for g in G)
    @functools.lru_cache(None)
    def options(ps):
        out=[]
        def rec(t,x,P,tr):
            if t==T:out.append((tuple(P),tr[0],x,tuple(tr)));return
            for p,y in opts(ps[t],G[t],x):rec(t+1,y,P+[p],tr+[x])
        for x in range(19):rec(0,x,[],[])
        return out
    def cyclic_graph(lab,ed):
        H=nx.DiGraph();H.add_nodes_from(range(len(lab)))
        H.add_edges_from((i,j) for i,s in enumerate(ed) for j in s)
        cs=[c for c in nx.strongly_connected_components(H) if len(c)>1 or any(H.has_edge(v,v) for v in c)]
        keep=sorted(set().union(*cs)) if cs else []
        idx={v:i for i,v in enumerate(keep)}
        comp={v:i for i,c in enumerate(cs) for v in c}
        return [lab[v] for v in keep],[{idx[j] for j in ed[v] if j in idx and comp[j]==comp[v]} for v in keep]
    def quotient(lab,ed):
        ids={};cl=[ids.setdefault(p,len(ids)) for p in lab]
        while True:
            tab={};new=[tab.setdefault((cl[i],tuple(sorted({cl[j] for j in s}))),len(tab)) for i,s in enumerate(ed)]
            if len(tab)==len(set(cl)):cl=new;break
            cl=new
        L=[None]*len(set(cl));E=[set() for _ in L]
        for i,k in enumerate(cl):L[k]=lab[i];E[k].update(cl[j] for j in ed[i])
        return L,E
    prior=None
    for width in range(1,20):
        nodes=[];groups=[]
        for i,p in enumerate(labels):
            by=collections.defaultdict(list)
            for p0,x,y,tr in options(p):
                v=len(nodes);nodes.append((i,p0,x,y,tr));by[x].append(v)
            groups.append(by)
        ed=[{v for j in edges[i] for v in groups[j].get(y,[])} for i,p,x,y,tr in nodes]
        first={i for i,(_,p,x,y,tr) in enumerate(nodes) if p==INIT and all(tr)}
        H=nx.DiGraph();H.add_nodes_from(first)
        H.add_edges_from((i,j) for i in first for j in ed[i] if j in first)
        assert nx.is_directed_acyclic_graph(H),("actual head",T,width)
        L,E=cyclic_graph([n[1] for n in nodes],ed)
        labels,edges=quotient(L,E)
        print("width",width,"classes",len(labels),"arcs",sum(map(len,edges)),"initial cycle absent")
        assert len(set(labels))==len(labels)
        sig=frozenset((p,frozenset(labels[j] for j in edges[i])) for i,p in enumerate(labels))
        if sig==prior:
            print("EXACT LABELED FIXED POINT",T,width)
            return
        prior=sig
    raise RuntimeError("no fixed point found")
if __name__=="__main__":
    run(4)
    run(8)
