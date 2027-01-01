"""Original decimal folded arithmetic; paper/audit only, not Lean."""
from collections import deque
from itertools import product
import networkx as nx


def cyclic_step(q, g):
    n = len(q)
    l = int(next(x for x in reversed(q) if x != 9) > 9)
    h = int(next(x for x in q if x != 9) > 9)
    L, H = l, h
    A, B, ls, hs = [], [0]*n, [], [0]*n
    for x in q:
        ls.append(l)
        l, a = divmod(x+l, 10)
        A.append(a)
    for i in reversed(range(n)):
        h, B[i] = divmod(q[i]+h, 10)
        hs[i] = h
    assert (l,h) == (L,H)
    return tuple(A[i]+B[(i-g)%n] for i in range(n)), tuple((ls[i],hs[i],B[i-1] if g else 0) for i in range(n))


def ring_control():
    count = hits = 0
    sizes = []
    for n in range(2,10):
        graph = nx.DiGraph()
        growth = set()
        for q in product((0,9,18), repeat=n):
            if len(set(q)) == 1:
                continue
            graph.add_node(q)
            count += 1
            for g in (0,1):
                z,_ = cyclic_step(q,g)
                if all(x%9 == 0 for x in z) and len(set(z)) > 1:
                    graph.add_edge(q,z)
                    if g:
                        growth.add((q,z))
        C = set().union(*(c for c in nx.strongly_connected_components(graph) if len(c)>1 or any(graph.has_edge(v,v) for v in c)))
        live = C | set().union(*(nx.ancestors(graph,v) for v in C))
        for q,z in growth:
            if z in live:
                assert n%3 == 0 and any(z == tuple(s if i%3==a else 9 for i in range(n)) for s in (0,18) for a in range(3))
                hits += 1
        sizes.append((n,len(live),len(C)))
    assert (count,hits) == (29496,168)
    print('RING CONTROL',count,hits,sizes)


def gf_edges(s):
    l,h,d,L,H = s
    for q in range(19):
        for hh in (0,1):
            if (q+hh)//10 != h:
                continue
            q1 = (q+l)%10+d
            for HH in (0,1):
                if (q1+HH)//10 != H:
                    continue
                q2 = (q1+L)%10+(q1+HH)%10
                yield ((q+l)//10,hh,(q+hh)%10,(q1+L)//10,HH),q,q1,q2

A=(0,0,0,0,0)
B=(1,1,0,0,0)
TILES={A:[((0,9,0),A),((0,18,0),A),((0,18,9),B)], B:[((9,18,0),A),((9,18,9),B)]}


def inverse_graph():
    P=list(product(range(2),range(2),range(10),range(2),range(2)))
    for pattern in [(0,18,18),(18,0,0)]:
        graph=nx.MultiDiGraph()
        graph.add_nodes_from((s,i) for s in P for i in range(3))
        for s in P:
            for ss,q,q1,q2 in gf_edges(s):
                for i in range(3):
                    if q2==pattern[i]:
                        graph.add_edge((s,i),(ss,(i+1)%3),q=q,q1=q1)
        components=[c for c in nx.strongly_connected_components(graph) if len(c)>1 or any(graph.has_edge(v,v) for v in c)]
        assert len(components)==1
        C=components[0]
        assert (len(graph),graph.number_of_edges(),len(C),graph.subgraph(C).number_of_edges())==(480,456,8,11)
        outside=graph.subgraph(set(graph)-C)
        assert nx.is_directed_acyclic_graph(outside) and nx.dag_longest_path_length(outside)==8
        assert all(v in C for v,w in graph.edges() if w in C)
        exits=[(v,w,d) for v,w,d in graph.edges(data=True) if v in C and w not in C]
        assert len(exits)==2 and all(graph.out_degree(w)==0 for v,w,d in exits)
        assert all(d['q']%9==d['q1']%9==0 for v,w,d in graph.edges(data=True) if v in C)
        if pattern==(0,18,18):
            assert {s for s,i in C if i==0}=={A,B}
            for s in (A,B):
                paths=[(s,(),())]
                for y in pattern:
                    paths=[(ss,word+(q,),middle+(q1,)) for v,word,middle in paths for ss,q,q1,q2 in gf_edges(v) if q2==y]
                loops={(word,ss) for ss,word,middle in paths if ss in (A,B)}
                assert loops==set(TILES[s])
                assert all(middle==(0,9,9) for ss,word,middle in paths if ss in (A,B))
        print('GF INVERSE',pattern,480,456,8,11,'outside depth 8; no ingress; two neutral exits to sinks')


CAPS=[(17,8,2,0,18,9),(8,16,10,2,9,9),(17,13,1,5,18,18),(8,12,5,6,14,18),(17,4,11,13,9,18),(8,12,6,6,4,9),(17,4,13,12,8,18),(8,12,8,7,11,17),(17,4,17,15,3,16)]
PATTERNS=[None,(0,9,9),(0,18,18),(9,9,18),(0,0,18),(9,0,9),(18,0,18),(18,9,9),(18,0,0)]
CAL=(1,0)*4
PORTS=[(1,1,0),(0,0,0),(1,0,8),(1,1,0),(1,0,8),(0,0,0),(1,1,9),(1,1,0)]


def cap_step(q,g,port):
    L,H,d=port
    l=0; h=H; low=[]; high=[]
    for x in q:
        l,a=divmod(x+l,10);low.append(a)
    for x in reversed(q):
        h,b=divmod(x+h,10);high.append(b)
    high.reverse()
    assert l==L and h==g
    if g:
        assert high[-1]==d
    return tuple(a+b for a,b in zip(low,[1]+high[:-1] if g else high))


def tile_words(k,port=B):
    if not k:
        yield (),port
        return
    for tile,end in TILES[port]:
        for rest,last in tile_words(k-1,end):
            yield tile+rest,last


def fold(n):
    s=list(map(int,str(n)));m=len(s)//2
    return tuple(s[i]+s[-1-i] for i in range(m)),2*s[m] if len(s)%2 else None


def realize(q):
    hi=[max(0,x-9) for x in q];lo=[x-h for x,h in zip(q,hi)]
    assert hi[0]>0
    return int(''.join(map(str,hi+lo[::-1])))


def physical_family():
    for t,g in enumerate(CAL):
        assert cap_step(CAPS[t],g,PORTS[t])==CAPS[t+1]
        if t>=2:
            q,p=cyclic_step(PATTERNS[t],g)
            assert q==PATTERNS[t+1] and p[0]==PORTS[t]
    count=0
    for k in range(1,8):
        for tile,last in tile_words(k):
            n=realize(CAPS[0]+tile)
            for t in range(9):
                G=(t+1)//2;length=3*k+G//2
                body=tile if not t else tuple(PATTERNS[t][i%3] for i in range(length))
                c=None if G%2==0 else PATTERNS[t][length%3]
                assert fold(n)==(CAPS[t]+body,c)
                assert str(n)!=str(n)[::-1]
                if t<8:
                    n+=int(str(n)[::-1])
            count+=1
    assert count==986
    print('PHYSICAL MIXED TILE',count,8*count,9*count)


def stationary_bridge():
    cal=(1,0)*6
    root=tuple((0,g,g) for g in cal)
    targets=set()
    for s in (0,18):
        for a in range(3):
            q=tuple(s if i==a else 18-s for i in range(3));q0=q;ports=[]
            for g in cal:
                q,p=cyclic_step(q,g);ports.append(p[0])
            assert q==q0
            targets.add(tuple(ports))
    assert len(targets)==6
    def edges(port,first=False):
        out=[];new=[]
        def rec(t,q,q0):
            if t==len(cal):
                if q==q0:out.append(tuple(new))
                return
            l,h,d=port[t];g=cal[t];L,a=divmod(q+l,10)
            for H in (0,1):
                hh,b=divmod(q+H,10)
                if hh!=h:continue
                new.append((L,H,b if g else 0));rec(t+1,a+(d if g else b),q0);new.pop()
        for q in range(int(first),19):rec(0,q,q)
        return out
    todo=deque();seen=set();nedge=0
    for v in edges(root,True):
        nedge+=1
        if v not in seen:seen.add(v);todo.append(v)
    while todo:
        for w in edges(todo.popleft()):
            nedge+=1
            if w not in seen:seen.add(w);todo.append(w)
    assert (len(seen),nedge,len(seen&targets))==(640,640,0)
    print('STATIONARY GF12',len(seen),nedge,len(targets),len(seen&targets))


if __name__=='__main__':
    ring_control()
    inverse_graph()
    physical_family()
    stationary_bridge()
    print('NEUTRAL_RENEWAL_AUDIT_PASS')
