from collections import defaultdict,deque
from pathlib import Path
import networkx as nx
E=defaultdict(set)
for m in range(7):
    lines=Path(f'mode{m}.log').read_text().splitlines()
    assert any(l.startswith('NFA states ') and l.endswith('COMPLETE') for l in lines)
    assert 'surviving vertices 0' in lines
    for l in lines:
        if l.startswith('edge '):
            a,b,x,y,c,d=map(int,l.split()[1:]); E[((a,c),(b,d),x,y)].add(m)
G=nx.DiGraph((u,v) for u,v,_,_ in E)
assert len(E)==54264 and len(G)==11184 and len(G.edges)==54264
S=[s for s in nx.strongly_connected_components(G) if len(s)>1 or G.has_edge(next(iter(s)),next(iter(s)))]
assert sorted((len(s),len(G.subgraph(s).edges)) for s in S)==[(100,497),(100,497)]
P=defaultdict(set)
for s in S:
    for (u,v,x,y),ms in E.items():
        if u in s and v in s:P[u[0],v[0],x,y].update(ms)
assert len(P)==20
for k,v in sorted(P.items()):print(k,sorted(v))
# The first macro has an exact deterministic letter relation, so compatibility.py
# exhaustively checks the second macro's entire input language on its image.
import json
J=json.loads(Path('compatibility.json').read_text()); assert len(J)==24
assert all(x['arcs']==0 and x['terminal_triples']==0 for x in J)
for a,b,c in [(2342,2620,2895),(3937,4347,1587)]:
    e1=[(k,v) for k,v in P.items() if k[0:2]==(a,b)]
    e2=[(k,v) for k,v in P.items() if k[0:2]==(b,c)]
    assert len(e1)==len(e2)==1 and e1[0][1]=={2,5} and e2[0][1]=={0,1,2,3,4,6}
    assert {k[1] for k in P if k[0]==b}=={c}
    assert {(tuple(x['path']),tuple(x['modes'])) for x in J if x['path']==[a,b,c]}=={((a,b,c),(m,n)) for m in [2,5] for n in [0,1,2,3,4,6]}
    # Every infinite path must eventually stay in a cyclic SCC; no edge a->b
    # in that SCC can be followed by any allowed internal b->c edge.
    G.remove_edges_from([(u,v) for u,v in G.edges if u[0]==a and v[0]==b])
assert nx.is_directed_acyclic_graph(G)
print('PASS union variable-center obstruction; residual DAG longest path',nx.dag_longest_path_length(G))
