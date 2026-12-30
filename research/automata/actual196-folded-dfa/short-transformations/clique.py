"""Select a largest clique in the finite word-action witness graph."""
from itertools import combinations
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'transition-images'))
from cliques import best_clique

def select(infile,outfile):
    edges={}
    graph={}
    for line in Path(infile).read_text().splitlines()[1:-1]:
        a,b,t,k,d,r=line.split()
        t,k,d,r=map(int,(t,k,d,r))
        a,b=(x.replace('_','') for x in (a,b))
        if a>b:
            a,b,r=b,a,1-r
        assert a!=b and (a,b) not in edges
        edges[a,b]=[t,k,d,r]
        graph.setdefault(a,set()).add(b)
        graph.setdefault(b,set()).add(a)
    vertices=sorted(graph,key=lambda p:(-len(graph[p]),len(p),p))
    ws=best_clique(vertices,graph)
    records=[edges[p,q] for p,q in combinations(ws,2)]
    print('action count',len(ws),'witnesses',len(records),'latest source',max(r[0] for r in records))
    print(ws)
    Path(outfile).write_text(json.dumps(dict(words=ws,witnesses=records),separators=(',',':'))+'\n')

if __name__=='__main__':
    select(*sys.argv[1:])
