"""Find a large known clique of prefix inequalities for each final letter."""
import itertools
import json
import sys
from pathlib import Path

def best_clique(vertices, graph):
    ids = {w:i for i,w in enumerate(vertices)}
    adjacent = [sum(1<<ids[x] for x in graph[v]) for v in vertices]
    best = []
    def search(chosen, candidates):
        nonlocal best
        if len(chosen)>len(best):
            best=list(chosen)
        if candidates.bit_count()<=len(best)-len(chosen):
            return
        rest=candidates
        order=[]
        colors=0
        while rest:
            colors+=1
            col=rest
            while col:
                b=col & -col
                u=b.bit_length()-1
                rest^=b
                col&=rest & ~adjacent[u]
                order.append((u,colors))
        for u,c in reversed(order):
            if len(chosen)+c<=len(best):
                return
            search(chosen+[u],candidates & adjacent[u])
            candidates^=1<<u
    search([], (1<<len(vertices))-1)
    return sorted(vertices[i] for i in best)

def select(src,dst):
    graph=[{} for _ in range(19)]
    witnesses=[{} for _ in range(19)]
    for line in Path(src).read_text().splitlines():
        if not line.startswith('edge '):
            continue
        _, l, x, y, t, d, r = line.split()
        l,t,d,r = map(int,(l,t,d,r))
        assert x>y and x[-1]==y[-1]==chr(l+97)
        g=graph[l]
        g.setdefault(x,set()).add(y)
        g.setdefault(y,set()).add(x)
        witnesses[l][y,x]=[t,d,1-r]
    out=[]
    for x,g in enumerate(graph):
        vertices=sorted(g,key=lambda p:(-len(g[p]),p))
        c=best_clique(vertices,g)
        records=[witnesses[x][p,q] for p,q in itertools.combinations(c,2)]
        out.append(dict(letter=x,clique=c,witnesses=records))
        print(x,len(c),c,flush=True)
    Path(dst).write_text(json.dumps(out,separators=(',',':'))+'\n')

if __name__=='__main__':
    select(*sys.argv[1:])
