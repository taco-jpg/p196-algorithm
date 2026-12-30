"""Find simultaneous state-capacity requirements for fixed DFA quotients."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys


def single_pair(actual, time, path, arithmetic, strip):
    fold,ordinary,step=arithmetic
    pairset=set()
    u=actual[time]
    for w in path:
        assert u[-1]==w[-1]
        a,b=u[:-1],w[:-1]
        if strip:
            while a and b and a[-1]==b[-1]:
                a,b=a[:-1],b[:-1]
        if a!=b:
            pairset.add(tuple(sorted((a,b))))
        u=fold(step(ordinary(w)))
    n=str(step(ordinary(path[-1])))
    assert n==n[::-1]
    if len(pairset)==1:
        return next(iter(pairset))
    return None


def largest_clique(graph):
    best=[]
    def search(chosen,candidates,excluded):
        nonlocal best
        if len(chosen)+len(candidates)<=len(best):
            return
        if not candidates:
            best=chosen
            return
        pivot=min(candidates|excluded,key=lambda v:(-len(graph[v]&candidates),v))
        for vertex in sorted(candidates-graph[pivot]):
            if len(chosen)+len(candidates)<=len(best):
                break
            search(chosen+[vertex],candidates&graph[vertex],excluded&graph[vertex])
            candidates.remove(vertex)
            excluded.add(vertex)
    search([],set(graph),set())
    return sorted(best)


def analyze(args):
    sys.path.insert(0,args.library)
    sys.path.insert(0,args.parity)
    from audit_models import fold,ordinary,run,step
    from lift import canonical,rows
    actual=[]
    n=196
    for _ in range(126):
        actual.append(fold(n))
        n=step(n)
    edges={}
    for folder in args.history:
        for proof in sorted(Path(folder).glob('*/*.quotient')):
            for time,path in rows(proof.read_text()):
                for strip in (False,True):
                    pair=single_pair(actual,time,path,(fold,ordinary,step),strip)
                    if pair is None:
                        continue
                    cost=(sum(map(len,path))+len(actual[time]),len(path),time,tuple(path),strip)
                    if pair not in edges or cost<edges[pair][0]:
                        edges[pair]=(cost,dict(time=time,inputs=path,trim_shared_suffix=strip))
    results={}
    for path in sorted(Path(args.bases).glob('*/*.json')):
        table=canonical(json.loads(path.read_text())['transition'])[0]
        graphs=defaultdict(lambda:defaultdict(set))
        for a,b in edges:
            q=run(table,a+'A')[0]
            if q==run(table,b+'A')[0]:
                graphs[q][a].add(b)
                graphs[q][b].add(a)
        found=[]
        for q,graph in sorted(graphs.items()):
            clique=largest_clique(graph)
            assert len(clique)>=2
            witnesses=[dict(prefixes=[a,b],**edges[a,b][1]) for a,b in combinations(clique,2)]
            found.append(dict(state=q,prefixes=clique,witnesses=witnesses))
        result=dict(base_states=len(table),bound=len(table)+sum(len(c['prefixes'])-1 for c in found),
                    widest=max((len(c['prefixes']) for c in found),default=1),cliques=found)
        results[str(path.relative_to(args.bases).with_suffix(''))]=result
    print('single-pair arithmetic witnesses',len(edges),'over',len(results),'base tables')
    for name,row in results.items():
        print(name,'base',row['base_states'],'refinement bound',row['bound'],'widest',row['widest'])
    Path(args.output).write_text(json.dumps(results,separators=(',',':'),sort_keys=True)+'\n')


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for key in ('library','parity','bases','output'):
        parser.add_argument(key)
    parser.add_argument('history',nargs='+')
    analyze(parser.parse_args())
