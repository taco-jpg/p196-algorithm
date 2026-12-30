"""Direct prefix incompatibilities inside known transition quotients."""
import argparse
from collections import defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

import discover
from guards import HERE, actual, canonical, fold, ordinary, run, step
sys.path.insert(0,str(HERE.parent/'color-covers'))
from fiber_cliques import largest_clique

BASE = HERE.parent/'shortest-terminal-paths/models'


def inputs():
    for path in sorted(BASE.glob('*/*.json')):
        table = canonical(json.loads(path.read_text())['transition'])[0]
        yield str(path.relative_to(BASE).with_suffix('')),table


def check(p,q,code,seeds=actual,last=95):
    index,ops = code.split(':')
    assert 0 <= int(index) <= last
    w = seeds[int(index)]
    for op in ops:
        if op=='F':
            w = fold(step(ordinary(w)))
        else:
            assert op in 'LR'
            a,b = (p,q) if op=='L' else (q,p)
            assert w.startswith(a)
            w = b+w[len(a):]
    n = str(step(ordinary(w)))
    assert n==n[::-1]


def find(reps):
    results = {}
    edges = {}
    for key,table in inputs():
        groups = defaultdict(list)
        for p in reps:
            groups[run(table,p+'A')[0]].append(p)
        selected = {}
        for state,group in sorted(groups.items()):
            adj = defaultdict(set)
            for p,q in combinations(group,2):
                witness = discover.walk(((p,q),),600,50)
                if witness:
                    adj[p].add(q)
                    adj[q].add(p)
            clique = largest_clique(adj)
            if not clique:
                continue
            for p,q in combinations(clique,2):
                t,ops = discover.walk(((p,q),),600,50)
                moves = ''.join('F' if e==['F'] else 'L' if e==[p,q] else 'R' for e in ops)
                edges[p+':'+q] = str(t)+':'+moves
            selected[str(state)] = clique
        total = len(table)+sum(len(c)-1 for c in selected.values())
        results[key] = dict(size=len(table),minimum=total,groups=selected)
        print(key,len(table),total,flush=True)
    return dict(prefixes=len(reps),tables=results,witnesses=edges)


def audit(data,reps):
    assert len(reps)==data['prefixes']
    checked = set()
    totals = []
    assert set(data['tables'])==set(dict(inputs()))
    for key,table in inputs():
        row = data['tables'][key]
        assert row['size']==len(table)
        total = len(table)
        for state,c in row['groups'].items():
            assert c==sorted(set(c)) and len(c)>=2 and str(int(state))==state
            assert all(w in reps and str(run(table,w+'A')[0])==state for w in c)
            for p,q in combinations(c,2):
                label = p+':'+q
                check(p,q,data['witnesses'][label])
                checked.add(label)
            total += len(c)-1
        assert row['minimum']==total
        totals.append(total)
    assert checked==set(data['witnesses'])
    print('PASS',len(checked),'arithmetic traces,',len(totals),
          'quotient-specific minima from',min(totals),'to',max(totals))


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('output',type=Path)
    parser.add_argument('--shared')
    args=parser.parse_args()
    reps = sorted({w[:i] for w in actual[:96] for i in range(min(13,len(w)))})
    if args.shared:
        discover.initialize(args.shared)
        data = find(reps)
        args.output.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    audit(json.loads(args.output.read_text()),reps)
