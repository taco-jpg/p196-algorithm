"""Increase the clique in a destination fiber when an extension misses every old slot."""
import argparse
import json
from pathlib import Path
from itertools import combinations
from capacities import HERE, inputs, check, discover, run, actual, audit

FOCUS='k45p72/000'


def grow(key,table,base):
    initial = {}
    queue = [(0,'')]
    for i,p in queue:
        if i in initial:
            continue
        initial[i] = p
        for x,q in enumerate(table[i]):
            if q not in initial:
                queue.append((q,p+chr(97+x)))
    groups = base['tables'][key]['groups']
    reps = [list(groups.get(str(i),[initial[i]])) for i in range(len(table))]
    todo = [(i,p) for i,c in enumerate(reps) for p in c]
    # Newly added prefixes themselves become sources of extensions.
    for i,p in todo:
        for x,q in enumerate(table[i]):
            w = p+chr(97+x)
            if any(v==w or not discover.walk(((w,v),),480,45) for v in reps[q]):
                continue
            reps[q].append(w)
            todo.append((q,w))
            assert len(todo)<=500
    return reps


def witness(w,v):
    trace = discover.walk(((w,v),),480,45)
    if trace is None:
        return None
    t,ops = trace
    return str(t)+':'+''.join('F' if e==['F'] else 'L' if e==[w,v] else 'R' for e in ops)


def generate(base):
    tables = {}
    proofs = {}
    cuts = {}
    for key,table in inputs():
        reps = grow(key,table,base)
        for group in reps:
            for p,q in combinations(group,2):
                if p+':'+q not in base['witnesses']:
                    proof = witness(q,p)
                    assert proof
                    proofs[q+':'+p] = proof
        tables[key] = dict(base_states=len(table),bound=sum(map(len,reps)),
                           cliques=[dict(state=i,prefixes=c) for i,c in enumerate(reps)])
        if key==FOCUS:
            words = {p+chr(97+x) for c in reps for p in c for x in range(19)}
            words.update(w[:i] for w in actual[:96] for i in range(len(w)))
            for w in sorted(words):
                for q in reps[run(table,w+'A')[0]]:
                    if w!=q and (proof:=witness(w,q)):
                        cuts[w+':'+q] = proof
    return dict(tables=tables,proofs=proofs,cuts=cuts)


def validate(data,base):
    audit(base,sorted({w[:i] for w in actual[:96] for i in range(min(13,len(w)))}))
    used = set()
    totals = []
    assert set(data['tables'])==set(dict(inputs()))
    for key,table in inputs():
        row = data['tables'][key]
        assert row['base_states']==len(table)==len(row['cliques'])
        total = 0
        for i,clique in enumerate(row['cliques']):
            group = clique['prefixes']
            assert clique['state']==i and group and len(group)==len(set(group))
            assert all(run(table,p+'A')[0]==i for p in group)
            for p,q in combinations(group,2):
                if p+':'+q in base['witnesses']:
                    continue
                label = q+':'+p
                check(q,p,data['proofs'][label])
                used.add(label)
            total += len(group)
        assert total==row['bound']
        totals.append(total)
        if key==FOCUS:
            assert row['cliques'][0]['prefixes']==['']
            for label,proof in data['cuts'].items():
                p,q=label.split(':')
                assert p!=q and q in row['cliques'][run(table,p+'A')[0]]['prefixes']
                check(p,q,proof)
    assert used==set(data['proofs'])
    print('PASS',len(used),'new pair traces,',len(data['cuts']),'slot exclusions,',
          'minima from',min(totals),'to',max(totals),'and',data['tables'][FOCUS]['bound'],'for',FOCUS)


if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('file',type=Path)
    parser.add_argument('--shared')
    args=parser.parse_args()
    base=json.loads((HERE/'capacities.json').read_text())
    if args.shared:
        discover.initialize(args.shared)
        data=generate(base)
        args.file.write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
    validate(json.loads(args.file.read_text()),base)
