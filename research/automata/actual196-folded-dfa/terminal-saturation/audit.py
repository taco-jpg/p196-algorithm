"""Check the terminal-saturation refutations by ordinary decimal reversal."""
import json
from pathlib import Path
import sys
from collections import Counter

root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root/'power-refinement'))
from audit_models import first_pal,fold,ordinary,run,step

def normalize(table):
    order=[0]
    ids={0:0}
    normal=[]
    for q in order:
        row=[]
        for r in table[q]:
            if r not in ids:
                ids[r]=len(order)
                order.append(r)
            row.append(ids[r])
        normal.append(tuple(row))
    return tuple(normal)

def audit(models,archived):
    orbit=[196]
    for _ in range(125):
        orbit.append(step(orbit[-1]))
    actual=[fold(x) for x in orbit]
    old={normalize(table) for folder in archived for f in Path(folder).glob('*/*.json')
         if (table:=json.loads(f.read_text()).get('transition')) is not None}
    counts=Counter()
    path_lengths=Counter()
    distinct=set()
    failed=0
    for f in sorted(Path(models).glob('k*/*.json')):
        d=json.loads(f.read_text())
        table,final=d['transition'],d['terminal']
        k=int(f.parent.name[1:])
        assert len(table)==len(final)==k
        assert all(len(row)==19 and all(type(x)==int and 0<=x<k for x in row) for row in table)
        assert all(len(row)==11 and all(type(x)==bool for x in row) for row in final)
        ident=normalize(table)
        assert ident not in old and ident not in distinct
        distinct.add(ident)
        def accept(w):
            q,z=run(table,w)
            return final[q][z]
        assert all(accept(w) for w in actual[:48])
        assert len(d['counterexamples'])==28
        for u,v in d['counterexamples']:
            assert accept(u) and not accept(v) and fold(step(ordinary(u)))==v
            failed+=1
        t,h,*path=f.with_suffix('.terminal').read_text().split()
        t,h=int(t),int(h)
        assert 0<=t<=125 and 0<=h<=36 and path
        if k in {46,47,49,53,55,57,61,63}:
            assert t==0
        if k in {47,49,55,57,63}:
            seed_state=table[0][7]
            for q,row in enumerate(table):
                assert 0 not in row
                assert all(v!=seed_state or (q,x)==(0,7) for x,v in enumerate(row))
        u=actual[t]
        for w in path:
            assert run(table,u)==run(table,w)
            u=fold(step(ordinary(w)))
        first_pal(ordinary(path[-1]),h)
        counts[k]+=1
        path_lengths[len(path)]+=1
    print('Distinct transition tables by size:',sorted(counts.items()))
    print('Refutation path lengths:',sorted(path_lengths.items()))
    print(f'PASS: {sum(counts.values())} terminal-independent refutations and {failed} literal closure failures.')

if __name__=='__main__':
    audit(sys.argv[1],sys.argv[2:])
