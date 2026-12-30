"""Replay candidate failures, learned cuts and inherited cut arithmetic."""
import json
from pathlib import Path
import sys
from collections import Counter

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'power-refinement'))
from audit_models import first_pal,fold,ordinary,run,step

def canonical(transitions):
    order=[0]
    ids={0:0}
    normal=[]
    for q in order:
        row=[]
        for r in transitions[q]:
            if r not in ids:
                ids[r]=len(order)
                order.append(r)
            row.append(ids[r])
        normal.append(tuple(row))
    return tuple(normal)

def audit(root,ranks,older):
    root=Path(root)
    rank_rows=json.loads(Path(ranks).read_text())
    old={canonical(table) for directory in older for f in Path(directory).glob('*/*.json')
         if (table:=json.loads(f.read_text()).get('transition')) is not None}
    orbit=[196]
    for _ in range(125):
        orbit.append(step(orbit[-1]))
    results=Counter()
    cuts=set()
    tables=set()
    equivalent=0
    for path in sorted(root.glob('k*/*.json')):
        data=json.loads(path.read_text())
        T,F=data['transition'],data['terminal']
        n=int(path.parent.name[1:])
        assert len(T)==len(F)==n
        assert all(len(r)==19 and all(type(x)==int and 0<=x<n for x in r) for r in T)
        assert all(len(r)==11 and all(type(x)==bool for x in r) for r in F)
        identity=canonical(T)
        equivalent += identity in tables or identity in old
        tables.add(identity)
        def accepted(w):
            q,z=run(T,w)
            return F[q][z]
        assert all(accepted(fold(n)) for n in orbit[:48])
        for row in rank_rows:
            states={run(T,p+'A')[0] for p in row['clique']}
            assert len(states)==len(row['clique'])
        cs=data['counterexamples']
        assert len(cs)==40
        for u,v in cs:
            assert accepted(u) and not accepted(v) and fold(step(ordinary(u)))==v
        trace=path.with_suffix('.cuts').read_text().splitlines()
        assert trace
        for line in trace:
            t,d,w=line.split()
            t,d=int(t),int(d)
            assert 0<=t<=125 and 0<=d<=96
            real=fold(orbit[t])
            assert run(T,real)==run(T,w)
            first_pal(ordinary(w),d)
            assert real[-1]==w[-1]
            p,q=real[:-1],w[:-1]
            while p and q and p[-1]==q[-1]:
                p,q=p[:-1],q[:-1]
            assert p!=q
            cuts.add(tuple(sorted((p,q))))
        results[n]+=1
    print('Trial tables by size:', sorted(results.items()))
    print(f'Checked {sum(results.values())*40} failed implications and {len(cuts)} distinct reusable cuts.')
    print(f'Equivalent to an earlier reachable transition table in the checked model sets: {equivalent}.')
    assert equivalent==0

if __name__=='__main__':
    audit(sys.argv[1],sys.argv[2],sys.argv[3:])
