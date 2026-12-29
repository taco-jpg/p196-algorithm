"""Replay every published model's failed implications and terminal-independent refutation."""
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'adjacent'))
from verify import first_pal, fold, realize, step

def ordinary(word):
    if len(word) != 1:
        return realize(word)
    n = ord(word)-66
    assert 1<=n<=9 and fold(n)==word
    return n

def run(table,word):
    q = 0
    for c in word[:-1]:
        q = table[q][ord(c)-97]
    return q,ord(word[-1])-65

def audit(root):
    root = Path(root)
    orbit = [196]
    for _ in range(95):
        orbit.append(step(orbit[-1]))
    models = set()
    bad = 0
    for f in sorted(root.glob('k*/*.json')):
        data = json.loads(f.read_text())
        table,accept = data['transition'],data['terminal']
        k = int(f.parent.name[1:])
        key = tuple(map(tuple,table))
        assert key not in models
        models.add(key)
        assert len(table)==len(accept)==k
        assert all(len(r)==19 and all(isinstance(x,int) and 0<=x<k for x in r) for r in table)
        assert all(len(r)==11 and all(isinstance(x,bool) for x in r) for r in accept)
        for n in orbit[:64]:
            q,z = run(table,fold(n))
            assert accept[q][z]
        for u,v in data['counterexamples']:
            assert fold(step(ordinary(u))) == v
            q,z = run(table,u)
            assert accept[q][z]
            q,z = run(table,v)
            assert not accept[q][z]
            bad += 1
        source,offset,altered = f.with_suffix('.refutation').read_text().split()
        t,d = int(source),int(offset)
        assert 0<=t<=95 and 0<=d<=96
        assert run(table,fold(orbit[t])) == run(table,altered)
        n = first_pal(ordinary(altered),d)
        print(k,f.stem,t,d+1,altered,n)
    assert len(models)==13 and bad==585
    print(f'PASS: {len(models)} distinct tables, {bad} literal failed implications and {len(models)} terminal-independent refutations.')

if __name__=='__main__':
    audit(sys.argv[1])
