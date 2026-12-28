"""Check the selected pairwise word-action witnesses by decimal arithmetic."""
from itertools import combinations
import json
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'power-refinement'))
from audit_models import first_pal,fold,ordinary,step

def audit(file):
    data=json.loads(Path(file).read_text())
    prefixes=data['words']
    assert len(prefixes)==len(set(prefixes))==45
    assert all(len(p)<=2 and all('a'<=c<='s' for c in p) for p in prefixes)
    actual=[196]
    for _ in range(95):
        actual.append(step(actual[-1]))
    n=0
    for (a,b),(t,k,d,r) in zip(combinations(prefixes,2),data['witnesses'],strict=True):
        assert r in (0,1) and 0<=t<=95 and 0<=d<=55
        u=fold(actual[t])
        p,q=(b,a) if r else (a,b)
        assert u[k:k+len(p)]==p and k+len(p)<len(u)
        alternate=u[:k]+q+u[k+len(p):]
        first_pal(ordinary(alternate),d)
        n+=1
    assert n==990
    print(f'PASS: {n} checked pairwise inequalities among {len(prefixes)} word actions.')

if __name__=='__main__':
    audit(sys.argv[1])
