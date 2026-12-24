#!/usr/bin/env python3
"""Exact local projection for the claimed 100 overflow-preimage adjacency.
This computes only 19^2 * 4 scalar assignments, not physical trajectories.
Witness carries are existential and need not be globally coherent.
"""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent

def mix(x,y,a,b):
    return (y+(x+a)//10)%10+(x+(y+b)//10)%10

def low(s):
    return s <= 4 or 9 <= s <= 14

def weight(x):
    return x%10+x//10

def nine_neighbor(x):
    return x <= 5 or 10 <= x <= 14 or x == 18

def symbolic(x,y):
    if x == 9:
        return y == 9 or nine_neighbor(y)
    if y == 9:
        return nine_neighbor(x)
    return low(weight(x)+weight(y))

rows=[]
allowed=[]
for x in range(19):
    row=[]
    for y in range(19):
        witnesses=[{'a':a,'b':b,'mix':mix(x,y,a,b)} for a in range(2) for b in range(2) if low(mix(x,y,a,b))]
        actual=bool(witnesses)
        assert actual == symbolic(x,y), (x,y,witnesses)
        assert actual == symbolic(y,x)
        rows.append({'x':x,'y':y,'allowed':actual,'witnesses':witnesses})
        if actual:
            allowed.append([x,y])
            row.append(y)
    print(f'{x}: {row}')
result={
    'scope':'Exact scalar existential projection only; not whole-word carry coherence or actual196 occurrence.',
    'bounds':{'x':[0,18],'y':[0,18],'a':[0,1],'b':[0,1]},
    'predicate':'exists binary a,b: mix(x,y,a,b)<=4 or 9<=mix(x,y,a,b)<=14',
    'mix':'(y+(x+a)//10)%10+(x+(y+b)//10)%10',
    'symbolic':'x=9 ? (y=9 or y<=5 or 10<=y<=14 or y=18) : y=9 ? (x<=5 or 10<=x<=14 or x=18) : LowSource(weight(x)+weight(y))',
    'weight':'x%10+x//10',
    'total_pairs':361,
    'allowed_count':len(allowed),
    'forbidden_count':361-len(allowed),
    'allowed_pairs':allowed,
    'rows':rows,
}
(ROOT/'pair_relation.json').write_text(json.dumps(result,indent=2)+'\n')
summary={k:v for k,v in result.items() if k not in ('rows','allowed_pairs')}
(ROOT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
