#!/usr/bin/env python3
"""One finite scout of the NEW 190 odd-source-center pairs.
These numerical observations are unverified until corresponding Lean gates pass.
No original trajectories, earlier pair census, or solver traces are evaluated.
"""
import hashlib,json
from pathlib import Path
ROOT=Path(__file__).resolve().parent

def low(w):
    return w<=4 or 9<=w<=14

def weight(x):
    return x%10+x//10

def mix(x,y,a,b):
    return (y+(x+a)//10)%10+(x+(y+b)//10)%10

def actual_center(x,d,c):
    return mix(x,2*d,c,(x+c)//10)

def fixed_guard(x,d,c):
    if x==9:
        return d<=2 or 5<=d<=6 or (d==7 and c==0) or (d==9 and c==1)
    return low(weight(x)+weight(2*d))

def allowed(x,d):
    if x==9:
        return d<=2 or 5<=d<=7 or d==9
    return low(weight(x)+weight(2*d))

rows=[]
for x in range(19):
    for d in range(10):
        witnesses=[]
        for c in range(2):
            w=actual_center(x,d,c)
            holds=low(w)
            assert holds == fixed_guard(x,d,c),(x,d,c,w)
            if x!=9:
                assert w==weight(x)+weight(2*d),(x,d,c,w)
            if holds:
                witnesses.append({'c':c,'c1':(x+c)//10,'w':w})
        assert bool(witnesses)==allowed(x,d),(x,d,witnesses)
        rows.append({'x':x,'d':d,'allowed':bool(witnesses),'witnesses':witnesses})
result={
    'status':'unverified finite scout; no Lean launch',
    'bounds':{'x':[0,18],'d':[0,9],'c':[0,1]},
    'predicate':'exists c in {0,1}: LowSource(mix(x,2*d,c,(x+c)//10))',
    'new_pair_count':190,
    'allowed_count':sum(r['allowed'] for r in rows),
    'excluded_count':sum(not r['allowed'] for r in rows),
    'fixed_carry_allowed_count':sum(len(r['witnesses']) for r in rows),
    'allowed_by_x':{str(x):[r['d'] for r in rows if r['x']==x and r['allowed']] for x in range(19)},
    'rows':rows,
}
(ROOT/'scout.json').write_text(json.dumps(result,indent=2)+'\n')
summary={k:v for k,v in result.items() if k!='rows'}
(ROOT/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(ROOT/'scout_receipt.json').write_text(json.dumps({'command':['python3',str(Path(__file__).resolve())],'exit_code':0,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'result_sha256':hashlib.sha256((ROOT/'scout.json').read_bytes()).hexdigest(),'status':'numerical scout only'},indent=2)+'\n')
print(json.dumps(summary,indent=2))
