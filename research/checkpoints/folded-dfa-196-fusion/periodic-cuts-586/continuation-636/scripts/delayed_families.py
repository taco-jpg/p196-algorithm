#!/usr/bin/env python3
"""Finite exact decimal diagnostics, with timeout/nonhit reported as unknown."""
import json
from pathlib import Path
import sys
import time

sys.set_int_max_str_digits(0)
ROOT=Path(__file__).resolve().parent

def realize(pairs):
    high=[min(x,9) for x in pairs]
    low=[x-y for x,y in zip(pairs,high)]
    return int(''.join(map(str,high+low[::-1])))

def hit(pairs, horizon):
    n=realize(pairs)
    for t in range(1,horizon+1):
        n+=int(str(n)[::-1])
        s=str(n)
        if s==s[::-1]:return {'palindrome_step':t,'digits':len(s),'value':s}
    return {'palindrome_step':None,'status':'unknown beyond tested horizon','horizon':horizon,'last_digits':len(str(n))}

families={
    'one_A_many_B':lambda r:[11,0]+[15,8]*(r+1),
    'balanced_20_insertions':lambda r:[11,0]+[2,0]*r+[15,8]+[2,0]*r,
    'balanced_110_insertions':lambda r:[11,0]*(r+1)+[15,8]+[11,0]*r,
}
started=time.monotonic()
records=[]
for name, make in families.items():
    for r in range(1,25):
        records.append({'family':name,'parameter':r,**hit(make(r),1000)})
    print(name,[(d['parameter'],d['palindrome_step']) for d in records if d['family']==name],flush=True)
(ROOT/'delayed_families.json').write_text(json.dumps({'kind':'finite diagnostic only','horizon':1000,'parameters':'1..24 inclusive','elapsed_seconds':time.monotonic()-started,'records':records},indent=2)+'\n')
