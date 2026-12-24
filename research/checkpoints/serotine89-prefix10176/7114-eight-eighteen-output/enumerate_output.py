#!/usr/bin/env python3
"""Preliminary finite scalar evidence; Lean proof remains authoritative."""
from itertools import product
import json
from pathlib import Path
all_cases={}
for q3,E3,lo,hi in [(8,13,10,13),(18,18,14,18)]:
    vals=[]
    for X,a,b,c,d in product(range(lo,hi+1),range(2),range(2),range(2),range(2)):
        Y=(X+1)%10+(X+a)%10
        if (Y+b)//10 != (0 if q3==8 else 1):continue
        Z=(Y+1)%10+(Y+b)%10
        e=(Z+c)//10
        U=(Z+1)%10+(E3+e)%10
        if (U+d)//10!=1:continue
        V=U%10+(U+d)%10
        vals.append(dict(X=X,Y=Y,Z=Z,U=U,V=V,a=a,b=b,c=c,d=d,e=e))
    all_cases[str(q3)]={'status':'COMPUTATIONAL_EVIDENCE_ONLY','columns':{'X':'C4','Y':'D4','Z':'E4','U':'F4','V':'Q4','a':'Ccut(W-5)','b':'Dcut(W-5)','c':'Ecut(W-5)','d':'Fcut(W-4)','e':'Ecut(W-4)'},'cases':vals}
Path(__file__).with_name('scalar-evidence.json').write_text(json.dumps(all_cases,indent=2)+'\n')
print(json.dumps({k:len(v['cases']) for k,v in all_cases.items()}))
