"""New scalar necessary-condition diagnostic for phase5 fourth d>=2.

This is not a physical-row search or a replay of a saved transition query.
All seven omitted carries remain independent. Its output is provisional
until an exact Lean statement is checked. Root owns d>=2; Frontier owns d1.
"""
from pathlib import Path
from itertools import product
import hashlib,json

ROOT=Path(__file__).resolve().parent
OUT=ROOT/'PHASE5_THREE_SCALAR_DIAGNOSTIC.json'
if OUT.exists(): raise SystemExit('Original result already exists; do not replay')
source=Path(__file__).read_bytes()
result={'status':'COMPUTATIONAL_EVIDENCE_ONLY','source_sha256':hashlib.sha256(source).hexdigest(),'domain':'2<=d<=18; seven independent bits a,b,c,e,f,g,h','physical_witness':False,'cases':{}}
for d in range(2,19):
    survivors=[]
    for a,b,c,e,f,g,h in product(range(2),repeat=7):
        A=(d+a)//10
        r=d%10+(d+a)%10
        B=(r+b)//10
        u=r%10+7+A+B
        C=(u+c)//10
        v=u%10+(u+c)%10
        D=(v+e)//10
        n=9+2*A+C
        z=(v+1)%10+4+2*A+C+D
        E=(z+f)//10
        if (n+E)//10!=1: continue
        k=n%10+(n+E)%10
        m=(z+n//10)%10+(z+f)%10
        F=(m+g)//10
        V=(k+1)%10+1+(k+F)//10
        W=(m+(k+1)//10)%10+(k+F)%10
        H=(W+h)//10
        if (V==2 and H==1) or (V==7 and H==0):
            survivors.append({'bits':[a,b,c,e,f,g,h],'phase11':[1,V,W],'cuts':[A,B,C,D,E,F,H]})
    result['cases'][str(d)]={'count':len(survivors),'survivors':survivors}
result['excluded_candidates']=[int(d) for d,r in result['cases'].items() if not r['count']]
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'status':result['status'],'counts':{d:r['count'] for d,r in result['cases'].items()},'excluded_candidates':result['excluded_candidates']}))
