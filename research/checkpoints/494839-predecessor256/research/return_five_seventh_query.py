"""New actual-return-five seventh-coefficient necessary conditions."""
from pathlib import Path
from itertools import product
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parents[1];PREV=ROOT.parent/'checkpoint255'
OUT=ROOT/'research'/'return_five_seventh_result.json'
if OUT.exists():raise SystemExit('Use the saved result.')
old=json.loads((PREV/'research/phase5_fourth9_fifth_head_result.json').read_text())
source=(PREV/'research/phase5_fourth9_fifth_head_query.py').read_text()
assert hashlib.sha256(source.encode()).hexdigest()==old['source_sha256']
core={'Path':Path,'ast':ast,'re':re};exec(source[source.index('spec='):source.index('cuts=')],core)
norm,step=core['norm'],core['step']
def five_tail(y,cuts):
    a,b,c,d,e=cuts
    return ((y==9 and (a,b,c,d,e)==(0,1,1,0,0)) or
            (y==16 and ((b==0 and d==1) or (b==1 and d==0 and e==0))) or
            (y==18 and (b,c,d,e)==(1,1,0,0)))
cases={}
for y in (9,16,18):
    for z in range(19):
        survivors=[]
        for bits in product((0,1),repeat=5):
            q=[17,3,6,10,5,y,z];cuts=[];trace=[]
            for t,c in enumerate(bits):
                k=6 if t==0 else 5
                cuts.append(norm(q[k:][::-1],c)[1])
                dst=step(t,q,c);trace.append({'phase':t,'src':q,'inlet':c,'dst':dst});q=dst
            if not five_tail(y,cuts):continue
            if q[:4]!=[7,10,3,9] or q[4] not in (9,11,12,13,14):continue
            survivors.append({'bits':bits,'actual_cut_values':cuts,'phase5':q,'trace':trace})
        cases[f'{y},{z}']={'survivors':survivors}
answer={'status':'COMPUTATIONAL_EVIDENCE_ONLY','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'reused_definition_sha256':old['source_sha256'],'five_tail_source':'6bd85bd2357db8baa1d9e1a59a581b60ffff7156',
        'fifth_source':'4591021d0e276a3f163f886498516504624172ba','cases':cases,
        'surviving_seventh':{y:[z for z in range(19) if cases[f'{y},{z}']['survivors']] for y in (9,16,18)},
        'scope':'Necessary early actual-cut and verified phase5 fifth constraints only.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n');print(json.dumps(answer['surviving_seventh']))
