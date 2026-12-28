"""New six-cell prefix question after the verified fifth alternatives."""
from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parents[1];PREV=ROOT.parent/'checkpoint255'
OUT=ROOT/'research'/'phase5_fourth9_sixth_head_result.json'
if OUT.exists():raise SystemExit('Read the saved result; no replay.')
old=json.loads((PREV/'research/phase5_fourth9_fifth_head_result.json').read_text())
source=(PREV/'research/phase5_fourth9_fifth_head_query.py').read_text()
assert hashlib.sha256(source.encode()).hexdigest()==old['source_sha256']
core={'Path':Path,'ast':ast,'re':re}
# Reuse only the pure definition block; the old query is never executed.
exec(source[source.index('spec='):source.index('cuts=')],core)
norm,step,left,cut=(core[k] for k in ['norm','step','left','cut'])
cuts={int(k):v for k,v in old['known_cuts'].items()}
prefixes={int(k):v for k,v in old['known_prefixes'].items()}
cases={}
for n in (9,11,12,13,14):
    for m in range(19):
        frontier={(7,10,3,9,n,m):[]};counts=[]
        for t in range(5,28):
            nxt={}
            for q,path in frontier.items():
                if t in prefixes and list(q[:len(prefixes[t])])!=prefixes[t]:continue
                for c in (0,1):
                    if t in cuts:
                        j,v=cuts[t]
                        if norm(list(q[j:])[::-1],c)[1]!=v:continue
                    r=step(t,q,c)
                    if not r or r[0]!=left[(t+1)%8][cut(t+1)%20]:continue
                    if t+1 in prefixes and r[:len(prefixes[t+1])]!=prefixes[t+1]:continue
                    nxt.setdefault(tuple(r),path+[{'phase':t,'src':q,'inlet':c,'dst':r}])
            frontier=nxt;counts.append([t+1,len(frontier)])
            if not frontier:break
        cases[f'{n},{m}']={'counts':counts,'survivors':[{'last':q,'trace':p} for q,p in frontier.items()]}
answer={'status':'COMPUTATIONAL_EVIDENCE_ONLY','source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'reused_definitions_sha256':old['source_sha256'],'fifth_theorem_source':'4591021d0e276a3f163f886498516504624172ba',
        'cases':cases,'surviving_sixth':{n:[m for m in range(19) if cases[f'{n},{m}']['survivors']] for n in (9,11,12,13,14)},
        'scope':'Independent omitted inlets and actual known prefixes/cuts; no full closure.'}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps(answer['surviving_sixth']))
