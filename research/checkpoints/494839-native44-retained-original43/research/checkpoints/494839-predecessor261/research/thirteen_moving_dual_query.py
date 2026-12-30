"""New finite implication at moving8, distinct from the old forward search."""
from pathlib import Path
import ast, hashlib, itertools, json, re
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research/thirteen_moving_dual_result.json'
if OUT.exists(): raise SystemExit('Read the saved original finite implication result.')
old=ROOT.parent/'checkpoint255/research/phase5_fourth9_fifth_head_query.py'
text=old.read_text()
scope={'Path':Path,'ast':ast,'re':re}
exec(text[text.index('spec='):text.index('cuts=')],scope)
norm,step,low=(scope[k] for k in ('norm','step','low'))
cases=[]
for m in (13,17):
    for a,b,c,d,e in itertools.product((0,1),repeat=5):
        q5=[7,10,3,9,13,m]
        q6=step(5,q5,a)
        q7=step(6,q6,b)
        q8=step(7,q7,c)
        q9=step(8,q8,d)
        gates=[norm(q5[4:][::-1],a)[1]==1,
               norm(q6[4:][::-1],b)[1]==0,
               norm(q7[4:][::-1],c)[1]==1,
               norm(q9[3:][::-1],e)[1]==1]
        state=[norm(q8,low(8))[1],d,e,(q8[5]+d)%10]
        cases.append({'m':m,'bits':[a,b,c,d,e],'rows':[q5,q6,q7,q8,q9],
                      'gates':gates,'state':state,'antecedent':all(gates),
                      'dual':state==[1,0,0,9]})
result={'status':'COMPUTATIONAL_FINITE_IMPLICATION_ONLY',
        'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'reused_definition_file_sha256':hashlib.sha256(old.read_bytes()).hexdigest(),
        'cases':cases,'old_query_replays':0,
        'all_implications':all(not c['antecedent'] or c['dual'] for c in cases),
        'scope':'64 assignments; only the four accepted actual cuts are assumed. Kernel certificate and actual adapter remain separate obligations.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'cases':len(cases),'antecedents':sum(c['antecedent'] for c in cases),
                  'all_implications':result['all_implications'],
                  'antecedent_cases':[c for c in cases if c['antecedent']]}))
