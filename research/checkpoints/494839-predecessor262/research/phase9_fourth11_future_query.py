"""Distinct fourth11 future join using the accepted same-row phase17 pair.
The old CP256 transition search is not executed.
"""
from pathlib import Path
import ast, hashlib, itertools, json, re
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research/phase9_fourth11_future_result.json'
if OUT.exists(): raise SystemExit('Read the retained future-join result.')
old=ROOT.parent/'checkpoint255/research/phase5_fourth9_fifth_head_query.py'
text=old.read_text();scope={'Path':Path,'ast':ast,'re':re}
exec(text[text.index('spec='):text.index('cuts=')],scope)
norm,step=(scope[k] for k in ('norm','step'))
cuts={9:(3,1),11:(3,0),13:(2,0),15:(2,1)}
prefixes={11:[1,7,6],12:[3,14,12],13:[8,8],14:[17,16],15:[8,15],16:[17,11],17:[10]}
cases=[];surviving={}
for p in range(19):
    good=[]
    for bits in itertools.product((0,1),repeat=9):
        q=[5,12,14,11,p];trace=[];rejected=None
        for t in range(9,18):
            c=bits[t-9]
            if t in cuts:
                i,v=cuts[t]
                if norm(q[i:][::-1],c)[1]!=v:
                    rejected={'phase':t,'kind':'CUT'};break
            if t in prefixes and q[:len(prefixes[t])]!=prefixes[t]:
                rejected={'phase':t,'kind':'PREFIX'};break
            if t==17:
                pair=(q[1],norm(q[2:][::-1],c)[1])
                if pair not in ((0,1),(2,1),(5,0),(7,0)):
                    rejected={'phase':17,'kind':'PAIR'}
                break
            r=step(t,q,c)
            trace.append({'phase':t,'src':q,'inlet':c,'dst':r})
            q=r
        record={'p':p,'bits':bits,'rejected':rejected}
        if rejected is None:
            record['trace']=trace;record['q17']=q;good.append(record)
        cases.append(record)
    surviving[p]={'count':len(good),'phase9_suffix_bits':sorted({r['bits'][0] for r in good}),
                  'first_witness':good[0] if good else None}
result={'status':'COMPUTATIONAL_FUTURE_JOIN_ONLY','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'reused_definitions_sha256':hashlib.sha256(old.read_bytes()).hexdigest(),
        'accepted_phase17_actual':'e3fe44c855ffeddfac82795993d8189b5921db80',
        'cases':cases,'surviving':surviving,'original_query_replays':0,
        'scope':'Necessary finite projection with actual forced prefixes/cuts and actual phase17 pair. No actual caps witness or uncompiled exclusion is asserted.'}
OUT.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({'assignments':len(cases),'surviving':{p:{k:v for k,v in r.items() if k!='first_witness'} for p,r in surviving.items() if r['count']}}))
