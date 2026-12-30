"""New weaker three-cut/phase17 implication on saved future-join assignments."""
from pathlib import Path
import ast,hashlib,json,re
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'research/phase9_fourth11_minimal_gate_result.json'
if OUT.exists():raise SystemExit('Read the saved minimal-gate implication.')
old=ROOT.parent/'checkpoint255/research/phase5_fourth9_fifth_head_query.py'
text=old.read_text();s={'Path':Path,'ast':ast,'re':re};exec(text[text.index('spec='):text.index('cuts=')],s)
norm,step=s['norm'],s['step']
saved=json.loads((ROOT/'research/phase9_fourth11_future_result.json').read_text())
records=[]
for rec in saved['cases']:
    p=rec['p']
    if p not in (4,5,6,7,8,12,13):continue
    bits=rec['bits'];q=[5,12,14,11,p];gates=[]
    for t in range(9,18):
        c=bits[t-9]
        if t in (11,13,15):
            k,v={11:(3,0),13:(2,0),15:(2,1)}[t]
            gates.append(norm(q[k:][::-1],c)[1]==v)
        if t==17:gates.append((q[1],norm(q[2:][::-1],c)[1]) in ((0,1),(2,1),(5,0),(7,0)))
        else:q=step(t,q,c)
    target=(p==4 and bits[0]==0) or (p in (7,8) and bits[0]==1)
    records.append({'p':p,'bits':bits,'gates':gates,'target':target})
answer={'status':'COMPUTATIONAL_MINIMAL_GATE_ONLY','script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'saved_input_sha256':hashlib.sha256((ROOT/'research/phase9_fourth11_future_result.json').read_bytes()).hexdigest(),
        'records':records,'all_implications':all(not all(r['gates']) or r['target'] for r in records)}
OUT.write_text(json.dumps(answer,indent=2)+'\n')
print(json.dumps({'assignments':len(records),'antecedents':sum(all(r['gates']) for r in records),
                  'all_implications':answer['all_implications'],
                  'counterexamples':[r for r in records if all(r['gates']) and not r['target']][:3]}))
