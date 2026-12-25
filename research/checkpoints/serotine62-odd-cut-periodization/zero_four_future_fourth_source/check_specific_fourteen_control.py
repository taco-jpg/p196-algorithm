"""Check one explicitly supplied hand-derived word; no orbit or inverse search."""
from pathlib import Path
import json

def advance(q):
    c=[0]
    d=[]
    for x in q:
        d.append((x+c[-1])%10)
        c.append((x+c[-1])//10)
    if c[-1]:
        d.append(c[-1])
    return [x+y for x,y in zip(d,reversed(d))],c,d

Q=[11,0,4,14,18,7,7,18,14,4,0,11]
rows=[]
q=Q
for name in ['Q','A','B','S']:
    nxt,c,d=advance(q)
    rows.append({'row':name,'coefficients':q,'carries':c,'emitted_digits':d,'next_coefficients':nxt})
    q=nxt
assert [r['carries'][-1] for r in rows]==[1,0,0,0]
assert all(x<=9 for x in rows[-1]['coefficients'])
assert rows[-1]['emitted_digits']==list(reversed(rows[-1]['emitted_digits']))
assert Q[3]==14
out={'status':'EXPLICIT_SINGLE_CONTROL_COMPUTATIONAL_CHECK_ONLY_AWAIT_LEAN','enumeration_runs':0,'inverse_queries':0,'rows':rows,'scope':'Admissible Q local future, including all-S-small and final emitted palindrome; no actual196 ancestry claim'}
p=Path(__file__).with_name('specific_fourteen_control.json')
p.write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
