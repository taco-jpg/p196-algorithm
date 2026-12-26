#!/usr/bin/env python3
"""Independent arithmetic checks of the saved constructive outputs.

No SAT solver is called. An open temporal strip is checked only as an open
strip: its interior high inlet may differ by phase. This is not an orbit.
"""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'t12_attempt'

def literal(row,inlet):
    left=[];a=0
    for x in row:
        left.append((x+a)%10);a=(x+a)//10
    right=[0]*len(row);b=inlet
    for j in range(len(row)-1,-1,-1):
        right[j]=(row[j]+b)%10;b=(row[j]+b)//10
    if b:out=[left[0]+1]+[left[j]+right[j-1] for j in range(1,len(row))]
    else:out=[x+y for x,y in zip(left,right)]
    return out,b,a

def verify_rows(rows):
    N=len(rows);c=[];A=[]
    for t,row in enumerate(rows):
        assert all(isinstance(x,int) and 0<=x<=18 for x in row)
        allowed=[]
        for inlet in [0,1]:
            out,g,a=literal(row,inlet)
            if g==int(t%4==0) and out==rows[(t+1)%N]:allowed.append(inlet)
        assert allowed,(t,'no admissible high inlet')
        c.append(a);A.append(sum(1<<b for b in allowed))
    return {'c':c,'A':A,'x':[row[-1] for row in rows]}

def minimal_period(rows):
    return next(n for n in range(1,len(rows)+1) if len(rows)%n==0 and all(rows[t]==rows[t%n] for t in range(len(rows))))

def main():
    known=json.loads((BASE/'control_w9.json').read_text())['exterior_rows']
    records=[]
    for name in ['positive_control.json','positive_control_v2.json','path_positive_control.json','path_positive_control_lookahead.json']:
        path=HERE/name
        if not path.exists():continue
        d=json.loads(path.read_text());assert d['control'] is True
        rows=d['candidate']['root_rows'];assert rows==known
        verify_rows(rows)
        records.append({'file':name,'status':'PASS','meaning':'Reconstructed all published B34 rows from the first 30 columns','phases':len(rows),'width':len(rows[0])})
    fixtures={x['id']:x['rows'] for x in json.loads((BASE/'birth_prefixes.json').read_text())}
    for path in sorted(HERE.glob('path_birth48*.json')):
        d=json.loads(path.read_text());p=d.get('finite_prefix')
        if p is None:continue
        rows=p['rows'];original=fixtures[p['id']];w=len(original[0])
        assert all(row[:w]==old for row,old in zip(rows,original))
        assert len(rows[0])==w+p['added_width']
        assert verify_rows(rows)==p['terminal_interface']
        records.append({'file':path.name,'status':'PASS','meaning':'Admissible finite rooted temporal prefix only','source_case':p['id'],'phases':len(rows),'minimal_period':minimal_period(rows),'width':len(rows[0]),'added_width':p['added_width']})
    out={'status':'PASS','checks':records,'scope':'Functional arithmetic validation only; no complete-number return or uniform pumping certificate.'}
    (HERE/'verification.json').write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps(out))

if __name__=='__main__':main()
